//! Semantic analysis, bidirectional type checking, and fallibility propagation.

pub mod ebnf;
pub mod expr;
pub mod pat;
pub mod types;

use std::collections::{BTreeSet, HashMap, HashSet};

use dbt_antlr_codegen::inspect::{ElementKind, Quantifier as G4Quant};

use crate::ast::owned::{Decl, ProducesAttr, ProducesItem, RuleBody, Spec, TokenPat, TypeRef};
use crate::ast::{Quantifier as AstQuant, Span};
use crate::diag::DiagCollector;
use crate::projection::ProjectedCst;
use crate::schemas::{CtorTarget, GrammarSchema, SchemaEnv};

use self::ebnf::{align_rule_arm, describe_g4_elem, is_single_token_alt, single_token_alt_ids};
use self::expr::{DeclIndex, ExprChecker, LocalFnSig, RuleSig, is_unsupported_expr};
use self::types::{
    BuiltinTy, ExternFnId, LocalFnId, ProducesItemSpec, ProducesSpec, RuleId, Ty, TypedExternFn,
    TypedLocalFn, TypedRule, TypedRuleArm, TypedRuleKind, TypedSpec, TypedTokenMapArm,
    TypedTokenPat, UnwrapAlt,
};

struct PendingRule<'a> {
    id: RuleId,
    name: String,
    grammar_rule_index: usize,
    is_entry: bool,
    is_default: bool,
    params: Vec<(String, Ty)>,
    ret_ty: Ty,
    source: PendingRuleSource<'a>,
    span: Span,
}

enum PendingRuleSource<'a> {
    Extern {
        ctx_param: String,
        declared_fallible: bool,
        produces: Option<ProducesSpec>,
    },
    Unwrap,
    Body(&'a RuleBody),
}

struct PendingLocalFn<'a> {
    id: LocalFnId,
    name: String,
    params: Vec<(String, Ty)>,
    ret_ty: Ty,
    body: &'a crate::ast::owned::Expr,
    span: Span,
}

/// Runs semantic analysis and bidirectional type checking over `spec`.
pub fn check(
    spec: &Spec,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    diags: &mut DiagCollector,
) -> TypedSpec {
    let (
        extern_fns,
        extern_by_name,
        pending_local_fns,
        local_fn_sigs,
        local_fn_by_name,
        pending_rules,
        rule_sigs,
        rules_by_name,
        rules_by_grammar,
    ) = collect_declarations(spec, schemas, diags);

    let decl_index = DeclIndex {
        extern_fns: &extern_fns,
        extern_by_name: &extern_by_name,
        local_fn_sigs: &local_fn_sigs,
        local_fn_by_name: &local_fn_by_name,
        rule_sigs: &rule_sigs,
        rules_by_name: &rules_by_name,
        rules_by_grammar: &rules_by_grammar,
    };

    let mut local_fns: Vec<TypedLocalFn> = Vec::with_capacity(pending_local_fns.len());
    for plf in pending_local_fns {
        local_fns.push(check_local_fn(plf, schemas, projected, &decl_index, diags));
    }

    let mut rules: Vec<TypedRule> = Vec::with_capacity(pending_rules.len());
    let mut entry_rules = Vec::new();

    for pr in pending_rules {
        if pr.is_entry {
            entry_rules.push(pr.id);
        }
        let typed = check_pending_rule(pr, schemas, projected, &decl_index, diags);
        rules.push(typed);
    }

    propagate_fallibility(&mut rules, &mut local_fns);

    let any_fallible = rules.iter().any(|r| r.fallible)
        || local_fns.iter().any(|f| f.fallible)
        || extern_fns.iter().any(|f| f.fallible);

    TypedSpec {
        name: spec.name.as_str().to_owned(),
        asdl_module: spec.asdl_module.as_str().to_owned(),
        extern_fns,
        local_fns,
        rules,
        entry_rules,
        any_fallible,
    }
}

#[allow(clippy::type_complexity, clippy::too_many_lines)]
fn collect_declarations<'a>(
    spec: &'a Spec,
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> (
    Vec<TypedExternFn>,
    HashMap<String, ExternFnId>,
    Vec<PendingLocalFn<'a>>,
    Vec<LocalFnSig>,
    HashMap<String, LocalFnId>,
    Vec<PendingRule<'a>>,
    Vec<RuleSig>,
    HashMap<String, Vec<RuleId>>,
    HashMap<usize, Vec<RuleId>>,
) {
    let mut extern_fns = Vec::new();
    let mut extern_by_name = HashMap::new();
    let mut pending_local_fns = Vec::new();
    let mut local_fn_sigs = Vec::new();
    let mut local_fn_by_name = HashMap::new();
    let mut pending = Vec::new();
    let mut rule_sigs = Vec::new();
    let mut rules_by_name: HashMap<String, Vec<RuleId>> = HashMap::new();
    let mut rules_by_grammar: HashMap<usize, Vec<RuleId>> = HashMap::new();
    for decl in &spec.decls {
        match decl {
            Decl::ExternFn(ef) => {
                let name = ef.name.as_str().to_owned();
                if extern_by_name.contains_key(&name) || local_fn_by_name.contains_key(&name) {
                    diags.error(
                        "dbt_lower::E100",
                        ef.span,
                        format!("duplicate `extern fn {name}` declaration"),
                        "duplicate declaration",
                    );
                    continue;
                }
                let params = resolve_params(&ef.params, schemas, diags);
                let (ret_ty, fallible) = resolve_ret_type_ref(&ef.ret, schemas, diags);
                let produces = resolve_produces(ef.produces.as_deref(), &ret_ty, schemas, diags);
                let id = ExternFnId(extern_fns.len());
                extern_by_name.insert(name.clone(), id);
                extern_fns.push(TypedExternFn {
                    id,
                    name,
                    params,
                    ret_ty,
                    fallible,
                    produces,
                    span: ef.span,
                });
            }
            Decl::LocalFn(lf) => {
                let name = lf.name.as_str().to_owned();
                if extern_by_name.contains_key(&name) || local_fn_by_name.contains_key(&name) {
                    diags.error(
                        "dbt_lower::E100",
                        lf.span,
                        format!("duplicate function `{name}` declaration"),
                        "duplicate declaration",
                    );
                    continue;
                }
                let params = resolve_params(&lf.params, schemas, diags);
                let (ret_ty, explicit_res) = resolve_ret_type_ref(&lf.ret, schemas, diags);
                if explicit_res {
                    diags.error(
                        "dbt_lower::E105",
                        lf.span,
                        "`fn` return types do not need `Result<...>`; fallibility is propagated automatically",
                        "remove `Result<...>` wrapper",
                    );
                }
                let id = LocalFnId(pending_local_fns.len());
                local_fn_by_name.insert(name.clone(), id);
                local_fn_sigs.push(LocalFnSig {
                    params: params.clone(),
                    ret_ty: ret_ty.clone(),
                });
                pending_local_fns.push(PendingLocalFn {
                    id,
                    name,
                    params,
                    ret_ty,
                    body: &lf.body,
                    span: lf.span,
                });
            }
            Decl::ExternRule(er) => {
                let name = er.name.as_str().to_owned();
                let Some(g_idx) = lookup_grammar_rule(&name, er.span, &schemas.grammar, diags)
                else {
                    continue;
                };
                let params = resolve_params(&er.params, schemas, diags);
                let (ret_ty, declared_fallible) = resolve_ret_type_ref(&er.ret, schemas, diags);
                let produces = resolve_produces(er.produces.as_deref(), &ret_ty, schemas, diags);
                let id = RuleId(pending.len());
                register_rule_sig(
                    id,
                    &name,
                    g_idx,
                    er.is_default,
                    &params,
                    &ret_ty,
                    &mut rule_sigs,
                    &mut rules_by_name,
                    &mut rules_by_grammar,
                );
                pending.push(PendingRule {
                    id,
                    name,
                    grammar_rule_index: g_idx,
                    is_entry: er.is_entry,
                    is_default: er.is_default,
                    params,
                    ret_ty,
                    source: PendingRuleSource::Extern {
                        ctx_param: er.ctx_param.as_str().to_owned(),
                        declared_fallible,
                        produces,
                    },
                    span: er.span,
                });
            }
            Decl::UnwrapRule(ur) => {
                let (ret_ty, fallible) = resolve_ret_type_ref(&ur.ret, schemas, diags);
                if fallible {
                    diags.error(
                        "dbt_lower::E105",
                        ur.span,
                        "`unwrap rule` return type should not be wrapped in `Result<...>`; fallibility is inferred automatically",
                        "remove `Result<...>` wrapper",
                    );
                }
                for rule_ident in &ur.rules {
                    let name = rule_ident.as_str().to_owned();
                    let Some(g_idx) = lookup_grammar_rule(&name, ur.span, &schemas.grammar, diags)
                    else {
                        continue;
                    };
                    let id = RuleId(pending.len());
                    register_rule_sig(
                        id,
                        &name,
                        g_idx,
                        ur.is_default,
                        &[],
                        &ret_ty,
                        &mut rule_sigs,
                        &mut rules_by_name,
                        &mut rules_by_grammar,
                    );
                    pending.push(PendingRule {
                        id,
                        name,
                        grammar_rule_index: g_idx,
                        is_entry: ur.is_entry,
                        is_default: ur.is_default,
                        params: Vec::new(),
                        ret_ty: ret_ty.clone(),
                        source: PendingRuleSource::Unwrap,
                        span: ur.span,
                    });
                }
            }
            Decl::Rule(r) => {
                let name = r.name.as_str().to_owned();
                let Some(g_idx) = lookup_grammar_rule(&name, r.span, &schemas.grammar, diags)
                else {
                    continue;
                };
                let params = resolve_params(&r.params, schemas, diags);
                let (ret_ty, explicit_res) = resolve_ret_type_ref(&r.ret, schemas, diags);
                if explicit_res {
                    diags.error(
                        "dbt_lower::E105",
                        r.span,
                        "`rule` return types do not need `Result<...>`; fallibility is propagated automatically",
                        "remove `Result<...>` wrapper",
                    );
                }
                let id = RuleId(pending.len());
                register_rule_sig(
                    id,
                    &name,
                    g_idx,
                    r.is_default,
                    &params,
                    &ret_ty,
                    &mut rule_sigs,
                    &mut rules_by_name,
                    &mut rules_by_grammar,
                );
                pending.push(PendingRule {
                    id,
                    name,
                    grammar_rule_index: g_idx,
                    is_entry: r.is_entry,
                    is_default: r.is_default,
                    params,
                    ret_ty,
                    source: PendingRuleSource::Body(&r.body),
                    span: r.span,
                });
            }
            Decl::RuleGroup(rg) => {
                let params = resolve_params(&rg.params, schemas, diags);
                let (ret_ty, explicit_res) = resolve_ret_type_ref(&rg.ret, schemas, diags);
                if explicit_res {
                    diags.error(
                        "dbt_lower::E105",
                        rg.span,
                        "`rule` return types do not need `Result<...>`; fallibility is propagated automatically",
                        "remove `Result<...>` wrapper",
                    );
                }
                for rule_ident in &rg.names {
                    let name = rule_ident.as_str().to_owned();
                    let Some(g_idx) = lookup_grammar_rule(&name, rg.span, &schemas.grammar, diags)
                    else {
                        continue;
                    };
                    let id = RuleId(pending.len());
                    register_rule_sig(
                        id,
                        &name,
                        g_idx,
                        rg.is_default,
                        &params,
                        &ret_ty,
                        &mut rule_sigs,
                        &mut rules_by_name,
                        &mut rules_by_grammar,
                    );
                    pending.push(PendingRule {
                        id,
                        name,
                        grammar_rule_index: g_idx,
                        is_entry: rg.is_entry,
                        is_default: rg.is_default,
                        params: params.clone(),
                        ret_ty: ret_ty.clone(),
                        source: PendingRuleSource::Body(&rg.body),
                        span: rg.span,
                    });
                }
            }
        }
    }

    (
        extern_fns,
        extern_by_name,
        pending_local_fns,
        local_fn_sigs,
        local_fn_by_name,
        pending,
        rule_sigs,
        rules_by_name,
        rules_by_grammar,
    )
}

#[allow(clippy::too_many_arguments)]
fn register_rule_sig(
    id: RuleId,
    name: &str,
    grammar_rule_index: usize,
    is_default: bool,
    params: &[(String, Ty)],
    ret_ty: &Ty,
    rule_sigs: &mut Vec<RuleSig>,
    rules_by_name: &mut HashMap<String, Vec<RuleId>>,
    rules_by_grammar: &mut HashMap<usize, Vec<RuleId>>,
) {
    rule_sigs.push(RuleSig {
        name: name.to_owned(),
        grammar_rule_index,
        is_default,
        params: params.to_vec(),
        ret_ty: ret_ty.clone(),
    });
    rules_by_name.entry(name.to_owned()).or_default().push(id);
    rules_by_grammar
        .entry(grammar_rule_index)
        .or_default()
        .push(id);
}

fn lookup_grammar_rule(
    name: &str,
    span: Span,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) -> Option<usize> {
    if let Some(&idx) = grammar.rule_by_name.get(name) {
        Some(idx)
    } else {
        diags.error(
            "dbt_lower::E106",
            span,
            format!(
                "grammar `{}` has no parser rule `{name}`",
                grammar.parser.name
            ),
            format!("unknown grammar rule `{name}`"),
        );
        None
    }
}

fn resolve_produces(
    attr: Option<&ProducesAttr>,
    ret_ty: &Ty,
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> Option<ProducesSpec> {
    let attr = attr?;
    if ret_ty.contains_error() {
        return None;
    }
    let mut asdl_types = BTreeSet::new();
    ret_ty.collect_asdl_type_names(&mut asdl_types);
    if asdl_types.is_empty() {
        diags.error(
            "dbt_lower::E143",
            attr.span,
            "`#[produces(...)]` requires an ASDL return type",
            "no ASDL return type",
        );
        return None;
    }

    let mut items = Vec::with_capacity(attr.items.len());
    let mut had_error = false;
    for item in &attr.items {
        match item {
            ProducesItem::ProducesCtor(pc) => {
                if let Some(resolved) = resolve_produces_ctor(pc, &asdl_types, schemas, diags) {
                    items.push(resolved);
                } else {
                    had_error = true;
                }
            }
            ProducesItem::ProducesWildcardFields(pw) => {
                if let Some(resolved) = resolve_produces_wildcard(pw, schemas, diags) {
                    items.push(resolved);
                } else {
                    had_error = true;
                }
            }
        }
    }

    if had_error {
        None
    } else {
        Some(ProducesSpec {
            items,
            span: attr.span,
        })
    }
}

fn resolve_produces_ctor(
    pc: &crate::ast::owned::produces_item::ProducesCtor,
    ret_asdl_types: &BTreeSet<String>,
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> Option<ProducesItemSpec> {
    let target = match pc.type_name {
        Some(ty_ident) => resolve_qualified_produces_ctor(
            ty_ident.as_str(),
            pc.name.as_str(),
            pc.span,
            schemas,
            diags,
        )?,
        None => resolve_unqualified_produces_ctor(
            pc.name.as_str(),
            pc.span,
            ret_asdl_types,
            schemas,
            diags,
        )?,
    };

    if !pc.has_fields {
        return Some(ProducesItemSpec::Ctor {
            target,
            fields: None,
        });
    }

    let all_fields = schemas.asdl.fields_of(&target);
    let mut selected = BTreeSet::new();
    let mut had_error = false;
    for field_ident in &pc.fields {
        let fname = field_ident.as_str();
        let exists = all_fields
            .iter()
            .any(|field| field.name.as_deref() == Some(fname));
        if !exists {
            had_error = true;
            let ctor_label = format_ctor_target(&target, schemas);
            let available: Vec<&str> = all_fields
                .iter()
                .filter_map(|field| {
                    let name = field.name.as_deref()?;
                    if schemas.asdl.has_span_type && name == "span" && field.ty == "span" {
                        None
                    } else {
                        Some(name)
                    }
                })
                .collect();
            let diag = diags.error(
                "dbt_lower::E143",
                pc.span,
                format!("unknown field `{fname}` on `{ctor_label}` in `#[produces(...)]`"),
                "unknown field",
            );
            if available.is_empty() {
                diag.with_help(format!("`{ctor_label}` declares no non-span fields"));
            } else {
                diag.with_help(format!("available fields: {}", available.join(", ")));
            }
            continue;
        }
        selected.insert(fname.to_owned());
    }

    if had_error {
        None
    } else {
        Some(ProducesItemSpec::Ctor {
            target,
            fields: Some(selected),
        })
    }
}

fn resolve_qualified_produces_ctor(
    type_name: &str,
    ctor_name: &str,
    span: Span,
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> Option<CtorTarget> {
    let Some(info) = schemas.asdl.type_info(type_name) else {
        diags.error(
            "dbt_lower::E143",
            span,
            format!("unknown ASDL type `{type_name}` in `#[produces(...)]`"),
            "unknown ASDL type",
        );
        return None;
    };
    if info.kind == dbt_asdl::codegen::rust::InfoKind::Product {
        let diag = diags.error(
            "dbt_lower::E143",
            span,
            format!("ASDL type `{type_name}` is a product type in `#[produces(...)]`"),
            "product type cannot be qualified with `::`",
        );
        diag.with_help(format!(
            "write `{type_name}` or `{type_name}(...)` without `::`"
        ));
        return None;
    }
    let resolved = schemas.asdl.resolve_ctor(ctor_name, Some(type_name));
    match resolved.as_slice() {
        [] => {
            let available: Vec<&str> = info
                .constructors
                .iter()
                .map(|ctor| ctor.name.as_str())
                .collect();
            let diag = diags.error(
                "dbt_lower::E143",
                span,
                format!(
                    "unknown constructor `{ctor_name}` in `#[produces(...)]` for ASDL type `{type_name}`"
                ),
                "unknown constructor",
            );
            diag.with_help(format!("expected one of: {}", available.join(", ")));
            None
        }
        [target] => Some(target.clone()),
        _ => {
            diags.error(
                "dbt_lower::E143",
                span,
                format!(
                    "constructor `{ctor_name}` is ambiguous in `#[produces(...)]` for ASDL type `{type_name}`"
                ),
                "ambiguous constructor",
            );
            None
        }
    }
}

fn resolve_unqualified_produces_ctor(
    name: &str,
    span: Span,
    ret_asdl_types: &BTreeSet<String>,
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> Option<CtorTarget> {
    let mut ret_candidates: Vec<CtorTarget> = Vec::new();
    for ty_name in ret_asdl_types {
        let Some(info) = schemas.asdl.type_info(ty_name) else {
            continue;
        };
        if info.kind == dbt_asdl::codegen::rust::InfoKind::Product {
            if name == ty_name || name == info.rust {
                push_unique_target(
                    &mut ret_candidates,
                    CtorTarget {
                        type_name: ty_name.clone(),
                        ctor_index: None,
                    },
                );
            }
        } else {
            for target in schemas.asdl.resolve_ctor(name, Some(ty_name)) {
                push_unique_target(&mut ret_candidates, target);
            }
        }
    }
    if ret_candidates.len() == 1 {
        return ret_candidates.pop();
    }
    if ret_candidates.len() > 1 {
        emit_ambiguous_produces_ctor(name, span, &ret_candidates, schemas, diags);
        return None;
    }

    let mut schema_candidates: Vec<CtorTarget> = Vec::new();
    if let Some(info) = schemas.asdl.type_info(name)
        && info.kind == dbt_asdl::codegen::rust::InfoKind::Product
    {
        push_unique_target(
            &mut schema_candidates,
            CtorTarget {
                type_name: name.to_owned(),
                ctor_index: None,
            },
        );
    }
    for target in schemas.asdl.all_ctors(name) {
        push_unique_target(&mut schema_candidates, target.clone());
    }
    if schema_candidates.len() == 1 {
        return schema_candidates.pop();
    }
    if schema_candidates.len() > 1 {
        emit_ambiguous_produces_ctor(name, span, &schema_candidates, schemas, diags);
        return None;
    }

    if let Some(info) = schemas.asdl.type_info(name) {
        let available: Vec<&str> = info
            .constructors
            .iter()
            .map(|ctor| ctor.name.as_str())
            .collect();
        let diag = diags.error(
            "dbt_lower::E143",
            span,
            format!("`{name}` is an ASDL sum type, not a constructor, in `#[produces(...)]`"),
            "sum type is not a constructor",
        );
        diag.with_help(format!(
            "list specific variants like `{name}::{}` or `{name}::*(field)`",
            available.first().copied().unwrap_or("Variant")
        ));
        return None;
    }

    let diag = diags.error(
        "dbt_lower::E143",
        span,
        format!("unknown constructor `{name}` in `#[produces(...)]`"),
        "unknown constructor",
    );
    if ret_asdl_types.len() == 1
        && let Some(ret_name) = ret_asdl_types.iter().next()
        && let Some(info) = schemas.asdl.type_info(ret_name)
    {
        if info.kind == dbt_asdl::codegen::rust::InfoKind::Product {
            diag.with_help(format!("return type `{ret_name}` is a product type"));
        } else {
            let available: Vec<&str> = info
                .constructors
                .iter()
                .map(|ctor| ctor.name.as_str())
                .collect();
            diag.with_help(format!(
                "return type `{ret_name}` constructors: {}",
                available.join(", ")
            ));
        }
    }
    None
}

fn resolve_produces_wildcard(
    pw: &crate::ast::owned::produces_item::ProducesWildcardFields,
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> Option<ProducesItemSpec> {
    let type_name = pw.type_name.as_str();
    let Some(info) = schemas.asdl.type_info(type_name) else {
        diags.error(
            "dbt_lower::E143",
            pw.span,
            format!("unknown ASDL type `{type_name}` in `#[produces(...)]`"),
            "unknown ASDL type",
        );
        return None;
    };
    if info.kind == dbt_asdl::codegen::rust::InfoKind::Product {
        let diag = diags.error(
            "dbt_lower::E143",
            pw.span,
            format!(
                "`{type_name}::*(...)` requires an ASDL sum type, but `{type_name}` is a product type"
            ),
            "product type",
        );
        diag.with_help(format!("write `{type_name}(...)` instead"));
        return None;
    }

    let mut declared_fields: BTreeSet<&str> = BTreeSet::new();
    let mut non_span_fields: BTreeSet<&str> = BTreeSet::new();
    for field in info
        .attributes
        .iter()
        .chain(info.constructors.iter().flat_map(|ctor| ctor.fields.iter()))
    {
        if let Some(fname) = field.name.as_deref() {
            declared_fields.insert(fname);
            if !(schemas.asdl.has_span_type && fname == "span" && field.ty == "span") {
                non_span_fields.insert(fname);
            }
        }
    }

    let mut selected = BTreeSet::new();
    let mut had_error = false;
    for field_ident in &pw.fields {
        let fname = field_ident.as_str();
        if !declared_fields.contains(fname) {
            had_error = true;
            let diag = diags.error(
                "dbt_lower::E143",
                pw.span,
                format!(
                    "unknown field `{fname}` on ASDL sum type `{type_name}` in `#[produces(...)]`"
                ),
                "unknown field",
            );
            if non_span_fields.is_empty() {
                diag.with_help(format!("ASDL sum type `{type_name}` declares no fields"));
            } else {
                let available: Vec<&str> = non_span_fields.iter().copied().collect();
                diag.with_help(format!("available fields: {}", available.join(", ")));
            }
            continue;
        }
        selected.insert(fname.to_owned());
    }

    if had_error {
        None
    } else {
        Some(ProducesItemSpec::WildcardFields {
            type_name: type_name.to_owned(),
            fields: selected,
        })
    }
}

fn push_unique_target(out: &mut Vec<CtorTarget>, target: CtorTarget) {
    if !out.iter().any(|existing| {
        existing.type_name == target.type_name && existing.ctor_index == target.ctor_index
    }) {
        out.push(target);
    }
}

fn format_ctor_target(target: &CtorTarget, schemas: &SchemaEnv) -> String {
    let info = &schemas.asdl.layout.types[&target.type_name];
    match target.ctor_index {
        Some(idx) => format!("{}::{}", target.type_name, info.constructors[idx].name),
        None => target.type_name.clone(),
    }
}

fn emit_ambiguous_produces_ctor(
    name: &str,
    span: Span,
    candidates: &[CtorTarget],
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) {
    let mut labels: Vec<String> = candidates
        .iter()
        .map(|target| format_ctor_target(target, schemas))
        .collect();
    labels.sort();
    let diag = diags.error(
        "dbt_lower::E143",
        span,
        format!("constructor `{name}` is ambiguous in `#[produces(...)]`"),
        "ambiguous constructor",
    );
    diag.with_help(format!("qualify with type name: {}", labels.join(", ")));
}

fn resolve_params(
    params: &[crate::ast::owned::Param],
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> Vec<(String, Ty)> {
    let mut out = Vec::with_capacity(params.len());
    let mut seen = HashSet::new();
    for p in params {
        let pname = p.name.as_str().to_owned();
        if !seen.insert(pname.clone()) {
            diags.error(
                "dbt_lower::E100",
                p.span,
                format!("duplicate parameter `{pname}`"),
                "duplicate parameter",
            );
        }
        let ty = resolve_type_ref(&p.ty, schemas, diags);
        out.push((pname, ty));
    }
    out
}

fn resolve_ret_type_ref(
    tr: &TypeRef,
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) -> (Ty, bool) {
    if let TypeRef::ResultType(r) = tr {
        (resolve_type_ref(&r.inner, schemas, diags), true)
    } else {
        (resolve_type_ref(tr, schemas, diags), false)
    }
}

/// Resolves a `.lower` AST [`TypeRef`] into a semantic [`Ty`].
pub(crate) fn resolve_type_ref(tr: &TypeRef, schemas: &SchemaEnv, diags: &mut DiagCollector) -> Ty {
    match tr {
        TypeRef::NamedType(nt) => {
            let name = nt.name.as_str();
            if name == "token" {
                return Ty::Token;
            }
            if let Some(b) = BuiltinTy::from_name(name) {
                return Ty::Builtin(b);
            }
            if schemas.asdl.type_info(name).is_some() {
                return Ty::Asdl(name.to_owned());
            }
            diags.error(
                "dbt_lower::E107",
                nt.span,
                format!("unknown type `{name}` (not an ASDL type, built-in, or `token`)"),
                format!("unknown type `{name}`"),
            );
            Ty::Error
        }
        TypeRef::CstType(ct) => {
            let rname = ct.rule_name.as_str();
            if let Some(&idx) = schemas.grammar.rule_by_name.get(rname) {
                Ty::CstRule(idx)
            } else {
                diags.error(
                    "dbt_lower::E106",
                    ct.span,
                    format!(
                        "unknown CST rule `@{rname}` in grammar `{}`",
                        schemas.grammar.parser.name
                    ),
                    format!("unknown grammar rule `{rname}`"),
                );
                Ty::Error
            }
        }
        TypeRef::QuantType(qt) => {
            let inner = resolve_type_ref(&qt.inner, schemas, diags);
            match qt.quant {
                AstQuant::One => inner,
                AstQuant::Optional => Ty::Option(Box::new(inner)),
                AstQuant::ZeroOrMore | AstQuant::OneOrMore => Ty::List(Box::new(inner)),
            }
        }
        TypeRef::ResultType(rt) => {
            diags.error(
                "dbt_lower::E105",
                rt.span,
                "`Result<T>` is only permitted as a top-level return type on `extern fn` or `extern rule`",
                "nested `Result<...>` not allowed",
            );
            resolve_type_ref(&rt.inner, schemas, diags)
        }
        TypeRef::TupleType(tt) => {
            if tt.elems.is_empty() {
                Ty::Unit
            } else {
                Ty::Tuple(
                    tt.elems
                        .iter()
                        .map(|e| resolve_type_ref(e, schemas, diags))
                        .collect(),
                )
            }
        }
    }
}

fn check_pending_rule(
    pr: PendingRule<'_>,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    decls: &DeclIndex<'_>,
    diags: &mut DiagCollector,
) -> TypedRule {
    match pr.source {
        PendingRuleSource::Extern {
            ctx_param,
            declared_fallible,
            produces,
        } => TypedRule {
            id: pr.id,
            name: pr.name,
            grammar_rule_index: pr.grammar_rule_index,
            is_entry: pr.is_entry,
            is_default: pr.is_default,
            params: pr.params,
            ret_ty: pr.ret_ty,
            fallible: declared_fallible,
            kind: TypedRuleKind::Extern {
                ctx_param,
                declared_fallible,
                produces,
            },
            callees: HashSet::new(),
            local_callees: HashSet::new(),
            extern_cst_leaves: HashSet::new(),
            inline_cst_matches: Vec::new(),
            had_arm_alignment_error: false,
            span: pr.span,
        },
        PendingRuleSource::Unwrap => check_unwrap_rule(pr, schemas, projected, decls, diags),
        PendingRuleSource::Body(body) => {
            check_rule_body(pr, body, schemas, projected, decls, diags)
        }
    }
}

fn check_unwrap_rule(
    pr: PendingRule<'_>,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    decls: &DeclIndex<'_>,
    diags: &mut DiagCollector,
) -> TypedRule {
    let g4_rule = schemas.grammar.rule(pr.grammar_rule_index);
    let auto = projected.rule(pr.grammar_rule_index);
    let mut delegations = Vec::with_capacity(g4_rule.alternatives.len());
    let mut callees = HashSet::new();

    for (alt_idx, alt) in g4_rule.alternatives.iter().enumerate() {
        let leaf_ranges = &auto.alts[alt_idx].nfa.elem_leaves;
        let mut child_call: Option<(usize, usize)> = None;
        let mut invalid_elem: Option<(String, dbt_antlr_codegen::inspect::SourceSpan)> = None;

        for (elem, lr) in alt.elements.iter().zip(leaf_ranges.iter()) {
            match &elem.kind {
                ElementKind::Action | ElementKind::Predicate | ElementKind::Epsilon => {}
                ElementKind::RuleCall(rc) => {
                    if elem.quantifier != G4Quant::One || child_call.is_some() {
                        invalid_elem = Some((describe_g4_elem(elem, &schemas.grammar), elem.span));
                        break;
                    }
                    child_call = Some((lr.leaves.start, rc.rule_index));
                }
                ElementKind::Terminal(t) => {
                    if elem.quantifier != G4Quant::One
                        || schemas.grammar.is_value_token(t.token_type)
                    {
                        invalid_elem = Some((describe_g4_elem(elem, &schemas.grammar), elem.span));
                        break;
                    }
                }
                ElementKind::Eof => {
                    if elem.quantifier != G4Quant::One {
                        invalid_elem = Some((describe_g4_elem(elem, &schemas.grammar), elem.span));
                        break;
                    }
                }
                ElementKind::Wildcard | ElementKind::Set { .. } | ElementKind::Block(_) => {
                    invalid_elem = Some((describe_g4_elem(elem, &schemas.grammar), elem.span));
                    break;
                }
            }
        }

        if let Some((desc, g4_span)) = invalid_elem {
            let diag = diags.error(
                "dbt_lower::E108",
                pr.span,
                format!(
                    "`unwrap rule {}` cannot unwrap alternative #{} containing `{desc}`",
                    pr.name,
                    alt_idx + 1
                ),
                "invalid `unwrap rule` alternative",
            );
            diag.with_help(
                "every alternative of an `unwrap rule` must have exactly one child rule call plus fixed punctuation/keywords",
            );
            if let Some(rel) = schemas.grammar.related_span(
                g4_span,
                format!("unsupported element `{desc}` in `unwrap rule`"),
                "cannot unwrap",
            ) {
                diag.with_related(rel);
            }
            continue;
        }

        let Some((child_leaf_pos, child_rule_index)) = child_call else {
            let diag = diags.error(
                "dbt_lower::E108",
                pr.span,
                format!(
                    "`unwrap rule {}` alternative #{} has no child rule call to delegate to",
                    pr.name,
                    alt_idx + 1
                ),
                "no child rule call in alternative",
            );
            if let Some(rel) = schemas.grammar.related_span(
                alt.span,
                "alternative has no child rule call",
                "missing child subrule",
            ) {
                diag.with_related(rel);
            }
            continue;
        };

        let child_name = &schemas.grammar.rule(child_rule_index).name;
        let matching: Vec<RuleId> = decls
            .rules_by_grammar
            .get(&child_rule_index)
            .into_iter()
            .flatten()
            .copied()
            .filter(|id| {
                let sig = &decls.rule_sigs[id.0];
                sig.params.is_empty() && sig.ret_ty == pr.ret_ty
            })
            .collect();

        let callee_rule_id = if matching.len() == 1 {
            matching[0]
        } else {
            let defaults: Vec<RuleId> = matching
                .iter()
                .copied()
                .filter(|id| decls.rule_sigs[id.0].is_default)
                .collect();
            if defaults.len() == 1 {
                defaults[0]
            } else {
                let diag = diags.error(
                    "dbt_lower::E201",
                    pr.span,
                    format!(
                        "`unwrap rule {} -> {}` requires a 0-argument lowering rule `{} -> {}`",
                        pr.name,
                        pr.ret_ty.display(&schemas.grammar),
                        child_name,
                        pr.ret_ty.display(&schemas.grammar),
                    ),
                    format!("missing lowering rule for `{child_name}`"),
                );
                if let Some(rel) = schemas.grammar.related_span(
                    alt.span,
                    format!("delegates to `{child_name}` here"),
                    "delegated child rule",
                ) {
                    diag.with_related(rel);
                }
                continue;
            }
        };

        callees.insert(callee_rule_id);
        delegations.push(UnwrapAlt {
            alt_index: alt_idx,
            child_leaf_pos,
            child_rule_index,
            callee_rule_id,
        });
    }

    TypedRule {
        id: pr.id,
        name: pr.name,
        grammar_rule_index: pr.grammar_rule_index,
        is_entry: pr.is_entry,
        is_default: pr.is_default,
        params: pr.params,
        ret_ty: pr.ret_ty,
        fallible: false,
        kind: TypedRuleKind::Unwrap { delegations },
        callees,
        local_callees: HashSet::new(),
        extern_cst_leaves: HashSet::new(),
        inline_cst_matches: Vec::new(),
        had_arm_alignment_error: false,
        span: pr.span,
    }
}

fn check_rule_body(
    pr: PendingRule<'_>,
    body: &RuleBody,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    decls: &DeclIndex<'_>,
    diags: &mut DiagCollector,
) -> TypedRule {
    let mut checker = ExprChecker::new(schemas, projected, decls, diags);
    for (pname, pty) in &pr.params {
        checker.bind(pname.clone(), pty.clone());
    }

    let g4_rule = schemas.grammar.rule(pr.grammar_rule_index);
    let auto = projected.rule(pr.grammar_rule_index);

    let mut had_arm_alignment_error = false;
    let kind = match body {
        RuleBody::Inline(inl) => {
            let empty = BTreeSet::new();
            let body_is_unsupported = is_unsupported_expr(&inl.body);
            let aligned = if inl.pattern.is_empty() {
                if g4_rule.alternatives.len() == 1 {
                    let g4_alt = &g4_rule.alternatives[0];
                    if !body_is_unsupported {
                        align_rule_arm(
                            g4_rule,
                            auto,
                            g4_alt.label.as_deref(),
                            &[],
                            inl.span,
                            false,
                            &empty,
                            &schemas.grammar,
                            checker.diags,
                        )
                    } else {
                        Some(ebnf::AlignedArm {
                            matched_alts: vec![0],
                            is_token_wildcard: false,
                            wildcard_binding: None,
                            is_catch_all: false,
                            slots: Vec::new(),
                            choice_constraints: types::ChoiceConstraints::default(),
                        })
                    }
                } else {
                    checker.diags.error(
                        "dbt_lower::E109",
                        inl.span,
                        format!(
                            "inline rule `{}` requires a grammar rule with 1 alternative, but `{}` has {}",
                            pr.name,
                            g4_rule.name,
                            g4_rule.alternatives.len()
                        ),
                        "use `{ ... }` arms for multi-alternative rules",
                    );
                    None
                }
            } else {
                align_rule_arm(
                    g4_rule,
                    auto,
                    None,
                    &inl.pattern,
                    inl.span,
                    body_is_unsupported,
                    &empty,
                    &schemas.grammar,
                    checker.diags,
                )
            };

            let mut arms = Vec::new();
            if let Some(mut al) = aligned {
                checker.resolve_aligned_arm(&mut al);
                checker.push_scope();
                checker.bind_aligned_arm(&al);
                let typed_body = checker.check_expr(&inl.body, Some(&pr.ret_ty));
                checker.pop_scope();
                arms.push(TypedRuleArm {
                    alt_label: None,
                    matched_alts: al.matched_alts,
                    is_token_wildcard: al.is_token_wildcard,
                    wildcard_binding: al.wildcard_binding,
                    is_catch_all: al.is_catch_all,
                    slots: al.slots,
                    body: typed_body,
                    span: inl.span,
                });
            } else {
                had_arm_alignment_error = true;
            }
            TypedRuleKind::Arms { arms }
        }
        RuleBody::Arms(arms_body) => {
            if let Some(tm_kind) =
                try_check_pure_token_arms(arms_body, g4_rule, &pr.ret_ty, schemas, &mut checker)
            {
                tm_kind
            } else {
                let mut already_covered = BTreeSet::new();
                let mut typed_arms = Vec::with_capacity(arms_body.arms.len());
                for arm in &arms_body.arms {
                    let body_is_unsupported = is_unsupported_expr(&arm.body);
                    let mut arm_pats: Vec<(Option<&str>, &[crate::ast::owned::EbnfElem], Span)> =
                        Vec::with_capacity(1 + arm.extra_patterns.len());
                    arm_pats.push((arm.alt_label.map(|id| id.as_str()), &arm.pattern, arm.span));
                    for extra in &arm.extra_patterns {
                        arm_pats.push((
                            extra.alt_label.map(|id| id.as_str()),
                            &extra.pattern,
                            extra.span,
                        ));
                    }
                    let mut prev_bind_names: Option<HashSet<String>> = None;
                    for (pat_label, pat_elems, pat_span) in arm_pats {
                        let Some(mut al) = align_rule_arm(
                            g4_rule,
                            auto,
                            pat_label,
                            pat_elems,
                            pat_span,
                            body_is_unsupported,
                            &already_covered,
                            &schemas.grammar,
                            checker.diags,
                        ) else {
                            had_arm_alignment_error = true;
                            continue;
                        };
                        checker.resolve_aligned_arm(&mut al);
                        let cur_names: HashSet<String> = al
                            .slots
                            .iter()
                            .map(|s| s.name.clone())
                            .chain(al.wildcard_binding.iter().cloned())
                            .collect();
                        if let Some(prev) = &prev_bind_names {
                            if *prev != cur_names {
                                checker.diags.error(
                                    "dbt_lower::E138",
                                    pat_span,
                                    "alternatives in a `|` rule arm must bind the exact same variable names",
                                    "mismatched bindings across `|`",
                                );
                            }
                        } else {
                            prev_bind_names = Some(cur_names);
                        }
                        for &idx in &al.matched_alts {
                            already_covered.insert(idx);
                        }
                        checker.push_scope();
                        checker.bind_aligned_arm(&al);
                        let typed_body = checker.check_expr(&arm.body, Some(&pr.ret_ty));
                        checker.pop_scope();
                        typed_arms.push(TypedRuleArm {
                            alt_label: pat_label.map(str::to_owned),
                            matched_alts: al.matched_alts,
                            is_token_wildcard: al.is_token_wildcard,
                            wildcard_binding: al.wildcard_binding,
                            is_catch_all: al.is_catch_all,
                            slots: al.slots,
                            body: typed_body,
                            span: arm.span,
                        });
                    }
                }
                TypedRuleKind::Arms { arms: typed_arms }
            }
        }
        RuleBody::TokenMap(tm) => {
            check_token_map_body(tm, g4_rule, &pr.ret_ty, schemas, &mut checker)
        }
    };
    match &kind {
        TypedRuleKind::Arms { arms } => {
            for arm in arms {
                expr::check_no_unbound_never(&arm.body, &schemas.grammar, checker.diags);
            }
        }
        TypedRuleKind::TokenMap { arms } => {
            for arm in arms {
                expr::check_no_unbound_never(&arm.body, &schemas.grammar, checker.diags);
            }
        }
        TypedRuleKind::Unwrap { .. } | TypedRuleKind::Extern { .. } => {}
    }

    TypedRule {
        id: pr.id,
        name: pr.name,
        grammar_rule_index: pr.grammar_rule_index,
        is_entry: pr.is_entry,
        is_default: pr.is_default,
        params: pr.params,
        ret_ty: pr.ret_ty,
        fallible: checker.direct_fallible,
        kind,
        callees: checker.callees,
        local_callees: checker.local_callees,
        extern_cst_leaves: checker.extern_cst_leaves,
        inline_cst_matches: checker.inline_cst_matches,
        had_arm_alignment_error,
        span: pr.span,
    }
}

fn check_local_fn(
    plf: PendingLocalFn<'_>,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    decls: &DeclIndex<'_>,
    diags: &mut DiagCollector,
) -> TypedLocalFn {
    let mut checker = ExprChecker::new(schemas, projected, decls, diags);
    for (pname, pty) in &plf.params {
        checker.bind(pname.clone(), pty.clone());
    }
    let body = checker.check_expr(plf.body, Some(&plf.ret_ty));
    expr::check_no_unbound_never(&body, &schemas.grammar, checker.diags);
    TypedLocalFn {
        id: plf.id,
        name: plf.name,
        params: plf.params,
        ret_ty: plf.ret_ty,
        fallible: checker.direct_fallible,
        body,
        callees: checker.callees,
        local_callees: checker.local_callees,
        extern_cst_leaves: checker.extern_cst_leaves,
        inline_cst_matches: checker.inline_cst_matches,
        span: plf.span,
    }
}

fn check_token_map_body(
    tm: &crate::ast::owned::rule_body::TokenMap,
    g4_rule: &dbt_antlr_codegen::inspect::ParserRule,
    ret_ty: &Ty,
    schemas: &SchemaEnv,
    checker: &mut ExprChecker<'_>,
) -> TypedRuleKind {
    let mut allowed_tokens: Option<BTreeSet<i32>> = Some(BTreeSet::new());
    for alt in &g4_rule.alternatives {
        if !is_single_token_alt(alt) {
            let diag = checker.diags.error(
                "dbt_lower::E109",
                tm.span,
                format!(
                    "`token_map` requires rule `{}` to consist solely of single-token alternatives",
                    g4_rule.name
                ),
                "not a pure-token rule",
            );
            if let Some(rel) = schemas.grammar.related_span(
                alt.span,
                "non-token alternative defined here",
                "not a single token",
            ) {
                diag.with_related(rel);
            }
            allowed_tokens = None;
            break;
        }
        if let Some(set) = &mut allowed_tokens {
            if let Some(ids) = single_token_alt_ids(alt) {
                set.extend(ids);
            } else {
                allowed_tokens = None;
            }
        }
    }

    let mut typed_arms = Vec::with_capacity(tm.arms.len());
    for arm in &tm.arms {
        let mut pats = Vec::with_capacity(arm.tokens.len());
        let mut bound_tok: Option<String> = None;
        for tp in &arm.tokens {
            match tp {
                TokenPat::NamedToken(nt) => {
                    let name = nt.name.as_str();
                    if let Some(tok_id) = schemas.grammar.token_id(name) {
                        if let Some(allowed) = &allowed_tokens
                            && !allowed.contains(&tok_id)
                        {
                            checker.diags.error(
                                "dbt_lower::E113",
                                nt.span,
                                format!(
                                    "token `{name}` does not appear in grammar rule `{}`",
                                    g4_rule.name
                                ),
                                "token not in rule",
                            );
                        }
                        pats.push(TypedTokenPat::Token(tok_id));
                    } else {
                        checker.diags.error(
                            "dbt_lower::E113",
                            nt.span,
                            format!("unknown token `{name}` in `token_map`"),
                            "unknown token",
                        );
                    }
                }
                TokenPat::AnyToken(_) => pats.push(TypedTokenPat::Any),
                TokenPat::BindAnyToken(b) => {
                    let bname = b.name.as_str().to_owned();
                    bound_tok = Some(bname.clone());
                    pats.push(TypedTokenPat::BindAny(bname));
                }
            }
        }
        checker.push_scope();
        if let Some(bname) = bound_tok {
            checker.bind(bname, Ty::Token);
        }
        let typed_body = checker.check_expr(&arm.body, Some(ret_ty));
        checker.pop_scope();
        typed_arms.push(TypedTokenMapArm {
            patterns: pats,
            body: typed_body,
            span: arm.span,
        });
    }
    TypedRuleKind::TokenMap { arms: typed_arms }
}

fn try_check_pure_token_arms(
    arms_body: &crate::ast::owned::rule_body::Arms,
    g4_rule: &dbt_antlr_codegen::inspect::ParserRule,
    ret_ty: &Ty,
    schemas: &SchemaEnv,
    checker: &mut ExprChecker<'_>,
) -> Option<TypedRuleKind> {
    if !g4_rule.alternatives.iter().all(is_single_token_alt) {
        return None;
    }
    if arms_body.arms.is_empty() {
        return None;
    }
    for arm in &arms_body.arms {
        let all_pats = std::iter::once((arm.alt_label.as_ref(), arm.pattern.as_slice())).chain(
            arm.extra_patterns
                .iter()
                .map(|e| (e.alt_label.as_ref(), e.pattern.as_slice())),
        );
        for (alt_label, pat) in all_pats {
            if alt_label.is_some() || pat.len() != 1 || pat[0].quant != AstQuant::One {
                return None;
            }
            let elem = &pat[0];
            let is_tok_pat = match elem.atom.as_ref() {
                crate::ast::owned::EbnfAtom::EbnfWildcard(_) => {
                    elem.binding.is_none() || elem.bind_kind == Some(crate::ast::BindKind::At)
                }
                crate::ast::owned::EbnfAtom::EbnfIdent(id) => {
                    elem.binding.is_none() && schemas.grammar.token_id(id.name.as_str()).is_some()
                }
                crate::ast::owned::EbnfAtom::EbnfGroup(grp) => {
                    elem.binding.is_none()
                        && grp.alts.iter().all(|a| {
                            a.elems.len() == 1
                                && a.elems[0].binding.is_none()
                                && a.elems[0].quant == AstQuant::One
                                && matches!(
                                    a.elems[0].atom.as_ref(),
                                    crate::ast::owned::EbnfAtom::EbnfIdent(id)
                                        if schemas.grammar.token_id(id.name.as_str()).is_some()
                                )
                        })
                }
                _ => false,
            };
            if !is_tok_pat {
                return None;
            }
        }
    }

    let mut allowed_tokens: Option<BTreeSet<i32>> = Some(BTreeSet::new());
    for alt in &g4_rule.alternatives {
        if let Some(set) = &mut allowed_tokens {
            if let Some(ids) = single_token_alt_ids(alt) {
                set.extend(ids);
            } else {
                allowed_tokens = None;
            }
        }
    }

    let mut typed_arms = Vec::with_capacity(arms_body.arms.len());
    for arm in &arms_body.arms {
        let mut pats = Vec::new();
        let mut bound_tok: Option<String> = None;
        let all_elems = std::iter::once(&arm.pattern[0])
            .chain(arm.extra_patterns.iter().map(|e| &e.pattern[0]));
        for elem in all_elems {
            match elem.atom.as_ref() {
                crate::ast::owned::EbnfAtom::EbnfWildcard(_) => {
                    if let Some(b) = elem.binding {
                        let bname = b.as_str().to_owned();
                        bound_tok = Some(bname.clone());
                        pats.push(TypedTokenPat::BindAny(bname));
                    } else {
                        pats.push(TypedTokenPat::Any);
                    }
                }
                crate::ast::owned::EbnfAtom::EbnfIdent(id) => {
                    let name = id.name.as_str();
                    if let Some(tok_id) = schemas.grammar.token_id(name) {
                        if let Some(allowed) = &allowed_tokens
                            && !allowed.contains(&tok_id)
                        {
                            checker.diags.error(
                                "dbt_lower::E113",
                                id.span,
                                format!(
                                    "token `{name}` does not appear in grammar rule `{}`",
                                    g4_rule.name
                                ),
                                "token not in rule",
                            );
                        }
                        pats.push(TypedTokenPat::Token(tok_id));
                    }
                }
                crate::ast::owned::EbnfAtom::EbnfGroup(grp) => {
                    for a in &grp.alts {
                        if let crate::ast::owned::EbnfAtom::EbnfIdent(id) = a.elems[0].atom.as_ref()
                        {
                            let name = id.name.as_str();
                            if let Some(tok_id) = schemas.grammar.token_id(name) {
                                if let Some(allowed) = &allowed_tokens
                                    && !allowed.contains(&tok_id)
                                {
                                    checker.diags.error(
                                        "dbt_lower::E113",
                                        id.span,
                                        format!(
                                            "token `{name}` does not appear in grammar rule `{}`",
                                            g4_rule.name
                                        ),
                                        "token not in rule",
                                    );
                                }
                                pats.push(TypedTokenPat::Token(tok_id));
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        checker.push_scope();
        if let Some(bname) = bound_tok {
            checker.bind(bname, Ty::Token);
        }
        let typed_body = checker.check_expr(&arm.body, Some(ret_ty));
        checker.pop_scope();
        typed_arms.push(TypedTokenMapArm {
            patterns: pats,
            body: typed_body,
            span: arm.span,
        });
    }

    Some(TypedRuleKind::TokenMap { arms: typed_arms })
}

fn propagate_fallibility(rules: &mut [TypedRule], local_fns: &mut [TypedLocalFn]) {
    let mut changed = true;
    while changed {
        changed = false;
        for idx in 0..rules.len() {
            if rules[idx].fallible {
                continue;
            }
            let callee_fallible = rules[idx]
                .callees
                .iter()
                .any(|callee_id| rules[callee_id.0].fallible)
                || rules[idx]
                    .local_callees
                    .iter()
                    .any(|fn_id| local_fns[fn_id.0].fallible);
            if callee_fallible {
                rules[idx].fallible = true;
                changed = true;
            }
        }
        for idx in 0..local_fns.len() {
            if local_fns[idx].fallible {
                continue;
            }
            let callee_fallible = local_fns[idx]
                .callees
                .iter()
                .any(|callee_id| rules[callee_id.0].fallible)
                || local_fns[idx]
                    .local_callees
                    .iter()
                    .any(|fn_id| local_fns[fn_id.0].fallible);
            if callee_fallible {
                local_fns[idx].fallible = true;
                changed = true;
            }
        }
    }
}
