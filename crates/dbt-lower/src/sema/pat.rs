//! Pattern typing and 5-way contextual `PatIdent` resolution.

use std::collections::{HashMap, HashSet};

use dbt_asdl::codegen::rust::InfoKind;
use dbt_asdl::schema::Field;

use crate::ast::Span;
use crate::ast::owned::{ClosureParam, MatchPat};
use crate::diag::DiagCollector;
use crate::schemas::{AsdlSchema, SchemaEnv};

use super::types::{BuiltinTy, Ty, TypedClosurePat, TypedPat};

/// Converts an ASDL [`Field`] into a semantic [`Ty`].
#[must_use]
pub(crate) fn asdl_field_ty(field: &Field) -> Ty {
    let base =
        BuiltinTy::from_name(&field.ty).map_or_else(|| Ty::Asdl(field.ty.clone()), Ty::Builtin);
    if field.seq {
        Ty::List(Box::new(base))
    } else if field.opt {
        Ty::Option(Box::new(base))
    } else {
        base
    }
}

/// Types one value/AST `MatchPat` against `scrutinee_ty`, collecting bound local variables.
pub(crate) fn check_match_pat(
    pat: &MatchPat,
    scrutinee_ty: &Ty,
    schemas: &SchemaEnv,
    bindings: &mut Vec<(String, Ty, Span)>,
    diags: &mut DiagCollector,
) -> TypedPat {
    if matches!(scrutinee_ty, Ty::Error) {
        return TypedPat::Error;
    }

    match pat {
        MatchPat::PatWildcard(_) => TypedPat::Wildcard,
        MatchPat::PatIdent(id) => resolve_pat_ident(
            id.name.as_str(),
            id.span,
            scrutinee_ty,
            schemas,
            bindings,
            diags,
        ),
        MatchPat::PatBool(b) => {
            if *scrutinee_ty != Ty::Builtin(BuiltinTy::Bool) {
                diags.error(
                    "dbt_lower::E110",
                    b.span,
                    format!(
                        "boolean pattern cannot match value of type `{}`",
                        scrutinee_ty.display(&schemas.grammar)
                    ),
                    "type mismatch in pattern",
                );
                return TypedPat::Error;
            }
            TypedPat::Bool(b.value)
        }
        MatchPat::PatInt(n) => {
            if !matches!(scrutinee_ty, Ty::Builtin(b) if b.is_integer()) {
                diags.error(
                    "dbt_lower::E110",
                    n.span,
                    format!(
                        "integer pattern cannot match value of type `{}`",
                        scrutinee_ty.display(&schemas.grammar)
                    ),
                    "type mismatch in pattern",
                );
                return TypedPat::Error;
            }
            TypedPat::Int(n.value)
        }
        MatchPat::PatStr(s) => {
            if !matches!(
                scrutinee_ty,
                Ty::Builtin(BuiltinTy::String | BuiltinTy::Identifier)
            ) {
                diags.error(
                    "dbt_lower::E110",
                    s.span,
                    format!(
                        "string pattern cannot match value of type `{}`",
                        scrutinee_ty.display(&schemas.grammar)
                    ),
                    "type mismatch in pattern",
                );
                return TypedPat::Error;
            }
            TypedPat::Str(s.value.as_ref().to_owned())
        }
        MatchPat::PatSome(some) => {
            let Ty::Option(inner_ty) = scrutinee_ty else {
                diags.error(
                    "dbt_lower::E110",
                    some.span,
                    format!(
                        "`Some(...)` pattern cannot match non-optional type `{}`",
                        scrutinee_ty.display(&schemas.grammar)
                    ),
                    "expected optional type",
                );
                return TypedPat::Error;
            };
            let inner = check_match_pat(&some.inner, inner_ty, schemas, bindings, diags);
            TypedPat::Some(Box::new(inner))
        }
        MatchPat::PatList(list) => {
            let Ty::List(elem_ty) = scrutinee_ty else {
                diags.error(
                    "dbt_lower::E110",
                    list.span,
                    format!(
                        "list pattern cannot match non-list type `{}`",
                        scrutinee_ty.display(&schemas.grammar)
                    ),
                    "expected list type",
                );
                return TypedPat::Error;
            };
            let elems = list
                .elems
                .iter()
                .map(|p| check_match_pat(p, elem_ty, schemas, bindings, diags))
                .collect();
            TypedPat::List(elems)
        }
        MatchPat::PatTuple(tup) => {
            let Ty::Tuple(elem_tys) = scrutinee_ty else {
                diags.error(
                    "dbt_lower::E110",
                    tup.span,
                    format!(
                        "tuple pattern cannot match non-tuple type `{}`",
                        scrutinee_ty.display(&schemas.grammar)
                    ),
                    "expected tuple type",
                );
                return TypedPat::Error;
            };
            if tup.elems.len() != elem_tys.len() {
                diags.error(
                    "dbt_lower::E111",
                    tup.span,
                    format!(
                        "tuple pattern has {} element(s), but scrutinee tuple has {}",
                        tup.elems.len(),
                        elem_tys.len()
                    ),
                    "tuple arity mismatch",
                );
                return TypedPat::Error;
            }
            let elems = tup
                .elems
                .iter()
                .zip(elem_tys.iter())
                .map(|(p, ty)| check_match_pat(p, ty, schemas, bindings, diags))
                .collect();
            TypedPat::Tuple(elems)
        }
        MatchPat::PatStruct(st) => check_struct_pat(st, scrutinee_ty, schemas, bindings, diags),
        MatchPat::PatCstAlt(cst) => {
            diags.error(
                "dbt_lower::E112",
                cst.span,
                format!(
                    "CST EBNF pattern cannot match non-CST scrutinee of type `{}`",
                    scrutinee_ty.display(&schemas.grammar)
                ),
                "expected a `@rule` CST value",
            );
            TypedPat::Error
        }
        MatchPat::PatOr(or_pat) => check_or_pat(or_pat, scrutinee_ty, schemas, bindings, diags),
    }
}

fn check_or_pat(
    or_pat: &crate::ast::owned::match_pat::PatOr,
    scrutinee_ty: &Ty,
    schemas: &SchemaEnv,
    bindings: &mut Vec<(String, Ty, Span)>,
    diags: &mut DiagCollector,
) -> TypedPat {
    let mut typed_alts = Vec::with_capacity(or_pat.alts.len());
    let mut expected_bindings: Option<Vec<(String, Ty, Span)>> = None;
    for alt in &or_pat.alts {
        let mut alt_bindings = Vec::new();
        let tp = check_match_pat(alt, scrutinee_ty, schemas, &mut alt_bindings, diags);
        if let Some(prev) = &expected_bindings {
            let prev_map: HashMap<&str, &Ty> =
                prev.iter().map(|(n, ty, _)| (n.as_str(), ty)).collect();
            let cur_map: HashMap<&str, &Ty> = alt_bindings
                .iter()
                .map(|(n, ty, _)| (n.as_str(), ty))
                .collect();
            let prev_names: HashSet<&str> = prev_map.keys().copied().collect();
            let cur_names: HashSet<&str> = cur_map.keys().copied().collect();
            if prev_names != cur_names {
                diags.error(
                    "dbt_lower::E138",
                    or_pat.span,
                    "alternatives in an OR-pattern must bind the exact same variable names",
                    "mismatched bindings across `|`",
                );
            } else {
                for (name, prev_ty) in &prev_map {
                    let cur_ty = cur_map[name];
                    if *prev_ty != cur_ty
                        && !matches!(prev_ty, Ty::Error)
                        && !matches!(cur_ty, Ty::Error)
                    {
                        diags.error(
                            "dbt_lower::E138",
                            or_pat.span,
                            format!(
                                "binding `{name}` has mismatched types across OR-pattern alternatives: `{}` vs `{}`",
                                prev_ty.display(&schemas.grammar),
                                cur_ty.display(&schemas.grammar),
                            ),
                            format!("incompatible types for `{name}` across `|`"),
                        );
                    }
                }
            }
        } else {
            expected_bindings = Some(alt_bindings);
        }
        typed_alts.push(tp);
    }
    if let Some(alt_bindings) = expected_bindings {
        for (name, ty, span) in alt_bindings {
            if bindings.iter().any(|(n, _, _)| n == &name) {
                diags.error(
                    "dbt_lower::E120",
                    span,
                    format!("identifier `{name}` is bound more than once in the same pattern"),
                    "duplicate binding in pattern",
                );
            } else {
                bindings.push((name, ty, span));
            }
        }
    }
    TypedPat::Or(typed_alts)
}

/// 5-way contextual `PatIdent` resolution:
/// 1. `None` (when scrutinee is `Option<T>`)
/// 2. Token constant (when scrutinee is `Token` / `TokenSet`)
/// 3. 0-ary ASDL constructor (when scrutinee is `Asdl(T)`)
/// 4. 1-element `@rule` alternative (handled by CST `match` dispatcher before calling `check_match_pat`)
/// 5. Lowercase variable binding (rejecting unmatched `UPPER_CASE` / `PascalCase` variant typos)
fn resolve_pat_ident(
    name: &str,
    span: Span,
    scrutinee_ty: &Ty,
    schemas: &SchemaEnv,
    bindings: &mut Vec<(String, Ty, Span)>,
    diags: &mut DiagCollector,
) -> TypedPat {
    if name == "None" && matches!(scrutinee_ty, Ty::Option(_)) {
        return TypedPat::None;
    }

    if let Ty::Token | Ty::TokenSet(_) = scrutinee_ty
        && let Some(tok_id) = schemas.grammar.token_id(name)
    {
        if let Ty::TokenSet(allowed) = scrutinee_ty
            && !allowed.contains(&tok_id)
        {
            let expected: Vec<String> = allowed
                .iter()
                .map(|&id| schemas.grammar.token_label(id))
                .collect();
            diags.error(
                "dbt_lower::E113",
                span,
                format!(
                    "token `{name}` cannot occur in scrutinee token set `({})`",
                    expected.join(" | ")
                ),
                "token not in scrutinee set",
            );
            return TypedPat::Error;
        }
        return TypedPat::Token(tok_id);
    }

    if let Ty::Asdl(ty_name) = scrutinee_ty {
        let targets = schemas.asdl.resolve_ctor(name, Some(ty_name));
        if let Some(target) = targets.into_iter().find(|t| t.type_name == *ty_name) {
            let info = &schemas.asdl.layout.types[ty_name];
            let has_data_fields = match target.ctor_index {
                None => !info.fields.is_empty(),
                Some(idx) => !info.constructors[idx].fields.is_empty(),
            };
            if has_data_fields {
                diags.error(
                    "dbt_lower::E114",
                    span,
                    format!(
                        "constructor `{name}` has fields and must be matched with `{name} {{ .. }}`"
                    ),
                    "missing `{ .. }` on constructor with fields",
                );
                return TypedPat::Error;
            }
            return TypedPat::AsdlCtor {
                target,
                fields: Vec::new(),
                has_rest: true,
            };
        }
    }

    if looks_like_constant_or_variant(name) {
        let mut msg = format!(
            "unresolved pattern identifier `{name}` for scrutinee type `{}`",
            scrutinee_ty.display(&schemas.grammar)
        );
        let hint = suggest_variant_help(name, scrutinee_ty, schemas);
        if name == "None" {
            msg = format!(
                "`None` pattern cannot match non-optional type `{}`",
                scrutinee_ty.display(&schemas.grammar)
            );
        }
        let diag = diags.error(
            "dbt_lower::E115",
            span,
            msg,
            "unknown variant or token constant",
        );
        if let Some(h) = hint {
            diag.with_help(h);
        } else {
            diag.with_help(
                "UPPER_CASE and PascalCase names are not silently bound as catch-all variables; use a lowercase name if you intend a binding",
            );
        }
        return TypedPat::Error;
    }

    if bindings.iter().any(|(n, _, _)| n == name) {
        diags.error(
            "dbt_lower::E120",
            span,
            format!("identifier `{name}` is bound more than once in the same pattern"),
            "duplicate binding in pattern",
        );
        return TypedPat::Error;
    }
    bindings.push((name.to_owned(), scrutinee_ty.clone(), span));
    TypedPat::Bind {
        name: name.to_owned(),
        ty: scrutinee_ty.clone(),
        span,
    }
}

fn check_struct_pat(
    st: &crate::ast::owned::match_pat::PatStruct,
    scrutinee_ty: &Ty,
    schemas: &SchemaEnv,
    bindings: &mut Vec<(String, Ty, Span)>,
    diags: &mut DiagCollector,
) -> TypedPat {
    let Ty::Asdl(ty_name) = scrutinee_ty else {
        diags.error(
            "dbt_lower::E110",
            st.span,
            format!(
                "constructor pattern `{}` cannot match non-ASDL type `{}`",
                st.ctor,
                scrutinee_ty.display(&schemas.grammar)
            ),
            "expected ASDL sum or product type",
        );
        return TypedPat::Error;
    };

    let ctor_name = st.ctor.as_str();
    let targets = schemas.asdl.resolve_ctor(ctor_name, Some(ty_name));
    let Some(target) = targets.into_iter().find(|t| t.type_name == *ty_name) else {
        let diag = diags.error(
            "dbt_lower::E116",
            st.span,
            format!("ASDL type `{ty_name}` has no constructor `{ctor_name}`"),
            format!("unknown constructor `{ctor_name}`"),
        );
        if let Some(h) = suggest_asdl_ctors(ty_name, &schemas.asdl) {
            diag.with_help(h);
        }
        return TypedPat::Error;
    };

    let all_fields = schemas.asdl.fields_of(&target);
    let field_map: HashMap<&str, &Field> = all_fields
        .iter()
        .filter_map(|f| f.name.as_deref().map(|n| (n, f)))
        .collect();

    let mut seen = HashSet::new();
    let mut typed_fields = Vec::with_capacity(st.fields.len());

    for fp in &st.fields {
        let fname = fp.name.as_str();
        if !seen.insert(fname.to_owned()) {
            diags.error(
                "dbt_lower::E117",
                fp.span,
                format!("duplicate field `{fname}` in pattern for `{ctor_name}`"),
                "duplicate field",
            );
            continue;
        }
        let Some(&field) = field_map.get(fname) else {
            diags.error(
                "dbt_lower::E118",
                fp.span,
                format!("constructor `{ctor_name}` has no field `{fname}`"),
                "unknown field",
            );
            continue;
        };
        let fty = asdl_field_ty(field);
        let sub_pat = match &fp.pat {
            Some(p) => check_match_pat(p, &fty, schemas, bindings, diags),
            None => {
                bindings.push((fname.to_owned(), fty.clone(), fp.span));
                TypedPat::Bind {
                    name: fname.to_owned(),
                    ty: fty,
                    span: fp.span,
                }
            }
        };
        typed_fields.push((fname.to_owned(), sub_pat));
    }

    if !st.has_rest {
        let info = &schemas.asdl.layout.types[ty_name];
        let data_fields: &[Field] = match target.ctor_index {
            None => &info.fields,
            Some(idx) => &info.constructors[idx].fields,
        };
        let missing: Vec<&str> = data_fields
            .iter()
            .filter_map(|f| f.name.as_deref())
            .filter(|n| !seen.contains(*n))
            .collect();
        if !missing.is_empty() {
            let diag = diags.error(
                "dbt_lower::E119",
                st.span,
                format!(
                    "pattern for `{ctor_name}` omits field(s) `{}` without `..`",
                    missing.join(", ")
                ),
                "missing fields in pattern",
            );
            diag.with_help("bind the remaining fields or add `..` to ignore them");
        }
    }

    TypedPat::AsdlCtor {
        target,
        fields: typed_fields,
        has_rest: st.has_rest,
    }
}

/// Types a `let` or closure destructuring pattern against `ty`.
pub(crate) fn check_closure_pat(
    pat: &ClosureParam,
    ty: &Ty,
    schemas: &SchemaEnv,
    bindings: &mut Vec<(String, Ty, Span)>,
    diags: &mut DiagCollector,
) -> TypedClosurePat {
    match pat {
        ClosureParam::ParamWildcard(_) => TypedClosurePat::Wildcard,
        ClosureParam::ParamIdent(id) => {
            let name = id.name.as_str().to_owned();
            if bindings.iter().any(|(n, _, _)| n == &name) {
                diags.error(
                    "dbt_lower::E120",
                    id.span,
                    format!("identifier `{name}` is bound more than once in the same pattern"),
                    "duplicate binding in pattern",
                );
                return TypedClosurePat::Wildcard;
            }
            bindings.push((name.clone(), ty.clone(), id.span));
            TypedClosurePat::Ident(name, ty.clone(), id.span)
        }
        ClosureParam::ParamTuple(tup) => match ty {
            Ty::Tuple(elem_tys) if elem_tys.len() == tup.elems.len() => {
                let elems = tup
                    .elems
                    .iter()
                    .zip(elem_tys.iter())
                    .map(|(p, ety)| check_closure_pat(p, ety, schemas, bindings, diags))
                    .collect();
                TypedClosurePat::Tuple(elems)
            }
            Ty::Error => TypedClosurePat::Wildcard,
            _ => {
                diags.error(
                    "dbt_lower::E111",
                    tup.span,
                    format!(
                        "cannot destructure `{}` into a {}-tuple",
                        ty.display(&schemas.grammar),
                        tup.elems.len()
                    ),
                    "tuple destructuring mismatch",
                );
                TypedClosurePat::Wildcard
            }
        },
        ClosureParam::ParamTyped(pt) => {
            let ann_ty = super::resolve_type_ref(&pt.ty, schemas, diags);
            let inner_ty = if matches!(ann_ty, Ty::Error) || matches!(ty, Ty::Error) {
                ty
            } else if ann_ty != *ty {
                diags.error(
                    "dbt_lower::E110",
                    pt.span,
                    format!(
                        "closure parameter type annotation `{}` does not match expected type `{}`",
                        ann_ty.display(&schemas.grammar),
                        ty.display(&schemas.grammar)
                    ),
                    "type mismatch in closure parameter",
                );
                &ann_ty
            } else {
                &ann_ty
            };
            check_closure_pat(&pt.pat, inner_ty, schemas, bindings, diags)
        }
    }
}

/// Returns `true` for `UPPER_CASE` or `PascalCase` identifiers (never silently treated as catch-all vars).
#[must_use]
pub(crate) fn looks_like_constant_or_variant(name: &str) -> bool {
    let Some(first) = name.chars().next() else {
        return false;
    };
    first.is_ascii_uppercase()
}

fn suggest_variant_help(name: &str, scrutinee_ty: &Ty, schemas: &SchemaEnv) -> Option<String> {
    match scrutinee_ty {
        Ty::TokenSet(ids) => {
            let labels: Vec<String> = ids
                .iter()
                .map(|&id| schemas.grammar.token_label(id))
                .collect();
            if let Some(best) = closest_name(name, &labels) {
                return Some(format!(
                    "did you mean token `{best}`? valid tokens: {}",
                    labels.join(", ")
                ));
            }
            Some(format!("valid tokens here: {}", labels.join(", ")))
        }
        Ty::Asdl(ty_name) => suggest_asdl_ctors(ty_name, &schemas.asdl),
        Ty::Option(_) => Some("valid `Option` patterns are `Some(...)` and `None`".to_owned()),
        _ => None,
    }
}

fn suggest_asdl_ctors(ty_name: &str, asdl: &AsdlSchema) -> Option<String> {
    let info = asdl.type_info(ty_name)?;
    match info.kind {
        InfoKind::Product => Some(format!("the product constructor is `{}`", info.rust)),
        InfoKind::SimpleSum | InfoKind::CompoundSum => {
            let names: Vec<&str> = info.constructors.iter().map(|c| c.name.as_str()).collect();
            Some(format!(
                "valid constructors for `{ty_name}`: {}",
                names.join(", ")
            ))
        }
    }
}

fn closest_name<'a>(needle: &str, candidates: &'a [String]) -> Option<&'a str> {
    candidates
        .iter()
        .map(|c| (edit_distance(needle, c), c.as_str()))
        .filter(|(d, _)| *d <= 3)
        .min_by_key(|(d, _)| *d)
        .map(|(_, s)| s)
}

fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0usize; b.len() + 1];
    for (i, &ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            cur[j + 1] = (prev[j + 1] + 1).min(cur[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()]
}
