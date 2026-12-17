//! `minijinja`-based Rust code generator from [`LowerIr`].

pub mod expr_emit;
pub mod model;

use crate::diag::CompileError;
use crate::ir::{IrRuleBody, LowerIr};
use crate::projection::ProjectedCst;
use crate::schemas::SchemaEnv;

use self::expr_emit::{RustEmitter, escape_ident, rust_ty, ty_needs_parse_lifetime};
use self::model::{FileContext, LocalFnModel, RuleFnModel, TraitMethodModel};

const RUST_TEMPLATE: &str = include_str!("../../templates/rust_lower.jinja");

/// Configuration options for Rust code emission.
#[derive(Clone, Debug)]
pub struct EmitOptions {
    /// Display filename of the `.lower` spec for the generated file header.
    pub spec_file_name: String,
    /// Rust path to the generated `dbt-antlr` parser module (for example `super::parser`).
    pub parser_mod: String,
    /// Rust path to the generated `dbt-asdl` arena module (for example `super::ast::arena`).
    pub asdl_mod: String,
}

/// Renders [`LowerIr`] into Rust source code using `templates/rust_lower.jinja`.
pub fn emit_rust(
    ir: &LowerIr<'_>,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    options: &EmitOptions,
) -> Result<String, CompileError> {
    let extern_fns = ir
        .extern_fns
        .iter()
        .map(|ef| {
            let has_parse_lifetime = ef.params.iter().any(|(_, ty)| ty_needs_parse_lifetime(ty))
                || ty_needs_parse_lifetime(&ef.ret_ty);
            let params = ef
                .params
                .iter()
                .map(|(n, ty)| format!("{}: {}", escape_ident(n), rust_ty(ty, schemas)))
                .collect::<Vec<_>>()
                .join(", ");
            let base_ret = rust_ty(&ef.ret_ty, schemas);
            let ret_ty = if ef.fallible {
                format!("Result<{base_ret}, Self::Error>")
            } else {
                base_ret
            };
            TraitMethodModel {
                name: escape_ident(&ef.name),
                has_parse_lifetime,
                params,
                ret_ty,
            }
        })
        .collect();

    let mut extern_rules = Vec::new();
    let mut rule_fns = Vec::with_capacity(ir.rules.len());
    let mut needs_u64_helper = false;
    let mut local_fns = Vec::with_capacity(ir.local_fns.len());
    for lf in ir.local_fns {
        let extra_params = if lf.params.is_empty() {
            String::new()
        } else {
            let list = lf
                .params
                .iter()
                .map(|(n, ty)| format!("{}: {}", escape_ident(n), rust_ty(ty, schemas)))
                .collect::<Vec<_>>()
                .join(", ");
            format!(", {list}")
        };
        let base_ret = rust_ty(&lf.ret_ty, schemas);
        let fn_ret_ty = if lf.fallible {
            format!("Result<{base_ret}, C::Error>")
        } else {
            base_ret
        };
        let mut emitter = RustEmitter::new(ir, schemas, projected, lf.fallible);
        let expr = emitter.emit_expr(&lf.body);
        needs_u64_helper |= emitter.uses_u64;
        let body = if lf.fallible {
            format!("    Ok({expr})\n")
        } else {
            format!("    {expr}\n")
        };
        local_fns.push(LocalFnModel {
            fn_name: format!("__fn_{}", lf.name),
            source_name: lf.name.clone(),
            extra_params,
            ret_ty: fn_ret_ty,
            body,
        });
    }

    for rule in &ir.rules {
        let g4_rule = schemas.grammar.rule(rule.grammar_rule_index);
        let ctx_all_type = schemas.grammar.context_all_type(rule.grammar_rule_index);
        let extra_params = if rule.params.is_empty() {
            String::new()
        } else {
            let list = rule
                .params
                .iter()
                .map(|(n, ty)| format!("{}: {}", escape_ident(n), rust_ty(ty, schemas)))
                .collect::<Vec<_>>()
                .join(", ");
            format!(", {list}")
        };
        let base_ret = rust_ty(rule.ret_ty, schemas);
        let fn_ret_ty = if rule.fallible {
            format!("Result<{base_ret}, C::Error>")
        } else {
            base_ret.clone()
        };

        let body = match &rule.body {
            IrRuleBody::Extern { ctx_param } => {
                let trait_params = if rule.params.is_empty() {
                    format!(
                        "{}: &'p __parser::{ctx_all_type}<'i, 'p>",
                        escape_ident(ctx_param)
                    )
                } else {
                    let rest = rule
                        .params
                        .iter()
                        .map(|(n, ty)| format!("{}: {}", escape_ident(n), rust_ty(ty, schemas)))
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!(
                        "{}: &'p __parser::{ctx_all_type}<'i, 'p>, {rest}",
                        escape_ident(ctx_param)
                    )
                };
                let trait_ret_ty = if rule.fallible {
                    format!("Result<{base_ret}, Self::Error>")
                } else {
                    base_ret
                };
                extern_rules.push(TraitMethodModel {
                    name: rule.fn_name.clone(),
                    has_parse_lifetime: true,
                    params: trait_params,
                    ret_ty: trait_ret_ty,
                });

                let mut call_args = vec!["__node".to_owned()];
                for (n, _) in rule.params {
                    call_args.push(escape_ident(n));
                }
                format!("    ctx.{}({})\n", rule.fn_name, call_args.join(", "))
            }
            IrRuleBody::TokenMap { arms } => {
                let mut emitter = RustEmitter::new(ir, schemas, projected, rule.fallible);
                let code = emitter.emit_token_map(arms);
                needs_u64_helper |= emitter.uses_u64;
                code
            }
            IrRuleBody::Unwrap {
                dispatch,
                delegations,
            } => {
                let mut emitter = RustEmitter::new(ir, schemas, projected, rule.fallible);
                let code = emitter.emit_unwrap(rule.grammar_rule_index, dispatch, delegations);
                needs_u64_helper |= emitter.uses_u64;
                code
            }
            IrRuleBody::Arms { dispatch, arms } => {
                let mut emitter = RustEmitter::new(ir, schemas, projected, rule.fallible);
                let expr =
                    emitter.emit_cst_arms_expr("__node", rule.grammar_rule_index, dispatch, arms);
                needs_u64_helper |= emitter.uses_u64;
                if rule.fallible {
                    format!("    Ok({expr})\n")
                } else {
                    format!("    {expr}\n")
                }
            }
        };

        rule_fns.push(RuleFnModel {
            fn_name: rule.fn_name.clone(),
            grammar_rule_name: g4_rule.name.clone(),
            ctx_all_type,
            extra_params,
            ret_ty: fn_ret_ty,
            body,
        });
    }

    let ctx = FileContext {
        spec_file_name: options.spec_file_name.clone(),
        spec_name: ir.spec_name.clone(),
        trait_name: format!("{}LoweringContext", ir.spec_name),
        parser_mod: options.parser_mod.clone(),
        asdl_mod: options.asdl_mod.clone(),
        node_kind_enum: schemas.grammar.node_kind_enum(),
        any_fallible: ir.any_fallible,
        has_span_type: ir.has_span_type,
        needs_u64_helper,
        extern_fns,
        extern_rules,
        local_fns,
        rule_fns,
    };

    let mut env = minijinja::Environment::new();
    env.set_auto_escape_callback(|_| minijinja::AutoEscape::None);
    env.add_template("rust_lower.jinja", RUST_TEMPLATE)
        .map_err(|err| CompileError::Emit {
            message: format!("failed to parse rust_lower.jinja template: {err}"),
        })?;
    let tmpl = env
        .get_template("rust_lower.jinja")
        .map_err(|err| CompileError::Emit {
            message: format!("failed to load rust_lower.jinja template: {err}"),
        })?;
    tmpl.render(&ctx).map_err(|err| CompileError::Emit {
        message: format!("failed to render rust_lower.jinja template: {err}"),
    })
}
