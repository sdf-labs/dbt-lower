//! Rust code emitter for types, cursors, patterns, coercions, and expressions.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use dbt_asdl::codegen::rust::{InfoKind, camel, rust_field, uncamel};

use crate::ast::{BinOp, UnaryOp};
use crate::ir::{IrArm, IrCursorPlan, IrOuterDispatch, LowerIr, build_outer_dispatch, lower_arm};
use crate::projection::{ProjectedCst, SymClass};
use crate::schemas::SchemaEnv;
use crate::sema::pat::asdl_field_ty;
use crate::sema::types::{
    BoundSlot, BuiltinMethod, BuiltinTy, Coercion, DefaultFieldValue, GroupCard, SlotCapture,
    SpanOfKind, Ty, TypedClosurePat, TypedExpr, TypedExprKind, TypedMatchArm, TypedPat,
    TypedTokenMapArm, TypedTokenPat,
};

/// Returns `true` when `ty` references any CST node or token with parse-arena lifetime `'p`.
#[must_use]
pub(crate) fn ty_needs_parse_lifetime(ty: &Ty) -> bool {
    match ty {
        Ty::Token | Ty::TokenSet(_) | Ty::CstRule(_) => true,
        Ty::Option(inner) | Ty::List(inner) => ty_needs_parse_lifetime(inner),
        Ty::Tuple(elems) => elems.iter().any(ty_needs_parse_lifetime),
        Ty::Asdl(_) | Ty::Builtin(_) | Ty::Unit | Ty::Never | Ty::Error => false,
    }
}

/// Renders a semantic [`Ty`] as a Rust type expression inside generated code.
#[must_use]
pub(crate) fn rust_ty(ty: &Ty, schemas: &SchemaEnv) -> String {
    match ty {
        Ty::Builtin(BuiltinTy::Byte) => "u8".to_owned(),
        Ty::Builtin(BuiltinTy::Int) => "i32".to_owned(),
        Ty::Builtin(BuiltinTy::Long) => "i64".to_owned(),
        Ty::Builtin(BuiltinTy::Bool) => "bool".to_owned(),
        Ty::Builtin(BuiltinTy::Identifier) => "dbt_asdl::Identifier".to_owned(),
        Ty::Builtin(BuiltinTy::String) => "&'a str".to_owned(),
        Ty::Token | Ty::TokenSet(_) => "&'p dbt_antlr_runtime::token::CommonToken<'i>".to_owned(),
        Ty::CstRule(idx) => {
            format!(
                "&'p __parser::{}<'i, 'p>",
                schemas.grammar.context_all_type(*idx)
            )
        }
        Ty::Asdl(name) => {
            let info = &schemas.asdl.layout.types[name];
            if info.is_compound() {
                format!("__asdl::{}Ref<'a>", info.rust)
            } else {
                format!("__asdl::{}{}", info.rust, info.lifetime_param())
            }
        }
        Ty::Option(inner) => format!("Option<{}>", rust_ty(inner, schemas)),
        Ty::List(inner) => {
            if ty_needs_parse_lifetime(inner) {
                format!("std::vec::Vec<{}>", rust_ty(inner, schemas))
            } else {
                format!("bumpalo::collections::Vec<'a, {}>", rust_ty(inner, schemas))
            }
        }
        Ty::Tuple(elems) => {
            let parts: Vec<String> = elems.iter().map(|e| rust_ty(e, schemas)).collect();
            if parts.len() == 1 {
                format!("({},)", parts[0])
            } else {
                format!("({})", parts.join(", "))
            }
        }
        Ty::Unit => "()".to_owned(),
        Ty::Never => "()".to_owned(),
        Ty::Error => "()".to_owned(),
    }
}

/// Escapes a `.lower` identifier so it is always a valid Rust variable or field identifier.
#[must_use]
pub(crate) fn escape_ident(name: &str) -> String {
    rust_field(name)
}

/// Stateful expression/statement emitter for one rule function.
pub(crate) struct RustEmitter<'a> {
    pub(crate) ir: &'a LowerIr<'a>,
    pub(crate) schemas: &'a SchemaEnv,
    pub(crate) projected: &'a ProjectedCst,
    pub(crate) rule_fallible: bool,
    counter: usize,
}

impl<'a> RustEmitter<'a> {
    pub(crate) fn new(
        ir: &'a LowerIr<'a>,
        schemas: &'a SchemaEnv,
        projected: &'a ProjectedCst,
        rule_fallible: bool,
    ) -> Self {
        Self {
            ir,
            schemas,
            projected,
            rule_fallible,
            counter: 0,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        let id = self.counter;
        self.counter += 1;
        format!("__{prefix}_{id}")
    }

    /// Emits a `token_map` rule body.
    pub(crate) fn emit_token_map(&mut self, arms: &[TypedTokenMapArm]) -> String {
        let mut out = String::new();
        writeln!(
            out,
            "    let __children = dbt_antlr_runtime::tree::NodeInner::as_node(__node).children_slice();"
        )
        .unwrap();
        writeln!(
            out,
            "    let __tok = __children[0].as_terminal_node().expect(\"token_map terminal\").symbol;"
        )
        .unwrap();
        writeln!(
            out,
            "    let __res = match dbt_antlr_runtime::token::Token::get_token_type(__tok) {{"
        )
        .unwrap();
        let mut has_wildcard = false;
        for arm in arms {
            let mut pat_parts = Vec::new();
            let mut bind_name: Option<&str> = None;
            for p in &arm.patterns {
                match p {
                    TypedTokenPat::Token(id) => {
                        pat_parts.push(format!(
                            "__parser::{}",
                            self.schemas.grammar.token_const(*id)
                        ));
                    }
                    TypedTokenPat::Any => {
                        has_wildcard = true;
                        pat_parts.push("_".to_owned());
                    }
                    TypedTokenPat::BindAny(name) => {
                        has_wildcard = true;
                        bind_name = Some(name.as_str());
                        pat_parts.push("_".to_owned());
                    }
                }
            }
            let body = self.emit_expr(&arm.body);
            if let Some(bname) = bind_name {
                let esc = escape_ident(bname);
                writeln!(
                    out,
                    "        {} => {{ let {esc} = __tok; {body} }},",
                    pat_parts.join(" | ")
                )
                .unwrap();
            } else {
                writeln!(out, "        {} => {{ {body} }},", pat_parts.join(" | ")).unwrap();
            }
        }
        if !has_wildcard {
            writeln!(
                out,
                "        __t => unreachable!(\"unexpected token type {{__t}} in token_map\"),"
            )
            .unwrap();
        }
        writeln!(out, "    }};").unwrap();
        if self.rule_fallible {
            writeln!(out, "    Ok(__res)").unwrap();
        } else {
            writeln!(out, "    __res").unwrap();
        }
        out
    }

    /// Emits a multi-arm `unwrap rule` body.
    pub(crate) fn emit_unwrap(
        &mut self,
        grammar_rule_index: usize,
        dispatch: &IrOuterDispatch,
        delegations: &[crate::ir::IrUnwrapDelegation],
    ) -> String {
        let mut out = String::new();
        let mut per_alt_bodies: Vec<(usize, String)> = Vec::with_capacity(delegations.len());
        for d in delegations {
            let child_ctx_all = self.schemas.grammar.context_all_type(d.child_rule_index);
            let callee_fn = &self.ir.rule_fn_names[d.callee_rule_id.0];
            let callee_fallible = self.ir.rules[d.callee_rule_id.0].fallible;
            let q = if callee_fallible { "?" } else { "" };

            let bind_child = match &d.cursor {
                IrCursorPlan::DirectIndex => {
                    format!(
                        "let __child = __children[{}].as_rule_context::<__parser::{child_ctx_all}<'i, 'p>>().expect(\"unwrap child\");",
                        d.child_leaf_pos
                    )
                }
                IrCursorPlan::SinglePass { n_leaves, table } => {
                    let slot = BoundSlot {
                        name: "__child".to_owned(),
                        span: crate::ast::Span { start: 0, end: 0 },
                        ty: Ty::CstRule(d.child_rule_index),
                        capture: SlotCapture::SingleRule {
                            rule_index: d.child_rule_index,
                            leaves: vec![d.child_leaf_pos],
                        },
                    };
                    self.emit_single_pass_cursor(*n_leaves, table, &[slot])
                }
                IrCursorPlan::U64Lookahead { tables } => {
                    let slot = BoundSlot {
                        name: "__child".to_owned(),
                        span: crate::ast::Span { start: 0, end: 0 },
                        ty: Ty::CstRule(d.child_rule_index),
                        capture: SlotCapture::SingleRule {
                            rule_index: d.child_rule_index,
                            leaves: vec![d.child_leaf_pos],
                        },
                    };
                    self.emit_u64_cursor(tables, &[slot])
                }
                IrCursorPlan::None => {
                    format!(
                        "let __child = __children[{}].as_rule_context::<__parser::{child_ctx_all}<'i, 'p>>().expect(\"unwrap child\");",
                        d.child_leaf_pos
                    )
                }
            };
            let call = format!("{bind_child} {callee_fn}(ctx, __child){q}");
            per_alt_bodies.push((d.alt_index, call));
        }

        let dispatched = self.emit_dispatch_block(
            "__node",
            grammar_rule_index,
            dispatch,
            &per_alt_bodies,
            None,
        );
        if self.rule_fallible {
            writeln!(out, "    Ok({dispatched})").unwrap();
        } else {
            writeln!(out, "    {dispatched}").unwrap();
        }
        out
    }

    /// Emits a general `rule` body (or inline `CstMatch` expression).
    pub(crate) fn emit_cst_arms_expr(
        &mut self,
        node_var: &str,
        grammar_rule_index: usize,
        dispatch: &IrOuterDispatch,
        arms: &[IrArm<'_>],
    ) -> String {
        let mut alt_bodies: Vec<(usize, String)> = Vec::new();
        let mut catch_all_body: Option<String> = None;

        for arm in arms {
            if arm.is_catch_all && arm.matched_alts.is_empty() {
                continue;
            }
            if arm.is_catch_all && arm.slots.is_empty() {
                let body = self.emit_catch_all_arm_body(node_var, arm);
                if arm.matched_alts.len() > 8 {
                    catch_all_body = Some(body);
                    continue;
                }
                for &alt_idx in arm.matched_alts {
                    alt_bodies.push((alt_idx, body.clone()));
                }
                continue;
            }

            if arm.cursors.is_empty() {
                let body = self.emit_expr(arm.body);
                for &alt_idx in arm.matched_alts {
                    alt_bodies.push((alt_idx, body.clone()));
                }
            } else {
                for (alt_idx, cursor) in &arm.cursors {
                    let bindings = self.emit_cursor_bindings(cursor, arm.slots);
                    let body = self.emit_expr(arm.body);
                    alt_bodies.push((*alt_idx, format!("{{ {bindings} {body} }}")));
                }
            }
        }

        self.emit_dispatch_block(
            node_var,
            grammar_rule_index,
            dispatch,
            &alt_bodies,
            catch_all_body.as_deref(),
        )
    }

    fn emit_catch_all_arm_body(&mut self, node_var: &str, arm: &IrArm<'_>) -> String {
        let body = self.emit_expr(arm.body);
        if let Some(wb) = arm.wildcard_binding {
            let esc = escape_ident(wb);
            if arm.is_token_wildcard {
                format!(
                    "{{ let {esc} = __children[0].as_terminal_node().expect(\"token wildcard\").symbol; {body} }}"
                )
            } else {
                format!("{{ let {esc} = {node_var}; {body} }}")
            }
        } else {
            format!("{{ {body} }}")
        }
    }

    fn emit_dispatch_block(
        &mut self,
        node_var: &str,
        grammar_rule_index: usize,
        dispatch: &IrOuterDispatch,
        alt_bodies: &[(usize, String)],
        catch_all: Option<&str>,
    ) -> String {
        match dispatch {
            IrOuterDispatch::SingleAlt => {
                let body = alt_bodies
                    .first()
                    .map(|(_, b)| b.as_str())
                    .or(catch_all)
                    .unwrap_or("unreachable!()");
                format!(
                    "{{ let __children = dbt_antlr_runtime::tree::NodeInner::as_node({node_var}).children_slice(); {body} }}"
                )
            }
            IrOuterDispatch::AltEnum { variants } => {
                let ctx_all = self.schemas.grammar.context_all_type(grammar_rule_index);
                let body_map: BTreeMap<usize, &str> =
                    alt_bodies.iter().map(|(i, b)| (*i, b.as_str())).collect();
                let mut out = format!("match {node_var} {{\n");
                for (alt_idx, variant) in variants {
                    let body = body_map
                        .get(alt_idx)
                        .copied()
                        .or(catch_all)
                        .unwrap_or("unreachable!()");
                    writeln!(
                        out,
                        "        __parser::{ctx_all}::{variant}(__alt_ctx) => {{ let __children = __alt_ctx.children_slice(); {body} }},"
                    )
                    .unwrap();
                }
                writeln!(
                    out,
                    "        __parser::{ctx_all}::Error(_) => unreachable!(\"error context in lowered CST\"),"
                )
                .unwrap();
                out.push_str("    }");
                out
            }
            IrOuterDispatch::ChildDfa {
                alphabet,
                transitions,
                accepting,
            } => {
                let classify = self.emit_classify_child(alphabet);
                let mut trans_arms = String::new();
                for (st_id, row) in transitions.iter().enumerate() {
                    let mut by_next: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
                    for (sym_idx, next) in row.iter().enumerate() {
                        if let Some(nxt) = next {
                            by_next.entry(*nxt).or_default().push(sym_idx);
                        }
                    }
                    for (nxt, syms) in by_next {
                        let pat = format_usize_or_ranges(&syms);
                        writeln!(trans_arms, "            ({st_id}, {pat}) => {nxt},").unwrap();
                    }
                }
                let mut accept_arms = String::new();
                for (st_id, acc) in accepting.iter().enumerate() {
                    if let Some(alt_idx) = acc {
                        writeln!(accept_arms, "            {st_id} => {alt_idx},").unwrap();
                    }
                }
                let mut alt_arms = String::new();
                for (alt_idx, body) in alt_bodies {
                    writeln!(alt_arms, "        {alt_idx} => {{ {body} }},").unwrap();
                }
                if let Some(ca) = catch_all {
                    writeln!(alt_arms, "        _ => {{ {ca} }},").unwrap();
                } else {
                    writeln!(
                        alt_arms,
                        "        __alt => unreachable!(\"unexpected alternative {{__alt}}\"),"
                    )
                    .unwrap();
                }

                format!(
                    "{{\n        let __children = dbt_antlr_runtime::tree::NodeInner::as_node({node_var}).children_slice();\n        let mut __state: usize = 0;\n        for &__ch in __children {{\n            let __sym: usize = ({classify}).expect(\"child in rule alphabet\");\n            __state = match (__state, __sym) {{\n{trans_arms}                _ => unreachable!(\"projected DFA dead transition\"),\n            }};\n        }}\n        let __alt: usize = match __state {{\n{accept_arms}            _ => unreachable!(\"projected DFA ended in non-accepting state\"),\n        }};\n        match __alt {{\n{alt_arms}        }}\n    }}"
                )
            }
        }
    }

    fn emit_cursor_bindings(&mut self, cursor: &IrCursorPlan, slots: &[BoundSlot]) -> String {
        if slots.is_empty() {
            return String::new();
        }
        match cursor {
            IrCursorPlan::None => String::new(),
            IrCursorPlan::DirectIndex => self.emit_direct_index_bindings(slots),
            IrCursorPlan::SinglePass { n_leaves, table } => {
                self.emit_single_pass_cursor(*n_leaves, table, slots)
            }
            IrCursorPlan::U64Lookahead { tables } => self.emit_u64_cursor(tables, slots),
        }
    }

    fn emit_direct_index_bindings(&self, slots: &[BoundSlot]) -> String {
        let mut out = String::new();
        for slot in slots {
            let var = escape_ident(&slot.name);
            let expr = self.emit_direct_index_slot_expr(&slot.ty, &slot.capture);
            writeln!(out, "let {var} = {expr};").unwrap();
        }
        out
    }

    fn emit_direct_index_slot_expr(&self, ty: &Ty, capture: &SlotCapture) -> String {
        match capture {
            SlotCapture::SingleRule { rule_index, leaves } => {
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                let idx = leaves[0];
                format!(
                    "__children[{idx}].as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\")"
                )
            }
            SlotCapture::SingleToken { leaves } => {
                let idx = leaves[0];
                format!("__children[{idx}].as_terminal_node().expect(\"token slot\").symbol")
            }
            SlotCapture::SingleRuleUnion { entries } => {
                let (rule_index, callee_id, leaves) = &entries[0];
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                let fn_name = &self.ir.rule_fn_names[callee_id.0];
                let q = if self.ir.rules[callee_id.0].fallible {
                    "?"
                } else {
                    ""
                };
                let idx = leaves[0];
                format!(
                    "{fn_name}(ctx, __children[{idx}].as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\")){q}"
                )
            }
            SlotCapture::ListRule { rule_index, leaves } => {
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                let mut out = format!(
                    "{{ let mut __v: std::vec::Vec<&'p __parser::{ctx_all}<'i, 'p>> = std::vec::Vec::with_capacity({}); ",
                    leaves.len()
                );
                for &idx in leaves {
                    write!(
                        out,
                        "__v.push(__children[{idx}].as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\")); "
                    )
                    .unwrap();
                }
                out.push_str("__v }");
                out
            }
            SlotCapture::ListRuleUnion { entries } => {
                let rty = rust_ty(ty, self.schemas);
                let is_cst = matches!(ty, Ty::List(inner) if ty_needs_parse_lifetime(inner));
                let init = if is_cst {
                    "std::vec::Vec::new()"
                } else {
                    "bumpalo::collections::Vec::new_in(ctx.bump())"
                };
                let mut pairs: Vec<(usize, usize, crate::sema::types::RuleId)> = Vec::new();
                for (rule_index, callee_id, leaves) in entries {
                    for &l in leaves {
                        pairs.push((l, *rule_index, *callee_id));
                    }
                }
                pairs.sort_by_key(|(l, _, _)| *l);
                let mut out = format!("{{ let mut __v: {rty} = {init}; ");
                for (idx, rule_index, callee_id) in pairs {
                    let ctx_all = self.schemas.grammar.context_all_type(rule_index);
                    let fn_name = &self.ir.rule_fn_names[callee_id.0];
                    let q = if self.ir.rules[callee_id.0].fallible {
                        "?"
                    } else {
                        ""
                    };
                    write!(
                        out,
                        "__v.push({fn_name}(ctx, __children[{idx}].as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\")){q}); "
                    )
                    .unwrap();
                }
                out.push_str("__v }");
                out
            }
            SlotCapture::ListToken { leaves } => {
                let mut out = format!(
                    "{{ let mut __v: std::vec::Vec<&'p dbt_antlr_runtime::token::CommonToken<'i>> = std::vec::Vec::with_capacity({}); ",
                    leaves.len()
                );
                for &idx in leaves {
                    write!(
                        out,
                        "__v.push(__children[{idx}].as_terminal_node().expect(\"token slot\").symbol); "
                    )
                    .unwrap();
                }
                out.push_str("__v }");
                out
            }
            SlotCapture::OptionalRule { rule_index, leaves } => {
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                let idx = leaves[0];
                format!(
                    "Some(__children[{idx}].as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\"))"
                )
            }
            SlotCapture::OptionalRuleUnion { entries } => {
                let (rule_index, callee_id, leaves) = &entries[0];
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                let fn_name = &self.ir.rule_fn_names[callee_id.0];
                let q = if self.ir.rules[callee_id.0].fallible {
                    "?"
                } else {
                    ""
                };
                let idx = leaves[0];
                format!(
                    "Some({fn_name}(ctx, __children[{idx}].as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\")){q})"
                )
            }
            SlotCapture::OptionalToken { leaves } => {
                let idx = leaves[0];
                format!("Some(__children[{idx}].as_terminal_node().expect(\"token slot\").symbol)")
            }
            SlotCapture::PresenceGroup { .. } => {
                if *ty == Ty::Unit {
                    "()".to_owned()
                } else {
                    "Some(())".to_owned()
                }
            }
            SlotCapture::TupleGroup { card, fields, .. } => {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|f| self.emit_direct_index_slot_expr(&f.ty, &f.capture))
                    .collect();
                let elem = if parts.len() == 1 {
                    parts[0].clone()
                } else {
                    format!("({})", parts.join(", "))
                };
                match card {
                    GroupCard::One => elem,
                    GroupCard::Optional => format!("Some({elem})"),
                    GroupCard::List => {
                        let is_cst =
                            matches!(ty, Ty::List(inner) if ty_needs_parse_lifetime(inner));
                        if is_cst {
                            format!("vec![{elem}]")
                        } else {
                            format!(
                                "{{ let mut __v = bumpalo::collections::Vec::with_capacity_in(1, ctx.bump()); __v.push({elem}); __v }}"
                            )
                        }
                    }
                }
            }
        }
    }

    fn emit_single_pass_cursor(
        &self,
        n_leaves: usize,
        table: &crate::projection::OneUnambiguousTable,
        slots: &[BoundSlot],
    ) -> String {
        let mut out = self.emit_slot_inits(slots);
        let classify = self.emit_classify_child(&table.alphabet.symbols);
        let mut trans_arms = String::new();
        for (st_id, row) in table.transitions.iter().enumerate() {
            let mut by_next: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            for (sym_idx, next) in row.iter().enumerate() {
                if let Some(nxt) = next {
                    by_next.entry(*nxt).or_default().push(sym_idx);
                }
            }
            for (nxt, syms) in by_next {
                let pat = format_usize_or_ranges(&syms);
                writeln!(trans_arms, "({st_id}, {pat}) => {nxt},").unwrap();
            }
        }
        let leaf_dispatch = self.emit_leaf_capture_arms(slots);
        writeln!(
            out,
            "let mut __pos: usize = {n_leaves};\nfor &__ch in __children {{\n    let __sym: usize = ({classify}).expect(\"child in alt alphabet\");\n    __pos = match (__pos, __sym) {{\n        {trans_arms}        _ => unreachable!(\"projected cursor dead transition\"),\n    }};\n    {leaf_dispatch}\n}}"
        )
        .unwrap();
        out.push_str(&self.emit_slot_unwraps(slots));
        out
    }

    fn emit_u64_cursor(
        &self,
        tables: &crate::projection::U64LookaheadTables,
        slots: &[BoundSlot],
    ) -> String {
        let mut out = self.emit_slot_inits(slots);
        let classify = self.emit_classify_child(&tables.alphabet.symbols);
        let follow = format_u64_slice(&tables.follow_masks);
        let preds = format_u64_slice(&tables.pred_masks);
        let sym_masks = format_u64_slice(&tables.sym_leaf_masks);
        let leaf_dispatch = self.emit_leaf_capture_arms(slots);
        writeln!(
            out,
            "let __positions = dbt_lower_runtime::bind_u64(__children, |&__ch| ({classify}).expect(\"child in alt alphabet\"), {:#x}u64, {:#x}u64, &[{follow}], &[{preds}], &[{sym_masks}]);\nfor (&__ch, __pos) in __children.iter().zip(__positions.into_iter()) {{\n    {leaf_dispatch}\n}}",
            tables.first_mask, tables.last_mask
        )
        .unwrap();
        out.push_str(&self.emit_slot_unwraps(slots));
        out
    }

    fn emit_slot_inits(&self, slots: &[BoundSlot]) -> String {
        let mut out = String::new();
        for slot in slots {
            let var = escape_ident(&slot.name);
            self.emit_one_slot_init(&var, &slot.ty, &slot.capture, &mut out);
        }
        out
    }

    fn emit_one_slot_init(&self, var: &str, ty: &Ty, capture: &SlotCapture, out: &mut String) {
        match capture {
            SlotCapture::SingleRule { rule_index, .. }
            | SlotCapture::OptionalRule { rule_index, .. } => {
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                writeln!(
                    out,
                    "let mut {var}: Option<&'p __parser::{ctx_all}<'i, 'p>> = None;"
                )
                .unwrap();
            }
            SlotCapture::ListRule { rule_index, .. } => {
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                writeln!(
                    out,
                    "let mut {var}: std::vec::Vec<&'p __parser::{ctx_all}<'i, 'p>> = std::vec::Vec::new();"
                )
                .unwrap();
            }
            SlotCapture::SingleRuleUnion { .. } | SlotCapture::OptionalRuleUnion { .. } => {
                let base_ty = match ty {
                    Ty::Option(inner) => inner.as_ref(),
                    other => other,
                };
                let rty = rust_ty(base_ty, self.schemas);
                writeln!(out, "let mut {var}: Option<{rty}> = None;").unwrap();
            }
            SlotCapture::ListRuleUnion { .. } => {
                let rty = rust_ty(ty, self.schemas);
                let is_cst = matches!(ty, Ty::List(inner) if ty_needs_parse_lifetime(inner));
                let init = if is_cst {
                    "std::vec::Vec::new()"
                } else {
                    "bumpalo::collections::Vec::new_in(ctx.bump())"
                };
                writeln!(out, "let mut {var}: {rty} = {init};").unwrap();
            }
            SlotCapture::SingleToken { .. } | SlotCapture::OptionalToken { .. } => {
                writeln!(
                    out,
                    "let mut {var}: Option<&'p dbt_antlr_runtime::token::CommonToken<'i>> = None;"
                )
                .unwrap();
            }
            SlotCapture::ListToken { .. } => {
                writeln!(
                    out,
                    "let mut {var}: std::vec::Vec<&'p dbt_antlr_runtime::token::CommonToken<'i>> = std::vec::Vec::new();"
                )
                .unwrap();
            }
            SlotCapture::PresenceGroup { .. } => {
                writeln!(out, "let mut {var}: Option<()> = None;").unwrap();
            }
            SlotCapture::TupleGroup { card, fields, .. } => {
                if *card == GroupCard::List {
                    let rty = rust_ty(ty, self.schemas);
                    let is_cst = matches!(ty, Ty::List(inner) if ty_needs_parse_lifetime(inner));
                    let init = if is_cst {
                        "std::vec::Vec::new()"
                    } else {
                        "bumpalo::collections::Vec::new_in(ctx.bump())"
                    };
                    writeln!(out, "let mut {var}: {rty} = {init};").unwrap();
                    writeln!(out, "let mut __{var}_prev: usize = usize::MAX;").unwrap();
                }
                writeln!(out, "let mut __{var}_active: bool = false;").unwrap();
                for (i, f) in fields.iter().enumerate() {
                    let fvar = format!("__{var}_f{i}");
                    self.emit_one_slot_init(&fvar, &f.ty, &f.capture, out);
                }
            }
        }
    }

    fn emit_tuple_group_take_expr(&self, var: &str, fields: &[BoundSlot]) -> String {
        let mut parts = Vec::with_capacity(fields.len());
        for (i, f) in fields.iter().enumerate() {
            let fvar = format!("__{var}_f{i}");
            let expr = match &f.capture {
                SlotCapture::SingleRule { .. }
                | SlotCapture::SingleToken { .. }
                | SlotCapture::SingleRuleUnion { .. } => {
                    format!(
                        "{fvar}.take().expect(\"required group field `{}`\")",
                        f.name
                    )
                }
                SlotCapture::OptionalRule { .. }
                | SlotCapture::OptionalToken { .. }
                | SlotCapture::OptionalRuleUnion { .. } => format!("{fvar}.take()"),
                SlotCapture::ListRule { .. } | SlotCapture::ListToken { .. } => {
                    format!("std::mem::take(&mut {fvar})")
                }
                SlotCapture::ListRuleUnion { .. } => {
                    let is_cst = matches!(&f.ty, Ty::List(inner) if ty_needs_parse_lifetime(inner));
                    if is_cst {
                        format!("std::mem::take(&mut {fvar})")
                    } else {
                        format!(
                            "std::mem::replace(&mut {fvar}, bumpalo::collections::Vec::new_in(ctx.bump()))"
                        )
                    }
                }
                SlotCapture::PresenceGroup { .. } => {
                    if f.ty == Ty::Unit {
                        format!("{{ {fvar} = None; () }}")
                    } else {
                        format!("{fvar}.take()")
                    }
                }
                SlotCapture::TupleGroup {
                    card,
                    fields: sub_fields,
                    ..
                } => {
                    let sub_take = self.emit_tuple_group_take_expr(&fvar, sub_fields);
                    match card {
                        GroupCard::One => {
                            format!("{{ __{fvar}_active = false; {sub_take} }}")
                        }
                        GroupCard::Optional => {
                            format!(
                                "if __{fvar}_active {{ __{fvar}_active = false; Some({sub_take}) }} else {{ None }}"
                            )
                        }
                        GroupCard::List => {
                            let is_cst =
                                matches!(&f.ty, Ty::List(inner) if ty_needs_parse_lifetime(inner));
                            let empty = if is_cst {
                                "std::vec::Vec::new()"
                            } else {
                                "bumpalo::collections::Vec::new_in(ctx.bump())"
                            };
                            format!(
                                "{{ if __{fvar}_active {{ {fvar}.push({sub_take}); __{fvar}_active = false; __{fvar}_prev = usize::MAX; }} std::mem::replace(&mut {fvar}, {empty}) }}"
                            )
                        }
                    }
                }
            };
            parts.push(expr);
        }
        if parts.len() == 1 {
            parts.into_iter().next().expect("len 1")
        } else {
            format!("({})", parts.join(", "))
        }
    }

    fn emit_leaf_capture_arms(&self, slots: &[BoundSlot]) -> String {
        let mut by_leaf: BTreeMap<usize, Vec<String>> = BTreeMap::new();
        for slot in slots {
            let var = escape_ident(&slot.name);
            self.collect_slot_leaf_stmts(&var, &slot.capture, &mut by_leaf);
        }

        let mut out = String::from("match __pos {\n");
        for (leaf, stmts) in by_leaf {
            writeln!(out, "        {leaf} => {{ {} }}", stmts.join(" ")).unwrap();
        }
        out.push_str("        _ => {}\n    }");
        out
    }

    fn collect_slot_leaf_stmts(
        &self,
        var: &str,
        capture: &SlotCapture,
        by_leaf: &mut BTreeMap<usize, Vec<String>>,
    ) {
        match capture {
            SlotCapture::SingleRule { rule_index, leaves }
            | SlotCapture::OptionalRule { rule_index, leaves } => {
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                let stmt = format!(
                    "{var} = Some(__ch.as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\"));"
                );
                for &l in leaves {
                    by_leaf.entry(l).or_default().push(stmt.clone());
                }
            }
            SlotCapture::ListRule { rule_index, leaves } => {
                let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                let stmt = format!(
                    "{var}.push(__ch.as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\"));"
                );
                for &l in leaves {
                    by_leaf.entry(l).or_default().push(stmt.clone());
                }
            }
            SlotCapture::SingleRuleUnion { entries }
            | SlotCapture::OptionalRuleUnion { entries } => {
                for (rule_index, callee_id, leaves) in entries {
                    let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                    let fn_name = &self.ir.rule_fn_names[callee_id.0];
                    let q = if self.ir.rules[callee_id.0].fallible {
                        "?"
                    } else {
                        ""
                    };
                    let stmt = format!(
                        "{var} = Some({fn_name}(ctx, __ch.as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\")){q});"
                    );
                    for &l in leaves {
                        by_leaf.entry(l).or_default().push(stmt.clone());
                    }
                }
            }
            SlotCapture::ListRuleUnion { entries } => {
                for (rule_index, callee_id, leaves) in entries {
                    let ctx_all = self.schemas.grammar.context_all_type(*rule_index);
                    let fn_name = &self.ir.rule_fn_names[callee_id.0];
                    let q = if self.ir.rules[callee_id.0].fallible {
                        "?"
                    } else {
                        ""
                    };
                    let stmt = format!(
                        "{var}.push({fn_name}(ctx, __ch.as_rule_context::<__parser::{ctx_all}<'i, 'p>>().expect(\"rule slot\")){q});"
                    );
                    for &l in leaves {
                        by_leaf.entry(l).or_default().push(stmt.clone());
                    }
                }
            }
            SlotCapture::SingleToken { leaves } | SlotCapture::OptionalToken { leaves } => {
                let stmt =
                    format!("{var} = Some(__ch.as_terminal_node().expect(\"token slot\").symbol);");
                for &l in leaves {
                    by_leaf.entry(l).or_default().push(stmt.clone());
                }
            }
            SlotCapture::ListToken { leaves } => {
                let stmt =
                    format!("{var}.push(__ch.as_terminal_node().expect(\"token slot\").symbol);");
                for &l in leaves {
                    by_leaf.entry(l).or_default().push(stmt.clone());
                }
            }
            SlotCapture::PresenceGroup { trigger_leaves } => {
                let stmt = format!("{var} = Some(());");
                for &l in trigger_leaves {
                    by_leaf.entry(l).or_default().push(stmt.clone());
                }
            }
            SlotCapture::TupleGroup {
                card,
                leaf_start,
                leaf_end,
                internal_follow,
                fields,
                ..
            } => {
                let take_expr = if *card == GroupCard::List {
                    Some(self.emit_tuple_group_take_expr(var, fields))
                } else {
                    None
                };
                for pos in *leaf_start..*leaf_end {
                    let preamble = if let Some(take) = &take_expr {
                        let internal_preds: Vec<usize> = internal_follow
                            .iter()
                            .enumerate()
                            .filter_map(|(off, outs)| {
                                outs.contains(&pos).then_some(*leaf_start + off)
                            })
                            .collect();
                        if internal_preds.is_empty() {
                            format!(
                                "if __{var}_active {{ {var}.push({take}); }} __{var}_active = true; __{var}_prev = {pos};"
                            )
                        } else {
                            let pat = format_usize_or_ranges(&internal_preds);
                            format!(
                                "if __{var}_active && !matches!(__{var}_prev, {pat}) {{ {var}.push({take}); }} __{var}_active = true; __{var}_prev = {pos};"
                            )
                        }
                    } else {
                        format!("__{var}_active = true;")
                    };
                    by_leaf.entry(pos).or_default().push(preamble);
                }
                for (i, f) in fields.iter().enumerate() {
                    let fvar = format!("__{var}_f{i}");
                    self.collect_slot_leaf_stmts(&fvar, &f.capture, by_leaf);
                }
            }
        }
    }

    fn emit_slot_unwraps(&self, slots: &[BoundSlot]) -> String {
        let mut out = String::new();
        for slot in slots {
            let var = escape_ident(&slot.name);
            match &slot.capture {
                SlotCapture::SingleRule { .. }
                | SlotCapture::SingleToken { .. }
                | SlotCapture::SingleRuleUnion { .. } => {
                    writeln!(
                        out,
                        "let {var} = {var}.expect(\"required EBNF binding `{}`\");",
                        slot.name
                    )
                    .unwrap();
                }
                SlotCapture::PresenceGroup { .. } if slot.ty == Ty::Unit => {
                    writeln!(out, "let {var} = ();").unwrap();
                }
                SlotCapture::TupleGroup { card, fields, .. } => {
                    let take = self.emit_tuple_group_take_expr(&var, fields);
                    match card {
                        GroupCard::List => {
                            writeln!(out, "if __{var}_active {{ {var}.push({take}); }}").unwrap();
                        }
                        GroupCard::Optional => {
                            writeln!(
                                out,
                                "let {var} = if __{var}_active {{ Some({take}) }} else {{ None }};"
                            )
                            .unwrap();
                        }
                        GroupCard::One => {
                            writeln!(out, "let {var} = {take};").unwrap();
                        }
                    }
                }
                _ => {}
            }
        }
        out
    }

    fn emit_classify_child(&self, symbols: &[SymClass]) -> String {
        let mut tok_arms = String::new();
        let mut rule_arms = String::new();
        let mut other_idx = None;

        for (idx, &sym) in symbols.iter().enumerate() {
            match sym {
                SymClass::Token(t) => {
                    let tconst = self.schemas.grammar.token_const(t);
                    writeln!(tok_arms, "__parser::{tconst} => Some({idx}),").unwrap();
                }
                SymClass::Rule(r) => {
                    writeln!(rule_arms, "{r} => Some({idx}),").unwrap();
                }
                SymClass::OtherToken => {
                    other_idx = Some(idx);
                }
            }
        }

        let tok_default = match other_idx {
            Some(idx) => {
                format!(
                    "__t if __t != dbt_antlr_runtime::token::TOKEN_EOF => Some({idx}), _ => None"
                )
            }
            None => "_ => None".to_owned(),
        };

        format!(
            "if let Some(__term) = __ch.as_terminal_node() {{ match dbt_antlr_runtime::token::Token::get_token_type(__term.symbol) {{ {tok_arms} {tok_default} }} }} else {{ match dbt_antlr_runtime::rule_context::RuleContext::get_rule_index(__ch) {{ {rule_arms} _ => None }} }}"
        )
    }

    /// Emits a typed expression with its implicit [`Coercion`] applied.
    pub(crate) fn emit_expr(&mut self, expr: &TypedExpr) -> String {
        let raw = self.emit_expr_raw(expr);
        self.apply_coercion(&expr.coercion, &raw, &expr.coerced_ty)
    }

    fn apply_coercion(&mut self, coercion: &Coercion, val: &str, target_ty: &Ty) -> String {
        match coercion {
            Coercion::Identity | Coercion::WidenToken => val.to_owned(),
            Coercion::IntCast(b) => {
                let target = rust_ty(&Ty::Builtin(*b), self.schemas);
                format!("(({val}) as {target})")
            }
            Coercion::LowerRule { rule_id } => {
                let fn_name = &self.ir.rule_fn_names[rule_id.0];
                let q = if self.ir.rules[rule_id.0].fallible {
                    "?"
                } else {
                    ""
                };
                format!("{fn_name}(ctx, {val}){q}")
            }
            Coercion::MapOption(inner) => {
                let tmp = self.fresh("opt");
                let inner_target = match target_ty {
                    Ty::Option(t) => t.as_ref(),
                    _ => target_ty,
                };
                let mapped = self.apply_coercion(inner, &tmp, inner_target);
                format!("match {val} {{ Some({tmp}) => Some({mapped}), None => None }}")
            }
            Coercion::MapList(inner) => {
                let src_var = self.fresh("src");
                let vec_var = self.fresh("vec");
                let item_var = self.fresh("item");
                let elem_target = match target_ty {
                    Ty::List(t) => t.as_ref(),
                    _ => target_ty,
                };
                let mapped = self.apply_coercion(inner, &item_var, elem_target);
                let init_vec = if ty_needs_parse_lifetime(elem_target) {
                    format!("std::vec::Vec::with_capacity({src_var}.len())")
                } else {
                    format!(
                        "bumpalo::collections::Vec::with_capacity_in({src_var}.len(), ctx.bump())"
                    )
                };
                format!(
                    "{{ let {src_var} = {val}; let mut {vec_var} = {init_vec}; for {item_var} in {src_var} {{ {vec_var}.push({mapped}); }} {vec_var} }}"
                )
            }
            Coercion::MapTuple(cs) => {
                let elem_targets: Vec<&Ty> = match target_ty {
                    Ty::Tuple(ts) => ts.iter().collect(),
                    _ => vec![target_ty; cs.len()],
                };
                let vars: Vec<String> = (0..cs.len()).map(|_| self.fresh("tup")).collect();
                let mapped: Vec<String> = cs
                    .iter()
                    .enumerate()
                    .map(|(i, c)| {
                        let t = elem_targets.get(i).copied().unwrap_or(target_ty);
                        self.apply_coercion(c, &vars[i], t)
                    })
                    .collect();
                if vars.len() == 1 {
                    format!("{{ let ({},) = {val}; ({},) }}", vars[0], mapped[0])
                } else {
                    format!(
                        "{{ let ({}) = {val}; ({}) }}",
                        vars.join(", "),
                        mapped.join(", ")
                    )
                }
            }
            Coercion::WrapSome(inner) => {
                let inner_target = match target_ty {
                    Ty::Option(t) => t.as_ref(),
                    _ => target_ty,
                };
                let mapped = self.apply_coercion(inner, val, inner_target);
                format!("Some({mapped})")
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn emit_expr_raw(&mut self, expr: &TypedExpr) -> String {
        match &expr.kind {
            TypedExprKind::Var(name) => escape_ident(name),
            TypedExprKind::NoneLit => {
                if let Ty::Option(inner) = &expr.ty
                    && !inner.contains_any_never()
                {
                    format!("None::<{}>", rust_ty(inner, self.schemas))
                } else {
                    "None".to_owned()
                }
            }
            TypedExprKind::UnitCtor { target, defaults } => {
                self.emit_asdl_ctor(target, &[], defaults)
            }
            TypedExprKind::TokenTypeEq {
                tok,
                token_id,
                negated,
            } => {
                let tok_expr = self.emit_expr(tok);
                let const_name = self.schemas.grammar.token_const(*token_id);
                let op = if *negated { "!=" } else { "==" };
                format!(
                    "(dbt_antlr_runtime::token::Token::get_token_type({tok_expr}) {op} __parser::{const_name})"
                )
            }
            TypedExprKind::StrLit(s) => format!("{s:?}"),
            TypedExprKind::IntLit(n) => {
                let suffix = match expr.ty {
                    Ty::Builtin(BuiltinTy::Byte) => "u8",
                    Ty::Builtin(BuiltinTy::Long) => "i64",
                    _ => "i32",
                };
                format!("{n}_{suffix}")
            }
            TypedExprKind::BoolLit(b) => b.to_string(),
            TypedExprKind::CurrentSpan => "ctx.span_of(__cur_node)".to_owned(),
            TypedExprKind::StructLit {
                target,
                fields,
                defaults,
            } => self.emit_asdl_ctor(target, fields, defaults),
            TypedExprKind::StructUpdate {
                target,
                base,
                fields,
            } => self.emit_struct_update(target, base, fields),
            TypedExprKind::SumAttrUpdate {
                type_name,
                base,
                fields,
            } => self.emit_sum_attr_update(type_name, base, fields),
            TypedExprKind::ListLit(elems) => {
                let elem_ty = match &expr.ty {
                    Ty::List(inner) => Some(inner.as_ref()),
                    _ => None,
                };
                let is_cst = elem_ty.is_some_and(ty_needs_parse_lifetime);
                let typed_suffix = elem_ty
                    .filter(|t| !t.contains_any_never())
                    .map(|t| format!("::<{}>", rust_ty(t, self.schemas)))
                    .unwrap_or_default();
                if elems.is_empty() {
                    return if is_cst {
                        format!("std::vec::Vec{typed_suffix}::new()")
                    } else {
                        format!("bumpalo::collections::Vec{typed_suffix}::new_in(ctx.bump())")
                    };
                }
                let cap = elems.len();
                let init = if is_cst {
                    format!("std::vec::Vec{typed_suffix}::with_capacity({cap})")
                } else {
                    format!(
                        "bumpalo::collections::Vec{typed_suffix}::with_capacity_in({cap}, ctx.bump())"
                    )
                };
                let vec_var = self.fresh("list");
                let mut out = format!("{{ let mut {vec_var} = {init}; ");
                for e in elems {
                    let ev = self.emit_expr(e);
                    write!(out, "{vec_var}.push({ev}); ").unwrap();
                }
                write!(out, "{vec_var} }}").unwrap();
                out
            }
            TypedExprKind::TupleLit(elems) => {
                if elems.is_empty() {
                    return "()".to_owned();
                }
                let parts: Vec<String> = elems.iter().map(|e| self.emit_expr(e)).collect();
                if parts.len() == 1 {
                    format!("({},)", parts[0])
                } else {
                    format!("({})", parts.join(", "))
                }
            }
            TypedExprKind::SomeWrap(inner) => format!("Some({})", self.emit_expr(inner)),
            TypedExprKind::SpanOf {
                target,
                target_kind,
            } => self.emit_span_of(target, *target_kind),
            TypedExprKind::Zip(a, b) => self.emit_zip(a, b, &expr.ty),
            TypedExprKind::FoldLeft {
                init,
                iter,
                acc_pat,
                item_pat,
                body,
            } => self.emit_fold_left(init, iter, acc_pat, item_pat, body),
            TypedExprKind::MapList {
                iter,
                item_pat,
                body,
            } => self.emit_map_list(iter, item_pat, body, &expr.ty),
            TypedExprKind::FlatMapList {
                iter,
                item_pat,
                body,
            } => self.emit_flat_map_list(iter, item_pat, body, &expr.ty),
            TypedExprKind::OptionMap {
                receiver,
                param_pat,
                body,
            } => {
                let recv_s = self.emit_expr(receiver);
                let body_s = self.emit_expr(body);
                let pat_s = emit_closure_pat(param_pat);
                format!("match {recv_s} {{ Some({pat_s}) => Some({body_s}), None => None }}")
            }
            TypedExprKind::OptionAndThen {
                receiver,
                param_pat,
                body,
            } => {
                let recv_s = self.emit_expr(receiver);
                let body_s = self.emit_expr(body);
                let pat_s = emit_closure_pat(param_pat);
                format!("match {recv_s} {{ Some({pat_s}) => {body_s}, None => None }}")
            }
            TypedExprKind::ExternCall { fn_id, args } => {
                let sig = &self.ir.extern_fns[fn_id.0];
                let rendered_args: Vec<String> = args.iter().map(|a| self.emit_expr(a)).collect();
                let q = if sig.fallible { "?" } else { "" };
                format!(
                    "ctx.{}({}){q}",
                    escape_ident(&sig.name),
                    rendered_args.join(", ")
                )
            }
            TypedExprKind::LocalFnCall { fn_id, args } => {
                let lf = &self.ir.local_fns[fn_id.0];
                let q = if lf.fallible { "?" } else { "" };
                let mut call_args = vec!["ctx".to_owned(), "__cur_node".to_owned()];
                for a in args {
                    call_args.push(self.emit_expr(a));
                }
                format!("__fn_{}({}){q}", lf.name, call_args.join(", "))
            }
            TypedExprKind::MethodCall {
                receiver,
                method,
                args,
            } => self.emit_method_call(receiver, *method, args),
            TypedExprKind::FieldAccess {
                receiver,
                field,
                is_compound_sum,
            } => self.emit_field_access(receiver, field, *is_compound_sum, &expr.ty),
            TypedExprKind::TupleIndex { receiver, index } => {
                let r = self.fresh("tup");
                let recv_s = self.emit_expr(receiver);
                let cloned = self.clone_from_ref(&format!("&({r}).{index}"), &expr.ty);
                format!("{{ let {r} = &({recv_s}); {cloned} }}")
            }
            TypedExprKind::LowerCall {
                rule_id,
                target,
                args,
            } => {
                let fn_name = &self.ir.rule_fn_names[rule_id.0];
                let q = if self.ir.rules[rule_id.0].fallible {
                    "?"
                } else {
                    ""
                };
                let target_s = self.emit_expr(target);
                let mut call_args = vec!["ctx".to_owned(), target_s];
                for a in args {
                    call_args.push(self.emit_expr(a));
                }
                format!("{fn_name}({}){q}", call_args.join(", "))
            }
            TypedExprKind::Unsupported { args } => {
                let msg = match args.len() {
                    0 => "std::borrow::Cow::Borrowed(\"unsupported\")".to_owned(),
                    1 => {
                        if let TypedExprKind::StrLit(s) = &args[0].kind {
                            format!("std::borrow::Cow::Borrowed({s:?})")
                        } else {
                            let e = self.emit_expr(&args[0]);
                            format!("std::borrow::Cow::Owned(format!(\"{{:?}}\", {e}))")
                        }
                    }
                    _ => {
                        let rendered: Vec<String> =
                            args.iter().map(|a| self.emit_expr(a)).collect();
                        format!("std::borrow::Cow::Owned(format!({}))", rendered.join(", "))
                    }
                };
                format!("return Err(ctx.unsupported(__cur_node, {msg}))")
            }
            TypedExprKind::Matches { scrutinee, pattern } => {
                let sv = self.fresh("m");
                let scrut_s = self.emit_expr(scrutinee);
                let lbl = self.fresh("mlbl");
                let mut check = String::new();
                self.emit_pat_branch(
                    &sv,
                    &scrutinee.coerced_ty,
                    pattern,
                    &format!("break '{lbl} true;"),
                    &mut check,
                );
                format!("'{lbl}: {{ let {sv} = &({scrut_s}); {check} false }}")
            }
            TypedExprKind::Binary { op, left, right } => {
                self.emit_binary(*op, left, right, &expr.ty)
            }
            TypedExprKind::Unary { op, operand } => match op {
                UnaryOp::Not => format!("!({})", self.emit_expr(operand)),
            },
            TypedExprKind::Match {
                scrutinee, arms, ..
            } => self.emit_value_match(scrutinee, arms),
            TypedExprKind::CstMatch {
                scrutinee,
                grammar_rule_index,
                arms,
            } => {
                let sv = self.fresh("cst");
                let scrut_s = self.emit_expr(scrutinee);
                let auto = self.projected.rule(*grammar_rule_index);
                let dispatch = build_outer_dispatch(auto, self.schemas);
                let ir_arms: Vec<IrArm<'_>> = arms.iter().map(|a| lower_arm(a, auto)).collect();
                let dispatched =
                    self.emit_cst_arms_expr(&sv, *grammar_rule_index, &dispatch, &ir_arms);
                format!("{{ let {sv} = {scrut_s}; {dispatched} }}")
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = self.emit_expr(cond);
                let t = self.emit_expr(then_branch);
                let e = self.emit_expr(else_branch);
                format!("if {c} {{ {t} }} else {{ {e} }}")
            }
            TypedExprKind::Block { stmts, tail } => {
                let mut out = String::from("{ ");
                for (pat, val) in stmts {
                    let p = emit_closure_pat(pat);
                    let v = self.emit_expr(val);
                    write!(out, "let {p} = {v}; ").unwrap();
                }
                let t = self.emit_expr(tail);
                write!(out, "{t} }}").unwrap();
                out
            }
            TypedExprKind::Error => "unreachable!(\"error expr\")".to_owned(),
        }
    }

    fn emit_zip(&mut self, a: &TypedExpr, b: &TypedExpr, result_ty: &Ty) -> String {
        let va = self.emit_expr(a);
        let vb = self.emit_expr(b);
        let va_v = self.fresh("za");
        let vb_v = self.fresh("zb");
        let out_var = self.fresh("zip");
        let is_cst = matches!(result_ty, Ty::List(inner) if ty_needs_parse_lifetime(inner));
        let init = if is_cst {
            format!("std::vec::Vec::with_capacity(std::cmp::min({va_v}.len(), {vb_v}.len()))")
        } else {
            format!(
                "bumpalo::collections::Vec::with_capacity_in(std::cmp::min({va_v}.len(), {vb_v}.len()), ctx.bump())"
            )
        };
        format!(
            "{{ let {va_v} = {va}; let {vb_v} = {vb}; let mut {out_var} = {init}; for __pair in {va_v}.into_iter().zip({vb_v}.into_iter()) {{ {out_var}.push(__pair); }} {out_var} }}"
        )
    }

    fn emit_fold_left(
        &mut self,
        init: &TypedExpr,
        iter: &TypedExpr,
        acc_pat: &TypedClosurePat,
        item_pat: &TypedClosurePat,
        body: &TypedExpr,
    ) -> String {
        let init_s = self.emit_expr(init);
        let iter_s = self.emit_expr(iter);
        let body_s = self.emit_expr(body);
        let acc_v = self.fresh("acc");
        let item_v = self.fresh("it");
        let acc_p = emit_closure_pat(acc_pat);
        let item_p = emit_closure_pat(item_pat);
        format!(
            "{{ let mut {acc_v} = {init_s}; for {item_v} in {iter_s} {{ let {acc_p} = {acc_v}; let {item_p} = {item_v}; {acc_v} = {body_s}; }} {acc_v} }}"
        )
    }

    fn emit_map_list(
        &mut self,
        iter: &TypedExpr,
        item_pat: &TypedClosurePat,
        body: &TypedExpr,
        result_ty: &Ty,
    ) -> String {
        let iter_s = self.emit_expr(iter);
        let body_s = self.emit_expr(body);
        let src_v = self.fresh("src");
        let out_v = self.fresh("map");
        let item_v = self.fresh("it");
        let item_p = emit_closure_pat(item_pat);
        let elem_ty = match result_ty {
            Ty::List(inner) => Some(inner.as_ref()),
            _ => None,
        };
        let is_cst = elem_ty.is_some_and(ty_needs_parse_lifetime);
        let typed_suffix = elem_ty
            .filter(|t| !t.contains_any_never())
            .map(|t| format!("::<{}>", rust_ty(t, self.schemas)))
            .unwrap_or_default();
        let init = if is_cst {
            format!("std::vec::Vec{typed_suffix}::with_capacity({src_v}.len())")
        } else {
            format!(
                "bumpalo::collections::Vec{typed_suffix}::with_capacity_in({src_v}.len(), ctx.bump())"
            )
        };
        let src_ty_ann = if !iter.coerced_ty.contains_any_never() {
            format!(": {}", rust_ty(&iter.coerced_ty, self.schemas))
        } else {
            String::new()
        };
        format!(
            "{{ let {src_v}{src_ty_ann} = {iter_s}; let mut {out_v} = {init}; for {item_v} in {src_v} {{ let {item_p} = {item_v}; {out_v}.push({body_s}); }} {out_v} }}"
        )
    }

    fn emit_flat_map_list(
        &mut self,
        iter: &TypedExpr,
        item_pat: &TypedClosurePat,
        body: &TypedExpr,
        result_ty: &Ty,
    ) -> String {
        let iter_s = self.emit_expr(iter);
        let body_s = self.emit_expr(body);
        let src_v = self.fresh("src");
        let out_v = self.fresh("fmap");
        let item_v = self.fresh("it");
        let item_p = emit_closure_pat(item_pat);
        let elem_ty = match result_ty {
            Ty::List(inner) => Some(inner.as_ref()),
            _ => None,
        };
        let is_cst = elem_ty.is_some_and(ty_needs_parse_lifetime);
        let typed_suffix = elem_ty
            .filter(|t| !t.contains_any_never())
            .map(|t| format!("::<{}>", rust_ty(t, self.schemas)))
            .unwrap_or_default();
        let init = if is_cst {
            format!("std::vec::Vec{typed_suffix}::with_capacity({src_v}.len())")
        } else {
            format!(
                "bumpalo::collections::Vec{typed_suffix}::with_capacity_in({src_v}.len(), ctx.bump())"
            )
        };
        let src_ty_ann = if !iter.coerced_ty.contains_any_never() {
            format!(": {}", rust_ty(&iter.coerced_ty, self.schemas))
        } else {
            String::new()
        };
        let push_stmt = if matches!(body.coerced_ty, Ty::Never) {
            format!("{body_s};")
        } else {
            format!("{out_v}.extend({body_s});")
        };
        format!(
            "{{ let {src_v}{src_ty_ann} = {iter_s}; let mut {out_v} = {init}; for {item_v} in {src_v} {{ let {item_p} = {item_v}; {push_stmt} }} {out_v} }}"
        )
    }

    fn emit_asdl_ctor(
        &mut self,
        target: &crate::schemas::CtorTarget,
        fields: &[(String, TypedExpr)],
        defaults: &[(String, DefaultFieldValue)],
    ) -> String {
        let info = &self.schemas.asdl.layout.types[&target.type_name];
        match info.kind {
            InfoKind::SimpleSum => {
                let idx = target.ctor_index.expect("simple sum ctor index");
                let ctor_rust = camel(&info.constructors[idx].name);
                format!("__asdl::{}::{ctor_rust}", info.rust)
            }
            InfoKind::Product => {
                let inits = self.emit_field_inits(fields, defaults);
                let lit = format!("__asdl::{} {{ {inits} }}", info.rust);
                if info.is_compound() {
                    format!("&*ctx.bump().alloc({lit})")
                } else {
                    lit
                }
            }
            InfoKind::CompoundSum => {
                let idx = target.ctor_index.expect("compound sum ctor index");
                let ctor_rust = camel(&info.constructors[idx].name);
                let is_unit_variant =
                    info.attributes.is_empty() && info.constructors[idx].fields.is_empty();
                if is_unit_variant {
                    format!("&*ctx.bump().alloc(__asdl::{}::{ctor_rust})", info.rust)
                } else {
                    let mod_name = uncamel(&info.rust);
                    let inits = self.emit_field_inits(fields, defaults);
                    format!(
                        "&*ctx.bump().alloc(__asdl::{}::{ctor_rust}(ctx.bump().alloc(__asdl::{mod_name}::{ctor_rust} {{ {inits} }})))",
                        info.rust
                    )
                }
            }
        }
    }

    fn emit_struct_update(
        &mut self,
        target: &crate::schemas::CtorTarget,
        base: &TypedExpr,
        fields: &[(String, TypedExpr)],
    ) -> String {
        let info = &self.schemas.asdl.layout.types[&target.type_name];
        let rust_name = info.rust.clone();
        let is_compound = info.is_compound();
        let all_fields = self.schemas.asdl.fields_of(target);

        let mut out = String::from("{ ");
        let mut overrides: BTreeMap<&str, String> = BTreeMap::new();
        for (fname, val) in fields {
            let v = self.fresh("upd");
            let ev = self.emit_expr(val);
            write!(out, "let {v} = {ev}; ").unwrap();
            overrides.insert(fname.as_str(), v);
        }

        let base_v = self.fresh("base");
        let base_s = self.emit_expr(base);
        write!(out, "let {base_v} = &({base_s}); ").unwrap();

        let mut inits = Vec::with_capacity(all_fields.len());
        for f in &all_fields {
            let Some(fname) = f.name.as_deref() else {
                continue;
            };
            let rf = rust_field(fname);
            let rhs = if let Some(ov) = overrides.get(fname) {
                ov.clone()
            } else {
                let fty = asdl_field_ty(f);
                self.clone_from_ref(&format!("&({base_v}).{rf}"), &fty)
            };
            inits.push(format!("{rf}: {rhs}"));
        }

        let lit = format!("__asdl::{rust_name} {{ {} }}", inits.join(", "));
        if is_compound {
            write!(out, "&*ctx.bump().alloc({lit}) }}").unwrap();
        } else {
            write!(out, "{lit} }}").unwrap();
        }
        out
    }

    fn emit_sum_attr_update(
        &mut self,
        type_name: &str,
        base: &TypedExpr,
        fields: &[(String, TypedExpr)],
    ) -> String {
        let info = &self.schemas.asdl.layout.types[type_name];
        let rust_name = info.rust.clone();
        let mod_name = uncamel(&rust_name);
        let attrs = info.attributes.clone();
        let ctors = info.constructors.clone();

        let mut out = String::from("{ ");
        let mut overrides: BTreeMap<&str, String> = BTreeMap::new();
        for (fname, val) in fields {
            let v = self.fresh("upd");
            let ev = self.emit_expr(val);
            write!(out, "let {v} = {ev}; ").unwrap();
            overrides.insert(fname.as_str(), v);
        }

        let base_v = self.fresh("base");
        let base_s = self.emit_expr(base);
        write!(out, "let {base_v} = {base_s}; match {base_v} {{ ").unwrap();

        for ctor in &ctors {
            let ctor_rust = camel(&ctor.name);
            let is_unit_variant = attrs.is_empty() && ctor.fields.is_empty();
            if is_unit_variant {
                write!(out, "__asdl::{rust_name}::{ctor_rust} => {base_v}, ").unwrap();
                continue;
            }
            let mut inits = Vec::with_capacity(attrs.len() + ctor.fields.len());
            for f in attrs.iter().chain(ctor.fields.iter()) {
                let Some(fname) = f.name.as_deref() else {
                    continue;
                };
                let rf = rust_field(fname);
                let rhs = if let Some(ov) = overrides.get(fname) {
                    ov.clone()
                } else {
                    let fty = asdl_field_ty(f);
                    self.clone_from_ref(&format!("&(__p).{rf}"), &fty)
                };
                inits.push(format!("{rf}: {rhs}"));
            }
            write!(
                out,
                "__asdl::{rust_name}::{ctor_rust}(__p) => &*ctx.bump().alloc(__asdl::{rust_name}::{ctor_rust}(ctx.bump().alloc(__asdl::{mod_name}::{ctor_rust} {{ {} }}))), ",
                inits.join(", ")
            )
            .unwrap();
        }
        write!(out, "}} }}").unwrap();
        out
    }

    fn emit_field_access(
        &mut self,
        receiver: &TypedExpr,
        field: &str,
        is_compound_sum: bool,
        field_ty: &Ty,
    ) -> String {
        let recv_s = self.emit_expr(receiver);
        let rf = rust_field(field);
        if is_compound_sum && let Ty::Asdl(type_name) = &receiver.coerced_ty {
            let info = &self.schemas.asdl.layout.types[type_name];
            let rust_name = info.rust.clone();
            let ctors = info.constructors.clone();
            let mut arms = Vec::with_capacity(ctors.len());
            for c in &ctors {
                let cr = camel(&c.name);
                let val = self.clone_from_ref(&format!("&(__p).{rf}"), field_ty);
                arms.push(format!("__asdl::{rust_name}::{cr}(__p) => {val}"));
            }
            return format!("match {recv_s} {{ {} }}", arms.join(", "));
        }
        let r = self.fresh("recv");
        let cloned = self.clone_from_ref(&format!("&({r}).{rf}"), field_ty);
        format!("{{ let {r} = &({recv_s}); {cloned} }}")
    }
    fn emit_field_inits(
        &mut self,
        fields: &[(String, TypedExpr)],
        defaults: &[(String, DefaultFieldValue)],
    ) -> String {
        let mut parts = Vec::with_capacity(fields.len() + defaults.len());
        for (fname, val) in fields {
            let rf = rust_field(fname);
            let ev = self.emit_expr(val);
            parts.push(format!("{rf}: {ev}"));
        }
        for (fname, def) in defaults {
            let rf = rust_field(fname);
            let dv = match def {
                DefaultFieldValue::CurrentSpan => "ctx.span_of(__cur_node)",
                DefaultFieldValue::False => "false",
                DefaultFieldValue::None => "None",
                DefaultFieldValue::EmptyVec => "bumpalo::collections::Vec::new_in(ctx.bump())",
            };
            parts.push(format!("{rf}: {dv}"));
        }
        parts.join(", ")
    }

    fn emit_span_of(&mut self, target: &TypedExpr, kind: SpanOfKind) -> String {
        let tv = self.emit_expr(target);
        match kind {
            SpanOfKind::CstRule => format!("ctx.span_of({tv})"),
            SpanOfKind::Token => format!("ctx.token_span({tv})"),
            SpanOfKind::AsdlNode { is_compound_sum } => {
                if !is_compound_sum {
                    format!("({tv}).span")
                } else if let Ty::Asdl(name) = &target.coerced_ty {
                    let info = &self.schemas.asdl.layout.types[name];
                    let arms: Vec<String> = info
                        .constructors
                        .iter()
                        .map(|c| {
                            let cr = camel(&c.name);
                            format!("__asdl::{}::{cr}(__p) => __p.span", info.rust)
                        })
                        .collect();
                    format!("match {tv} {{ {} }}", arms.join(", "))
                } else {
                    format!("({tv}).span")
                }
            }
        }
    }

    fn emit_method_call(
        &mut self,
        receiver: &TypedExpr,
        method: BuiltinMethod,
        args: &[TypedExpr],
    ) -> String {
        let recv = self.emit_expr(receiver);
        match method {
            BuiltinMethod::IsSome => format!("({recv}).is_some()"),
            BuiltinMethod::IsNone => format!("({recv}).is_none()"),
            BuiltinMethod::IsEmpty => format!("({recv}).is_empty()"),
            BuiltinMethod::Len => format!("(({recv}).len() as i32)"),
            BuiltinMethod::Trim => format!("({recv}).trim()"),
            BuiltinMethod::UnwrapOr => {
                let def = self.emit_expr(&args[0]);
                format!("({recv}).unwrap_or({def})")
            }
            BuiltinMethod::Flatten => {
                let v = self.fresh("flat");
                format!("match {recv} {{ Some({v}) => {v}, None => None }}")
            }
            BuiltinMethod::Text => match receiver.coerced_ty {
                Ty::Token | Ty::TokenSet(_) => {
                    format!(
                        "ctx.bump().alloc_str(dbt_antlr_runtime::token::Token::get_text({recv}))"
                    )
                }
                _ => {
                    format!(
                        "ctx.bump().alloc_str(&dbt_antlr_runtime::parser_rule_context::ParserRuleContext::get_text({recv}))"
                    )
                }
            },
        }
    }

    fn emit_binary(
        &mut self,
        op: BinOp,
        left: &TypedExpr,
        right: &TypedExpr,
        result_ty: &Ty,
    ) -> String {
        if op == BinOp::Concat {
            return self.emit_concat(left, right, result_ty);
        }
        if op == BinOp::Coalesce
            && let TypedExprKind::OptionMap {
                receiver,
                param_pat,
                body,
            } = &left.kind
        {
            let inner_coercion = match &left.coercion {
                Coercion::Identity => Some(&Coercion::Identity),
                Coercion::MapOption(c) => Some(c.as_ref()),
                _ => None,
            };
            if let Some(c) = inner_coercion {
                let recv_s = self.emit_expr(receiver);
                let raw_body_s = self.emit_expr(body);
                let body_s = if *c == Coercion::Identity {
                    raw_body_s
                } else {
                    self.apply_coercion(c, &raw_body_s, result_ty)
                };
                let pat_s = emit_closure_pat(param_pat);
                let r = self.emit_expr(right);
                return format!("match {recv_s} {{ Some({pat_s}) => {body_s}, None => {r} }}");
            }
        }
        let l = self.emit_expr(left);
        let r = self.emit_expr(right);
        match op {
            BinOp::Concat => unreachable!(),
            BinOp::Coalesce => {
                let v = self.fresh("opt");
                format!("match {l} {{ Some({v}) => {v}, None => {r} }}")
            }
            BinOp::Or => format!("(({l}) || ({r}))"),
            BinOp::And => format!("(({l}) && ({r}))"),
            BinOp::Eq | BinOp::NotEq => {
                let sym = if op == BinOp::Eq { "==" } else { "!=" };
                if matches!(left.coerced_ty, Ty::Token | Ty::TokenSet(_)) {
                    format!(
                        "(dbt_antlr_runtime::token::Token::get_token_type({l}) {sym} dbt_antlr_runtime::token::Token::get_token_type({r}))"
                    )
                } else {
                    format!("(({l}) {sym} ({r}))")
                }
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn emit_concat(&mut self, left: &TypedExpr, right: &TypedExpr, result_ty: &Ty) -> String {
        enum ConcatSeg<'b> {
            Elems(&'b [TypedExpr]),
            MappedList(&'b TypedExpr, &'b Coercion),
            MapListExpr {
                orig: &'b TypedExpr,
                iter: &'b TypedExpr,
                item_pat: &'b TypedClosurePat,
                body: &'b TypedExpr,
            },
            List(&'b TypedExpr),
        }

        fn collect<'b>(expr: &'b TypedExpr, out: &mut Vec<ConcatSeg<'b>>) {
            if expr.coercion == Coercion::Identity {
                match &expr.kind {
                    TypedExprKind::Binary {
                        op: BinOp::Concat,
                        left,
                        right,
                    } => {
                        collect(left, out);
                        collect(right, out);
                        return;
                    }
                    TypedExprKind::ListLit(elems) => {
                        if !elems.is_empty() {
                            out.push(ConcatSeg::Elems(elems));
                        }
                        return;
                    }
                    TypedExprKind::MapList {
                        iter,
                        item_pat,
                        body,
                    } => {
                        out.push(ConcatSeg::MapListExpr {
                            orig: expr,
                            iter,
                            item_pat,
                            body,
                        });
                        return;
                    }
                    _ => {}
                }
            } else if let Coercion::MapList(inner) = &expr.coercion {
                out.push(ConcatSeg::MappedList(expr, inner));
                return;
            }
            out.push(ConcatSeg::List(expr));
        }

        let mut segs = Vec::new();
        collect(left, &mut segs);
        collect(right, &mut segs);

        let elem_ty = match result_ty {
            Ty::List(inner) => Some(inner.as_ref()),
            _ => None,
        };
        let is_cst = elem_ty.is_some_and(ty_needs_parse_lifetime);
        let typed_suffix = elem_ty
            .filter(|t| !t.contains_any_never())
            .map(|t| format!("::<{}>", rust_ty(t, self.schemas)))
            .unwrap_or_default();

        if segs.is_empty() {
            return if is_cst {
                format!("std::vec::Vec{typed_suffix}::new()")
            } else {
                format!("bumpalo::collections::Vec{typed_suffix}::new_in(ctx.bump())")
            };
        }

        if segs.len() == 1 {
            return match segs[0] {
                ConcatSeg::List(e)
                | ConcatSeg::MappedList(e, _)
                | ConcatSeg::MapListExpr { orig: e, .. } => self.emit_expr(e),
                ConcatSeg::Elems(elems) => {
                    let cap = elems.len();
                    let init = if is_cst {
                        format!("std::vec::Vec{typed_suffix}::with_capacity({cap})")
                    } else {
                        format!(
                            "bumpalo::collections::Vec{typed_suffix}::with_capacity_in({cap}, ctx.bump())"
                        )
                    };
                    let v = self.fresh("cat");
                    let mut out = format!("{{ let mut {v} = {init}; ");
                    for e in elems {
                        let ev = self.emit_expr(e);
                        write!(out, "{v}.push({ev}); ").unwrap();
                    }
                    write!(out, "{v} }}").unwrap();
                    out
                }
            };
        }

        if let ConcatSeg::List(first_list) = segs[0] {
            let v = self.fresh("cat");
            let first_s = self.emit_expr(first_list);
            let mut out = format!("{{ let mut {v} = {first_s}; ");
            for seg in &segs[1..] {
                match seg {
                    ConcatSeg::Elems(elems) => {
                        if elems.len() > 1 {
                            write!(out, "{v}.reserve({}); ", elems.len()).unwrap();
                        }
                        for e in *elems {
                            let ev = self.emit_expr(e);
                            write!(out, "{v}.push({ev}); ").unwrap();
                        }
                    }
                    ConcatSeg::MappedList(e, inner) => {
                        let src_v = self.fresh("src");
                        let item_v = self.fresh("it");
                        let raw_s = self.emit_expr_raw(e);
                        let elem_target = elem_ty.unwrap_or(result_ty);
                        let mapped = self.apply_coercion(inner, &item_v, elem_target);
                        write!(
                            out,
                            "let {src_v} = {raw_s}; {v}.reserve({src_v}.len()); for {item_v} in {src_v} {{ {v}.push({mapped}); }} "
                        )
                        .unwrap();
                    }
                    ConcatSeg::MapListExpr {
                        iter,
                        item_pat,
                        body,
                        ..
                    } => {
                        let src_v = self.fresh("src");
                        let item_v = self.fresh("it");
                        let iter_s = self.emit_expr(iter);
                        let body_s = self.emit_expr(body);
                        let item_p = emit_closure_pat(item_pat);
                        write!(
                            out,
                            "let {src_v} = {iter_s}; {v}.reserve({src_v}.len()); for {item_v} in {src_v} {{ let {item_p} = {item_v}; {v}.push({body_s}); }} "
                        )
                        .unwrap();
                    }
                    ConcatSeg::List(e) => {
                        let rs = self.emit_expr(e);
                        write!(out, "{v}.extend({rs}); ").unwrap();
                    }
                }
            }
            write!(out, "{v} }}").unwrap();
            return out;
        }

        enum EvalSeg<'b> {
            Elems(Vec<String>),
            MappedList(String, &'b Coercion),
            MapListExpr(String, &'b TypedClosurePat, &'b TypedExpr),
            List(String),
        }

        let mut out = String::from("{ ");
        let mut const_len: usize = 0;
        let mut dyn_lens: Vec<String> = Vec::new();
        let mut eval_segs: Vec<EvalSeg<'_>> = Vec::with_capacity(segs.len());

        for seg in segs {
            match seg {
                ConcatSeg::Elems(elems) => {
                    let mut vars = Vec::with_capacity(elems.len());
                    for e in elems {
                        let ev = self.fresh("el");
                        let es = self.emit_expr(e);
                        write!(out, "let {ev} = {es}; ").unwrap();
                        vars.push(ev);
                    }
                    const_len += vars.len();
                    eval_segs.push(EvalSeg::Elems(vars));
                }
                ConcatSeg::MappedList(e, inner) => {
                    let src_v = self.fresh("src");
                    let raw_s = self.emit_expr_raw(e);
                    write!(out, "let {src_v} = {raw_s}; ").unwrap();
                    dyn_lens.push(format!("{src_v}.len()"));
                    eval_segs.push(EvalSeg::MappedList(src_v, inner));
                }
                ConcatSeg::MapListExpr {
                    iter,
                    item_pat,
                    body,
                    ..
                } => {
                    let src_v = self.fresh("src");
                    let iter_s = self.emit_expr(iter);
                    write!(out, "let {src_v} = {iter_s}; ").unwrap();
                    dyn_lens.push(format!("{src_v}.len()"));
                    eval_segs.push(EvalSeg::MapListExpr(src_v, item_pat, body));
                }
                ConcatSeg::List(e) => {
                    let lv = self.fresh("seg");
                    let ls = self.emit_expr(e);
                    let ty_ann = if !e.coerced_ty.contains_any_never() {
                        format!(": {}", rust_ty(&e.coerced_ty, self.schemas))
                    } else {
                        String::new()
                    };
                    write!(out, "let {lv}{ty_ann} = {ls}; ").unwrap();
                    dyn_lens.push(format!("{lv}.len()"));
                    eval_segs.push(EvalSeg::List(lv));
                }
            }
        }

        let mut cap_parts = Vec::new();
        if const_len > 0 {
            cap_parts.push(format!("{const_len}usize"));
        }
        cap_parts.extend(dyn_lens);
        let cap_expr = if cap_parts.is_empty() {
            "0usize".to_owned()
        } else {
            cap_parts.join(" + ")
        };

        let v = self.fresh("cat");
        let init = if is_cst {
            format!("std::vec::Vec{typed_suffix}::with_capacity({cap_expr})")
        } else {
            format!(
                "bumpalo::collections::Vec{typed_suffix}::with_capacity_in({cap_expr}, ctx.bump())"
            )
        };
        write!(out, "let mut {v} = {init}; ").unwrap();

        let elem_target = elem_ty.unwrap_or(result_ty);
        for seg in eval_segs {
            match seg {
                EvalSeg::Elems(vars) => {
                    for ev in vars {
                        write!(out, "{v}.push({ev}); ").unwrap();
                    }
                }
                EvalSeg::MappedList(src_v, inner) => {
                    let item_v = self.fresh("it");
                    let mapped = self.apply_coercion(inner, &item_v, elem_target);
                    write!(out, "for {item_v} in {src_v} {{ {v}.push({mapped}); }} ").unwrap();
                }
                EvalSeg::MapListExpr(src_v, item_pat, body) => {
                    let item_v = self.fresh("it");
                    let item_p = emit_closure_pat(item_pat);
                    let body_s = self.emit_expr(body);
                    write!(
                        out,
                        "for {item_v} in {src_v} {{ let {item_p} = {item_v}; {v}.push({body_s}); }} "
                    )
                    .unwrap();
                }
                EvalSeg::List(lv) => {
                    write!(out, "{v}.extend({lv}); ").unwrap();
                }
            }
        }
        write!(out, "{v} }}").unwrap();
        out
    }

    fn emit_value_match(&mut self, scrutinee: &TypedExpr, arms: &[TypedMatchArm]) -> String {
        let lbl = self.fresh("match");
        let mut out = format!("'{lbl}: {{\n");

        if scrutinee.coercion == Coercion::Identity
            && let TypedExprKind::TupleLit(elems) = &scrutinee.kind
            && !elems.is_empty()
        {
            let elem_tys: Vec<Ty> = elems.iter().map(|e| e.coerced_ty.clone()).collect();
            let svs: Vec<String> = elems
                .iter()
                .map(|e| {
                    let sv = self.fresh("scrut");
                    let es = self.emit_expr(e);
                    writeln!(out, "        let {sv} = &({es});").unwrap();
                    sv
                })
                .collect();
            for arm in arms {
                let body = self.emit_expr(&arm.body);
                let break_stmt = format!("break '{lbl} ({body});");
                for pat in &arm.patterns {
                    match pat {
                        TypedPat::Wildcard | TypedPat::Error => {
                            writeln!(out, "        {{ {break_stmt} }}").unwrap();
                        }
                        TypedPat::Bind { name, .. } => {
                            let var = escape_ident(name);
                            let parts: Vec<String> = svs
                                .iter()
                                .zip(&elem_tys)
                                .map(|(sv, ty)| self.clone_from_ref(sv, ty))
                                .collect();
                            let val = if parts.len() == 1 {
                                format!("({},)", parts[0])
                            } else {
                                format!("({})", parts.join(", "))
                            };
                            writeln!(out, "        {{ let {var} = {val}; {break_stmt} }}").unwrap();
                        }
                        TypedPat::Tuple(pats) if pats.len() == svs.len() => {
                            let mut nested = break_stmt.clone();
                            for (i, p) in pats.iter().enumerate().rev() {
                                let mut next = String::new();
                                self.emit_pat_branch(&svs[i], &elem_tys[i], p, &nested, &mut next);
                                nested = next;
                            }
                            out.push_str(&nested);
                        }
                        TypedPat::Or(alts) => {
                            for alt in alts {
                                if let TypedPat::Tuple(pats) = alt
                                    && pats.len() == svs.len()
                                {
                                    let mut nested = break_stmt.clone();
                                    for (i, p) in pats.iter().enumerate().rev() {
                                        let mut next = String::new();
                                        self.emit_pat_branch(
                                            &svs[i],
                                            &elem_tys[i],
                                            p,
                                            &nested,
                                            &mut next,
                                        );
                                        nested = next;
                                    }
                                    out.push_str(&nested);
                                }
                            }
                        }
                        _ => {
                            writeln!(out, "        {{ {break_stmt} }}").unwrap();
                        }
                    }
                }
            }
        } else {
            let sv = self.fresh("scrut");
            let scrut_s = self.emit_expr(scrutinee);
            writeln!(out, "        let {sv} = &({scrut_s});").unwrap();
            for arm in arms {
                let body = self.emit_expr(&arm.body);
                let break_stmt = format!("break '{lbl} ({body});");
                for pat in &arm.patterns {
                    self.emit_pat_branch(&sv, &scrutinee.coerced_ty, pat, &break_stmt, &mut out);
                }
            }
        }

        writeln!(
            out,
            "        unreachable!(\"non-exhaustive match verified by dbt-lower\")\n    }}"
        )
        .unwrap();
        out
    }

    /// Emits a pattern check against `scrut`, where `scrut` is an immutable reference `&T`.
    fn emit_pat_branch(
        &mut self,
        scrut: &str,
        ty: &Ty,
        pat: &TypedPat,
        on_match: &str,
        out: &mut String,
    ) {
        match pat {
            TypedPat::Wildcard | TypedPat::Error => {
                writeln!(out, "        {{ {on_match} }}").unwrap();
            }
            TypedPat::Bind { name, ty: bty, .. } => {
                let var = escape_ident(name);
                let val_expr = self.clone_from_ref(scrut, bty);
                writeln!(out, "        {{ let {var} = {val_expr}; {on_match} }}").unwrap();
            }
            TypedPat::None => {
                writeln!(out, "        if ({scrut}).is_none() {{ {on_match} }}").unwrap();
            }
            TypedPat::Some(inner) => {
                let inner_ty = match ty {
                    Ty::Option(t) => t.as_ref(),
                    _ => &Ty::Error,
                };
                let iv = self.fresh("some");
                let mut inner_body = String::new();
                self.emit_pat_branch(&iv, inner_ty, inner, on_match, &mut inner_body);
                writeln!(
                    out,
                    "        if let Some({iv}) = ({scrut}) {{ {inner_body} }}"
                )
                .unwrap();
            }
            TypedPat::Token(id) => {
                let tconst = self.schemas.grammar.token_const(*id);
                writeln!(
                    out,
                    "        if dbt_antlr_runtime::token::Token::get_token_type(*({scrut})) == __parser::{tconst} {{ {on_match} }}"
                )
                .unwrap();
            }
            TypedPat::Bool(b) => {
                writeln!(out, "        if *({scrut}) == {b} {{ {on_match} }}").unwrap();
            }
            TypedPat::Int(n) => {
                writeln!(out, "        if *({scrut}) == {n} {{ {on_match} }}").unwrap();
            }
            TypedPat::Str(s) => {
                if matches!(ty, Ty::Builtin(BuiltinTy::Identifier)) {
                    writeln!(
                        out,
                        "        if ({scrut}).as_str() == {s:?} {{ {on_match} }}"
                    )
                    .unwrap();
                } else {
                    writeln!(out, "        if *({scrut}) == {s:?} {{ {on_match} }}").unwrap();
                }
            }
            TypedPat::Tuple(elems) => {
                let elem_tys = match ty {
                    Ty::Tuple(ts) => ts.as_slice(),
                    _ => &[],
                };
                let mut nested = on_match.to_owned();
                for (i, p) in elems.iter().enumerate().rev() {
                    let field_expr = format!("&({scrut}).{i}");
                    let ety = elem_tys.get(i).unwrap_or(&Ty::Error);
                    let mut next = String::new();
                    self.emit_pat_branch(&field_expr, ety, p, &nested, &mut next);
                    nested = next;
                }
                out.push_str(&nested);
            }
            TypedPat::List(elems) => {
                let elem_ty = match ty {
                    Ty::List(t) => t.as_ref(),
                    _ => &Ty::Error,
                };
                let mut nested = on_match.to_owned();
                for (i, p) in elems.iter().enumerate().rev() {
                    let elem_expr = format!("&({scrut})[{i}]");
                    let mut next = String::new();
                    self.emit_pat_branch(&elem_expr, elem_ty, p, &nested, &mut next);
                    nested = next;
                }
                writeln!(
                    out,
                    "        if ({scrut}).len() == {} {{ {nested} }}",
                    elems.len()
                )
                .unwrap();
            }
            TypedPat::Or(alts) => {
                for alt in alts {
                    self.emit_pat_branch(scrut, ty, alt, on_match, out);
                }
            }
            TypedPat::AsdlCtor { target, fields, .. } => {
                let info = &self.schemas.asdl.layout.types[&target.type_name];
                match info.kind {
                    InfoKind::SimpleSum => {
                        let idx = target.ctor_index.expect("simple sum ctor");
                        let cr = camel(&info.constructors[idx].name);
                        writeln!(
                            out,
                            "        if matches!(*({scrut}), __asdl::{}::{cr}) {{ {on_match} }}",
                            info.rust
                        )
                        .unwrap();
                    }
                    InfoKind::Product => {
                        let holder = if info.is_compound() {
                            format!("*({scrut})")
                        } else {
                            scrut.to_owned()
                        };
                        let nested = self.emit_asdl_field_pats(&holder, target, fields, on_match);
                        out.push_str(&nested);
                    }
                    InfoKind::CompoundSum => {
                        let idx = target.ctor_index.expect("compound sum ctor");
                        let cr = camel(&info.constructors[idx].name);
                        let is_unit_variant =
                            info.attributes.is_empty() && info.constructors[idx].fields.is_empty();
                        if is_unit_variant {
                            writeln!(
                                out,
                                "        if matches!(*({scrut}), __asdl::{}::{cr}) {{ {on_match} }}",
                                info.rust
                            )
                            .unwrap();
                        } else {
                            let pv = self.fresh("p");
                            let nested = self.emit_asdl_field_pats(&pv, target, fields, on_match);
                            writeln!(
                                out,
                                "        if let __asdl::{}::{cr}({pv}) = *({scrut}) {{ {nested} }}",
                                info.rust
                            )
                            .unwrap();
                        }
                    }
                }
            }
        }
    }

    fn emit_asdl_field_pats(
        &mut self,
        holder: &str,
        target: &crate::schemas::CtorTarget,
        fields: &[(String, TypedPat)],
        on_match: &str,
    ) -> String {
        let all_fields = self.schemas.asdl.fields_of(target);
        let mut nested = on_match.to_owned();
        for (fname, fpat) in fields.iter().rev() {
            let fty = all_fields
                .iter()
                .find(|f| f.name.as_deref() == Some(fname.as_str()))
                .map_or(Ty::Error, asdl_field_ty);
            let rf = rust_field(fname);
            let access = format!("&({holder}).{rf}");
            let mut next = String::new();
            self.emit_pat_branch(&access, &fty, fpat, &nested, &mut next);
            nested = next;
        }
        nested
    }

    fn is_rust_copy(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Builtin(_)
            | Ty::Token
            | Ty::TokenSet(_)
            | Ty::CstRule(_)
            | Ty::Unit
            | Ty::Never
            | Ty::Error => true,
            Ty::Asdl(name) => {
                let info = &self.schemas.asdl.layout.types[name];
                info.is_compound() || info.copyable || info.kind == InfoKind::SimpleSum
            }
            Ty::Option(inner) => self.is_rust_copy(inner),
            Ty::List(_) => false,
            Ty::Tuple(elems) => elems.iter().all(|e| self.is_rust_copy(e)),
        }
    }

    /// Produces an owned `T` value from an immutable reference `ref_expr: &T`.
    fn clone_from_ref(&mut self, ref_expr: &str, ty: &Ty) -> String {
        if self.is_rust_copy(ty) {
            return format!("*({ref_expr})");
        }
        match ty {
            Ty::Asdl(name) => {
                let info = &self.schemas.asdl.layout.types[name];
                let rust_name = info.rust.clone();
                let all_fields: Vec<dbt_asdl::schema::Field> = info
                    .attributes
                    .iter()
                    .chain(info.fields.iter())
                    .cloned()
                    .collect();
                let inits: Vec<String> = all_fields
                    .iter()
                    .filter_map(|f| {
                        let fname = f.name.as_deref()?;
                        let rf = rust_field(fname);
                        let fty = asdl_field_ty(f);
                        let fval = self.clone_from_ref(&format!("&({ref_expr}).{rf}"), &fty);
                        Some(format!("{rf}: {fval}"))
                    })
                    .collect();
                format!("__asdl::{rust_name} {{ {} }}", inits.join(", "))
            }
            Ty::Option(inner) => {
                let iv = self.fresh("opt");
                let cloned = self.clone_from_ref(&iv, inner);
                format!("match ({ref_expr}) {{ Some({iv}) => Some({cloned}), None => None }}")
            }
            Ty::List(inner) => {
                if ty_needs_parse_lifetime(inner) {
                    if self.is_rust_copy(inner) {
                        format!("({ref_expr}).clone()")
                    } else {
                        let el = self.fresh("el");
                        let cloned = self.clone_from_ref(&el, inner);
                        format!(
                            "({ref_expr}).iter().map(|{el}| {cloned}).collect::<std::vec::Vec<_>>()"
                        )
                    }
                } else if self.is_rust_copy(inner) {
                    let cl = self.fresh("cl");
                    format!(
                        "{{ let mut {cl} = bumpalo::collections::Vec::with_capacity_in(({ref_expr}).len(), ctx.bump()); {cl}.extend_from_slice(({ref_expr}).as_slice()); {cl} }}"
                    )
                } else {
                    let cl = self.fresh("cl");
                    let el = self.fresh("el");
                    let cloned = self.clone_from_ref(&el, inner);
                    format!(
                        "{{ let mut {cl} = bumpalo::collections::Vec::with_capacity_in(({ref_expr}).len(), ctx.bump()); for {el} in ({ref_expr}).iter() {{ {cl}.push({cloned}); }} {cl} }}"
                    )
                }
            }
            Ty::Tuple(elems) => {
                let parts: Vec<String> = elems
                    .iter()
                    .enumerate()
                    .map(|(i, e)| self.clone_from_ref(&format!("&({ref_expr}).{i}"), e))
                    .collect();
                if parts.len() == 1 {
                    format!("({},)", parts[0])
                } else {
                    format!("({})", parts.join(", "))
                }
            }
            _ => format!("*({ref_expr})"),
        }
    }
}

fn emit_closure_pat(pat: &TypedClosurePat) -> String {
    match pat {
        TypedClosurePat::Wildcard => "_".to_owned(),
        TypedClosurePat::Ident(name, _, _) => escape_ident(name),
        TypedClosurePat::Tuple(elems) => {
            let parts: Vec<String> = elems.iter().map(emit_closure_pat).collect();
            if parts.len() == 1 {
                format!("({},)", parts[0])
            } else {
                format!("({})", parts.join(", "))
            }
        }
    }
}

fn format_usize_or_ranges(nums: &[usize]) -> String {
    if nums.is_empty() {
        return "_".to_owned();
    }
    let mut parts = Vec::new();
    let mut start = nums[0];
    let mut prev = nums[0];
    for &n in &nums[1..] {
        if n == prev + 1 {
            prev = n;
        } else {
            push_range(&mut parts, start, prev);
            start = n;
            prev = n;
        }
    }
    push_range(&mut parts, start, prev);
    parts.join(" | ")
}

fn push_range(parts: &mut Vec<String>, start: usize, end: usize) {
    if start == end {
        parts.push(start.to_string());
    } else if start + 1 == end {
        parts.push(start.to_string());
        parts.push(end.to_string());
    } else {
        parts.push(format!("{start}..={end}"));
    }
}

fn format_u64_slice(vals: &[u64]) -> String {
    vals.iter()
        .map(|v| format!("{v:#x}u64"))
        .collect::<Vec<_>>()
        .join(", ")
}
