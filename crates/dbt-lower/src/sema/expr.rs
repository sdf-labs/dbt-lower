//! Bidirectional expression type checker and implicit coercion insertion.

use std::collections::{BTreeSet, HashMap, HashSet};

use dbt_asdl::codegen::rust::InfoKind;
use dbt_asdl::schema::Field;

use crate::ast::owned::{EbnfAtom, EbnfElem, Expr, MatchArm, MatchPat};
use crate::ast::{BinOp, Quantifier as AstQuant, Span};
use crate::diag::DiagCollector;
use crate::projection::ProjectedCst;
use crate::schemas::{CtorTarget, SchemaEnv};

use super::ebnf::{AlignedArm, align_rule_arm};
use super::pat::{
    asdl_field_ty, check_closure_pat, check_match_pat, looks_like_constant_or_variant,
};
use super::types::{
    BoundSlot, BuiltinMethod, BuiltinTy, ChoiceConstraints, Coercion, DefaultFieldValue,
    ExternFnId, GroupCard, InlineCstMatchSite, LocalFnId, RuleId, SlotCapture, SpanOfKind,
    TupleChoiceConstraints, Ty, TypedClosurePat, TypedExpr, TypedExprKind, TypedExternFn,
    TypedMatchArm, TypedRuleArm,
};

/// Read-only declaration index used during expression checking.
#[derive(Debug)]
pub(crate) struct DeclIndex<'a> {
    pub(crate) extern_fns: &'a [TypedExternFn],
    pub(crate) extern_by_name: &'a HashMap<String, ExternFnId>,
    pub(crate) local_fn_sigs: &'a [LocalFnSig],
    pub(crate) local_fn_by_name: &'a HashMap<String, LocalFnId>,
    pub(crate) rule_sigs: &'a [RuleSig],
    pub(crate) rules_by_name: &'a HashMap<String, Vec<RuleId>>,
    pub(crate) rules_by_grammar: &'a HashMap<usize, Vec<RuleId>>,
}

/// Summary signature of one declared private `fn` helper.
#[derive(Clone, Debug)]
pub(crate) struct LocalFnSig {
    pub(crate) params: Vec<(String, Ty)>,
    pub(crate) ret_ty: Ty,
}

/// Summary signature of one declared lowering rule.
#[derive(Clone, Debug)]
pub(crate) struct RuleSig {
    pub(crate) name: String,
    pub(crate) grammar_rule_index: usize,
    pub(crate) is_default: bool,
    pub(crate) params: Vec<(String, Ty)>,
    pub(crate) ret_ty: Ty,
}

/// Mutable checking state for one rule body.
pub(crate) struct ExprChecker<'a> {
    pub(crate) schemas: &'a SchemaEnv,
    pub(crate) projected: &'a ProjectedCst,
    pub(crate) decls: &'a DeclIndex<'a>,
    pub(crate) diags: &'a mut DiagCollector,
    pub(crate) scopes: Vec<HashMap<String, Ty>>,
    pub(crate) choice_scopes: Vec<ChoiceConstraints>,
    pub(crate) tuple_constraint_scopes: Vec<HashMap<String, TupleChoiceConstraints>>,
    pub(crate) list_elem_constraint_scopes: Vec<HashMap<String, TupleChoiceConstraints>>,
    pub(crate) opt_inner_constraint_scopes: Vec<HashMap<String, TupleChoiceConstraints>>,
    pub(crate) callees: HashSet<RuleId>,
    pub(crate) local_callees: HashSet<LocalFnId>,
    pub(crate) extern_cst_leaves: HashSet<usize>,
    pub(crate) inline_cst_matches: Vec<InlineCstMatchSite>,
    pub(crate) direct_fallible: bool,
}

impl<'a> ExprChecker<'a> {
    pub(crate) fn new(
        schemas: &'a SchemaEnv,
        projected: &'a ProjectedCst,
        decls: &'a DeclIndex<'a>,
        diags: &'a mut DiagCollector,
    ) -> Self {
        Self {
            schemas,
            projected,
            decls,
            diags,
            scopes: vec![HashMap::new()],
            choice_scopes: vec![ChoiceConstraints::default()],
            tuple_constraint_scopes: vec![HashMap::new()],
            list_elem_constraint_scopes: vec![HashMap::new()],
            opt_inner_constraint_scopes: vec![HashMap::new()],
            callees: HashSet::new(),
            local_callees: HashSet::new(),
            extern_cst_leaves: HashSet::new(),
            inline_cst_matches: Vec::new(),
            direct_fallible: false,
        }
    }

    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
        self.choice_scopes.push(ChoiceConstraints::default());
        self.tuple_constraint_scopes.push(HashMap::new());
        self.list_elem_constraint_scopes.push(HashMap::new());
        self.opt_inner_constraint_scopes.push(HashMap::new());
    }

    pub(crate) fn pop_scope(&mut self) {
        self.scopes.pop();
        self.choice_scopes.pop();
        self.tuple_constraint_scopes.pop();
        self.list_elem_constraint_scopes.pop();
        self.opt_inner_constraint_scopes.pop();
    }

    pub(crate) fn bind(&mut self, name: impl Into<String>, ty: Ty) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.into(), ty);
        }
    }

    pub(crate) fn resolve_aligned_arm(&mut self, aligned: &mut AlignedArm) {
        self.resolve_rule_union_slots(&mut aligned.slots);
    }

    fn resolve_rule_union_slots(&mut self, slots: &mut [BoundSlot]) {
        for slot in slots {
            match &mut slot.capture {
                SlotCapture::SingleRuleUnion { entries }
                | SlotCapture::OptionalRuleUnion { entries }
                | SlotCapture::ListRuleUnion { entries } => {
                    let mut common_ty: Option<Ty> = None;
                    let mut failed = false;
                    for (rule_index, callee_id, _) in entries.iter_mut() {
                        if let Some((rid, target_ty)) = self.find_unique_implicit_rule(*rule_index)
                        {
                            *callee_id = rid;
                            self.callees.insert(rid);
                            if let Some(prev) = &common_ty {
                                if prev != &target_ty {
                                    let gname = &self.schemas.grammar.rule(*rule_index).name;
                                    self.diags.error(
                                        "dbt_lower::E104",
                                        slot.span,
                                        format!(
                                            "binding `{}` merges heterogeneous rule `@{gname}` (target `{}`) with incompatible target `{}`",
                                            slot.name,
                                            target_ty.display(&self.schemas.grammar),
                                            prev.display(&self.schemas.grammar),
                                        ),
                                        "incompatible rule choice target types",
                                    );
                                    failed = true;
                                }
                            } else {
                                common_ty = Some(target_ty);
                            }
                        } else {
                            let gname = &self.schemas.grammar.rule(*rule_index).name;
                            self.diags.error(
                                "dbt_lower::E104",
                                slot.span,
                                format!(
                                    "binding `{}` merges rule `@{gname}`, which has no unique zero-argument lowering rule",
                                    slot.name
                                ),
                                "missing unique lowering rule for choice branch",
                            );
                            failed = true;
                        }
                    }
                    let base = if failed {
                        Ty::Error
                    } else {
                        common_ty.unwrap_or(Ty::Error)
                    };
                    slot.ty = match &slot.capture {
                        SlotCapture::SingleRuleUnion { .. } => base,
                        SlotCapture::OptionalRuleUnion { .. } => Ty::Option(Box::new(base)),
                        SlotCapture::ListRuleUnion { .. } => Ty::List(Box::new(base)),
                        _ => unreachable!(),
                    };
                }
                SlotCapture::TupleGroup { card, fields, .. } => {
                    let card = *card;
                    self.resolve_rule_union_slots(fields);
                    let elem_ty = if fields.len() == 1 {
                        fields[0].ty.clone()
                    } else {
                        Ty::Tuple(fields.iter().map(|f| f.ty.clone()).collect())
                    };
                    slot.ty = match card {
                        GroupCard::One => elem_ty,
                        GroupCard::Optional => Ty::Option(Box::new(elem_ty)),
                        GroupCard::List => Ty::List(Box::new(elem_ty)),
                    };
                }
                _ => {}
            }
        }
    }

    pub(crate) fn bind_aligned_arm(&mut self, aligned: &AlignedArm) {
        if let Some(wb) = &aligned.wildcard_binding {
            self.bind(wb.clone(), Ty::Token);
        }
        for slot in &aligned.slots {
            self.bind(slot.name.clone(), slot.ty.clone());
            if let SlotCapture::TupleGroup {
                card, constraints, ..
            } = &slot.capture
                && !constraints.is_empty()
            {
                match card {
                    GroupCard::One => {
                        if let Some(s) = self.tuple_constraint_scopes.last_mut() {
                            s.insert(slot.name.clone(), constraints.clone());
                        }
                    }
                    GroupCard::Optional => {
                        if let Some(s) = self.opt_inner_constraint_scopes.last_mut() {
                            s.insert(slot.name.clone(), constraints.clone());
                        }
                    }
                    GroupCard::List => {
                        if let Some(s) = self.list_elem_constraint_scopes.last_mut() {
                            s.insert(slot.name.clone(), constraints.clone());
                        }
                    }
                }
            }
        }
        if let Some(cs) = self.choice_scopes.last_mut() {
            cs.non_all_none
                .extend(aligned.choice_constraints.non_all_none.iter().cloned());
            cs.mutually_exclusive.extend(
                aligned
                    .choice_constraints
                    .mutually_exclusive
                    .iter()
                    .cloned(),
            );
        }
    }

    fn lookup_tuple_constraints(&self, name: &str) -> Option<TupleChoiceConstraints> {
        for scope in self.tuple_constraint_scopes.iter().rev() {
            if let Some(c) = scope.get(name) {
                return Some(c.clone());
            }
        }
        None
    }

    fn lookup_list_elem_constraints(&self, expr: &TypedExpr) -> Option<TupleChoiceConstraints> {
        let TypedExprKind::Var(name) = &expr.kind else {
            return None;
        };
        for scope in self.list_elem_constraint_scopes.iter().rev() {
            if let Some(c) = scope.get(name) {
                return Some(c.clone());
            }
        }
        None
    }

    fn lookup_opt_inner_constraints(&self, expr: &TypedExpr) -> Option<TupleChoiceConstraints> {
        let TypedExprKind::Var(name) = &expr.kind else {
            return None;
        };
        for scope in self.opt_inner_constraint_scopes.iter().rev() {
            if let Some(c) = scope.get(name) {
                return Some(c.clone());
            }
        }
        None
    }

    fn bind_closure_pat_constraints(
        &mut self,
        pat: &TypedClosurePat,
        constraints: &TupleChoiceConstraints,
    ) {
        if constraints.is_empty() {
            return;
        }
        match pat {
            TypedClosurePat::Ident(name, _, _) => {
                if let Some(scope) = self.tuple_constraint_scopes.last_mut() {
                    scope.insert(name.clone(), constraints.clone());
                }
            }
            TypedClosurePat::Tuple(elems) => {
                let mut col_names: HashMap<usize, String> = HashMap::new();
                for (idx, ep) in elems.iter().enumerate() {
                    if let TypedClosurePat::Ident(name, _, _) = ep {
                        col_names.insert(idx, name.clone());
                    }
                }
                if let Some(cs) = self.choice_scopes.last_mut() {
                    for group in &constraints.non_all_none {
                        let mapped: Option<Vec<String>> =
                            group.iter().map(|i| col_names.get(i).cloned()).collect();
                        if let Some(names) = mapped
                            && names.len() >= 2
                        {
                            cs.non_all_none.push(names);
                        }
                    }
                    for &(ia, ib) in &constraints.mutually_exclusive {
                        if let (Some(a), Some(b)) = (col_names.get(&ia), col_names.get(&ib)) {
                            cs.mutually_exclusive.push((a.clone(), b.clone()));
                        }
                    }
                }
            }
            TypedClosurePat::Wildcard => {}
        }
    }

    fn lookup_var(&self, name: &str) -> Option<&Ty> {
        for scope in self.scopes.iter().rev() {
            if let Some(ty) = scope.get(name) {
                return Some(ty);
            }
        }
        None
    }

    /// Type-checks `expr`, coercing it to `expected` when provided.
    pub(crate) fn check_expr(&mut self, expr: &Expr, expected: Option<&Ty>) -> TypedExpr {
        let raw = self.infer_or_check_raw(expr, expected);
        match expected {
            Some(exp) => self.coerce(raw, exp),
            None => raw,
        }
    }

    fn infer_or_check_raw(&mut self, expr: &Expr, expected: Option<&Ty>) -> TypedExpr {
        match expr {
            Expr::Var(v) => self.check_var(v.name.as_str(), v.span, expected),
            Expr::StrLit(s) => plain(
                Ty::Builtin(BuiltinTy::String),
                TypedExprKind::StrLit(s.value.as_ref().to_owned()),
                s.span,
            ),
            Expr::IntLit(n) => {
                let ty = match expected {
                    Some(Ty::Builtin(b)) if b.is_integer() => Ty::Builtin(*b),
                    _ => Ty::Builtin(BuiltinTy::Int),
                };
                plain(ty, TypedExprKind::IntLit(n.value), n.span)
            }
            Expr::BoolLit(b) => plain(
                Ty::Builtin(BuiltinTy::Bool),
                TypedExprKind::BoolLit(b.value),
                b.span,
            ),
            Expr::CurrentSpan(s) => {
                if !self.schemas.asdl.has_span_type {
                    self.diags.error(
                        "dbt_lower::E120",
                        s.span,
                        "`@span` used, but the ASDL schema defines no `span` type",
                        "ASDL schema has no `span` type",
                    );
                    return error_expr(s.span);
                }
                plain(
                    Ty::Asdl("span".to_owned()),
                    TypedExprKind::CurrentSpan,
                    s.span,
                )
            }
            Expr::StructLit(st) => self.check_struct_lit(st, expected),
            Expr::ListLit(list) => self.check_list_lit(list, expected),
            Expr::TupleLit(tup) => self.check_tuple_lit(tup, expected),
            Expr::Call(call) => self.check_call(call, expected),
            Expr::MethodCall(mc) => self.check_method_call(mc, expected),
            Expr::FieldAccess(fa) => self.check_field_access(fa),
            Expr::TupleIndex(ti) => self.check_tuple_index(ti),
            Expr::LowerCall(lc) => self.check_lower_call(lc, expected),
            Expr::Unsupported(u) => {
                self.direct_fallible = true;
                let args = u.args.iter().map(|a| self.check_expr(a, None)).collect();
                plain(Ty::Never, TypedExprKind::Unsupported { args }, u.span)
            }
            Expr::Matches(m) => {
                let mut scrutinee = self.check_expr(&m.scrutinee, None);
                if let Ty::CstRule(rule_idx) = scrutinee.coerced_ty
                    && let Some(target_ty) = self.find_unique_implicit_target(rule_idx)
                    && pat_expects_lowered_value(&m.pattern, &target_ty, self.schemas)
                {
                    scrutinee = self.retro_coerce(scrutinee, &target_ty);
                } else if let Ty::Option(inner) = &scrutinee.coerced_ty
                    && let Ty::CstRule(rule_idx) = **inner
                    && let Some(target_ty) = self.find_unique_implicit_target(rule_idx)
                    && pat_some_expects_lowered_value(&m.pattern, &target_ty, self.schemas)
                {
                    scrutinee = self.retro_coerce(scrutinee, &Ty::Option(Box::new(target_ty)));
                }
                let mut bindings = Vec::new();
                let pattern = check_match_pat(
                    &m.pattern,
                    &scrutinee.coerced_ty,
                    self.schemas,
                    &mut bindings,
                    self.diags,
                );
                for (name, _, bspan) in bindings {
                    let diag = self.diags.error(
                        "dbt_lower::E139",
                        bspan,
                        format!("pattern binding `{name}` is not allowed inside `matches!`"),
                        "variable binding in `matches!`",
                    );
                    diag.with_help(
                        "use `_` to match any value, or check spelling if you meant a token constant or ASDL constructor",
                    );
                }
                plain(
                    Ty::Builtin(BuiltinTy::Bool),
                    TypedExprKind::Matches {
                        scrutinee: Box::new(scrutinee),
                        pattern,
                    },
                    m.span,
                )
            }
            Expr::Binary(bin) => self.check_binary(bin, expected),
            Expr::Unary(un) => {
                let operand = self.check_expr(&un.operand, Some(&Ty::Builtin(BuiltinTy::Bool)));
                plain(
                    Ty::Builtin(BuiltinTy::Bool),
                    TypedExprKind::Unary {
                        op: un.op,
                        operand: Box::new(operand),
                    },
                    un.span,
                )
            }
            Expr::Closure(c) => {
                self.diags.error(
                    "dbt_lower::E121",
                    c.span,
                    "closures are only supported as arguments to `fold_left`, `map`, `flat_map`, `.map`, and `.and_then`",
                    "standalone closure not supported",
                );
                error_expr(c.span)
            }
            Expr::Match(m) => self.check_match(m, expected),
            Expr::If(i) => self.check_if(i, expected),
            Expr::Block(b) => self.check_block(b, expected),
        }
    }

    fn check_var(&mut self, name: &str, span: Span, expected: Option<&Ty>) -> TypedExpr {
        if let Some(ty) = self.lookup_var(name).cloned() {
            return plain(ty, TypedExprKind::Var(name.to_owned()), span);
        }

        if name == "None" {
            let ty = match expected {
                Some(Ty::Option(inner)) => Ty::Option(inner.clone()),
                _ => Ty::Option(Box::new(Ty::Never)),
            };
            return plain(ty, TypedExprKind::NoneLit, span);
        }

        let expected_asdl = expected.and_then(unwrap_asdl_type_name);
        let targets = self.schemas.asdl.resolve_ctor(name, expected_asdl);
        if targets.len() == 1 {
            let target = targets.into_iter().next().expect("len 1");
            return self.check_unit_ctor(name, target, span);
        } else if targets.len() > 1 {
            let types: Vec<&str> = targets.iter().map(|t| t.type_name.as_str()).collect();
            let diag = self.diags.error(
                "dbt_lower::E122",
                span,
                format!(
                    "constructor `{name}` is ambiguous across ASDL types `{}`",
                    types.join("`, `")
                ),
                "ambiguous constructor",
            );
            diag.with_help("add a type annotation (e.g. `let x: <type> = ...`) to disambiguate");
            return error_expr(span);
        } else if let Some(exp_ty) = expected_asdl {
            let all = self.schemas.asdl.all_ctors(name);
            if !all.is_empty() {
                let actual: Vec<&str> = all.iter().map(|t| t.type_name.as_str()).collect();
                self.diags.error(
                    "dbt_lower::E140",
                    span,
                    format!(
                        "type mismatch: constructor `{name}` belongs to ASDL type `{}`, expected `{exp_ty}`",
                        actual.join("` / `")
                    ),
                    format!("expected `{exp_ty}`"),
                );
                return error_expr(span);
            }
        }

        if self.schemas.grammar.token_id(name).is_some() {
            let diag = self.diags.error(
                "dbt_lower::E123",
                span,
                format!("token constant `{name}` cannot be used as a runtime token value"),
                "token constant is not a `&CommonToken` value",
            );
            diag.with_help(format!(
                "use `matches!(tok, {name})` or `tok == {name}` to test a token"
            ));
            return error_expr(span);
        }

        self.diags.error(
            "dbt_lower::E123",
            span,
            format!("undefined variable or constructor `{name}`"),
            "not found in this scope",
        );
        error_expr(span)
    }

    fn check_unit_ctor(&mut self, name: &str, target: CtorTarget, span: Span) -> TypedExpr {
        let info = &self.schemas.asdl.layout.types[&target.type_name];
        let mut defaults = Vec::new();
        if info.kind != InfoKind::SimpleSum {
            for field in self.schemas.asdl.fields_of(&target) {
                let Some(fname) = field.name.as_deref() else {
                    continue;
                };
                if let Some(def) = default_for_field(&field, self.schemas.asdl.has_span_type) {
                    defaults.push((fname.to_owned(), def));
                } else {
                    self.diags.error(
                        "dbt_lower::E124",
                        span,
                        format!(
                            "constructor `{name}` requires field `{fname}`; write `{name} {{ {fname}: ... }}`"
                        ),
                        format!("missing required field `{fname}`"),
                    );
                    return error_expr(span);
                }
            }
        }
        plain(
            Ty::Asdl(target.type_name.clone()),
            TypedExprKind::UnitCtor { target, defaults },
            span,
        )
    }

    fn check_struct_update(
        &mut self,
        st: &crate::ast::owned::expr::StructLit,
        base_expr: &Expr,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let ctor_name = st.ctor.as_str();
        let expected_asdl = expected.and_then(unwrap_asdl_type_name);

        let compound_sum_match: Option<String> = self
            .schemas
            .asdl
            .layout
            .order
            .iter()
            .find(|type_name| {
                let info = &self.schemas.asdl.layout.types[*type_name];
                info.kind == InfoKind::CompoundSum
                    && (type_name.as_str() == ctor_name || info.rust == ctor_name)
                    && expected_asdl.is_none_or(|exp| exp == type_name.as_str())
            })
            .cloned();

        if let Some(type_name) = compound_sum_match {
            let attrs = self.schemas.asdl.layout.types[&type_name]
                .attributes
                .clone();
            let attr_map: HashMap<&str, &Field> = attrs
                .iter()
                .filter_map(|f| f.name.as_deref().map(|n| (n, f)))
                .collect();
            let base_ty = Ty::Asdl(type_name.clone());
            let base = self.check_expr(base_expr, Some(&base_ty));
            let mut seen = HashSet::new();
            let mut typed_fields = Vec::with_capacity(st.fields.len());
            for init in &st.fields {
                let fname = init.name.as_str();
                if !seen.insert(fname.to_owned()) {
                    self.diags.error(
                        "dbt_lower::E126",
                        init.span,
                        format!("duplicate attribute `{fname}` in `{ctor_name}`"),
                        "duplicate attribute",
                    );
                    continue;
                }
                let Some(&field) = attr_map.get(fname) else {
                    self.diags.error(
                        "dbt_lower::E127",
                        init.span,
                        format!("ASDL sum type `{type_name}` has no shared attribute `{fname}`"),
                        "unknown shared attribute",
                    );
                    continue;
                };
                let fty = asdl_field_ty(field);
                let val = self.check_expr(&init.value, Some(&fty));
                typed_fields.push((fname.to_owned(), val));
            }
            return plain(
                base_ty,
                TypedExprKind::SumAttrUpdate {
                    type_name,
                    base: Box::new(base),
                    fields: typed_fields,
                },
                st.span,
            );
        }

        let all_targets = self.schemas.asdl.resolve_ctor(ctor_name, expected_asdl);
        let product_targets: Vec<CtorTarget> = all_targets
            .iter()
            .filter(|t| t.ctor_index.is_none())
            .cloned()
            .collect();

        if product_targets.len() == 1 {
            let target = product_targets.into_iter().next().expect("len 1");
            let all_fields = self.schemas.asdl.fields_of(&target);
            let field_map: HashMap<&str, &Field> = all_fields
                .iter()
                .filter_map(|f| f.name.as_deref().map(|n| (n, f)))
                .collect();
            let base_ty = Ty::Asdl(target.type_name.clone());
            let base = self.check_expr(base_expr, Some(&base_ty));
            let mut seen = HashSet::new();
            let mut typed_fields = Vec::with_capacity(st.fields.len());
            for init in &st.fields {
                let fname = init.name.as_str();
                if !seen.insert(fname.to_owned()) {
                    self.diags.error(
                        "dbt_lower::E126",
                        init.span,
                        format!("duplicate field `{fname}` in `{ctor_name}`"),
                        "duplicate field",
                    );
                    continue;
                }
                let Some(&field) = field_map.get(fname) else {
                    self.diags.error(
                        "dbt_lower::E127",
                        init.span,
                        format!(
                            "product `{ctor_name}` (on ASDL type `{}`) has no field `{fname}`",
                            target.type_name
                        ),
                        "unknown field",
                    );
                    continue;
                };
                let fty = asdl_field_ty(field);
                let val = self.check_expr(&init.value, Some(&fty));
                typed_fields.push((fname.to_owned(), val));
            }
            return plain(
                base_ty,
                TypedExprKind::StructUpdate {
                    target,
                    base: Box::new(base),
                    fields: typed_fields,
                },
                st.span,
            );
        }

        if let Some(sum_variant) = all_targets.first() {
            let sum_rust = &self.schemas.asdl.layout.types[&sum_variant.type_name].rust;
            let diag = self.diags.error(
                "dbt_lower::E127",
                st.span,
                format!(
                    "`..base` record update cannot target sum variant `{ctor_name}` of `{}`",
                    sum_variant.type_name
                ),
                "cannot update individual sum variant",
            );
            diag.with_help(format!(
                "update shared attributes via `{sum_rust} {{ ..base }}` or `match` on the variant"
            ));
            return error_expr(st.span);
        }

        if let Some(exp_ty) = expected_asdl {
            let any_sum = self.schemas.asdl.layout.order.iter().find(|t| {
                let info = &self.schemas.asdl.layout.types[*t];
                info.kind == InfoKind::CompoundSum
                    && (t.as_str() == ctor_name || info.rust == ctor_name)
            });
            if let Some(actual_ty) = any_sum {
                self.diags.error(
                    "dbt_lower::E140",
                    st.span,
                    format!(
                        "type mismatch: `{ctor_name}` updates ASDL type `{actual_ty}`, expected `{exp_ty}`"
                    ),
                    format!("expected `{exp_ty}`"),
                );
                return error_expr(st.span);
            }
        }

        self.diags.error(
            "dbt_lower::E125",
            st.span,
            format!("unknown ASDL product or compound sum type `{ctor_name}` for `..base` update"),
            "unknown record update target",
        );
        error_expr(st.span)
    }

    fn check_field_access(&mut self, fa: &crate::ast::owned::expr::FieldAccess) -> TypedExpr {
        let receiver = self.check_expr(&fa.receiver, None);
        let recv_ty = receiver.coerced_ty.clone();
        if matches!(recv_ty, Ty::Error) {
            return error_expr(fa.span);
        }
        let field_name = fa.field.as_str();
        match &recv_ty {
            Ty::Asdl(type_name) => {
                let info = &self.schemas.asdl.layout.types[type_name];
                match info.kind {
                    InfoKind::Product => {
                        let found = info
                            .attributes
                            .iter()
                            .chain(info.fields.iter())
                            .find(|f| f.name.as_deref() == Some(field_name));
                        let Some(field) = found else {
                            self.diags.error(
                                "dbt_lower::E127",
                                fa.span,
                                format!(
                                    "ASDL product type `{type_name}` has no field `{field_name}`"
                                ),
                                "unknown field",
                            );
                            return error_expr(fa.span);
                        };
                        let fty = asdl_field_ty(field);
                        plain(
                            fty,
                            TypedExprKind::FieldAccess {
                                receiver: Box::new(receiver),
                                field: field_name.to_owned(),
                                is_compound_sum: false,
                            },
                            fa.span,
                        )
                    }
                    InfoKind::CompoundSum => {
                        let found = info
                            .attributes
                            .iter()
                            .find(|f| f.name.as_deref() == Some(field_name));
                        let Some(field) = found else {
                            self.diags.error(
                                "dbt_lower::E127",
                                fa.span,
                                format!(
                                    "ASDL sum type `{type_name}` has no shared attribute `{field_name}`"
                                ),
                                "unknown shared attribute",
                            );
                            return error_expr(fa.span);
                        };
                        let fty = asdl_field_ty(field);
                        plain(
                            fty,
                            TypedExprKind::FieldAccess {
                                receiver: Box::new(receiver),
                                field: field_name.to_owned(),
                                is_compound_sum: true,
                            },
                            fa.span,
                        )
                    }
                    InfoKind::SimpleSum => {
                        self.diags.error(
                            "dbt_lower::E127",
                            fa.span,
                            format!(
                                "ASDL simple sum type `{type_name}` has no field `{field_name}`"
                            ),
                            "simple sums have no fields",
                        );
                        error_expr(fa.span)
                    }
                }
            }
            Ty::CstRule(rule_idx) => {
                let gname = &self.schemas.grammar.rule(*rule_idx).name;
                let diag = self.diags.error(
                    "dbt_lower::E127",
                    fa.span,
                    format!("cannot access field `{field_name}` on raw CST node `@{gname}`"),
                    "field access on CST node",
                );
                diag.with_help(
                    "lower the CST node first with `lower(...)` before accessing ASDL fields",
                );
                error_expr(fa.span)
            }
            other => {
                self.diags.error(
                    "dbt_lower::E127",
                    fa.span,
                    format!(
                        "cannot access field `{field_name}` on type `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "field access requires ASDL product or sum",
                );
                error_expr(fa.span)
            }
        }
    }

    fn check_tuple_index(&mut self, ti: &crate::ast::owned::expr::TupleIndex) -> TypedExpr {
        let receiver = self.check_expr(&ti.receiver, None);
        let recv_ty = receiver.coerced_ty.clone();
        if matches!(recv_ty, Ty::Error) {
            return error_expr(ti.span);
        }
        let Ty::Tuple(elems) = &recv_ty else {
            self.diags.error(
                "dbt_lower::E127",
                ti.span,
                format!(
                    "tuple indexing `.{}` requires a tuple receiver, found `{}`",
                    ti.index,
                    recv_ty.display(&self.schemas.grammar)
                ),
                "expected tuple",
            );
            return error_expr(ti.span);
        };
        let Ok(idx) = usize::try_from(ti.index) else {
            self.diags.error(
                "dbt_lower::E127",
                ti.span,
                format!("invalid negative tuple index `.{}`", ti.index),
                "invalid tuple index",
            );
            return error_expr(ti.span);
        };
        let Some(elem_ty) = elems.get(idx) else {
            self.diags.error(
                "dbt_lower::E127",
                ti.span,
                format!(
                    "tuple index `.{idx}` out of bounds for {}-tuple `{}`",
                    elems.len(),
                    recv_ty.display(&self.schemas.grammar)
                ),
                "tuple index out of bounds",
            );
            return error_expr(ti.span);
        };
        plain(
            elem_ty.clone(),
            TypedExprKind::TupleIndex {
                receiver: Box::new(receiver),
                index: idx,
            },
            ti.span,
        )
    }

    fn check_struct_lit(
        &mut self,
        st: &crate::ast::owned::expr::StructLit,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        if let Some(base_expr) = &st.base {
            return self.check_struct_update(st, base_expr, expected);
        }
        let ctor_name = st.ctor.as_str();
        let expected_asdl = expected.and_then(unwrap_asdl_type_name);
        let mut targets = self.schemas.asdl.resolve_ctor(ctor_name, expected_asdl);

        if targets.len() > 1 {
            let written: HashSet<&str> = st.fields.iter().map(|f| f.name.as_str()).collect();
            let compat: Vec<CtorTarget> = targets
                .iter()
                .filter(|t| {
                    let cand_fields: HashSet<String> = self
                        .schemas
                        .asdl
                        .fields_of(t)
                        .into_iter()
                        .filter_map(|f| f.name)
                        .collect();
                    written.iter().all(|w| cand_fields.contains(*w))
                })
                .cloned()
                .collect();
            if !compat.is_empty() {
                targets = compat;
            }
        }

        let target = match targets.len() {
            0 => {
                if let Some(exp_ty) = expected_asdl {
                    let all = self.schemas.asdl.all_ctors(ctor_name);
                    if !all.is_empty() {
                        let actual: Vec<&str> = all.iter().map(|t| t.type_name.as_str()).collect();
                        self.diags.error(
                            "dbt_lower::E140",
                            st.span,
                            format!(
                                "type mismatch: constructor `{ctor_name}` belongs to ASDL type `{}`, expected `{exp_ty}`",
                                actual.join("` / `")
                            ),
                            format!("expected `{exp_ty}`"),
                        );
                        return error_expr(st.span);
                    }
                }
                self.diags.error(
                    "dbt_lower::E125",
                    st.span,
                    format!("unknown ASDL constructor `{ctor_name}`"),
                    "unknown constructor",
                );
                return error_expr(st.span);
            }
            1 => targets.into_iter().next().expect("len 1"),
            _ => {
                let types: Vec<&str> = targets.iter().map(|t| t.type_name.as_str()).collect();
                let diag = self.diags.error(
                    "dbt_lower::E122",
                    st.span,
                    format!(
                        "constructor `{ctor_name}` is ambiguous across ASDL types `{}`",
                        types.join("`, `")
                    ),
                    "ambiguous constructor",
                );
                diag.with_help(
                    "add a type annotation (e.g. `let x: <type> = ...`) to disambiguate",
                );
                return error_expr(st.span);
            }
        };

        let all_fields = self.schemas.asdl.fields_of(&target);
        let field_map: HashMap<&str, &Field> = all_fields
            .iter()
            .filter_map(|f| f.name.as_deref().map(|n| (n, f)))
            .collect();

        let mut seen = HashSet::new();
        let mut typed_fields = Vec::with_capacity(st.fields.len());

        for init in &st.fields {
            let fname = init.name.as_str();
            if !seen.insert(fname.to_owned()) {
                self.diags.error(
                    "dbt_lower::E126",
                    init.span,
                    format!("duplicate field `{fname}` in `{ctor_name}`"),
                    "duplicate field",
                );
                continue;
            }
            let Some(&field) = field_map.get(fname) else {
                self.diags.error(
                    "dbt_lower::E127",
                    init.span,
                    format!(
                        "constructor `{ctor_name}` (on ASDL type `{}`) has no field `{fname}`",
                        target.type_name
                    ),
                    "unknown field",
                );
                continue;
            };
            let fty = asdl_field_ty(field);
            let val = self.check_expr(&init.value, Some(&fty));
            typed_fields.push((fname.to_owned(), val));
        }

        let mut defaults = Vec::new();
        let mut missing_required = Vec::new();
        for field in &all_fields {
            let Some(fname) = field.name.as_deref() else {
                continue;
            };
            if seen.contains(fname) {
                continue;
            }
            if let Some(def) = default_for_field(field, self.schemas.asdl.has_span_type) {
                defaults.push((fname.to_owned(), def));
            } else {
                missing_required.push((fname.to_owned(), field.ty.clone()));
            }
        }

        if !missing_required.is_empty() {
            let list: Vec<String> = missing_required
                .iter()
                .map(|(n, t)| format!("`{n}: {t}`"))
                .collect();
            let diag = self.diags.error(
                "dbt_lower::E128",
                st.span,
                format!(
                    "missing required field(s) {} in constructor `{ctor_name}`",
                    list.join(", ")
                ),
                format!("missing {}", list.join(", ")),
            );
            diag.with_help(
                "only `bool`, `T?`, `T*`, and `span` fields have automatic ASDL elision defaults",
            );
        }

        plain(
            Ty::Asdl(target.type_name.clone()),
            TypedExprKind::StructLit {
                target,
                fields: typed_fields,
                defaults,
            },
            st.span,
        )
    }

    fn check_list_lit(
        &mut self,
        list: &crate::ast::owned::expr::ListLit,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let exp_elem = match expected {
            Some(Ty::List(inner)) => Some(inner.as_ref()),
            Some(Ty::Option(opt_inner)) => match opt_inner.as_ref() {
                Ty::List(inner) => Some(inner.as_ref()),
                _ => None,
            },
            _ => None,
        };

        if list.elems.is_empty() {
            let elem_ty = exp_elem.cloned().unwrap_or(Ty::Never);
            return plain(
                Ty::List(Box::new(elem_ty)),
                TypedExprKind::ListLit(Vec::new()),
                list.span,
            );
        }

        if let Some(et) = exp_elem {
            let typed: Vec<TypedExpr> = list
                .elems
                .iter()
                .map(|e| self.check_expr(e, Some(et)))
                .collect();
            return plain(
                Ty::List(Box::new(et.clone())),
                TypedExprKind::ListLit(typed),
                list.span,
            );
        }

        let mut typed = Vec::with_capacity(list.elems.len());
        let mut elem_ty: Option<Ty> = None;
        for e in &list.elems {
            let te = self.check_expr(e, None);
            if let Some(cur) = &elem_ty {
                if let Some(joined) = self.join_types(cur, &te.coerced_ty) {
                    elem_ty = Some(joined);
                    typed.push(te);
                } else {
                    let coerced = self.coerce(te, cur);
                    typed.push(coerced);
                }
            } else {
                elem_ty = Some(te.coerced_ty.clone());
                typed.push(te);
            }
        }
        let final_elem = elem_ty.unwrap_or(Ty::Never);
        let typed: Vec<TypedExpr> = typed
            .into_iter()
            .map(|te| self.retro_coerce(te, &final_elem))
            .collect();
        plain(
            Ty::List(Box::new(final_elem)),
            TypedExprKind::ListLit(typed),
            list.span,
        )
    }

    fn check_tuple_lit(
        &mut self,
        tup: &crate::ast::owned::expr::TupleLit,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        if tup.elems.is_empty() {
            return plain(Ty::Unit, TypedExprKind::TupleLit(Vec::new()), tup.span);
        }
        let exp_elems = match expected {
            Some(Ty::Tuple(ts)) if ts.len() == tup.elems.len() => Some(ts.as_slice()),
            _ => None,
        };
        let mut typed = Vec::with_capacity(tup.elems.len());
        let mut tys = Vec::with_capacity(tup.elems.len());
        for (i, e) in tup.elems.iter().enumerate() {
            let te = self.check_expr(e, exp_elems.map(|s| &s[i]));
            tys.push(te.coerced_ty.clone());
            typed.push(te);
        }
        plain(Ty::Tuple(tys), TypedExprKind::TupleLit(typed), tup.span)
    }

    fn check_call(
        &mut self,
        call: &crate::ast::owned::expr::Call,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let callee = call.callee.as_str();
        match callee {
            "Some" => self.check_some_call(call, expected),
            "span_of" => self.check_span_of_call(call),
            "zip" => self.check_zip_call(call),
            "fold_left" => self.check_fold_left_call(call, expected),
            "map" => self.check_map_call(call, expected),
            "flat_map" => self.check_flat_map_call(call, expected),
            _ => self.check_local_or_extern_fn_call(call),
        }
    }

    fn check_some_call(
        &mut self,
        call: &crate::ast::owned::expr::Call,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        if call.args.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                call.span,
                format!("`Some` expects 1 argument, found {}", call.args.len()),
                "wrong argument count",
            );
            return error_expr(call.span);
        }
        let inner_exp = match expected {
            Some(Ty::Option(inner)) => Some(inner.as_ref()),
            _ => None,
        };
        let inner = self.check_expr(&call.args[0], inner_exp);
        let ty = Ty::Option(Box::new(inner.coerced_ty.clone()));
        plain(ty, TypedExprKind::SomeWrap(Box::new(inner)), call.span)
    }

    fn check_span_of_call(&mut self, call: &crate::ast::owned::expr::Call) -> TypedExpr {
        if !self.schemas.asdl.has_span_type {
            self.diags.error(
                "dbt_lower::E120",
                call.span,
                "`span_of(...)` used, but the ASDL schema defines no `span` type",
                "ASDL schema has no `span` type",
            );
            return error_expr(call.span);
        }
        if call.args.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                call.span,
                format!("`span_of` expects 1 argument, found {}", call.args.len()),
                "wrong argument count",
            );
            return error_expr(call.span);
        }
        let target = self.check_expr(&call.args[0], None);
        let target_kind = match &target.coerced_ty {
            Ty::CstRule(_) => SpanOfKind::CstRule,
            Ty::Token | Ty::TokenSet(_) => SpanOfKind::Token,
            Ty::Asdl(name) => {
                let has_span = self.schemas.asdl.type_info(name).is_some_and(|info| {
                    info.attributes
                        .iter()
                        .chain(info.fields.iter())
                        .any(|f| f.name.as_deref() == Some("span"))
                });
                if !has_span {
                    self.diags.error(
                        "dbt_lower::E130",
                        call.span,
                        format!("ASDL type `{name}` has no `span` attribute for `span_of(...)`"),
                        "no `span` attribute",
                    );
                    return error_expr(call.span);
                }
                let is_compound_sum = self
                    .schemas
                    .asdl
                    .type_info(name)
                    .is_some_and(|info| info.kind == InfoKind::CompoundSum);
                SpanOfKind::AsdlNode { is_compound_sum }
            }
            Ty::Error => return error_expr(call.span),
            other => {
                self.diags.error(
                    "dbt_lower::E130",
                    call.span,
                    format!(
                        "`span_of` expects a CST node, token, or spanned ASDL value, found `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "unsupported `span_of` target",
                );
                return error_expr(call.span);
            }
        };
        plain(
            Ty::Asdl("span".to_owned()),
            TypedExprKind::SpanOf {
                target: Box::new(target),
                target_kind,
            },
            call.span,
        )
    }

    fn check_zip_call(&mut self, call: &crate::ast::owned::expr::Call) -> TypedExpr {
        if call.args.len() != 2 {
            self.diags.error(
                "dbt_lower::E129",
                call.span,
                format!("`zip` expects 2 arguments, found {}", call.args.len()),
                "wrong argument count",
            );
            return error_expr(call.span);
        }
        let a = self.check_expr(&call.args[0], None);
        let b = self.check_expr(&call.args[1], None);
        let (Ty::List(ta), Ty::List(tb)) = (&a.coerced_ty, &b.coerced_ty) else {
            if !matches!(
                (&a.coerced_ty, &b.coerced_ty),
                (Ty::Error, _) | (_, Ty::Error)
            ) {
                self.diags.error(
                    "dbt_lower::E131",
                    call.span,
                    format!(
                        "`zip` expects two lists, found `{}` and `{}`",
                        a.coerced_ty.display(&self.schemas.grammar),
                        b.coerced_ty.display(&self.schemas.grammar)
                    ),
                    "expected list arguments",
                );
            }
            return error_expr(call.span);
        };
        let ty = Ty::List(Box::new(Ty::Tuple(vec![(**ta).clone(), (**tb).clone()])));
        plain(ty, TypedExprKind::Zip(Box::new(a), Box::new(b)), call.span)
    }

    fn check_fold_left_call(
        &mut self,
        call: &crate::ast::owned::expr::Call,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        if call.args.len() != 3 {
            self.diags.error(
                "dbt_lower::E129",
                call.span,
                format!(
                    "`fold_left` expects 3 arguments `(init, list, |acc, item| body)`, found {}",
                    call.args.len()
                ),
                "wrong argument count",
            );
            return error_expr(call.span);
        }
        let Expr::Closure(closure) = &call.args[2] else {
            self.diags.error(
                "dbt_lower::E131",
                call.args[2].span_of(),
                "`fold_left` third argument must be a closure `|acc, item| ...`",
                "expected closure",
            );
            return error_expr(call.span);
        };
        if closure.params.len() != 2 {
            self.diags.error(
                "dbt_lower::E129",
                closure.span,
                format!(
                    "`fold_left` closure expects 2 parameters `|acc, item|`, found {}",
                    closure.params.len()
                ),
                "expected 2 closure parameters",
            );
            return error_expr(call.span);
        }

        let (acc_param_inner, ann_acc_ty) = match &closure.params[0] {
            crate::ast::owned::ClosureParam::ParamTyped(pt) => (
                pt.pat.as_ref(),
                Some(super::resolve_type_ref(&pt.ty, self.schemas, self.diags)),
            ),
            other => (other, None),
        };
        let init_expected = ann_acc_ty.as_ref().or(expected);
        let mut init = self.check_expr(&call.args[0], init_expected);
        if init_expected.is_none()
            && let Ty::CstRule(rule_idx) = init.coerced_ty
            && let Some(target_ty) = self.find_unique_implicit_target(rule_idx)
        {
            init = self.coerce(init, &target_ty);
        }
        let mut iter = self.check_expr(&call.args[1], None);
        let mut elem_ty = match &iter.coerced_ty {
            Ty::List(e) => (**e).clone(),
            Ty::Error => Ty::Error,
            other => {
                self.diags.error(
                    "dbt_lower::E131",
                    call.args[1].span_of(),
                    format!(
                        "`fold_left` second argument must be a list, found `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "expected list",
                );
                Ty::Error
            }
        };
        let item_param_inner = match &closure.params[1] {
            crate::ast::owned::ClosureParam::ParamTyped(pt) => {
                let ann_ty = super::resolve_type_ref(&pt.ty, self.schemas, self.diags);
                if !matches!(ann_ty, Ty::Error)
                    && !matches!(elem_ty, Ty::Error)
                    && ann_ty != elem_ty
                {
                    if self.find_coercion(&elem_ty, &ann_ty).is_some() {
                        iter = self.retro_coerce(iter, &Ty::List(Box::new(ann_ty.clone())));
                        elem_ty = ann_ty;
                    } else {
                        self.diags.error(
                            "dbt_lower::E110",
                            pt.span,
                            format!(
                                "closure parameter type annotation `{}` does not match element type `{}`",
                                ann_ty.display(&self.schemas.grammar),
                                elem_ty.display(&self.schemas.grammar)
                            ),
                            "type mismatch in closure parameter",
                        );
                    }
                }
                pt.pat.as_ref()
            }
            other => other,
        };

        let acc_ty = init.coerced_ty.clone();
        self.push_scope();
        let mut bindings = Vec::new();
        let acc_pat = check_closure_pat(
            acc_param_inner,
            &acc_ty,
            self.schemas,
            &mut bindings,
            self.diags,
        );
        let item_pat = check_closure_pat(
            item_param_inner,
            &elem_ty,
            self.schemas,
            &mut bindings,
            self.diags,
        );
        for (name, ty, _) in bindings {
            self.bind(name, ty);
        }
        if let Some(cs) = self.lookup_list_elem_constraints(&iter) {
            self.bind_closure_pat_constraints(&item_pat, &cs);
        }
        let body = self.check_expr(&closure.body, Some(&acc_ty));
        self.pop_scope();

        plain(
            acc_ty,
            TypedExprKind::FoldLeft {
                init: Box::new(init),
                iter: Box::new(iter),
                acc_pat,
                item_pat,
                body: Box::new(body),
            },
            call.span,
        )
    }

    fn check_map_call(
        &mut self,
        call: &crate::ast::owned::expr::Call,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        if call.args.len() != 2 {
            self.diags.error(
                "dbt_lower::E129",
                call.span,
                format!(
                    "`map` expects 2 arguments `(list, |item| body)`, found {}",
                    call.args.len()
                ),
                "wrong argument count",
            );
            return error_expr(call.span);
        }
        let mut iter = self.check_expr(&call.args[0], None);
        let mut elem_ty = match &iter.coerced_ty {
            Ty::List(e) => (**e).clone(),
            Ty::Error => Ty::Error,
            other => {
                self.diags.error(
                    "dbt_lower::E131",
                    call.args[0].span_of(),
                    format!(
                        "`map` first argument must be a list, found `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "expected list",
                );
                Ty::Error
            }
        };
        let Expr::Closure(closure) = &call.args[1] else {
            self.diags.error(
                "dbt_lower::E131",
                call.args[1].span_of(),
                "`map` second argument must be a closure `|item| ...`",
                "expected closure",
            );
            return error_expr(call.span);
        };
        if closure.params.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                closure.span,
                format!(
                    "`map` closure expects 1 parameter `|item|`, found {}",
                    closure.params.len()
                ),
                "expected 1 closure parameter",
            );
            return error_expr(call.span);
        }

        let exp_out = match expected {
            Some(Ty::List(inner)) => Some(inner.as_ref()),
            _ => None,
        };
        self.push_scope();
        let mut bindings = Vec::new();
        let item_param_inner = match &closure.params[0] {
            crate::ast::owned::ClosureParam::ParamTyped(pt) => {
                let ann_ty = super::resolve_type_ref(&pt.ty, self.schemas, self.diags);
                if !matches!(ann_ty, Ty::Error)
                    && !matches!(elem_ty, Ty::Error)
                    && ann_ty != elem_ty
                {
                    if self.find_coercion(&elem_ty, &ann_ty).is_some() {
                        iter = self.retro_coerce(iter, &Ty::List(Box::new(ann_ty.clone())));
                        elem_ty = ann_ty;
                    } else {
                        self.diags.error(
                            "dbt_lower::E110",
                            pt.span,
                            format!(
                                "closure parameter type annotation `{}` does not match element type `{}`",
                                ann_ty.display(&self.schemas.grammar),
                                elem_ty.display(&self.schemas.grammar)
                            ),
                            "type mismatch in closure parameter",
                        );
                    }
                }
                pt.pat.as_ref()
            }
            other => other,
        };
        let item_pat = check_closure_pat(
            item_param_inner,
            &elem_ty,
            self.schemas,
            &mut bindings,
            self.diags,
        );
        for (name, ty, _) in bindings {
            self.bind(name, ty);
        }
        if let Some(cs) = self.lookup_list_elem_constraints(&iter) {
            self.bind_closure_pat_constraints(&item_pat, &cs);
        }
        let body = self.check_expr(&closure.body, exp_out);
        self.pop_scope();

        let out_ty = Ty::List(Box::new(body.coerced_ty.clone()));
        plain(
            out_ty,
            TypedExprKind::MapList {
                iter: Box::new(iter),
                item_pat,
                body: Box::new(body),
            },
            call.span,
        )
    }

    fn check_flat_map_call(
        &mut self,
        call: &crate::ast::owned::expr::Call,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        if call.args.len() != 2 {
            self.diags.error(
                "dbt_lower::E129",
                call.span,
                format!(
                    "`flat_map` expects 2 arguments `(list, |item| list_body)`, found {}",
                    call.args.len()
                ),
                "wrong argument count",
            );
            return error_expr(call.span);
        }
        let mut iter = self.check_expr(&call.args[0], None);
        let mut elem_ty = match &iter.coerced_ty {
            Ty::List(e) => (**e).clone(),
            Ty::Error => Ty::Error,
            other => {
                self.diags.error(
                    "dbt_lower::E131",
                    call.args[0].span_of(),
                    format!(
                        "`flat_map` first argument must be a list, found `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "expected list",
                );
                Ty::Error
            }
        };
        let Expr::Closure(closure) = &call.args[1] else {
            self.diags.error(
                "dbt_lower::E131",
                call.args[1].span_of(),
                "`flat_map` second argument must be a closure `|item| ...`",
                "expected closure",
            );
            return error_expr(call.span);
        };
        if closure.params.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                closure.span,
                format!(
                    "`flat_map` closure expects 1 parameter `|item|`, found {}",
                    closure.params.len()
                ),
                "expected 1 closure parameter",
            );
            return error_expr(call.span);
        }

        let exp_out = match expected {
            Some(Ty::List(_)) => expected,
            _ => None,
        };
        self.push_scope();
        let mut bindings = Vec::new();
        let item_param_inner = match &closure.params[0] {
            crate::ast::owned::ClosureParam::ParamTyped(pt) => {
                let ann_ty = super::resolve_type_ref(&pt.ty, self.schemas, self.diags);
                if !matches!(ann_ty, Ty::Error)
                    && !matches!(elem_ty, Ty::Error)
                    && ann_ty != elem_ty
                {
                    if self.find_coercion(&elem_ty, &ann_ty).is_some() {
                        iter = self.retro_coerce(iter, &Ty::List(Box::new(ann_ty.clone())));
                        elem_ty = ann_ty;
                    } else {
                        self.diags.error(
                            "dbt_lower::E110",
                            pt.span,
                            format!(
                                "closure parameter type annotation `{}` does not match element type `{}`",
                                ann_ty.display(&self.schemas.grammar),
                                elem_ty.display(&self.schemas.grammar)
                            ),
                            "type mismatch in closure parameter",
                        );
                    }
                }
                pt.pat.as_ref()
            }
            other => other,
        };
        let item_pat = check_closure_pat(
            item_param_inner,
            &elem_ty,
            self.schemas,
            &mut bindings,
            self.diags,
        );
        for (name, ty, _) in bindings {
            self.bind(name, ty);
        }
        if let Some(cs) = self.lookup_list_elem_constraints(&iter) {
            self.bind_closure_pat_constraints(&item_pat, &cs);
        }
        let body = self.check_expr(&closure.body, exp_out);
        self.pop_scope();

        let out_ty = match &body.coerced_ty {
            Ty::List(_) => body.coerced_ty.clone(),
            Ty::Never => exp_out
                .cloned()
                .unwrap_or_else(|| Ty::List(Box::new(Ty::Never))),
            Ty::Error => return error_expr(call.span),
            other => {
                self.diags.error(
                    "dbt_lower::E131",
                    closure.body.span_of(),
                    format!(
                        "`flat_map` closure body must return a list, found `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "expected list",
                );
                return error_expr(call.span);
            }
        };
        plain(
            out_ty,
            TypedExprKind::FlatMapList {
                iter: Box::new(iter),
                item_pat,
                body: Box::new(body),
            },
            call.span,
        )
    }

    fn check_local_or_extern_fn_call(&mut self, call: &crate::ast::owned::expr::Call) -> TypedExpr {
        let name = call.callee.as_str();
        if let Some(&fn_id) = self.decls.local_fn_by_name.get(name) {
            let sig = &self.decls.local_fn_sigs[fn_id.0];
            if call.args.len() != sig.params.len() {
                self.diags.error(
                    "dbt_lower::E129",
                    call.span,
                    format!(
                        "`fn {name}` expects {} argument(s), found {}",
                        sig.params.len(),
                        call.args.len()
                    ),
                    "wrong argument count",
                );
                return error_expr(call.span);
            }
            let mut args = Vec::with_capacity(call.args.len());
            for (arg, (_, param_ty)) in call.args.iter().zip(sig.params.iter()) {
                args.push(self.check_expr(arg, Some(param_ty)));
            }
            self.local_callees.insert(fn_id);
            return plain(
                sig.ret_ty.clone(),
                TypedExprKind::LocalFnCall { fn_id, args },
                call.span,
            );
        }
        self.check_extern_fn_call(call)
    }
    fn check_extern_fn_call(&mut self, call: &crate::ast::owned::expr::Call) -> TypedExpr {
        let name = call.callee.as_str();
        let Some(&fn_id) = self.decls.extern_by_name.get(name) else {
            self.diags.error(
                "dbt_lower::E132",
                call.span,
                format!("undefined function `{name}`"),
                "unknown function",
            );
            return error_expr(call.span);
        };
        let sig = &self.decls.extern_fns[fn_id.0];
        if sig.fallible {
            self.direct_fallible = true;
        }
        if call.args.len() != sig.params.len() {
            self.diags.error(
                "dbt_lower::E129",
                call.span,
                format!(
                    "`extern fn {name}` expects {} argument(s), found {}",
                    sig.params.len(),
                    call.args.len()
                ),
                "wrong argument count",
            );
            return error_expr(call.span);
        }
        let mut args = Vec::with_capacity(call.args.len());
        for (arg, (_, param_ty)) in call.args.iter().zip(sig.params.iter()) {
            let checked = self.check_expr(arg, Some(param_ty));
            record_raw_cst_leaves(param_ty, &mut self.extern_cst_leaves);
            args.push(checked);
        }
        plain(
            sig.ret_ty.clone(),
            TypedExprKind::ExternCall { fn_id, args },
            call.span,
        )
    }

    fn check_method_call(
        &mut self,
        mc: &crate::ast::owned::expr::MethodCall,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let receiver = self.check_expr(&mc.receiver, None);
        let recv_ty = receiver.coerced_ty.clone();
        if matches!(recv_ty, Ty::Error) {
            return error_expr(mc.span);
        }
        let method = mc.method.as_str();
        match method {
            "is_some" | "is_none" => {
                if !matches!(recv_ty, Ty::Option(_)) || !mc.args.is_empty() {
                    self.diags.error(
                        "dbt_lower::E133",
                        mc.span,
                        format!(
                            "`.{method}()` requires an optional receiver with 0 arguments, found `{}`",
                            recv_ty.display(&self.schemas.grammar)
                        ),
                        "invalid method call",
                    );
                    return error_expr(mc.span);
                }
                let kind = if method == "is_some" {
                    BuiltinMethod::IsSome
                } else {
                    BuiltinMethod::IsNone
                };
                plain(
                    Ty::Builtin(BuiltinTy::Bool),
                    TypedExprKind::MethodCall {
                        receiver: Box::new(receiver),
                        method: kind,
                        args: Vec::new(),
                    },
                    mc.span,
                )
            }
            "is_empty" | "len" => {
                if !matches!(recv_ty, Ty::List(_) | Ty::Builtin(BuiltinTy::String))
                    || !mc.args.is_empty()
                {
                    self.diags.error(
                        "dbt_lower::E133",
                        mc.span,
                        format!(
                            "`.{method}()` requires a list or string receiver with 0 arguments, found `{}`",
                            recv_ty.display(&self.schemas.grammar)
                        ),
                        "invalid method call",
                    );
                    return error_expr(mc.span);
                }
                let (kind, ret) = if method == "is_empty" {
                    (BuiltinMethod::IsEmpty, Ty::Builtin(BuiltinTy::Bool))
                } else {
                    (BuiltinMethod::Len, Ty::Builtin(BuiltinTy::Int))
                };
                plain(
                    ret,
                    TypedExprKind::MethodCall {
                        receiver: Box::new(receiver),
                        method: kind,
                        args: Vec::new(),
                    },
                    mc.span,
                )
            }
            "text" => {
                if !matches!(recv_ty, Ty::CstRule(_) | Ty::Token | Ty::TokenSet(_))
                    || !mc.args.is_empty()
                {
                    self.diags.error(
                        "dbt_lower::E133",
                        mc.span,
                        format!(
                            "`.text()` requires a CST node or token receiver with 0 arguments, found `{}`",
                            recv_ty.display(&self.schemas.grammar)
                        ),
                        "invalid method call",
                    );
                    return error_expr(mc.span);
                }
                plain(
                    Ty::Builtin(BuiltinTy::String),
                    TypedExprKind::MethodCall {
                        receiver: Box::new(receiver),
                        method: BuiltinMethod::Text,
                        args: Vec::new(),
                    },
                    mc.span,
                )
            }
            "trim" => {
                if !matches!(recv_ty, Ty::Builtin(BuiltinTy::String)) || !mc.args.is_empty() {
                    self.diags.error(
                        "dbt_lower::E133",
                        mc.span,
                        format!(
                            "`.trim()` requires a string receiver with 0 arguments, found `{}`",
                            recv_ty.display(&self.schemas.grammar)
                        ),
                        "invalid method call",
                    );
                    return error_expr(mc.span);
                }
                plain(
                    Ty::Builtin(BuiltinTy::String),
                    TypedExprKind::MethodCall {
                        receiver: Box::new(receiver),
                        method: BuiltinMethod::Trim,
                        args: Vec::new(),
                    },
                    mc.span,
                )
            }
            "unwrap_or" => {
                let Ty::Option(inner) = recv_ty else {
                    self.diags.error(
                        "dbt_lower::E133",
                        mc.span,
                        format!(
                            "`.unwrap_or(...)` requires an optional receiver, found `{}`",
                            recv_ty.display(&self.schemas.grammar)
                        ),
                        "invalid method call",
                    );
                    return error_expr(mc.span);
                };
                if mc.args.len() != 1 {
                    self.diags.error(
                        "dbt_lower::E129",
                        mc.span,
                        format!("`.unwrap_or` expects 1 argument, found {}", mc.args.len()),
                        "wrong argument count",
                    );
                    return error_expr(mc.span);
                }
                let target_ty = expected.unwrap_or(&inner);
                let def = self.check_expr(&mc.args[0], Some(target_ty));
                let receiver = self.coerce(receiver, &Ty::Option(Box::new(def.coerced_ty.clone())));
                plain(
                    def.coerced_ty.clone(),
                    TypedExprKind::MethodCall {
                        receiver: Box::new(receiver),
                        method: BuiltinMethod::UnwrapOr,
                        args: vec![def],
                    },
                    mc.span,
                )
            }
            "map" => self.check_option_map_call(mc, receiver, recv_ty, expected),
            "and_then" => self.check_option_and_then_call(mc, receiver, recv_ty, expected),
            "flatten" => self.check_option_flatten_call(mc, receiver, recv_ty),
            _ => {
                self.diags.error(
                    "dbt_lower::E133",
                    mc.span,
                    format!(
                        "unknown method `{method}` on type `{}`",
                        recv_ty.display(&self.schemas.grammar)
                    ),
                    "unknown method",
                );
                error_expr(mc.span)
            }
        }
    }

    fn check_option_map_call(
        &mut self,
        mc: &crate::ast::owned::expr::MethodCall,
        mut receiver: TypedExpr,
        recv_ty: Ty,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let Ty::Option(mut inner) = recv_ty else {
            self.diags.error(
                "dbt_lower::E133",
                mc.span,
                format!(
                    "`.map(...)` requires an optional receiver, found `{}`",
                    recv_ty.display(&self.schemas.grammar)
                ),
                "invalid method call",
            );
            return error_expr(mc.span);
        };
        if mc.args.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                mc.span,
                format!("`.map` expects 1 argument, found {}", mc.args.len()),
                "wrong argument count",
            );
            return error_expr(mc.span);
        }
        let Expr::Closure(closure) = &mc.args[0] else {
            self.diags.error(
                "dbt_lower::E131",
                mc.args[0].span_of(),
                "`.map` argument must be a closure `|x| ...`",
                "expected closure",
            );
            return error_expr(mc.span);
        };
        if closure.params.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                closure.span,
                format!(
                    "`.map` closure expects 1 parameter `|x|`, found {}",
                    closure.params.len()
                ),
                "expected 1 closure parameter",
            );
            return error_expr(mc.span);
        }
        let param_inner = match &closure.params[0] {
            crate::ast::owned::ClosureParam::ParamTyped(pt) => {
                let ann_ty = super::resolve_type_ref(&pt.ty, self.schemas, self.diags);
                if !matches!(ann_ty, Ty::Error) && !matches!(*inner, Ty::Error) && ann_ty != *inner
                {
                    if self.find_coercion(&inner, &ann_ty).is_some() {
                        receiver =
                            self.retro_coerce(receiver, &Ty::Option(Box::new(ann_ty.clone())));
                        *inner = ann_ty;
                    } else {
                        self.diags.error(
                            "dbt_lower::E110",
                            pt.span,
                            format!(
                                "closure parameter type annotation `{}` does not match optional inner type `{}`",
                                ann_ty.display(&self.schemas.grammar),
                                inner.display(&self.schemas.grammar)
                            ),
                            "type mismatch in closure parameter",
                        );
                    }
                }
                pt.pat.as_ref()
            }
            other => other,
        };
        if matches!(param_inner, crate::ast::owned::ClosureParam::ParamTuple(_))
            && let Ty::CstRule(rule_idx) = *inner
            && let Some(target_ty) = self.find_unique_implicit_target(rule_idx)
            && matches!(target_ty, Ty::Tuple(_))
        {
            receiver = self.retro_coerce(receiver, &Ty::Option(Box::new(target_ty.clone())));
            *inner = target_ty;
        }
        let exp_out = match expected {
            Some(Ty::Option(t)) => Some(t.as_ref()),
            _ => None,
        };
        self.push_scope();
        let mut bindings = Vec::new();
        let param_pat =
            check_closure_pat(param_inner, &inner, self.schemas, &mut bindings, self.diags);
        for (name, ty, _) in bindings {
            self.bind(name, ty);
        }
        if let Some(cs) = self.lookup_opt_inner_constraints(&receiver) {
            self.bind_closure_pat_constraints(&param_pat, &cs);
        }
        let body = self.check_expr(&closure.body, exp_out);
        self.pop_scope();
        let out_ty = Ty::Option(Box::new(body.coerced_ty.clone()));
        plain(
            out_ty,
            TypedExprKind::OptionMap {
                receiver: Box::new(receiver),
                param_pat,
                body: Box::new(body),
            },
            mc.span,
        )
    }

    fn check_option_and_then_call(
        &mut self,
        mc: &crate::ast::owned::expr::MethodCall,
        mut receiver: TypedExpr,
        recv_ty: Ty,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let Ty::Option(mut inner) = recv_ty else {
            self.diags.error(
                "dbt_lower::E133",
                mc.span,
                format!(
                    "`.and_then(...)` requires an optional receiver, found `{}`",
                    recv_ty.display(&self.schemas.grammar)
                ),
                "invalid method call",
            );
            return error_expr(mc.span);
        };
        if mc.args.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                mc.span,
                format!("`.and_then` expects 1 argument, found {}", mc.args.len()),
                "wrong argument count",
            );
            return error_expr(mc.span);
        }
        let Expr::Closure(closure) = &mc.args[0] else {
            self.diags.error(
                "dbt_lower::E131",
                mc.args[0].span_of(),
                "`.and_then` argument must be a closure `|x| ...`",
                "expected closure",
            );
            return error_expr(mc.span);
        };
        if closure.params.len() != 1 {
            self.diags.error(
                "dbt_lower::E129",
                closure.span,
                format!(
                    "`.and_then` closure expects 1 parameter `|x|`, found {}",
                    closure.params.len()
                ),
                "expected 1 closure parameter",
            );
            return error_expr(mc.span);
        }
        let param_inner = match &closure.params[0] {
            crate::ast::owned::ClosureParam::ParamTyped(pt) => {
                let ann_ty = super::resolve_type_ref(&pt.ty, self.schemas, self.diags);
                if !matches!(ann_ty, Ty::Error) && !matches!(*inner, Ty::Error) && ann_ty != *inner
                {
                    if self.find_coercion(&inner, &ann_ty).is_some() {
                        receiver =
                            self.retro_coerce(receiver, &Ty::Option(Box::new(ann_ty.clone())));
                        *inner = ann_ty;
                    } else {
                        self.diags.error(
                            "dbt_lower::E110",
                            pt.span,
                            format!(
                                "closure parameter type annotation `{}` does not match optional inner type `{}`",
                                ann_ty.display(&self.schemas.grammar),
                                inner.display(&self.schemas.grammar)
                            ),
                            "type mismatch in closure parameter",
                        );
                    }
                }
                pt.pat.as_ref()
            }
            other => other,
        };
        if matches!(param_inner, crate::ast::owned::ClosureParam::ParamTuple(_))
            && let Ty::CstRule(rule_idx) = *inner
            && let Some(target_ty) = self.find_unique_implicit_target(rule_idx)
            && matches!(target_ty, Ty::Tuple(_))
        {
            receiver = self.retro_coerce(receiver, &Ty::Option(Box::new(target_ty.clone())));
            *inner = target_ty;
        }
        let exp_out = match expected {
            Some(Ty::Option(_)) => expected,
            _ => None,
        };
        self.push_scope();
        let mut bindings = Vec::new();
        let param_pat =
            check_closure_pat(param_inner, &inner, self.schemas, &mut bindings, self.diags);
        for (name, ty, _) in bindings {
            self.bind(name, ty);
        }
        if let Some(cs) = self.lookup_opt_inner_constraints(&receiver) {
            self.bind_closure_pat_constraints(&param_pat, &cs);
        }
        let body = self.check_expr(&closure.body, exp_out);
        self.pop_scope();
        let out_ty = match &body.coerced_ty {
            Ty::Option(_) => body.coerced_ty.clone(),
            Ty::Never => exp_out
                .cloned()
                .unwrap_or_else(|| Ty::Option(Box::new(Ty::Never))),
            Ty::Error => return error_expr(mc.span),
            other => {
                self.diags.error(
                    "dbt_lower::E133",
                    closure.body.span_of(),
                    format!(
                        "`.and_then(...)` closure body must return an optional value, found `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "expected optional return",
                );
                return error_expr(mc.span);
            }
        };
        plain(
            out_ty,
            TypedExprKind::OptionAndThen {
                receiver: Box::new(receiver),
                param_pat,
                body: Box::new(body),
            },
            mc.span,
        )
    }

    fn check_option_flatten_call(
        &mut self,
        mc: &crate::ast::owned::expr::MethodCall,
        mut receiver: TypedExpr,
        recv_ty: Ty,
    ) -> TypedExpr {
        if !mc.args.is_empty() {
            self.diags.error(
                "dbt_lower::E129",
                mc.span,
                format!("`.flatten` expects 0 arguments, found {}", mc.args.len()),
                "wrong argument count",
            );
            return error_expr(mc.span);
        }
        let Ty::Option(mut outer_inner) = recv_ty else {
            self.diags.error(
                "dbt_lower::E133",
                mc.span,
                format!(
                    "`.flatten()` requires a nested optional receiver `T??`, found `{}`",
                    recv_ty.display(&self.schemas.grammar)
                ),
                "invalid method call",
            );
            return error_expr(mc.span);
        };
        if let Ty::CstRule(rule_idx) = *outer_inner
            && let Some(target_ty) = self.find_unique_implicit_target(rule_idx)
            && matches!(target_ty, Ty::Option(_))
        {
            receiver = self.retro_coerce(receiver, &Ty::Option(Box::new(target_ty.clone())));
            *outer_inner = target_ty;
        }
        if !matches!(outer_inner.as_ref(), Ty::Option(_)) {
            self.diags.error(
                "dbt_lower::E133",
                mc.span,
                format!(
                    "`.flatten()` requires a nested optional receiver `T??`, found `{}`",
                    Ty::Option(outer_inner).display(&self.schemas.grammar)
                ),
                "invalid method call",
            );
            return error_expr(mc.span);
        }
        plain(
            *outer_inner,
            TypedExprKind::MethodCall {
                receiver: Box::new(receiver),
                method: BuiltinMethod::Flatten,
                args: Vec::new(),
            },
            mc.span,
        )
    }

    fn check_lower_call(
        &mut self,
        lc: &crate::ast::owned::expr::LowerCall,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let target = self.check_expr(&lc.target, None);
        let Ty::CstRule(rule_idx) = target.coerced_ty else {
            if !matches!(target.coerced_ty, Ty::Error) {
                self.diags.error(
                    "dbt_lower::E134",
                    lc.span,
                    format!(
                        "`lower` target must be a `@rule` CST node, found `{}`",
                        target.coerced_ty.display(&self.schemas.grammar)
                    ),
                    "expected CST rule node",
                );
            }
            return error_expr(lc.span);
        };

        let Some(rule_id) = self.resolve_lower_target(
            lc.rule_name.map(|id| id.as_str()),
            rule_idx,
            lc.args.len(),
            expected,
            lc.span,
        ) else {
            return error_expr(lc.span);
        };

        let sig = &self.decls.rule_sigs[rule_id.0];
        let mut provided: HashMap<&str, &Expr> = HashMap::new();
        for na in &lc.args {
            if provided.insert(na.name.as_str(), &na.value).is_some() {
                self.diags.error(
                    "dbt_lower::E126",
                    na.span,
                    format!("duplicate named argument `{}` in `lower` call", na.name),
                    "duplicate argument",
                );
            }
        }

        let mut ordered_args = Vec::with_capacity(sig.params.len());
        let mut used = HashSet::new();
        for (pname, pty) in &sig.params {
            if let Some(&val_expr) = provided.get(pname.as_str()) {
                used.insert(pname.as_str());
                ordered_args.push(self.check_expr(val_expr, Some(pty)));
            } else {
                self.diags.error(
                    "dbt_lower::E129",
                    lc.span,
                    format!("missing named argument `{pname}` in `lower {}`", sig.name),
                    format!("missing `{pname} = ...`"),
                );
                ordered_args.push(error_expr(lc.span));
            }
        }
        for na in &lc.args {
            if !used.contains(na.name.as_str()) {
                self.diags.error(
                    "dbt_lower::E129",
                    na.span,
                    format!("rule `{}` has no parameter named `{}`", sig.name, na.name),
                    "unknown parameter",
                );
            }
        }

        self.callees.insert(rule_id);
        plain(
            sig.ret_ty.clone(),
            TypedExprKind::LowerCall {
                rule_id,
                target: Box::new(target),
                args: ordered_args,
            },
            lc.span,
        )
    }

    fn resolve_lower_target(
        &mut self,
        explicit_name: Option<&str>,
        target_grammar_rule: usize,
        extra_arg_count: usize,
        expected: Option<&Ty>,
        span: Span,
    ) -> Option<RuleId> {
        let candidates: Vec<RuleId> = if let Some(name) = explicit_name {
            self.decls
                .rules_by_name
                .get(name)
                .cloned()
                .unwrap_or_default()
        } else {
            self.decls
                .rules_by_grammar
                .get(&target_grammar_rule)
                .cloned()
                .unwrap_or_default()
        };

        let matching: Vec<RuleId> = candidates
            .into_iter()
            .filter(|id| {
                let sig = &self.decls.rule_sigs[id.0];
                sig.grammar_rule_index == target_grammar_rule && sig.params.len() == extra_arg_count
            })
            .collect();

        if matching.is_empty() {
            let gname = &self.schemas.grammar.rule(target_grammar_rule).name;
            self.diags.error(
                "dbt_lower::E135",
                span,
                format!(
                    "no lowering rule found for grammar rule `{gname}` with {extra_arg_count} extra argument(s)"
                ),
                "no matching lowering rule",
            );
            return None;
        }
        if matching.len() == 1 {
            return Some(matching[0]);
        }

        if let Some(exp) = expected {
            let by_ret: Vec<RuleId> = matching
                .iter()
                .copied()
                .filter(|id| self.decls.rule_sigs[id.0].ret_ty == *exp)
                .collect();
            if by_ret.len() == 1 {
                return Some(by_ret[0]);
            }
        }

        let defaults: Vec<RuleId> = matching
            .iter()
            .copied()
            .filter(|id| self.decls.rule_sigs[id.0].is_default)
            .collect();
        if defaults.len() == 1 {
            return Some(defaults[0]);
        }

        let gname = &self.schemas.grammar.rule(target_grammar_rule).name;
        self.diags.error(
            "dbt_lower::E136",
            span,
            format!("multiple lowering rules match grammar rule `{gname}`; mark one `default` or specify an explicit `lower`"),
            "ambiguous lowering rule",
        );
        None
    }

    fn check_binary(
        &mut self,
        bin: &crate::ast::owned::expr::Binary,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        match bin.op {
            BinOp::Concat => {
                let exp_list = match expected {
                    Some(Ty::List(_)) => expected,
                    Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::List(_)) => {
                        Some(inner.as_ref())
                    }
                    _ => None,
                };
                let (left, right, list_ty) = if let Some(et) = exp_list {
                    let left = self.check_expr(&bin.left, Some(et));
                    let right = self.check_expr(&bin.right, Some(et));
                    (left, right, et.clone())
                } else {
                    let left = self.check_expr(&bin.left, None);
                    let right = self.check_expr(&bin.right, None);
                    if let Some(joined) = self.join_types(&left.coerced_ty, &right.coerced_ty) {
                        let left = self.retro_coerce(left, &joined);
                        let right = self.retro_coerce(right, &joined);
                        (left, right, joined)
                    } else {
                        let ty = left.coerced_ty.clone();
                        let right = self.coerce(right, &ty);
                        (left, right, ty)
                    }
                };
                if !matches!(list_ty, Ty::List(_) | Ty::Error) {
                    self.diags.error(
                        "dbt_lower::E137",
                        bin.span,
                        format!(
                            "`++` requires list operands, found `{}`",
                            list_ty.display(&self.schemas.grammar)
                        ),
                        "expected list",
                    );
                    return error_expr(bin.span);
                }
                plain(
                    list_ty,
                    TypedExprKind::Binary {
                        op: BinOp::Concat,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    bin.span,
                )
            }
            BinOp::Or | BinOp::And => {
                let bool_ty = Ty::Builtin(BuiltinTy::Bool);
                let left = self.check_expr(&bin.left, Some(&bool_ty));
                let right = self.check_expr(&bin.right, Some(&bool_ty));
                plain(
                    bool_ty,
                    TypedExprKind::Binary {
                        op: bin.op,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    bin.span,
                )
            }
            BinOp::Eq | BinOp::NotEq => {
                let negated = matches!(bin.op, BinOp::NotEq);
                let left_tok = self.bare_token_const(&bin.left);
                let right_tok = self.bare_token_const(&bin.right);
                match (left_tok, right_tok) {
                    (Some(a), Some(b)) => {
                        return plain(
                            Ty::Builtin(BuiltinTy::Bool),
                            TypedExprKind::BoolLit(if negated { a != b } else { a == b }),
                            bin.span,
                        );
                    }
                    (None, Some(token_id)) => {
                        let tok = self.check_expr(&bin.left, None);
                        if !matches!(tok.coerced_ty, Ty::Token | Ty::TokenSet(_) | Ty::Error) {
                            self.diags.error(
                                "dbt_lower::E140",
                                bin.left.span_of(),
                                format!(
                                    "cannot compare `{}` with token constant `{}`",
                                    tok.coerced_ty.display(&self.schemas.grammar),
                                    self.schemas.grammar.token_label(token_id)
                                ),
                                "expected `token`",
                            );
                            return error_expr(bin.span);
                        }
                        return plain(
                            Ty::Builtin(BuiltinTy::Bool),
                            TypedExprKind::TokenTypeEq {
                                tok: Box::new(tok),
                                token_id,
                                negated,
                            },
                            bin.span,
                        );
                    }
                    (Some(token_id), None) => {
                        let tok = self.check_expr(&bin.right, None);
                        if !matches!(tok.coerced_ty, Ty::Token | Ty::TokenSet(_) | Ty::Error) {
                            self.diags.error(
                                "dbt_lower::E140",
                                bin.right.span_of(),
                                format!(
                                    "cannot compare token constant `{}` with `{}`",
                                    self.schemas.grammar.token_label(token_id),
                                    tok.coerced_ty.display(&self.schemas.grammar)
                                ),
                                "expected `token`",
                            );
                            return error_expr(bin.span);
                        }
                        return plain(
                            Ty::Builtin(BuiltinTy::Bool),
                            TypedExprKind::TokenTypeEq {
                                tok: Box::new(tok),
                                token_id,
                                negated,
                            },
                            bin.span,
                        );
                    }
                    (None, None) => {}
                }

                let left = self.check_expr(&bin.left, None);
                let right = self.check_expr(&bin.right, None);
                for side in [&left, &right] {
                    if let Ty::CstRule(rule_idx) = side.coerced_ty {
                        let diag = self.diags.error(
                            "dbt_lower::E142",
                            side.span,
                            format!(
                                "raw CST node `@{}` cannot be compared with `==`/`!=`",
                                self.schemas.grammar.rule(rule_idx).name
                            ),
                            "CST nodes do not support equality",
                        );
                        diag.with_help("lower the CST node first or `match` on it");
                        return error_expr(bin.span);
                    }
                }
                let (left, right) =
                    if let Some(joined) = self.join_types(&left.coerced_ty, &right.coerced_ty) {
                        (
                            self.retro_coerce(left, &joined),
                            self.retro_coerce(right, &joined),
                        )
                    } else {
                        let ty = left.coerced_ty.clone();
                        let right = self.coerce(right, &ty);
                        (left, right)
                    };
                plain(
                    Ty::Builtin(BuiltinTy::Bool),
                    TypedExprKind::Binary {
                        op: bin.op,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    bin.span,
                )
            }
            BinOp::Coalesce => self.check_coalesce_binary(bin, expected),
        }
    }

    fn check_coalesce_binary(
        &mut self,
        bin: &crate::ast::owned::expr::Binary,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let left_expected = match expected {
            Some(exp) if !matches!(exp, Ty::Option(_)) && !exp.contains_any_never() => {
                Some(Ty::Option(Box::new(exp.clone())))
            }
            _ => None,
        };
        let mut left = self.infer_or_check_raw(&bin.left, left_expected.as_ref());
        let mut inner = match &left.coerced_ty {
            Ty::Option(t) => (**t).clone(),
            Ty::Error => return error_expr(bin.span),
            other => {
                self.diags.error(
                    "dbt_lower::E137",
                    bin.left.span_of(),
                    format!(
                        "`??` requires an optional left operand, found `{}`",
                        other.display(&self.schemas.grammar)
                    ),
                    "expected optional",
                );
                return error_expr(bin.span);
            }
        };
        if let Some(exp) = expected
            && !matches!(exp, Ty::Option(_))
            && !matches!(inner, Ty::Never)
            && inner != *exp
        {
            left = self.retro_coerce(left, &Ty::Option(Box::new(exp.clone())));
            inner = match &left.coerced_ty {
                Ty::Option(t) => (**t).clone(),
                _ => Ty::Error,
            };
        } else if matches!(inner, Ty::CstRule(_))
            && let Ty::CstRule(rule_idx) = inner
            && let Some(target_ty) = self.find_unique_implicit_target(rule_idx)
        {
            left = self.retro_coerce(left, &Ty::Option(Box::new(target_ty.clone())));
            inner = target_ty;
        }
        let rhs_expected = match expected {
            Some(exp) if !matches!(exp, Ty::Option(_)) => Some(exp.clone()),
            _ if !inner.contains_any_never() && !matches!(inner, Ty::Error | Ty::TokenSet(_)) => {
                Some(inner.clone())
            }
            _ => None,
        };
        let mut right = self.check_expr(&bin.right, rhs_expected.as_ref());
        let res_ty = if matches!(inner, Ty::Never) {
            let rt = right.coerced_ty.clone();
            left = self.retro_coerce(left, &Ty::Option(Box::new(rt.clone())));
            rt
        } else if inner == right.coerced_ty || matches!(right.coerced_ty, Ty::Never) {
            inner
        } else if let Some(joined) = self.join_types(&inner, &right.coerced_ty) {
            left = self.retro_coerce(left, &Ty::Option(Box::new(joined.clone())));
            right = self.retro_coerce(right, &joined);
            joined
        } else {
            right = self.coerce(right, &inner);
            inner
        };
        plain(
            res_ty,
            TypedExprKind::Binary {
                op: BinOp::Coalesce,
                left: Box::new(left),
                right: Box::new(right),
            },
            bin.span,
        )
    }

    fn check_match(
        &mut self,
        m: &crate::ast::owned::expr::Match,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let mut scrutinee = self.check_expr(&m.scrutinee, None);
        if let Ty::CstRule(rule_idx) = scrutinee.coerced_ty {
            if let Some((_, target_ty)) = self.find_unique_implicit_rule(rule_idx)
                && arms_expect_lowered_value(&m.arms, &target_ty, self.schemas)
            {
                scrutinee = self.retro_coerce(scrutinee, &target_ty);
            } else {
                return self.check_cst_match(scrutinee, rule_idx, &m.arms, m.span, expected);
            }
        } else if let Ty::Option(inner) = &scrutinee.coerced_ty
            && let Ty::CstRule(rule_idx) = inner.as_ref()
            && let Some((_, target_ty)) = self.find_unique_implicit_rule(*rule_idx)
            && some_arms_expect_lowered_value(&m.arms, &target_ty, self.schemas)
        {
            scrutinee = self.retro_coerce(scrutinee, &Ty::Option(Box::new(target_ty)));
        } else if let Ty::Tuple(elems) = &scrutinee.coerced_ty {
            let mut target_elems = elems.clone();
            let mut changed = false;
            for (col_idx, elem_ty) in elems.iter().enumerate() {
                match elem_ty {
                    Ty::CstRule(rule_idx) => {
                        if let Some((_, target_ty)) = self.find_unique_implicit_rule(*rule_idx)
                            && tuple_col_arms_expect_lowered_value(
                                &m.arms,
                                col_idx,
                                elems.len(),
                                &target_ty,
                                false,
                                self.schemas,
                            )
                        {
                            target_elems[col_idx] = target_ty;
                            changed = true;
                        }
                    }
                    Ty::Option(inner) => {
                        if let Ty::CstRule(rule_idx) = inner.as_ref()
                            && let Some((_, target_ty)) = self.find_unique_implicit_rule(*rule_idx)
                            && tuple_col_arms_expect_lowered_value(
                                &m.arms,
                                col_idx,
                                elems.len(),
                                &target_ty,
                                true,
                                self.schemas,
                            )
                        {
                            target_elems[col_idx] = Ty::Option(Box::new(target_ty));
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
            if changed {
                scrutinee = self.retro_coerce(scrutinee, &Ty::Tuple(target_elems));
            }
        }
        let uninhabited = self.collect_match_uninhabited(&scrutinee);

        let scrut_ty = scrutinee.coerced_ty.clone();
        let mut typed_arms = Vec::with_capacity(m.arms.len());
        let mut arm_ty: Option<Ty> = expected.cloned();

        for arm in &m.arms {
            let mut pat_bindings: Option<Vec<(String, Ty, Span)>> = None;
            let mut typed_pats = Vec::with_capacity(arm.patterns.len());
            for pat in &arm.patterns {
                let mut b = Vec::new();
                let tp = check_match_pat(pat, &scrut_ty, self.schemas, &mut b, self.diags);
                if let Some(prev) = &pat_bindings {
                    let prev_map: HashMap<&str, &Ty> =
                        prev.iter().map(|(n, ty, _)| (n.as_str(), ty)).collect();
                    let cur_map: HashMap<&str, &Ty> =
                        b.iter().map(|(n, ty, _)| (n.as_str(), ty)).collect();
                    let prev_names: HashSet<&str> = prev_map.keys().copied().collect();
                    let cur_names: HashSet<&str> = cur_map.keys().copied().collect();
                    if prev_names != cur_names {
                        self.diags.error(
                            "dbt_lower::E138",
                            arm.span,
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
                                self.diags.error(
                                    "dbt_lower::E138",
                                    arm.span,
                                    format!(
                                        "binding `{name}` has mismatched types across OR-pattern alternatives: `{}` vs `{}`",
                                        prev_ty.display(&self.schemas.grammar),
                                        cur_ty.display(&self.schemas.grammar)
                                    ),
                                    format!("incompatible types for `{name}` across `|`"),
                                );
                            }
                        }
                    }
                } else {
                    pat_bindings = Some(b);
                }
                typed_pats.push(tp);
            }

            self.push_scope();
            for (name, ty, _) in pat_bindings.unwrap_or_default() {
                self.bind(name, ty);
            }
            let body = self.check_expr(&arm.body, expected);
            self.pop_scope();

            let body = if expected.is_none() {
                if let Some(cur) = &arm_ty {
                    if let Some(joined) = self.join_types(cur, &body.coerced_ty) {
                        arm_ty = Some(joined);
                        body
                    } else {
                        self.coerce(body, cur)
                    }
                } else {
                    if !matches!(body.coerced_ty, Ty::Never | Ty::Error) {
                        arm_ty = Some(body.coerced_ty.clone());
                    }
                    body
                }
            } else {
                body
            };
            typed_arms.push(TypedMatchArm {
                patterns: typed_pats,
                body,
                span: arm.span,
            });
        }

        let res_ty = arm_ty.unwrap_or(Ty::Never);
        if expected.is_none() && !matches!(res_ty, Ty::Never | Ty::Error) {
            for arm in &mut typed_arms {
                let b = std::mem::replace(&mut arm.body, error_expr(arm.span));
                arm.body = self.retro_coerce(b, &res_ty);
            }
        }
        plain(
            res_ty,
            TypedExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms: typed_arms,
                uninhabited,
            },
            m.span,
        )
    }

    fn check_cst_match(
        &mut self,
        scrutinee: TypedExpr,
        rule_idx: usize,
        arms: &[MatchArm],
        match_span: Span,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        let g4_rule = self.schemas.grammar.rule(rule_idx);
        let auto = self.projected.rule(rule_idx);
        let mut already_covered = BTreeSet::new();
        let mut has_wildcard = false;
        let mut typed_arms = Vec::with_capacity(arms.len());
        let mut arm_ty: Option<Ty> = expected.cloned();

        for arm in arms {
            let body_is_unsupported = is_unsupported_expr(&arm.body);
            for pat in &arm.patterns {
                let (alt_label, ebnf_elems, var_catch_all): (
                    Option<&str>,
                    Vec<EbnfElem>,
                    Option<&str>,
                ) = match pat {
                    MatchPat::PatCstAlt(c) => {
                        (c.alt_label.map(|id| id.as_str()), c.pattern.clone(), None)
                    }
                    MatchPat::PatWildcard(w) => (
                        None,
                        vec![EbnfElem {
                            binding: None,
                            bind_kind: None,
                            atom: Box::new(EbnfAtom::EbnfWildcard(Box::new(
                                crate::ast::owned::ebnf_atom::EbnfWildcard { span: w.span },
                            ))),
                            quant: AstQuant::One,
                            span: w.span,
                        }],
                        None,
                    ),
                    MatchPat::PatIdent(id) => {
                        let synth = vec![EbnfElem {
                            binding: None,
                            bind_kind: None,
                            atom: Box::new(EbnfAtom::EbnfIdent(Box::new(
                                crate::ast::owned::ebnf_atom::EbnfIdent {
                                    name: id.name,
                                    span: id.span,
                                },
                            ))),
                            quant: AstQuant::One,
                            span: id.span,
                        }];
                        if self.matches_single_elem_alt(rule_idx, &synth) {
                            (None, synth, None)
                        } else if looks_like_constant_or_variant(id.name.as_str()) {
                            self.diags.error(
                                "dbt_lower::E115",
                                id.span,
                                format!(
                                    "unresolved pattern identifier `{}` for CST rule `@{}`",
                                    id.name, g4_rule.name
                                ),
                                "unknown token or alternative",
                            );
                            continue;
                        } else {
                            (None, Vec::new(), Some(id.name.as_str()))
                        }
                    }
                    other => {
                        self.diags.error(
                            "dbt_lower::E112",
                            arm.span,
                            format!(
                                "cannot match CST rule `@{}` with non-CST pattern",
                                g4_rule.name
                            ),
                            "expected CST EBNF pattern",
                        );
                        let _ = other;
                        continue;
                    }
                };

                let aligned = if let Some(var_name) = var_catch_all {
                    let remaining: Vec<usize> = (0..g4_rule.alternatives.len())
                        .filter(|idx| !already_covered.contains(idx))
                        .collect();
                    has_wildcard = true;
                    self.push_scope();
                    self.bind(var_name, Ty::CstRule(rule_idx));
                    let body = self.check_expr(&arm.body, arm_ty.as_ref());
                    self.pop_scope();
                    if arm_ty.is_none() && !matches!(body.coerced_ty, Ty::Never | Ty::Error) {
                        arm_ty = Some(body.coerced_ty.clone());
                    }
                    for &idx in &remaining {
                        already_covered.insert(idx);
                    }
                    typed_arms.push(TypedRuleArm {
                        alt_label: None,
                        matched_alts: remaining,
                        is_token_wildcard: false,
                        wildcard_binding: Some(var_name.to_owned()),
                        is_catch_all: true,
                        slots: Vec::new(),
                        body,
                        span: arm.span,
                    });
                    continue;
                } else {
                    align_rule_arm(
                        g4_rule,
                        auto,
                        alt_label,
                        &ebnf_elems,
                        arm.span,
                        body_is_unsupported,
                        &already_covered,
                        &self.schemas.grammar,
                        self.diags,
                    )
                };

                let Some(mut aligned) = aligned else {
                    continue;
                };
                self.resolve_aligned_arm(&mut aligned);
                if aligned.is_catch_all {
                    has_wildcard = true;
                }
                for &idx in &aligned.matched_alts {
                    already_covered.insert(idx);
                }

                self.push_scope();
                self.bind_aligned_arm(&aligned);
                let body = self.check_expr(&arm.body, expected);
                self.pop_scope();

                let body = if expected.is_none() {
                    if let Some(cur) = &arm_ty {
                        if let Some(joined) = self.join_types(cur, &body.coerced_ty) {
                            arm_ty = Some(joined);
                            body
                        } else {
                            self.coerce(body, cur)
                        }
                    } else {
                        if !matches!(body.coerced_ty, Ty::Never | Ty::Error) {
                            arm_ty = Some(body.coerced_ty.clone());
                        }
                        body
                    }
                } else {
                    body
                };

                typed_arms.push(TypedRuleArm {
                    alt_label: alt_label.map(str::to_owned),
                    matched_alts: aligned.matched_alts,
                    is_token_wildcard: aligned.is_token_wildcard,
                    wildcard_binding: aligned.wildcard_binding,
                    is_catch_all: aligned.is_catch_all,
                    slots: aligned.slots,
                    body,
                    span: arm.span,
                });
            }
        }

        self.inline_cst_matches.push(InlineCstMatchSite {
            grammar_rule_index: rule_idx,
            covered_alts: already_covered.into_iter().collect(),
            has_wildcard,
            span: match_span,
        });

        let res_ty = arm_ty.unwrap_or(Ty::Never);
        if expected.is_none() && !matches!(res_ty, Ty::Never | Ty::Error) {
            for arm in &mut typed_arms {
                let b = std::mem::replace(&mut arm.body, error_expr(arm.span));
                arm.body = self.retro_coerce(b, &res_ty);
            }
        }
        plain(
            res_ty,
            TypedExprKind::CstMatch {
                scrutinee: Box::new(scrutinee),
                grammar_rule_index: rule_idx,
                arms: typed_arms,
            },
            match_span,
        )
    }

    fn matches_single_elem_alt(&self, rule_idx: usize, synth: &[EbnfElem]) -> bool {
        let g4_rule = self.schemas.grammar.rule(rule_idx);
        let auto = self.projected.rule(rule_idx);
        let mut scratch = DiagCollector::new(std::sync::Arc::clone(self.diags.source()));
        let empty = BTreeSet::new();
        align_rule_arm(
            g4_rule,
            auto,
            None,
            synth,
            Span { start: 0, end: 0 },
            true,
            &empty,
            &self.schemas.grammar,
            &mut scratch,
        )
        .is_some()
    }

    fn check_if(&mut self, i: &crate::ast::owned::expr::If, expected: Option<&Ty>) -> TypedExpr {
        let cond = self.check_expr(&i.cond, Some(&Ty::Builtin(BuiltinTy::Bool)));
        let (then_branch, else_branch, ty) = if let Some(exp) = expected {
            let then_branch = self.check_expr(&i.then_branch, Some(exp));
            let else_branch = self.check_expr(&i.else_branch, Some(exp));
            (then_branch, else_branch, exp.clone())
        } else {
            let then_branch = self.check_expr(&i.then_branch, None);
            let else_branch = self.check_expr(&i.else_branch, None);
            if let Some(joined) = self.join_types(&then_branch.coerced_ty, &else_branch.coerced_ty)
            {
                let then_branch = self.retro_coerce(then_branch, &joined);
                let else_branch = self.retro_coerce(else_branch, &joined);
                (then_branch, else_branch, joined)
            } else {
                let target = then_branch.coerced_ty.clone();
                let else_branch = self.coerce(else_branch, &target);
                (then_branch, else_branch, target)
            }
        };
        plain(
            ty,
            TypedExprKind::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
            },
            i.span,
        )
    }

    fn check_block(
        &mut self,
        b: &crate::ast::owned::expr::Block,
        expected: Option<&Ty>,
    ) -> TypedExpr {
        self.push_scope();
        let mut stmts = Vec::with_capacity(b.stmts.len());
        for s in &b.stmts {
            let expected_ty =
                s.ty.as_deref()
                    .map(|tr| super::resolve_type_ref(tr, self.schemas, self.diags));
            let val = self.check_expr(&s.value, expected_ty.as_ref());
            if val.coerced_ty.contains_unbound_never() {
                let diag = self.diags.error(
                    "dbt_lower::E141",
                    s.span,
                    format!(
                        "cannot infer concrete type for `let` binding (inferred `{}`)",
                        val.coerced_ty.display(&self.schemas.grammar)
                    ),
                    "type annotation needed",
                );
                diag.with_help("add an explicit type annotation, e.g. `let x: T? = None;`");
            }
            let mut bindings = Vec::new();
            let pat = check_closure_pat(
                &s.pat,
                &val.coerced_ty,
                self.schemas,
                &mut bindings,
                self.diags,
            );
            for (name, ty, _) in bindings {
                self.bind(name, ty);
            }
            stmts.push((pat, val));
        }
        let tail = self.check_expr(&b.tail, expected);
        self.pop_scope();
        let ty = tail.coerced_ty.clone();
        plain(
            ty,
            TypedExprKind::Block {
                stmts,
                tail: Box::new(tail),
            },
            b.span,
        )
    }

    /// Inserts a type-directed coercion from `expr.coerced_ty` to `expected` or records a type error.
    pub(crate) fn coerce(&mut self, mut expr: TypedExpr, expected: &Ty) -> TypedExpr {
        if matches!(expr.coerced_ty, Ty::Never | Ty::Error) || matches!(expected, Ty::Error) {
            expr.coerced_ty = expected.clone();
            return expr;
        }
        if expr.coerced_ty == *expected {
            return expr;
        }
        if retype_never_in_expr(&mut expr, expected) {
            return expr;
        }

        if let Some((coercion, new_callees)) = self.find_coercion(&expr.coerced_ty, expected) {
            for r in new_callees {
                self.callees.insert(r);
            }
            expr.coercion = coercion;
            expr.coerced_ty = expected.clone();
            return expr;
        }

        self.diags.error(
            "dbt_lower::E140",
            expr.span,
            format!(
                "type mismatch: expected `{}`, found `{}`",
                expected.display(&self.schemas.grammar),
                expr.coerced_ty.display(&self.schemas.grammar)
            ),
            format!("expected `{}`", expected.display(&self.schemas.grammar)),
        );
        expr.coerced_ty = Ty::Error;
        expr
    }

    fn retro_coerce(&mut self, mut expr: TypedExpr, target: &Ty) -> TypedExpr {
        if expr.coerced_ty == *target
            || matches!(expr.coerced_ty, Ty::Error)
            || matches!(target, Ty::Error)
        {
            return expr;
        }
        if matches!(expr.coerced_ty, Ty::Never) {
            expr.coerced_ty = target.clone();
            return expr;
        }
        if retype_never_in_expr(&mut expr, target) {
            return expr;
        }
        if expr.coercion == Coercion::Identity {
            return self.coerce(expr, target);
        }
        if let Some((coercion, new_callees)) = self.find_coercion(&expr.ty, target) {
            for r in new_callees {
                self.callees.insert(r);
            }
            expr.coercion = coercion;
            expr.coerced_ty = target.clone();
            return expr;
        }
        self.coerce(expr, target)
    }

    fn bare_token_const(&self, expr: &Expr) -> Option<i32> {
        let Expr::Var(v) = expr else {
            return None;
        };
        let name = v.name.as_str();
        if self.lookup_var(name).is_some() {
            return None;
        }
        self.schemas.grammar.token_id(name)
    }

    fn find_unique_implicit_rule(&self, grammar_rule_index: usize) -> Option<(RuleId, Ty)> {
        let candidates = self.decls.rules_by_grammar.get(&grammar_rule_index)?;
        let zero_arg: Vec<RuleId> = candidates
            .iter()
            .copied()
            .filter(|id| self.decls.rule_sigs[id.0].params.is_empty())
            .collect();
        if zero_arg.len() == 1 {
            let id = zero_arg[0];
            return Some((id, self.decls.rule_sigs[id.0].ret_ty.clone()));
        }
        let defaults: Vec<RuleId> = zero_arg
            .into_iter()
            .filter(|id| self.decls.rule_sigs[id.0].is_default)
            .collect();
        if defaults.len() == 1 {
            let id = defaults[0];
            return Some((id, self.decls.rule_sigs[id.0].ret_ty.clone()));
        }
        None
    }

    fn find_unique_implicit_target(&self, grammar_rule_index: usize) -> Option<Ty> {
        self.find_unique_implicit_rule(grammar_rule_index)
            .map(|(_, ty)| ty)
    }

    fn collect_match_uninhabited(&self, scrutinee: &TypedExpr) -> TupleChoiceConstraints {
        let Ty::Tuple(elems) = &scrutinee.coerced_ty else {
            return TupleChoiceConstraints::default();
        };
        if let TypedExprKind::Var(name) = &scrutinee.kind {
            return self.lookup_tuple_constraints(name).unwrap_or_default();
        }
        let TypedExprKind::TupleLit(items) = &scrutinee.kind else {
            return TupleChoiceConstraints::default();
        };
        let mut var_to_col: HashMap<&str, usize> = HashMap::new();
        for (i, item) in items.iter().enumerate() {
            if matches!(elems.get(i), Some(Ty::Option(_)))
                && let TypedExprKind::Var(name) = &item.kind
            {
                var_to_col.insert(name.as_str(), i);
            }
        }
        if var_to_col.len() < 2 {
            return TupleChoiceConstraints::default();
        }
        let mut out = TupleChoiceConstraints::default();
        for scope in &self.choice_scopes {
            for group in &scope.non_all_none {
                let cols: Option<Vec<usize>> = group
                    .iter()
                    .map(|n| var_to_col.get(n.as_str()).copied())
                    .collect();
                if let Some(mut cols) = cols
                    && cols.len() >= 2
                {
                    cols.sort_unstable();
                    cols.dedup();
                    if cols.len() >= 2 && !out.non_all_none.contains(&cols) {
                        out.non_all_none.push(cols);
                    }
                }
            }
            for (a, b) in &scope.mutually_exclusive {
                if let (Some(&ca), Some(&cb)) =
                    (var_to_col.get(a.as_str()), var_to_col.get(b.as_str()))
                    && ca != cb
                {
                    let pair = if ca < cb { (ca, cb) } else { (cb, ca) };
                    if !out.mutually_exclusive.contains(&pair) {
                        out.mutually_exclusive.push(pair);
                    }
                }
            }
        }
        out
    }

    fn join_types(&self, a: &Ty, b: &Ty) -> Option<Ty> {
        if a == b {
            return Some(a.clone());
        }
        if matches!(a, Ty::Error) || matches!(b, Ty::Error) {
            return Some(Ty::Error);
        }
        if matches!(a, Ty::Never) {
            return Some(b.clone());
        }
        if matches!(b, Ty::Never) {
            return Some(a.clone());
        }
        match (a, b) {
            (Ty::TokenSet(s1), Ty::TokenSet(s2)) => {
                let mut merged = s1.clone();
                merged.extend(s2.iter().copied());
                merged.sort_unstable();
                merged.dedup();
                Some(Ty::TokenSet(merged))
            }
            (Ty::TokenSet(_), Ty::Token) | (Ty::Token, Ty::TokenSet(_)) => Some(Ty::Token),
            (Ty::Builtin(ba), Ty::Builtin(bb)) if ba.is_integer() && bb.is_integer() => {
                let wider = match (ba, bb) {
                    (BuiltinTy::Long, _) | (_, BuiltinTy::Long) => BuiltinTy::Long,
                    (BuiltinTy::Int, _) | (_, BuiltinTy::Int) => BuiltinTy::Int,
                    _ => BuiltinTy::Byte,
                };
                Some(Ty::Builtin(wider))
            }
            (Ty::Option(ia), Ty::Option(ib)) => {
                Some(Ty::Option(Box::new(self.join_types(ia, ib)?)))
            }
            (Ty::List(ia), Ty::List(ib)) => Some(Ty::List(Box::new(self.join_types(ia, ib)?))),
            (Ty::Tuple(ea), Ty::Tuple(eb)) if ea.len() == eb.len() => {
                let mut elems = Vec::with_capacity(ea.len());
                for (xa, xb) in ea.iter().zip(eb.iter()) {
                    elems.push(self.join_types(xa, xb)?);
                }
                Some(Ty::Tuple(elems))
            }
            _ => {
                if self.find_coercion(a, b).is_some() {
                    Some(b.clone())
                } else if self.find_coercion(b, a).is_some() {
                    Some(a.clone())
                } else {
                    None
                }
            }
        }
    }

    fn find_coercion(&self, from: &Ty, to: &Ty) -> Option<(Coercion, Vec<RuleId>)> {
        if from == to || matches!(from, Ty::Never | Ty::Error) {
            return Some((Coercion::Identity, Vec::new()));
        }
        if matches!(from, Ty::TokenSet(_)) && matches!(to, Ty::Token) {
            return Some((Coercion::WidenToken, Vec::new()));
        }
        if let (Ty::TokenSet(sub), Ty::TokenSet(sup)) = (from, to)
            && sub.iter().all(|id| sup.contains(id))
        {
            return Some((Coercion::WidenToken, Vec::new()));
        }
        if let (Ty::Builtin(a), Ty::Builtin(b)) = (from, to)
            && a.is_integer()
            && b.is_integer()
        {
            return Some((Coercion::IntCast(*b), Vec::new()));
        }
        if let Ty::CstRule(rule_idx) = from
            && !matches!(to, Ty::CstRule(_))
            && let Some(rule_id) = self.find_implicit_rule(*rule_idx, to)
        {
            return Some((Coercion::LowerRule { rule_id }, vec![rule_id]));
        }
        if let (Ty::Option(fa), Ty::Option(tb)) = (from, to) {
            let (inner, callees) = self.find_coercion(fa, tb)?;
            return Some((Coercion::MapOption(Box::new(inner)), callees));
        }
        if let (Ty::List(fa), Ty::List(tb)) = (from, to) {
            let (inner, callees) = self.find_coercion(fa, tb)?;
            return Some((Coercion::MapList(Box::new(inner)), callees));
        }
        if let (Ty::Tuple(fa), Ty::Tuple(tb)) = (from, to)
            && fa.len() == tb.len()
        {
            let mut inner_coercions = Vec::with_capacity(fa.len());
            let mut all_callees = Vec::new();
            for (a, b) in fa.iter().zip(tb.iter()) {
                let (c, callees) = self.find_coercion(a, b)?;
                inner_coercions.push(c);
                all_callees.extend(callees);
            }
            return Some((Coercion::MapTuple(inner_coercions), all_callees));
        }
        if let Ty::Option(tb) = to
            && !matches!(from, Ty::Option(_))
        {
            let (inner, callees) = self.find_coercion(from, tb)?;
            return Some((Coercion::WrapSome(Box::new(inner)), callees));
        }
        None
    }

    fn find_implicit_rule(&self, grammar_rule_index: usize, target: &Ty) -> Option<RuleId> {
        let candidates = self.decls.rules_by_grammar.get(&grammar_rule_index)?;
        let exact: Vec<RuleId> = candidates
            .iter()
            .copied()
            .filter(|id| {
                let sig = &self.decls.rule_sigs[id.0];
                sig.params.is_empty() && sig.ret_ty == *target
            })
            .collect();
        if exact.len() == 1 {
            return Some(exact[0]);
        }
        let defaults: Vec<RuleId> = exact
            .into_iter()
            .filter(|id| self.decls.rule_sigs[id.0].is_default)
            .collect();
        if defaults.len() == 1 {
            return Some(defaults[0]);
        }
        None
    }
}

fn plain(ty: Ty, kind: TypedExprKind, span: Span) -> TypedExpr {
    TypedExpr {
        coerced_ty: ty.clone(),
        ty,
        coercion: Coercion::Identity,
        kind,
        span,
    }
}

fn error_expr(span: Span) -> TypedExpr {
    plain(Ty::Error, TypedExprKind::Error, span)
}

fn unwrap_asdl_type_name(ty: &Ty) -> Option<&str> {
    match ty {
        Ty::Asdl(name) => Some(name.as_str()),
        Ty::Option(inner) => unwrap_asdl_type_name(inner),
        _ => None,
    }
}

/// Computes the canonical ASDL elision default for an omitted field, if one exists.
#[must_use]
pub(crate) fn default_for_field(field: &Field, has_span_type: bool) -> Option<DefaultFieldValue> {
    if field.opt {
        Some(DefaultFieldValue::None)
    } else if field.seq {
        Some(DefaultFieldValue::EmptyVec)
    } else if field.ty == "bool" {
        Some(DefaultFieldValue::False)
    } else if has_span_type && field.name.as_deref() == Some("span") && field.ty == "span" {
        Some(DefaultFieldValue::CurrentSpan)
    } else {
        None
    }
}

/// Returns `true` when an expression immediately diverges via `unsupported!(...)`.
#[must_use]
pub(crate) fn is_unsupported_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Unsupported(_) => true,
        Expr::Block(b) => is_unsupported_expr(&b.tail),
        _ => false,
    }
}

fn is_never_refinement(from: &Ty, to: &Ty) -> bool {
    if !from.contains_any_never() || matches!(to, Ty::Error) {
        return false;
    }
    fn matches_with_never(from: &Ty, to: &Ty) -> bool {
        if from == to || matches!(from, Ty::Never) {
            return true;
        }
        match (from, to) {
            (Ty::Option(a), Ty::Option(b)) | (Ty::List(a), Ty::List(b)) => matches_with_never(a, b),
            (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => a
                .iter()
                .zip(b.iter())
                .all(|(x, y)| matches_with_never(x, y)),
            _ => false,
        }
    }
    matches_with_never(from, to)
}

fn retype_never_in_expr(expr: &mut TypedExpr, target: &Ty) -> bool {
    if !is_never_refinement(&expr.coerced_ty, target) {
        return false;
    }
    expr.coerced_ty = target.clone();
    if expr.coercion == Coercion::Identity {
        expr.ty = target.clone();
        match &mut expr.kind {
            TypedExprKind::NoneLit => {}
            TypedExprKind::ListLit(elems) => {
                if let Ty::List(te) = target {
                    for e in elems {
                        retype_never_in_expr(e, te);
                    }
                }
            }
            TypedExprKind::TupleLit(elems) => {
                if let Ty::Tuple(ts) = target
                    && elems.len() == ts.len()
                {
                    for (e, t) in elems.iter_mut().zip(ts.iter()) {
                        retype_never_in_expr(e, t);
                    }
                }
            }
            TypedExprKind::SomeWrap(inner) => {
                if let Ty::Option(ti) = target {
                    retype_never_in_expr(inner, ti);
                }
            }
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                retype_never_in_expr(then_branch, target);
                retype_never_in_expr(else_branch, target);
            }
            TypedExprKind::Match { arms, .. } => {
                for arm in arms {
                    retype_never_in_expr(&mut arm.body, target);
                }
            }
            TypedExprKind::CstMatch { arms, .. } => {
                for arm in arms {
                    retype_never_in_expr(&mut arm.body, target);
                }
            }
            TypedExprKind::Block { tail, .. } => {
                retype_never_in_expr(tail, target);
            }
            TypedExprKind::Binary {
                op: BinOp::Concat,
                left,
                right,
            } => {
                retype_never_in_expr(left, target);
                retype_never_in_expr(right, target);
            }
            TypedExprKind::Binary {
                op: BinOp::Coalesce,
                left,
                right,
            } => {
                retype_never_in_expr(left, &Ty::Option(Box::new(target.clone())));
                retype_never_in_expr(right, target);
            }
            TypedExprKind::OptionMap { body, .. } => {
                if let Ty::Option(ti) = target {
                    retype_never_in_expr(body, ti);
                }
            }
            TypedExprKind::OptionAndThen { body, .. } => {
                retype_never_in_expr(body, target);
            }
            TypedExprKind::MethodCall {
                receiver,
                method: BuiltinMethod::Flatten,
                ..
            } => {
                retype_never_in_expr(receiver, &Ty::Option(Box::new(target.clone())));
            }
            TypedExprKind::MapList { body, .. } => {
                if let Ty::List(te) = target {
                    retype_never_in_expr(body, te);
                }
            }
            TypedExprKind::FlatMapList { body, .. } => {
                retype_never_in_expr(body, target);
            }
            _ => {}
        }
    }
    true
}

/// Checks that no unconstrained container-`Never` type (`!?`, `!*`, etc.) survived into `expr`.
pub(crate) fn check_no_unbound_never(
    expr: &TypedExpr,
    grammar: &crate::schemas::GrammarSchema,
    diags: &mut DiagCollector,
) {
    if expr.coerced_ty.contains_unbound_never() {
        let diag = diags.error(
            "dbt_lower::E141",
            expr.span,
            format!(
                "cannot infer concrete type for expression (inferred `{}`)",
                expr.coerced_ty.display(grammar)
            ),
            "type annotation needed",
        );
        diag.with_help("add a type annotation or bind this expression in a typed context");
        return;
    }
    match &expr.kind {
        TypedExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                check_no_unbound_never(v, grammar, diags);
            }
        }
        TypedExprKind::StructUpdate { base, fields, .. }
        | TypedExprKind::SumAttrUpdate { base, fields, .. } => {
            check_no_unbound_never(base, grammar, diags);
            for (_, v) in fields {
                check_no_unbound_never(v, grammar, diags);
            }
        }
        TypedExprKind::FieldAccess { receiver, .. }
        | TypedExprKind::TupleIndex { receiver, .. } => {
            check_no_unbound_never(receiver, grammar, diags);
        }
        TypedExprKind::ListLit(elems) | TypedExprKind::TupleLit(elems) => {
            for e in elems {
                check_no_unbound_never(e, grammar, diags);
            }
        }
        TypedExprKind::SomeWrap(inner)
        | TypedExprKind::SpanOf { target: inner, .. }
        | TypedExprKind::TokenTypeEq { tok: inner, .. }
        | TypedExprKind::Matches {
            scrutinee: inner, ..
        }
        | TypedExprKind::Unary { operand: inner, .. } => {
            check_no_unbound_never(inner, grammar, diags);
        }
        TypedExprKind::MethodCall { receiver, args, .. } => {
            check_no_unbound_never(receiver, grammar, diags);
            for a in args {
                check_no_unbound_never(a, grammar, diags);
            }
        }
        TypedExprKind::Unsupported { args } => {
            for a in args {
                check_no_unbound_never(a, grammar, diags);
            }
        }
        TypedExprKind::Zip(a, b)
        | TypedExprKind::Binary {
            left: a, right: b, ..
        } => {
            check_no_unbound_never(a, grammar, diags);
            check_no_unbound_never(b, grammar, diags);
        }
        TypedExprKind::FoldLeft {
            init, iter, body, ..
        } => {
            check_no_unbound_never(init, grammar, diags);
            check_no_unbound_never(iter, grammar, diags);
            check_no_unbound_never(body, grammar, diags);
        }
        TypedExprKind::MapList { iter, body, .. }
        | TypedExprKind::FlatMapList { iter, body, .. } => {
            check_no_unbound_never(iter, grammar, diags);
            check_no_unbound_never(body, grammar, diags);
        }
        TypedExprKind::OptionMap { receiver, body, .. }
        | TypedExprKind::OptionAndThen { receiver, body, .. } => {
            check_no_unbound_never(receiver, grammar, diags);
            check_no_unbound_never(body, grammar, diags);
        }
        TypedExprKind::ExternCall { args, .. } | TypedExprKind::LocalFnCall { args, .. } => {
            for a in args {
                check_no_unbound_never(a, grammar, diags);
            }
        }
        TypedExprKind::LowerCall { target, args, .. } => {
            check_no_unbound_never(target, grammar, diags);
            for a in args {
                check_no_unbound_never(a, grammar, diags);
            }
        }
        TypedExprKind::Match {
            scrutinee, arms, ..
        } => {
            check_no_unbound_never(scrutinee, grammar, diags);
            for arm in arms {
                check_no_unbound_never(&arm.body, grammar, diags);
            }
        }
        TypedExprKind::CstMatch {
            scrutinee, arms, ..
        } => {
            check_no_unbound_never(scrutinee, grammar, diags);
            for arm in arms {
                check_no_unbound_never(&arm.body, grammar, diags);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_no_unbound_never(cond, grammar, diags);
            check_no_unbound_never(then_branch, grammar, diags);
            check_no_unbound_never(else_branch, grammar, diags);
        }
        TypedExprKind::Block { stmts, tail } => {
            for (_, v) in stmts {
                // `let` statements already emitted `E141` if `v.coerced_ty.contains_unbound_never()`.
                if !v.coerced_ty.contains_unbound_never() {
                    check_no_unbound_never(v, grammar, diags);
                }
            }
            check_no_unbound_never(tail, grammar, diags);
        }
        TypedExprKind::Var(_)
        | TypedExprKind::NoneLit
        | TypedExprKind::UnitCtor { .. }
        | TypedExprKind::StrLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::CurrentSpan
        | TypedExprKind::Error => {}
    }
}
fn record_raw_cst_leaves(ty: &Ty, out: &mut HashSet<usize>) {
    match ty {
        Ty::CstRule(idx) => {
            out.insert(*idx);
        }
        Ty::Option(inner) | Ty::List(inner) => record_raw_cst_leaves(inner, out),
        Ty::Tuple(elems) => {
            for e in elems {
                record_raw_cst_leaves(e, out);
            }
        }
        _ => {}
    }
}

trait ExprSpanExt {
    fn span_of(&self) -> Span;
}

impl ExprSpanExt for Expr {
    fn span_of(&self) -> Span {
        match self {
            Self::Var(b) => b.span,
            Self::StrLit(b) => b.span,
            Self::IntLit(b) => b.span,
            Self::BoolLit(b) => b.span,
            Self::CurrentSpan(b) => b.span,
            Self::StructLit(b) => b.span,
            Self::ListLit(b) => b.span,
            Self::TupleLit(b) => b.span,
            Self::Call(b) => b.span,
            Self::MethodCall(b) => b.span,
            Self::FieldAccess(b) => b.span,
            Self::TupleIndex(b) => b.span,
            Self::LowerCall(b) => b.span,
            Self::Unsupported(b) => b.span,
            Self::Matches(b) => b.span,
            Self::Binary(b) => b.span,
            Self::Unary(b) => b.span,
            Self::Closure(b) => b.span,
            Self::Match(b) => b.span,
            Self::If(b) => b.span,
            Self::Block(b) => b.span,
        }
    }
}

fn pat_expects_lowered_value(pat: &MatchPat, target_ty: &Ty, schemas: &SchemaEnv) -> bool {
    match pat {
        MatchPat::PatTuple(_)
        | MatchPat::PatStruct(_)
        | MatchPat::PatList(_)
        | MatchPat::PatSome(_)
        | MatchPat::PatBool(_)
        | MatchPat::PatInt(_)
        | MatchPat::PatStr(_) => true,
        MatchPat::PatIdent(id) => {
            if let Ty::Asdl(asdl_name) = target_ty {
                !schemas
                    .asdl
                    .resolve_ctor(id.name.as_str(), Some(asdl_name.as_str()))
                    .is_empty()
            } else {
                false
            }
        }
        MatchPat::PatOr(or) => or
            .alts
            .iter()
            .any(|p| pat_expects_lowered_value(p, target_ty, schemas)),
        MatchPat::PatWildcard(_) | MatchPat::PatCstAlt(_) => false,
    }
}

fn arms_expect_lowered_value(arms: &[MatchArm], target_ty: &Ty, schemas: &SchemaEnv) -> bool {
    let mut saw_value = false;
    for arm in arms {
        for pat in &arm.patterns {
            if matches!(pat, MatchPat::PatCstAlt(_)) {
                return false;
            }
            if pat_expects_lowered_value(pat, target_ty, schemas) {
                saw_value = true;
            }
        }
    }
    saw_value
}

fn some_arms_expect_lowered_value(arms: &[MatchArm], target_ty: &Ty, schemas: &SchemaEnv) -> bool {
    for arm in arms {
        for pat in &arm.patterns {
            if pat_some_expects_lowered_value(pat, target_ty, schemas) {
                return true;
            }
        }
    }
    false
}

fn pat_some_expects_lowered_value(pat: &MatchPat, target_ty: &Ty, schemas: &SchemaEnv) -> bool {
    match pat {
        MatchPat::PatSome(s) => pat_expects_lowered_value(&s.inner, target_ty, schemas),
        MatchPat::PatOr(or) => or
            .alts
            .iter()
            .any(|p| pat_some_expects_lowered_value(p, target_ty, schemas)),
        _ => false,
    }
}

fn tuple_col_arms_expect_lowered_value(
    arms: &[MatchArm],
    col_idx: usize,
    arity: usize,
    target_ty: &Ty,
    is_option: bool,
    schemas: &SchemaEnv,
) -> bool {
    for arm in arms {
        for pat in &arm.patterns {
            if let MatchPat::PatTuple(t) = pat
                && t.elems.len() == arity
            {
                let sub = &t.elems[col_idx];
                if is_option {
                    if pat_some_expects_lowered_value(sub, target_ty, schemas) {
                        return true;
                    }
                } else if pat_expects_lowered_value(sub, target_ty, schemas) {
                    return true;
                }
            }
        }
    }
    false
}
