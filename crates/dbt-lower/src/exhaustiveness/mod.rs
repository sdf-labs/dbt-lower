//! Level-1 rule/alternative totality, Level-2 slot accounting, and Maranget pattern exhaustiveness.

pub mod maranget;

use std::collections::{BTreeSet, HashSet, VecDeque};

use crate::diag::DiagCollector;
use crate::projection::{AltBindingKind, ProjectedCst, format_sym};
use crate::schemas::SchemaEnv;
use crate::sema::ebnf::single_token_alt_ids;
use crate::sema::types::{
    LocalFnId, RuleId, Ty, TypedClosurePat, TypedExpr, TypedExprKind, TypedPat, TypedRule,
    TypedRuleArm, TypedRuleKind, TypedSpec, TypedTokenMapArm, TypedTokenPat,
};

use self::maranget::check_match_matrix;

/// Runs all static exhaustiveness, reachability, and dead-arm checks over `typed`.
pub fn check(
    typed: &TypedSpec,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    diags: &mut DiagCollector,
) {
    let (reachable_rules, reachable_fns) = compute_reachable(typed);

    for &rule_id in &reachable_rules {
        let rule = &typed.rules[rule_id.0];
        check_rule(rule, schemas, projected, diags);
    }
    for &fn_id in &reachable_fns {
        let lf = &typed.local_fns[fn_id.0];
        check_expr_exhaustiveness(&lf.body, schemas, projected, diags);
    }
}

pub(crate) fn compute_reachable(typed: &TypedSpec) -> (Vec<RuleId>, Vec<LocalFnId>) {
    let mut visited_rules = HashSet::new();
    let mut visited_fns = HashSet::new();
    let mut rule_order = Vec::new();
    let mut fn_order = Vec::new();
    let mut rule_queue = VecDeque::new();
    let mut fn_queue = VecDeque::new();

    if typed.entry_rules.is_empty() {
        for r in &typed.rules {
            if visited_rules.insert(r.id) {
                rule_queue.push_back(r.id);
            }
        }
        for lf in &typed.local_fns {
            if visited_fns.insert(lf.id) {
                fn_queue.push_back(lf.id);
            }
        }
    } else {
        for &id in &typed.entry_rules {
            if visited_rules.insert(id) {
                rule_queue.push_back(id);
            }
        }
    }

    while !rule_queue.is_empty() || !fn_queue.is_empty() {
        while let Some(id) = rule_queue.pop_front() {
            rule_order.push(id);
            let rule = &typed.rules[id.0];
            let mut callees: Vec<RuleId> = rule.callees.iter().copied().collect();
            callees.sort_unstable();
            for callee in callees {
                if visited_rules.insert(callee) {
                    rule_queue.push_back(callee);
                }
            }
            let mut local_callees: Vec<LocalFnId> = rule.local_callees.iter().copied().collect();
            local_callees.sort_unstable();
            for fn_id in local_callees {
                if visited_fns.insert(fn_id) {
                    fn_queue.push_back(fn_id);
                }
            }
        }
        while let Some(fn_id) = fn_queue.pop_front() {
            fn_order.push(fn_id);
            let lf = &typed.local_fns[fn_id.0];
            let mut callees: Vec<RuleId> = lf.callees.iter().copied().collect();
            callees.sort_unstable();
            for callee in callees {
                if visited_rules.insert(callee) {
                    rule_queue.push_back(callee);
                }
            }
            let mut local_callees: Vec<LocalFnId> = lf.local_callees.iter().copied().collect();
            local_callees.sort_unstable();
            for child_fn in local_callees {
                if visited_fns.insert(child_fn) {
                    fn_queue.push_back(child_fn);
                }
            }
        }
    }
    (rule_order, fn_order)
}

fn check_rule(
    rule: &TypedRule,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    diags: &mut DiagCollector,
) {
    if matches!(rule.kind, TypedRuleKind::Extern { .. }) {
        return;
    }

    check_projection_determinism(rule, schemas, projected, diags);

    match &rule.kind {
        TypedRuleKind::Extern { .. } | TypedRuleKind::Unwrap { .. } => {}
        TypedRuleKind::Arms { arms } => {
            if !rule.had_arm_alignment_error {
                check_cst_arms(
                    rule.grammar_rule_index,
                    arms,
                    rule.span,
                    &format!("rule `{}`", rule.name),
                    schemas,
                    projected,
                    diags,
                );
            }
            for arm in arms {
                check_expr_exhaustiveness(&arm.body, schemas, projected, diags);
            }
        }
        TypedRuleKind::TokenMap { arms } => {
            check_token_map(rule, arms, schemas, diags);
            for arm in arms {
                check_expr_exhaustiveness(&arm.body, schemas, projected, diags);
            }
        }
    }
}

fn check_projection_determinism(
    rule: &TypedRule,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    diags: &mut DiagCollector,
) {
    let auto = projected.rule(rule.grammar_rule_index);
    if !auto.has_alt_labels && !auto.outer_ambiguities.is_empty() {
        for ambig in &auto.outer_ambiguities {
            let syms: Vec<String> = ambig
                .witness_syms
                .iter()
                .map(|&s| format_sym(s, &schemas.grammar))
                .collect();
            let alts_str: Vec<String> = ambig.alts.iter().map(|a| format!("#{}", a + 1)).collect();
            diags.error(
                "dbt_lower::E205",
                rule.span,
                format!(
                    "alternatives {} of grammar rule `{}` produce identical child sequence `{}`",
                    alts_str.join(", "),
                    auto.rule_name,
                    syms.join(" ")
                ),
                "ambiguous outer alternatives in `children_slice()`",
            );
        }
    }

    if let TypedRuleKind::Arms { arms } = &rule.kind {
        for arm in arms {
            if arm.slots.is_empty() {
                continue;
            }
            for &alt_idx in &arm.matched_alts {
                match &auto.alts[alt_idx].binding_kind {
                    AltBindingKind::InternallyAmbiguous { witness_syms, .. } => {
                        let syms: Vec<String> = witness_syms
                            .iter()
                            .map(|&s| format_sym(s, &schemas.grammar))
                            .collect();
                        diags.error(
                            "dbt_lower::E205",
                            arm.span,
                            format!(
                                "alternative #{} of `{}` has an internally ambiguous binding on `{}`",
                                alt_idx + 1,
                                auto.rule_name,
                                syms.join(" ")
                            ),
                            "internally ambiguous EBNF binding",
                        );
                    }
                    AltBindingKind::UnambiguousNeedsLookahead {
                        fits_u64: false, ..
                    } => {
                        diags.error(
                            "dbt_lower::E205",
                            arm.span,
                            format!(
                                "alternative #{} of `{}` requires lookahead binding with >64 EBNF leaves",
                                alt_idx + 1,
                                auto.rule_name
                            ),
                            "exceeds 64-leaf lookahead limit",
                        );
                    }
                    AltBindingKind::OneUnambiguous
                    | AltBindingKind::UnambiguousNeedsLookahead { fits_u64: true, .. } => {}
                }
            }
        }
    }
}

fn check_cst_arms(
    grammar_rule_index: usize,
    arms: &[TypedRuleArm],
    owner_span: crate::ast::Span,
    owner_label: &str,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    diags: &mut DiagCollector,
) {
    let g4_rule = schemas.grammar.rule(grammar_rule_index);
    let total_alts = g4_rule.alternatives.len();
    let mut covered = BTreeSet::new();

    for arm in arms {
        let mut newly_covered = false;
        for &alt_idx in &arm.matched_alts {
            if covered.insert(alt_idx) {
                newly_covered = true;
            }
        }
        if !newly_covered && !arm.is_catch_all {
            diags.warn(
                "dbt_lower::W201",
                arm.span,
                format!("unreachable arm in {owner_label}: alternative already covered by an earlier arm"),
                "dead arm",
            );
        } else if !newly_covered && arm.is_catch_all {
            diags.warn(
                "dbt_lower::W201",
                arm.span,
                format!("unreachable catch-all arm in {owner_label}: all alternatives are already covered"),
                "dead arm",
            );
        }

        if !matches!(arm.body.kind, TypedExprKind::Unsupported { .. }) {
            check_unused_cst_slots(arm, &schemas.grammar, diags);
        }
    }

    for alt_idx in 0..total_alts {
        if !covered.contains(&alt_idx) {
            let alt = &g4_rule.alternatives[alt_idx];
            let alt_desc = alt.label.as_ref().map_or_else(
                || format!("alternative #{}", alt_idx + 1),
                |l| format!("`#{l}` (alternative #{})", alt_idx + 1),
            );
            let diag = diags.error(
                "dbt_lower::E201",
                owner_span,
                format!(
                    "non-exhaustive {owner_label}: missing {alt_desc} of grammar rule `{}`",
                    g4_rule.name
                ),
                format!("missing {alt_desc}"),
            );
            diag.with_help("add an arm covering this alternative (or mark it `unsupported!(...)`)");
            if let Some(rel) = schemas.grammar.related_span(
                alt.span,
                format!("uncovered {alt_desc} in `{}`", g4_rule.name),
                "missing in lowering",
            ) {
                diag.with_related(rel);
            }
        }
    }
    let _ = projected;
}

fn check_unused_cst_slots(
    arm: &TypedRuleArm,
    grammar: &crate::schemas::GrammarSchema,
    diags: &mut DiagCollector,
) {
    let mut used = HashSet::new();
    collect_used_vars(&arm.body, &mut used);

    if let Some(wb) = &arm.wildcard_binding
        && !wb.starts_with('_')
        && !used.contains(wb)
    {
        let diag = diags.error(
            "dbt_lower::E202",
            arm.span,
            format!("bound token wildcard `{wb}` is never used"),
            "unused token binding",
        );
        diag.with_help("use this binding in the arm body, prefix it with `_`, or replace with `_`");
    }

    for slot in &arm.slots {
        if slot.name.starts_with('_') {
            continue;
        }
        if !used.contains(&slot.name) {
            if contains_cst_rule(&slot.ty) {
                let diag = diags.error(
                    "dbt_lower::E202",
                    slot.span,
                    format!(
                        "bound CST subrule `{}: {}` is never lowered or used",
                        slot.name,
                        slot.ty.display(grammar)
                    ),
                    "unused CST binding",
                );
                diag.with_help(
                    "lower this binding, pass it to an `extern fn`, or explicitly discard it with `_`",
                );
            } else {
                let diag = diags.error(
                    "dbt_lower::E202",
                    slot.span,
                    format!(
                        "bound EBNF element `{}: {}` is never used",
                        slot.name,
                        slot.ty.display(grammar)
                    ),
                    "unused EBNF binding",
                );
                diag.with_help(
                    "use this binding in the arm body, prefix it with `_`, or explicitly discard it with `_`",
                );
            }
        }
    }
}

fn contains_cst_rule(ty: &Ty) -> bool {
    match ty {
        Ty::CstRule(_) => true,
        Ty::Option(inner) | Ty::List(inner) => contains_cst_rule(inner),
        Ty::Tuple(elems) => elems.iter().any(contains_cst_rule),
        _ => false,
    }
}

fn check_token_map(
    rule: &TypedRule,
    arms: &[TypedTokenMapArm],
    schemas: &SchemaEnv,
    diags: &mut DiagCollector,
) {
    let g4_rule = schemas.grammar.rule(rule.grammar_rule_index);
    let mut expected_tokens: Option<BTreeSet<i32>> = Some(BTreeSet::new());
    for alt in &g4_rule.alternatives {
        if let Some(set) = &mut expected_tokens {
            if let Some(ids) = single_token_alt_ids(alt) {
                set.extend(ids);
            } else {
                expected_tokens = None;
            }
        }
    }

    let mut covered_tokens = BTreeSet::new();
    let mut has_wildcard = false;

    for arm in arms {
        let mut arm_useful = false;
        for pat in &arm.patterns {
            match pat {
                TypedTokenPat::Token(id) => {
                    if !has_wildcard && covered_tokens.insert(*id) {
                        arm_useful = true;
                    }
                }
                TypedTokenPat::Any | TypedTokenPat::BindAny(_) => {
                    let all_covered = expected_tokens
                        .as_ref()
                        .is_some_and(|exp| exp.is_subset(&covered_tokens));
                    if !has_wildcard && !all_covered {
                        arm_useful = true;
                    }
                    has_wildcard = true;
                }
            }
        }
        if !arm_useful {
            diags.warn(
                "dbt_lower::W201",
                arm.span,
                format!("unreachable `token_map` arm in rule `{}`", rule.name),
                "dead arm",
            );
        }
    }

    if !has_wildcard {
        match expected_tokens {
            Some(exp) => {
                let missing: Vec<String> = exp
                    .difference(&covered_tokens)
                    .map(|&id| schemas.grammar.token_label(id))
                    .collect();
                if !missing.is_empty() {
                    let diag = diags.error(
                        "dbt_lower::E203",
                        rule.span,
                        format!(
                            "non-exhaustive `token_map` for rule `{}`: missing token(s) `{}`",
                            rule.name,
                            missing.join("`, `")
                        ),
                        format!("missing {}", missing.join(", ")),
                    );
                    if let Some(rel) = schemas.grammar.related_span(
                        g4_rule.span,
                        format!("grammar rule `{}` defined here", g4_rule.name),
                        "expected tokens",
                    ) {
                        diag.with_related(rel);
                    }
                }
            }
            None => {
                diags.error(
                    "dbt_lower::E203",
                    rule.span,
                    format!(
                        "non-exhaustive `token_map` for open-token rule `{}`: add a `_` or `tok @ _` wildcard arm",
                        rule.name
                    ),
                    "missing wildcard arm",
                );
            }
        }
    }
}

fn check_expr_exhaustiveness(
    expr: &TypedExpr,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
    diags: &mut DiagCollector,
) {
    match &expr.kind {
        TypedExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                check_expr_exhaustiveness(v, schemas, projected, diags);
            }
        }
        TypedExprKind::StructUpdate { base, fields, .. }
        | TypedExprKind::SumAttrUpdate { base, fields, .. } => {
            check_expr_exhaustiveness(base, schemas, projected, diags);
            for (_, v) in fields {
                check_expr_exhaustiveness(v, schemas, projected, diags);
            }
        }
        TypedExprKind::FieldAccess { receiver, .. }
        | TypedExprKind::TupleIndex { receiver, .. } => {
            check_expr_exhaustiveness(receiver, schemas, projected, diags);
        }
        TypedExprKind::ListLit(elems) | TypedExprKind::TupleLit(elems) => {
            for e in elems {
                check_expr_exhaustiveness(e, schemas, projected, diags);
            }
        }
        TypedExprKind::SomeWrap(inner)
        | TypedExprKind::SpanOf { target: inner, .. }
        | TypedExprKind::Unary { operand: inner, .. }
        | TypedExprKind::Matches {
            scrutinee: inner, ..
        } => {
            check_expr_exhaustiveness(inner, schemas, projected, diags);
        }
        TypedExprKind::Zip(a, b)
        | TypedExprKind::Binary {
            left: a, right: b, ..
        } => {
            check_expr_exhaustiveness(a, schemas, projected, diags);
            check_expr_exhaustiveness(b, schemas, projected, diags);
        }
        TypedExprKind::FoldLeft {
            init,
            iter,
            acc_pat,
            item_pat,
            body,
        } => {
            check_expr_exhaustiveness(init, schemas, projected, diags);
            check_expr_exhaustiveness(iter, schemas, projected, diags);
            check_unused_closure_pat(acc_pat, body, diags);
            check_unused_closure_pat(item_pat, body, diags);
            check_expr_exhaustiveness(body, schemas, projected, diags);
        }
        TypedExprKind::MapList {
            iter,
            item_pat,
            body,
        }
        | TypedExprKind::FlatMapList {
            iter,
            item_pat,
            body,
        } => {
            check_expr_exhaustiveness(iter, schemas, projected, diags);
            check_unused_closure_pat(item_pat, body, diags);
            check_expr_exhaustiveness(body, schemas, projected, diags);
        }
        TypedExprKind::OptionMap {
            receiver,
            param_pat,
            body,
        }
        | TypedExprKind::OptionAndThen {
            receiver,
            param_pat,
            body,
        } => {
            check_expr_exhaustiveness(receiver, schemas, projected, diags);
            check_unused_closure_pat(param_pat, body, diags);
            check_expr_exhaustiveness(body, schemas, projected, diags);
        }
        TypedExprKind::ExternCall { args, .. }
        | TypedExprKind::LocalFnCall { args, .. }
        | TypedExprKind::Unsupported { args } => {
            for a in args {
                check_expr_exhaustiveness(a, schemas, projected, diags);
            }
        }
        TypedExprKind::MethodCall { receiver, args, .. } => {
            check_expr_exhaustiveness(receiver, schemas, projected, diags);
            for a in args {
                check_expr_exhaustiveness(a, schemas, projected, diags);
            }
        }
        TypedExprKind::LowerCall { target, args, .. } => {
            check_expr_exhaustiveness(target, schemas, projected, diags);
            for a in args {
                check_expr_exhaustiveness(a, schemas, projected, diags);
            }
        }
        TypedExprKind::Match {
            scrutinee,
            arms,
            uninhabited,
        } => {
            check_expr_exhaustiveness(scrutinee, schemas, projected, diags);
            let arm_pats: Vec<Vec<_>> = arms.iter().map(|a| a.patterns.clone()).collect();
            let (dead_arms, witness) =
                check_match_matrix(&scrutinee.coerced_ty, &arm_pats, uninhabited, schemas);

            for dead_idx in dead_arms {
                diags.warn(
                    "dbt_lower::W202",
                    arms[dead_idx].span,
                    "unreachable match arm: pattern is already covered by previous arms",
                    "dead arm",
                );
            }
            if let Some(w) = witness {
                let formatted = w.format(schemas);
                diags.error(
                    "dbt_lower::E204",
                    expr.span,
                    format!("non-exhaustive `match`: pattern `{formatted}` not covered"),
                    format!("missing `{formatted}`"),
                );
            }
            for arm in arms {
                if let Some(first_pat) = arm.patterns.first() {
                    check_unused_match_pat(first_pat, &arm.body, diags);
                }
                check_expr_exhaustiveness(&arm.body, schemas, projected, diags);
            }
        }
        TypedExprKind::CstMatch {
            scrutinee,
            grammar_rule_index,
            arms,
        } => {
            check_expr_exhaustiveness(scrutinee, schemas, projected, diags);
            let gname = &schemas.grammar.rule(*grammar_rule_index).name;
            check_cst_arms(
                *grammar_rule_index,
                arms,
                expr.span,
                &format!("inline `match` on `@{gname}`"),
                schemas,
                projected,
                diags,
            );
            for arm in arms {
                check_expr_exhaustiveness(&arm.body, schemas, projected, diags);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_expr_exhaustiveness(cond, schemas, projected, diags);
            check_expr_exhaustiveness(then_branch, schemas, projected, diags);
            check_expr_exhaustiveness(else_branch, schemas, projected, diags);
        }
        TypedExprKind::Block { stmts, tail } => {
            for (i, (pat, v)) in stmts.iter().enumerate() {
                check_expr_exhaustiveness(v, schemas, projected, diags);
                check_unused_let_pat(pat, &stmts[i + 1..], tail, diags);
            }
            check_expr_exhaustiveness(tail, schemas, projected, diags);
        }
        TypedExprKind::TokenTypeEq { tok, .. } => {
            check_expr_exhaustiveness(tok, schemas, projected, diags);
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

fn collect_used_vars(expr: &TypedExpr, out: &mut HashSet<String>) {
    let empty = HashSet::new();
    collect_used_vars_scoped(expr, &empty, out);
}

fn collect_used_vars_scoped(
    expr: &TypedExpr,
    shadowed: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    match &expr.kind {
        TypedExprKind::Var(name) => {
            if !shadowed.contains(name) {
                out.insert(name.clone());
            }
        }
        TypedExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_used_vars_scoped(v, shadowed, out);
            }
        }
        TypedExprKind::StructUpdate { base, fields, .. }
        | TypedExprKind::SumAttrUpdate { base, fields, .. } => {
            collect_used_vars_scoped(base, shadowed, out);
            for (_, v) in fields {
                collect_used_vars_scoped(v, shadowed, out);
            }
        }
        TypedExprKind::FieldAccess { receiver, .. }
        | TypedExprKind::TupleIndex { receiver, .. } => {
            collect_used_vars_scoped(receiver, shadowed, out);
        }
        TypedExprKind::ListLit(es) | TypedExprKind::TupleLit(es) => {
            for e in es {
                collect_used_vars_scoped(e, shadowed, out);
            }
        }
        TypedExprKind::SomeWrap(e)
        | TypedExprKind::SpanOf { target: e, .. }
        | TypedExprKind::Unary { operand: e, .. }
        | TypedExprKind::Matches { scrutinee: e, .. }
        | TypedExprKind::TokenTypeEq { tok: e, .. } => {
            collect_used_vars_scoped(e, shadowed, out);
        }
        TypedExprKind::Zip(a, b)
        | TypedExprKind::Binary {
            left: a, right: b, ..
        } => {
            collect_used_vars_scoped(a, shadowed, out);
            collect_used_vars_scoped(b, shadowed, out);
        }
        TypedExprKind::FoldLeft {
            init,
            iter,
            acc_pat,
            item_pat,
            body,
        } => {
            collect_used_vars_scoped(init, shadowed, out);
            collect_used_vars_scoped(iter, shadowed, out);
            let mut inner = shadowed.clone();
            collect_closure_pat_names(acc_pat, &mut inner);
            collect_closure_pat_names(item_pat, &mut inner);
            collect_used_vars_scoped(body, &inner, out);
        }
        TypedExprKind::MapList {
            iter,
            item_pat,
            body,
        }
        | TypedExprKind::FlatMapList {
            iter,
            item_pat,
            body,
        } => {
            collect_used_vars_scoped(iter, shadowed, out);
            let mut inner = shadowed.clone();
            collect_closure_pat_names(item_pat, &mut inner);
            collect_used_vars_scoped(body, &inner, out);
        }
        TypedExprKind::OptionMap {
            receiver,
            param_pat,
            body,
        }
        | TypedExprKind::OptionAndThen {
            receiver,
            param_pat,
            body,
        } => {
            collect_used_vars_scoped(receiver, shadowed, out);
            let mut inner = shadowed.clone();
            collect_closure_pat_names(param_pat, &mut inner);
            collect_used_vars_scoped(body, &inner, out);
        }
        TypedExprKind::ExternCall { args, .. }
        | TypedExprKind::LocalFnCall { args, .. }
        | TypedExprKind::Unsupported { args } => {
            for a in args {
                collect_used_vars_scoped(a, shadowed, out);
            }
        }
        TypedExprKind::MethodCall { receiver, args, .. } => {
            collect_used_vars_scoped(receiver, shadowed, out);
            for a in args {
                collect_used_vars_scoped(a, shadowed, out);
            }
        }
        TypedExprKind::LowerCall { target, args, .. } => {
            collect_used_vars_scoped(target, shadowed, out);
            for a in args {
                collect_used_vars_scoped(a, shadowed, out);
            }
        }
        TypedExprKind::Match {
            scrutinee, arms, ..
        } => {
            collect_used_vars_scoped(scrutinee, shadowed, out);
            for arm in arms {
                let mut inner = shadowed.clone();
                for pat in &arm.patterns {
                    collect_typed_pat_names(pat, &mut inner);
                }
                collect_used_vars_scoped(&arm.body, &inner, out);
            }
        }
        TypedExprKind::CstMatch {
            scrutinee, arms, ..
        } => {
            collect_used_vars_scoped(scrutinee, shadowed, out);
            for arm in arms {
                let mut inner = shadowed.clone();
                if let Some(wb) = &arm.wildcard_binding {
                    inner.insert(wb.clone());
                }
                for slot in &arm.slots {
                    inner.insert(slot.name.clone());
                }
                collect_used_vars_scoped(&arm.body, &inner, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_used_vars_scoped(cond, shadowed, out);
            collect_used_vars_scoped(then_branch, shadowed, out);
            collect_used_vars_scoped(else_branch, shadowed, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            let mut inner = shadowed.clone();
            for (pat, v) in stmts {
                collect_used_vars_scoped(v, &inner, out);
                collect_closure_pat_names(pat, &mut inner);
            }
            collect_used_vars_scoped(tail, &inner, out);
        }
        TypedExprKind::NoneLit
        | TypedExprKind::UnitCtor { .. }
        | TypedExprKind::StrLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::CurrentSpan
        | TypedExprKind::Error => {}
    }
}

fn collect_closure_pat_names(pat: &TypedClosurePat, out: &mut HashSet<String>) {
    match pat {
        TypedClosurePat::Wildcard => {}
        TypedClosurePat::Ident(name, _, _) => {
            out.insert(name.clone());
        }
        TypedClosurePat::Tuple(elems) => {
            for e in elems {
                collect_closure_pat_names(e, out);
            }
        }
    }
}

fn collect_closure_pat_spans(pat: &TypedClosurePat, out: &mut Vec<(String, crate::ast::Span)>) {
    match pat {
        TypedClosurePat::Wildcard => {}
        TypedClosurePat::Ident(name, _, span) => out.push((name.clone(), *span)),
        TypedClosurePat::Tuple(elems) => {
            for e in elems {
                collect_closure_pat_spans(e, out);
            }
        }
    }
}

fn collect_typed_pat_spans(pat: &TypedPat, out: &mut Vec<(String, crate::ast::Span)>) {
    match pat {
        TypedPat::Bind { name, span, .. } => out.push((name.clone(), *span)),
        TypedPat::Some(inner) => collect_typed_pat_spans(inner, out),
        TypedPat::Tuple(elems) | TypedPat::List(elems) => {
            for e in elems {
                collect_typed_pat_spans(e, out);
            }
        }
        TypedPat::AsdlCtor { fields, .. } => {
            for (_, p) in fields {
                collect_typed_pat_spans(p, out);
            }
        }
        TypedPat::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_typed_pat_spans(first, out);
            }
        }
        _ => {}
    }
}

fn check_unused_closure_pat(pat: &TypedClosurePat, body: &TypedExpr, diags: &mut DiagCollector) {
    let mut binds = Vec::new();
    collect_closure_pat_spans(pat, &mut binds);
    if binds.is_empty() {
        return;
    }
    let mut used = HashSet::new();
    collect_used_vars(body, &mut used);
    for (name, span) in binds {
        if !name.starts_with('_') && !used.contains(&name) {
            diags.warn(
                "dbt_lower::W203",
                span,
                format!("unused closure parameter `{name}`"),
                "unused binding; prefix with `_` to silence",
            );
        }
    }
}

fn check_unused_match_pat(pat: &TypedPat, body: &TypedExpr, diags: &mut DiagCollector) {
    let mut binds = Vec::new();
    collect_typed_pat_spans(pat, &mut binds);
    if binds.is_empty() {
        return;
    }
    let mut used = HashSet::new();
    collect_used_vars(body, &mut used);
    for (name, span) in binds {
        if !name.starts_with('_') && !used.contains(&name) {
            diags.warn(
                "dbt_lower::W203",
                span,
                format!("unused pattern binding `{name}`"),
                "unused binding; prefix with `_` to silence",
            );
        }
    }
}

fn check_unused_let_pat(
    pat: &TypedClosurePat,
    rest_stmts: &[(TypedClosurePat, TypedExpr)],
    tail: &TypedExpr,
    diags: &mut DiagCollector,
) {
    let mut binds = Vec::new();
    collect_closure_pat_spans(pat, &mut binds);
    if binds.is_empty() {
        return;
    }
    let mut shadowed = HashSet::new();
    let mut used = HashSet::new();
    for (next_pat, next_val) in rest_stmts {
        collect_used_vars_scoped(next_val, &shadowed, &mut used);
        collect_closure_pat_names(next_pat, &mut shadowed);
    }
    collect_used_vars_scoped(tail, &shadowed, &mut used);
    for (name, span) in binds {
        if !name.starts_with('_') && !used.contains(&name) {
            diags.warn(
                "dbt_lower::W203",
                span,
                format!("unused `let` binding `{name}`"),
                "unused binding; prefix with `_` to silence",
            );
        }
    }
}

fn collect_typed_pat_names(pat: &TypedPat, out: &mut HashSet<String>) {
    match pat {
        TypedPat::Bind { name, .. } => {
            out.insert(name.clone());
        }
        TypedPat::Some(inner) => collect_typed_pat_names(inner, out),
        TypedPat::Tuple(elems) | TypedPat::List(elems) => {
            for e in elems {
                collect_typed_pat_names(e, out);
            }
        }
        TypedPat::AsdlCtor { fields, .. } => {
            for (_, p) in fields {
                collect_typed_pat_names(p, out);
            }
        }
        TypedPat::Or(alts) => {
            if let Some(first) = alts.first() {
                collect_typed_pat_names(first, out);
            }
        }
        TypedPat::Wildcard
        | TypedPat::None
        | TypedPat::Token(_)
        | TypedPat::Bool(_)
        | TypedPat::Int(_)
        | TypedPat::Str(_)
        | TypedPat::Error => {}
    }
}
