//! Lowering intermediate representation (`LowerIr`) bridging `sema` + `projection` to `emit_rust`.

use std::collections::HashMap;

use crate::projection::{
    AltBindingKind, CompiledRuleAutomaton, OneUnambiguousTable, ProjectedCst, SymClass,
    U64LookaheadTables,
};
use crate::schemas::SchemaEnv;
use crate::sema::types::{
    BoundSlot, RuleId, Ty, TypedExpr, TypedExternFn, TypedLocalFn, TypedRule, TypedRuleArm,
    TypedRuleKind, TypedSpec, TypedTokenMapArm, UnwrapAlt,
};

/// Lowered IR for one `.lower` specification ready for target code emission.
#[derive(Debug)]
pub struct LowerIr<'a> {
    /// Spec name (used for `<Name>LoweringContext`).
    pub spec_name: String,
    /// Target ASDL module name.
    pub asdl_module: String,
    /// Whether any rule or `extern fn` is fallible.
    pub any_fallible: bool,
    /// Whether the ASDL schema defines `span`.
    pub has_span_type: bool,
    /// Declared `extern fn`s.
    pub extern_fns: &'a [TypedExternFn],
    /// Declared private `fn` helpers.
    pub local_fns: &'a [TypedLocalFn],
    /// Generated Rust function name for each [`RuleId`].
    pub rule_fn_names: Vec<String>,
    /// Lowered rules in declaration order.
    pub rules: Vec<IrRule<'a>>,
}

/// One lowered rule function in [`LowerIr`].
#[derive(Debug)]
pub struct IrRule<'a> {
    /// Rule ID.
    pub id: RuleId,
    /// Emitted Rust function name (for example `lower_root`).
    pub fn_name: String,
    /// Grammar rule index.
    pub grammar_rule_index: usize,
    /// Whether this rule is marked `entry`.
    pub is_entry: bool,
    /// Extra inherited parameters.
    pub params: &'a [(String, Ty)],
    /// Semantic return type (without `Result<_, Self::Error>` wrapper).
    pub ret_ty: &'a Ty,
    /// Whether the emitted function returns `Result<T, Self::Error>`.
    pub fallible: bool,
    /// Lowered body strategy.
    pub body: IrRuleBody<'a>,
}

/// Lowered implementation body of one rule.
#[derive(Debug)]
pub enum IrRuleBody<'a> {
    /// Delegates to `<Name>LoweringContext::<fn_name>`.
    Extern {
        /// Context parameter name.
        ctx_param: &'a str,
    },
    /// Pure-token `token_map` dispatch.
    TokenMap {
        /// Arms in authored order.
        arms: &'a [TypedTokenMapArm],
    },
    /// Multi-arm `unwrap rule` delegation.
    Unwrap {
        /// Dispatch strategy across alternatives.
        dispatch: IrOuterDispatch,
        /// Per-alternative delegation plans.
        delegations: Vec<IrUnwrapDelegation>,
    },
    /// General CST rule with pattern arms.
    Arms {
        /// Dispatch strategy across alternatives.
        dispatch: IrOuterDispatch,
        /// Lowered arms.
        arms: Vec<IrArm<'a>>,
    },
}

/// Strategy for selecting the active outer alternative of a grammar rule.
#[derive(Debug)]
pub enum IrOuterDispatch {
    /// Rule has a single outer alternative (no dispatch needed).
    SingleAlt,
    /// Rule uses `@alt` `#altLabel` enum variants on `<Rule>ContextAll`.
    AltEnum {
        /// `(alt_index, rust_variant_name)` pairs.
        variants: Vec<(usize, String)>,
    },
    /// Rule uses `@plain` context and dispatches via the projected child-slice DFA.
    ChildDfa {
        /// Equivalence classes in the rule alphabet.
        alphabet: Vec<SymClass>,
        /// DFA transition table: `states[state][sym_idx] = Option<next_state>`.
        transitions: Vec<Vec<Option<usize>>>,
        /// Accepting alternative index per DFA state (`None` if non-accepting).
        accepting: Vec<Option<usize>>,
    },
}

/// Delegation plan for one alternative inside an `unwrap rule`.
#[derive(Debug)]
pub struct IrUnwrapDelegation {
    /// Alternative index.
    pub alt_index: usize,
    /// Child rule index to downcast to.
    pub child_rule_index: usize,
    /// Target lowering rule ID.
    pub callee_rule_id: RuleId,
    /// Cursor plan locating `child_leaf_pos` inside `children_slice()`.
    pub cursor: IrCursorPlan,
    /// Leaf position of the delegated child.
    pub child_leaf_pos: usize,
}

/// Lowered arm inside a rule or inline CST `match`.
#[derive(Debug)]
pub struct IrArm<'a> {
    /// Grammar alternative indices routed to this arm.
    pub matched_alts: &'a [usize],
    /// Whether this arm binds a single token via `tok @ _` or `_`.
    pub is_token_wildcard: bool,
    /// Optional token binding name for `tok @ _`.
    pub wildcard_binding: Option<&'a str>,
    /// Whether this arm is a catch-all arm.
    pub is_catch_all: bool,
    /// EBNF variable bindings.
    pub slots: &'a [BoundSlot],
    /// Cursor plan per matched alternative (aligned with `matched_alts` when `!slots.is_empty()`).
    pub cursors: Vec<(usize, IrCursorPlan)>,
    /// Typed RHS body expression.
    pub body: &'a TypedExpr,
}

/// Strategy for assigning child nodes to Glushkov leaf positions within one alternative.
#[derive(Debug)]
pub enum IrCursorPlan {
    /// No bindings need child-slice traversal.
    None,
    /// Every element has `Quantifier::One` and leaves map 1:1 to child indices `0..n`.
    DirectIndex,
    /// 1-unambiguous Glushkov NFA: single-pass deterministic state table.
    SinglePass {
        /// Number of leaves (START state index).
        n_leaves: usize,
        /// Deterministic transition table.
        table: OneUnambiguousTable,
    },
    /// Finite-lookahead Glushkov NFA (`<= 64` leaves): two-pass `u64` bitmask trace.
    U64Lookahead {
        /// Bitmask tables.
        tables: U64LookaheadTables,
    },
}

/// Builds [`LowerIr`] from a checked [`TypedSpec`], [`SchemaEnv`], and [`ProjectedCst`].
#[must_use]
pub fn build_ir<'a>(
    typed: &'a TypedSpec,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
) -> LowerIr<'a> {
    let mut name_counts: HashMap<&str, usize> = HashMap::new();
    for r in &typed.rules {
        *name_counts.entry(r.name.as_str()).or_insert(0) += 1;
    }

    let mut seen_counts: HashMap<&str, usize> = HashMap::new();
    let rule_fn_names: Vec<String> = typed
        .rules
        .iter()
        .map(|r| {
            let total = name_counts[r.name.as_str()];
            let occ = seen_counts.entry(r.name.as_str()).or_insert(0);
            let idx = *occ;
            *occ += 1;
            if total == 1 {
                format!("lower_{}", r.name)
            } else {
                format!("lower_{}_{}", r.name, idx)
            }
        })
        .collect();

    let rules = typed
        .rules
        .iter()
        .map(|r| lower_rule(r, &rule_fn_names[r.id.0], schemas, projected))
        .collect();

    LowerIr {
        spec_name: typed.name.clone(),
        asdl_module: typed.asdl_module.clone(),
        any_fallible: typed.any_fallible,
        has_span_type: schemas.asdl.has_span_type,
        extern_fns: &typed.extern_fns,
        local_fns: &typed.local_fns,
        rule_fn_names,
        rules,
    }
}

fn lower_rule<'a>(
    rule: &'a TypedRule,
    fn_name: &str,
    schemas: &SchemaEnv,
    projected: &ProjectedCst,
) -> IrRule<'a> {
    let auto = projected.rule(rule.grammar_rule_index);
    let body = match &rule.kind {
        TypedRuleKind::Extern { ctx_param, .. } => IrRuleBody::Extern { ctx_param },
        TypedRuleKind::TokenMap { arms } => IrRuleBody::TokenMap { arms },
        TypedRuleKind::Unwrap { delegations } => {
            let dispatch = build_outer_dispatch(auto, schemas);
            let ir_delegs = delegations
                .iter()
                .map(|d| lower_unwrap_deleg(d, auto))
                .collect();
            IrRuleBody::Unwrap {
                dispatch,
                delegations: ir_delegs,
            }
        }
        TypedRuleKind::Arms { arms } => {
            let dispatch = build_outer_dispatch(auto, schemas);
            let ir_arms = arms.iter().map(|a| lower_arm(a, auto)).collect();
            IrRuleBody::Arms {
                dispatch,
                arms: ir_arms,
            }
        }
    };

    IrRule {
        id: rule.id,
        fn_name: fn_name.to_owned(),
        grammar_rule_index: rule.grammar_rule_index,
        is_entry: rule.is_entry,
        params: &rule.params,
        ret_ty: &rule.ret_ty,
        fallible: rule.fallible,
        body,
    }
}

fn lower_unwrap_deleg(d: &UnwrapAlt, auto: &CompiledRuleAutomaton) -> IrUnwrapDelegation {
    let cursor = build_cursor_plan(auto, d.alt_index, true);
    IrUnwrapDelegation {
        alt_index: d.alt_index,
        child_rule_index: d.child_rule_index,
        callee_rule_id: d.callee_rule_id,
        cursor,
        child_leaf_pos: d.child_leaf_pos,
    }
}

/// Lowers one CST rule arm (shared by top-level rules and inline `CstMatch`).
#[must_use]
pub(crate) fn lower_arm<'a>(arm: &'a TypedRuleArm, auto: &CompiledRuleAutomaton) -> IrArm<'a> {
    let need_cursor = !arm.slots.is_empty();
    let cursors = if need_cursor {
        arm.matched_alts
            .iter()
            .map(|&alt_idx| (alt_idx, build_cursor_plan(auto, alt_idx, true)))
            .collect()
    } else {
        Vec::new()
    };

    IrArm {
        matched_alts: &arm.matched_alts,
        is_token_wildcard: arm.is_token_wildcard,
        wildcard_binding: arm.wildcard_binding.as_deref(),
        is_catch_all: arm.is_catch_all,
        slots: &arm.slots,
        cursors,
        body: &arm.body,
    }
}

/// Computes the outer-alternative dispatch strategy for a grammar rule.
#[must_use]
pub(crate) fn build_outer_dispatch(
    auto: &CompiledRuleAutomaton,
    schemas: &SchemaEnv,
) -> IrOuterDispatch {
    if auto.alts.len() == 1 {
        return IrOuterDispatch::SingleAlt;
    }

    if auto.has_alt_labels {
        let mut variants = Vec::with_capacity(auto.alts.len());
        let mut all_distinct_labeled = true;
        let mut seen_variants = std::collections::HashSet::new();
        for alt in &auto.alts {
            if let Some(label) = &alt.alt_label
                && let Some(variant) = schemas.grammar.alt_variant_name(auto.rule_index, label)
                && seen_variants.insert(variant)
            {
                variants.push((alt.alt_index, variant.to_owned()));
            } else {
                all_distinct_labeled = false;
                break;
            }
        }
        if all_distinct_labeled {
            return IrOuterDispatch::AltEnum { variants };
        }
    }

    let transitions = auto
        .dfa_states
        .iter()
        .map(|s| s.transitions.clone())
        .collect();
    let accepting = auto
        .dfa_states
        .iter()
        .map(|s| s.accepting_alts.first().copied())
        .collect();
    IrOuterDispatch::ChildDfa {
        alphabet: auto.alphabet.symbols.clone(),
        transitions,
        accepting,
    }
}

/// Selects the cursor plan for one alternative inside `auto`.
#[must_use]
pub(crate) fn build_cursor_plan(
    auto: &CompiledRuleAutomaton,
    alt_index: usize,
    need_bindings: bool,
) -> IrCursorPlan {
    if !need_bindings {
        return IrCursorPlan::None;
    }
    let alt = &auto.alts[alt_index];
    let nfa = &alt.nfa;
    if is_direct_linear_nfa(nfa) {
        return IrCursorPlan::DirectIndex;
    }
    match &alt.binding_kind {
        AltBindingKind::OneUnambiguous => {
            if let Some(table) = nfa.one_unambiguous_table() {
                IrCursorPlan::SinglePass {
                    n_leaves: nfa.leaves.len(),
                    table,
                }
            } else if let Some(tables) = nfa.u64_lookahead_tables() {
                IrCursorPlan::U64Lookahead { tables }
            } else {
                IrCursorPlan::None
            }
        }
        AltBindingKind::UnambiguousNeedsLookahead { .. }
        | AltBindingKind::InternallyAmbiguous { .. } => {
            if let Some(tables) = nfa.u64_lookahead_tables() {
                IrCursorPlan::U64Lookahead { tables }
            } else {
                IrCursorPlan::None
            }
        }
    }
}

fn is_direct_linear_nfa(nfa: &crate::projection::GlushkovNfa) -> bool {
    let n = nfa.leaves.len();
    if n == 0 || nfa.nullable {
        return false;
    }
    if nfa.first != vec![0] || nfa.last != vec![n - 1] {
        return false;
    }
    for (u, outs) in nfa.follow.iter().enumerate().take(n) {
        let expected: Vec<usize> = if u + 1 < n { vec![u + 1] } else { Vec::new() };
        if *outs != expected {
            return false;
        }
    }
    true
}
