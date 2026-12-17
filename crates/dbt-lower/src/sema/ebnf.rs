//! EBNF pattern alignment against `.g4` alternatives and Level-2 element accounting.

use std::collections::{BTreeSet, HashMap};

use dbt_antlr_codegen::inspect::{
    Alternative, Element, ElementKind, ParserRule, Quantifier as G4Quant, SourceSpan as G4Span,
};

use crate::ast::owned::{EbnfAtom, EbnfElem};
use crate::ast::{BindKind, Quantifier as AstQuant, Span};
use crate::diag::DiagCollector;
use crate::projection::{CompiledRuleAutomaton, ElemLeafRange};
use crate::schemas::{GrammarSchema, TOKEN_EOF};

use super::types::{BoundSlot, SlotCapture, Ty};

/// Result of aligning one `.lower` arm pattern against a `.g4` rule.
#[derive(Debug)]
pub(crate) struct AlignedArm {
    pub(crate) matched_alts: Vec<usize>,
    pub(crate) is_token_wildcard: bool,
    pub(crate) wildcard_binding: Option<String>,
    pub(crate) is_catch_all: bool,
    pub(crate) slots: Vec<BoundSlot>,
}

/// Checks whether a `.g4` alternative matches a single terminal token or token set.
#[must_use]
pub(crate) fn is_single_token_alt(alt: &Alternative) -> bool {
    let sig: Vec<&Element> = alt
        .elements
        .iter()
        .filter(|e| !is_transparent(&e.kind))
        .collect();
    if sig.len() != 1 || sig[0].quantifier != G4Quant::One {
        return false;
    }
    match &sig[0].kind {
        ElementKind::Terminal(_) | ElementKind::Wildcard | ElementKind::Set { .. } => true,
        ElementKind::Block(b) => b.alternatives.iter().all(is_single_token_alt),
        _ => false,
    }
}

/// Collects all explicit token type IDs accepted by a single-token alternative, or `None` if open (`~` or `.`).
#[must_use]
pub(crate) fn single_token_alt_ids(alt: &Alternative) -> Option<Vec<i32>> {
    let sig: Vec<&Element> = alt
        .elements
        .iter()
        .filter(|e| !is_transparent(&e.kind))
        .collect();
    if sig.len() != 1 || sig[0].quantifier != G4Quant::One {
        return None;
    }
    match &sig[0].kind {
        ElementKind::Terminal(t) => Some(vec![t.token_type]),
        ElementKind::Set {
            inverted: false,
            tokens,
        } => Some(tokens.iter().map(|t| t.token.token_type).collect()),
        ElementKind::Block(b) => {
            let mut out = Vec::new();
            for sub in &b.alternatives {
                out.extend(single_token_alt_ids(sub)?);
            }
            Some(out)
        }
        _ => None,
    }
}

fn is_transparent(kind: &ElementKind) -> bool {
    matches!(
        kind,
        ElementKind::Action | ElementKind::Predicate | ElementKind::Epsilon
    )
}

fn quants_match(ast_q: AstQuant, g4_q: G4Quant) -> bool {
    matches!(
        (ast_q, g4_q),
        (AstQuant::One, G4Quant::One)
            | (AstQuant::Optional, G4Quant::Optional { .. })
            | (AstQuant::ZeroOrMore, G4Quant::ZeroOrMore { .. })
            | (AstQuant::OneOrMore, G4Quant::OneOrMore { .. })
    )
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ContextCard {
    One,
    Optional,
    List,
}

impl ContextCard {
    fn combine(self, q: G4Quant) -> Self {
        match (self, q) {
            (Self::List, _) | (_, G4Quant::ZeroOrMore { .. } | G4Quant::OneOrMore { .. }) => {
                Self::List
            }
            (Self::Optional, _) | (_, G4Quant::Optional { .. }) => Self::Optional,
            (Self::One, G4Quant::One) => Self::One,
        }
    }
}

#[derive(Clone, Debug)]
struct RawBind {
    name: String,
    span: Span,
    kind: RawBindKind,
    card: ContextCard,
    explicit_list: bool,
    leaves: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum RawBindKind {
    Rule(usize),
    Token,
    TokenSet(Vec<i32>),
    PresenceGroup,
}

#[derive(Clone, Debug)]
struct UnaccountedElem {
    description: String,
    g4_span: G4Span,
    pat_span: Span,
}

#[derive(Debug)]
enum AlignMismatch {
    ExtraPatElem {
        pat_span: Span,
    },
    MissingG4Elem {
        g4_elem_desc: String,
        g4_span: G4Span,
    },
    MismatchAt {
        pat_span: Span,
        g4_elem_desc: String,
        g4_span: G4Span,
        reason: String,
    },
}

#[derive(Clone)]
struct AlignOk {
    binds: Vec<RawBind>,
    unaccounted: Vec<UnaccountedElem>,
}
fn active_binding(pe: &EbnfElem) -> Option<dbt_asdl::Identifier> {
    pe.binding.filter(|id| id.as_str() != "_")
}

fn describe_g4_block_tokens(tokens: &BTreeSet<i32>, grammar: &GrammarSchema) -> String {
    let names: Vec<String> = tokens.iter().map(|&id| grammar.token_label(id)).collect();
    format!("({})", names.join(" | "))
}

/// Aligns one `.lower` rule arm (or inline CST `match` arm) against `rule`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn align_rule_arm(
    rule: &ParserRule,
    auto: &CompiledRuleAutomaton,
    alt_label: Option<&str>,
    pattern: &[EbnfElem],
    arm_span: Span,
    body_is_unsupported: bool,
    already_covered: &BTreeSet<usize>,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) -> Option<AlignedArm> {
    if let Some(label) = alt_label {
        return align_labeled_arm(
            rule,
            auto,
            label,
            pattern,
            arm_span,
            body_is_unsupported,
            grammar,
            diags,
        );
    }

    if let Some(catch) = try_catch_all_arm(rule, pattern, arm_span, already_covered, grammar, diags)
    {
        return catch;
    }

    align_unlabeled_arm(
        rule,
        auto,
        pattern,
        arm_span,
        body_is_unsupported,
        already_covered,
        grammar,
        diags,
    )
}

#[allow(clippy::too_many_arguments)]
fn align_labeled_arm(
    rule: &ParserRule,
    auto: &CompiledRuleAutomaton,
    label: &str,
    pattern: &[EbnfElem],
    arm_span: Span,
    body_is_unsupported: bool,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) -> Option<AlignedArm> {
    let matching_indices: Vec<usize> = rule
        .alternatives
        .iter()
        .enumerate()
        .filter_map(|(idx, alt)| (alt.label.as_deref() == Some(label)).then_some(idx))
        .collect();

    if matching_indices.is_empty() {
        let diag = diags.error(
            "dbt_lower::E101",
            arm_span,
            format!("rule `{}` has no alternative labeled `#{label}`", rule.name),
            format!("unknown alternative label `#{label}`"),
        );
        if let Some(rel) = grammar.related_span(
            rule.name_span,
            format!("rule `{}` is defined here", rule.name),
            "grammar rule",
        ) {
            diag.with_related(rel);
        }
        return None;
    }

    let first_idx = matching_indices[0];
    let g4_alt = &rule.alternatives[first_idx];
    let elem_leaves = &auto.alts[first_idx].nfa.elem_leaves;

    if pattern.is_empty() {
        if !body_is_unsupported {
            check_bare_alt_unaccounted(rule, g4_alt, arm_span, grammar, diags);
        }
        return Some(AlignedArm {
            matched_alts: matching_indices,
            is_token_wildcard: false,
            wildcard_binding: None,
            is_catch_all: false,
            slots: Vec::new(),
        });
    }

    match align_sequence(
        pattern,
        &g4_alt.elements,
        elem_leaves,
        ContextCard::One,
        false,
        grammar,
    ) {
        Ok(ok) => {
            if !body_is_unsupported {
                report_unaccounted(&ok.unaccounted, grammar, diags);
            }
            let slots = finalize_bindings(ok.binds, arm_span, grammar, diags);
            Some(AlignedArm {
                matched_alts: matching_indices,
                is_token_wildcard: false,
                wildcard_binding: None,
                is_catch_all: false,
                slots,
            })
        }
        Err((_matched, mismatch)) => {
            report_align_mismatch(&rule.name, Some(label), arm_span, &mismatch, grammar, diags);
            None
        }
    }
}

fn try_catch_all_arm(
    rule: &ParserRule,
    pattern: &[EbnfElem],
    arm_span: Span,
    already_covered: &BTreeSet<usize>,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) -> Option<Option<AlignedArm>> {
    if pattern.len() != 1 || pattern[0].quant != AstQuant::One {
        return None;
    }
    let elem = &pattern[0];
    match elem.atom.as_ref() {
        EbnfAtom::EbnfWildcard(_) => {
            let remaining: Vec<usize> = (0..rule.alternatives.len())
                .filter(|idx| !already_covered.contains(idx))
                .collect();

            if elem.bind_kind == Some(BindKind::At) {
                let Some(tok_name) = elem.binding else {
                    return Some(None);
                };
                for &idx in &remaining {
                    if !is_single_token_alt(&rule.alternatives[idx]) {
                        let diag = diags.error(
                            "dbt_lower::E102",
                            arm_span,
                            format!(
                                "token wildcard `{tok_name} @ _` cannot cover non-token alternative #{} of rule `{}`",
                                idx + 1,
                                rule.name
                            ),
                            "token wildcard requires single-token alternatives",
                        );
                        if let Some(rel) = grammar.related_span(
                            rule.alternatives[idx].span,
                            "non-token alternative defined here",
                            "not a single token",
                        ) {
                            diag.with_related(rel);
                        }
                        return Some(None);
                    }
                }
                return Some(Some(AlignedArm {
                    matched_alts: remaining,
                    is_token_wildcard: true,
                    wildcard_binding: Some(tok_name.as_str().to_owned()),
                    is_catch_all: true,
                    slots: Vec::new(),
                }));
            }

            if elem.binding.is_none() {
                let all_single_tok = !remaining.is_empty()
                    && remaining
                        .iter()
                        .all(|&idx| is_single_token_alt(&rule.alternatives[idx]));
                return Some(Some(AlignedArm {
                    matched_alts: remaining,
                    is_token_wildcard: all_single_tok,
                    wildcard_binding: None,
                    is_catch_all: true,
                    slots: Vec::new(),
                }));
            }
            None
        }
        EbnfAtom::EbnfRest(_) if elem.binding.is_none() => {
            let remaining: Vec<usize> = (0..rule.alternatives.len())
                .filter(|idx| !already_covered.contains(idx))
                .collect();
            Some(Some(AlignedArm {
                matched_alts: remaining,
                is_token_wildcard: false,
                wildcard_binding: None,
                is_catch_all: true,
                slots: Vec::new(),
            }))
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn align_unlabeled_arm(
    rule: &ParserRule,
    auto: &CompiledRuleAutomaton,
    pattern: &[EbnfElem],
    arm_span: Span,
    body_is_unsupported: bool,
    already_covered: &BTreeSet<usize>,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) -> Option<AlignedArm> {
    let mut best_mismatch: Option<(usize, usize, AlignMismatch)> = None;
    let mut matches: Vec<(usize, AlignOk)> = Vec::new();

    for (alt_idx, g4_alt) in rule.alternatives.iter().enumerate() {
        let elem_leaves = &auto.alts[alt_idx].nfa.elem_leaves;
        match align_sequence(
            pattern,
            &g4_alt.elements,
            elem_leaves,
            ContextCard::One,
            false,
            grammar,
        ) {
            Ok(ok) => {
                matches.push((alt_idx, ok));
            }
            Err((score, mismatch)) => {
                let better = best_mismatch
                    .as_ref()
                    .is_none_or(|(best_score, _, _)| score > *best_score);
                if better {
                    best_mismatch = Some((score, alt_idx, mismatch));
                }
            }
        }
    }

    if !matches.is_empty() {
        let uncovered: Vec<(usize, AlignOk)> = matches
            .iter()
            .filter(|(idx, _)| !already_covered.contains(idx))
            .cloned()
            .collect();

        if uncovered.is_empty() {
            let matched_alts: Vec<usize> = matches.iter().map(|(i, _)| *i).collect();
            let (_, first_ok) = matches.into_iter().next().expect("non-empty matches");
            let slots = finalize_bindings(first_ok.binds, arm_span, grammar, diags);
            return Some(AlignedArm {
                matched_alts,
                is_token_wildcard: false,
                wildcard_binding: None,
                is_catch_all: false,
                slots,
            });
        }

        if uncovered.len() == 1 {
            let (alt_idx, ok) = uncovered.into_iter().next().expect("len 1");
            if !body_is_unsupported {
                report_unaccounted(&ok.unaccounted, grammar, diags);
            }
            let slots = finalize_bindings(ok.binds, arm_span, grammar, diags);
            return Some(AlignedArm {
                matched_alts: vec![alt_idx],
                is_token_wildcard: false,
                wildcard_binding: None,
                is_catch_all: false,
                slots,
            });
        }

        if uncovered.iter().all(|(_, ok)| ok.binds.is_empty()) {
            if !body_is_unsupported {
                for (_, ok) in &uncovered {
                    report_unaccounted(&ok.unaccounted, grammar, diags);
                }
            }
            return Some(AlignedArm {
                matched_alts: uncovered.into_iter().map(|(i, _)| i).collect(),
                is_token_wildcard: false,
                wildcard_binding: None,
                is_catch_all: false,
                slots: Vec::new(),
            });
        }

        let alt_nums: Vec<String> = uncovered
            .iter()
            .map(|(i, _)| format!("#{}", i + 1))
            .collect();
        let diag = diags.error(
            "dbt_lower::E105",
            arm_span,
            format!(
                "ambiguous pattern matches multiple alternatives ({}) of rule `{}` while binding variables",
                alt_nums.join(", "),
                rule.name
            ),
            "ambiguous multi-alternative pattern",
        );
        diag.with_help("disambiguate the pattern or split into separate arms");
        return None;
    }

    if let Some((score, alt_idx, mismatch)) = best_mismatch
        && (score > 0 || rule.alternatives.len() == 1)
    {
        report_align_mismatch(
            &rule.name,
            rule.alternatives[alt_idx].label.as_deref(),
            arm_span,
            &mismatch,
            grammar,
            diags,
        );
    } else {
        let diag = diags.error(
            "dbt_lower::E103",
            arm_span,
            format!(
                "EBNF pattern does not match any alternative of grammar rule `{}`",
                rule.name
            ),
            "no matching `.g4` alternative",
        );
        if let Some(rel) = grammar.related_span(
            rule.span,
            format!("alternatives of `{}` are defined here", rule.name),
            "grammar rule",
        ) {
            diag.with_related(rel);
        }
    }
    None
}

fn align_sequence(
    pat_elems: &[EbnfElem],
    g4_elems: &[Element],
    leaf_ranges: &[ElemLeafRange],
    card: ContextCard,
    inside_bound: bool,
    grammar: &GrammarSchema,
) -> Result<AlignOk, (usize, AlignMismatch)> {
    let sig_g4: Vec<(usize, &Element, &ElemLeafRange)> = g4_elems
        .iter()
        .zip(leaf_ranges.iter())
        .enumerate()
        .filter(|(_, (e, _))| !is_transparent(&e.kind))
        .map(|(idx, (e, lr))| (idx, e, lr))
        .collect();

    let mut binds = Vec::new();
    let mut unaccounted = Vec::new();
    let mut gi = 0usize;
    let mut matched = 0usize;

    for (pi, pe) in pat_elems.iter().enumerate() {
        if matches!(pe.atom.as_ref(), EbnfAtom::EbnfRest(_)) {
            if pi + 1 != pat_elems.len() {
                return Err((matched, AlignMismatch::ExtraPatElem { pat_span: pe.span }));
            }
            return Ok(AlignOk { binds, unaccounted });
        }

        let Some(&(_, ge, glr)) = sig_g4.get(gi) else {
            return Err((matched, AlignMismatch::ExtraPatElem { pat_span: pe.span }));
        };

        let elem_ok =
            align_elem(pe, ge, glr, card, inside_bound, grammar).map_err(|m| (matched, m))?;
        binds.extend(elem_ok.binds);
        unaccounted.extend(elem_ok.unaccounted);
        gi += 1;
        matched += 1;
    }

    if gi < sig_g4.len() {
        let (_, missing_ge, _) = sig_g4[gi];
        return Err((
            matched,
            AlignMismatch::MissingG4Elem {
                g4_elem_desc: describe_g4_elem(missing_ge, grammar),
                g4_span: missing_ge.span,
            },
        ));
    }

    Ok(AlignOk { binds, unaccounted })
}

fn align_elem(
    pe: &EbnfElem,
    ge: &Element,
    glr: &ElemLeafRange,
    outer_card: ContextCard,
    inside_bound: bool,
    grammar: &GrammarSchema,
) -> Result<AlignOk, AlignMismatch> {
    if matches!(pe.atom.as_ref(), EbnfAtom::EbnfWildcard(_)) {
        if pe.quant != AstQuant::One && !quants_match(pe.quant, ge.quantifier) {
            return Err(AlignMismatch::MismatchAt {
                pat_span: pe.span,
                g4_elem_desc: describe_g4_elem(ge, grammar),
                g4_span: ge.span,
                reason: format!("quantifier mismatch on `{}`", describe_g4_elem(ge, grammar)),
            });
        }
        let mut binds = Vec::new();
        if let Some(binding) = active_binding(pe) {
            let eff_card = outer_card.combine(ge.quantifier);
            let bind_kind = infer_g4_bind_kind(&ge.kind);
            binds.push(RawBind {
                name: binding.as_str().to_owned(),
                span: pe.span,
                kind: bind_kind,
                card: eff_card,
                explicit_list: pe.bind_kind == Some(BindKind::List),
                leaves: glr.leaves.clone().collect(),
            });
        }
        return Ok(AlignOk {
            binds,
            unaccounted: Vec::new(),
        });
    }

    if !quants_match(pe.quant, ge.quantifier) {
        return Err(AlignMismatch::MismatchAt {
            pat_span: pe.span,
            g4_elem_desc: describe_g4_elem(ge, grammar),
            g4_span: ge.span,
            reason: format!(
                "quantifier mismatch against `{}`",
                describe_g4_elem(ge, grammar)
            ),
        });
    }

    let eff_card = outer_card.combine(ge.quantifier);
    let is_bound = pe.binding.is_some() || inside_bound;
    let mut binds = Vec::new();
    let mut unaccounted = Vec::new();

    match (pe.atom.as_ref(), &ge.kind) {
        (EbnfAtom::EbnfIdent(id), ElementKind::RuleCall(rc)) if id.name.as_str() == rc.name => {
            if let Some(binding) = active_binding(pe) {
                binds.push(RawBind {
                    name: binding.as_str().to_owned(),
                    span: pe.span,
                    kind: RawBindKind::Rule(rc.rule_index),
                    card: eff_card,
                    explicit_list: pe.bind_kind == Some(BindKind::List),
                    leaves: glr.leaves.clone().collect(),
                });
            } else if !is_bound {
                unaccounted.push(UnaccountedElem {
                    description: format!("subrule `{}`", rc.name),
                    g4_span: ge.span,
                    pat_span: pe.span,
                });
            }
        }
        (EbnfAtom::EbnfIdent(id), ElementKind::Terminal(t))
            if grammar.token_id(id.name.as_str()) == Some(t.token_type) =>
        {
            if let Some(binding) = active_binding(pe) {
                let kind = if grammar.is_value_token(t.token_type) {
                    RawBindKind::Token
                } else {
                    RawBindKind::TokenSet(vec![t.token_type])
                };
                binds.push(RawBind {
                    name: binding.as_str().to_owned(),
                    span: pe.span,
                    kind,
                    card: eff_card,
                    explicit_list: pe.bind_kind == Some(BindKind::List),
                    leaves: glr.leaves.clone().collect(),
                });
            } else if !is_bound
                && (grammar.is_value_token(t.token_type)
                    || matches!(ge.quantifier, G4Quant::Optional { .. }))
            {
                unaccounted.push(UnaccountedElem {
                    description: describe_g4_elem(ge, grammar),
                    g4_span: ge.span,
                    pat_span: pe.span,
                });
            }
        }
        (EbnfAtom::EbnfIdent(id), ElementKind::Eof) if id.name.as_str() == "EOF" => {
            if let Some(binding) = active_binding(pe) {
                binds.push(RawBind {
                    name: binding.as_str().to_owned(),
                    span: pe.span,
                    kind: RawBindKind::TokenSet(vec![TOKEN_EOF]),
                    card: eff_card,
                    explicit_list: pe.bind_kind == Some(BindKind::List),
                    leaves: glr.leaves.clone().collect(),
                });
            }
        }
        (
            EbnfAtom::EbnfGroup(grp),
            ElementKind::Set {
                inverted: false,
                tokens,
            },
        ) => {
            let sub =
                align_positive_set(pe, grp, tokens, ge, glr, eff_card, inside_bound, grammar)?;
            binds.extend(sub.binds);
            unaccounted.extend(sub.unaccounted);
        }
        (
            EbnfAtom::EbnfNegate(neg),
            ElementKind::Set {
                inverted: true,
                tokens,
            },
        ) => {
            let sub = align_negated_set(pe, neg, tokens, ge, glr, eff_card, inside_bound, grammar)?;
            binds.extend(sub.binds);
            unaccounted.extend(sub.unaccounted);
        }
        (EbnfAtom::EbnfGroup(grp), ElementKind::Block(block)) => {
            let block_ok = align_block_group(pe, grp, block, glr, eff_card, is_bound, grammar)?;
            binds.extend(block_ok.binds);
            unaccounted.extend(block_ok.unaccounted);
        }
        _ => {
            return Err(AlignMismatch::MismatchAt {
                pat_span: pe.span,
                g4_elem_desc: describe_g4_elem(ge, grammar),
                g4_span: ge.span,
                reason: format!("expected `{}`", describe_g4_elem(ge, grammar)),
            });
        }
    }

    Ok(AlignOk { binds, unaccounted })
}

#[allow(clippy::too_many_arguments)]
fn align_positive_set(
    pe: &EbnfElem,
    grp: &crate::ast::owned::ebnf_atom::EbnfGroup,
    tokens: &[dbt_antlr_codegen::inspect::SetTokenRef],
    ge: &Element,
    glr: &ElemLeafRange,
    eff_card: ContextCard,
    inside_bound: bool,
    grammar: &GrammarSchema,
) -> Result<AlignOk, AlignMismatch> {
    let pat_tokens =
        extract_token_set_from_group(grp, grammar).ok_or_else(|| AlignMismatch::MismatchAt {
            pat_span: pe.span,
            g4_elem_desc: describe_g4_elem(ge, grammar),
            g4_span: ge.span,
            reason: "expected token set matching grammar choice".to_owned(),
        })?;
    let g4_tokens: BTreeSet<i32> = tokens.iter().map(|t| t.token.token_type).collect();
    if pat_tokens != g4_tokens {
        return Err(AlignMismatch::MismatchAt {
            pat_span: pe.span,
            g4_elem_desc: describe_g4_elem(ge, grammar),
            g4_span: ge.span,
            reason: format!(
                "token choice does not match grammar set `{}`",
                describe_g4_elem(ge, grammar)
            ),
        });
    }
    let mut binds = Vec::new();
    let mut unaccounted = Vec::new();
    let is_bound = pe.binding.is_some() || inside_bound;
    if let Some(binding) = active_binding(pe) {
        binds.push(RawBind {
            name: binding.as_str().to_owned(),
            span: pe.span,
            kind: RawBindKind::TokenSet(g4_tokens.into_iter().collect()),
            card: eff_card,
            explicit_list: pe.bind_kind == Some(BindKind::List),
            leaves: glr.leaves.clone().collect(),
        });
    } else if !is_bound && (g4_tokens.len() > 1 || eff_card != ContextCard::One) {
        unaccounted.push(UnaccountedElem {
            description: describe_g4_elem(ge, grammar),
            g4_span: ge.span,
            pat_span: pe.span,
        });
    }
    Ok(AlignOk { binds, unaccounted })
}

#[allow(clippy::too_many_arguments)]
fn align_negated_set(
    pe: &EbnfElem,
    neg: &crate::ast::owned::ebnf_atom::EbnfNegate,
    tokens: &[dbt_antlr_codegen::inspect::SetTokenRef],
    ge: &Element,
    glr: &ElemLeafRange,
    eff_card: ContextCard,
    inside_bound: bool,
    grammar: &GrammarSchema,
) -> Result<AlignOk, AlignMismatch> {
    let pat_tokens = extract_token_set_from_atom(&neg.inner, grammar).ok_or_else(|| {
        AlignMismatch::MismatchAt {
            pat_span: pe.span,
            g4_elem_desc: describe_g4_elem(ge, grammar),
            g4_span: ge.span,
            reason: "expected negated token set".to_owned(),
        }
    })?;
    let g4_tokens: BTreeSet<i32> = tokens.iter().map(|t| t.token.token_type).collect();
    if pat_tokens != g4_tokens {
        return Err(AlignMismatch::MismatchAt {
            pat_span: pe.span,
            g4_elem_desc: describe_g4_elem(ge, grammar),
            g4_span: ge.span,
            reason: format!(
                "negated token set does not match `{}`",
                describe_g4_elem(ge, grammar)
            ),
        });
    }
    let mut binds = Vec::new();
    let mut unaccounted = Vec::new();
    let is_bound = pe.binding.is_some() || inside_bound;
    if let Some(binding) = active_binding(pe) {
        binds.push(RawBind {
            name: binding.as_str().to_owned(),
            span: pe.span,
            kind: RawBindKind::Token,
            card: eff_card,
            explicit_list: pe.bind_kind == Some(BindKind::List),
            leaves: glr.leaves.clone().collect(),
        });
    } else if !is_bound {
        unaccounted.push(UnaccountedElem {
            description: describe_g4_elem(ge, grammar),
            g4_span: ge.span,
            pat_span: pe.span,
        });
    }
    Ok(AlignOk { binds, unaccounted })
}

fn align_block_group(
    pe: &EbnfElem,
    grp: &crate::ast::owned::ebnf_atom::EbnfGroup,
    block: &dbt_antlr_codegen::inspect::Block,
    glr: &ElemLeafRange,
    eff_card: ContextCard,
    is_bound: bool,
    grammar: &GrammarSchema,
) -> Result<AlignOk, AlignMismatch> {
    if let (Some(pat_toks), Some(g4_toks)) = (
        extract_token_set_from_group(grp, grammar),
        extract_g4_block_token_set(block),
    ) {
        if pat_toks != g4_toks {
            return Err(AlignMismatch::MismatchAt {
                pat_span: pe.span,
                g4_elem_desc: format!("block with {} alternatives", block.alternatives.len()),
                g4_span: block.span,
                reason: "token choice branches do not match grammar".to_owned(),
            });
        }
        let mut binds = Vec::new();
        let mut unaccounted = Vec::new();
        if let Some(binding) = active_binding(pe) {
            binds.push(RawBind {
                name: binding.as_str().to_owned(),
                span: pe.span,
                kind: RawBindKind::TokenSet(g4_toks.into_iter().collect()),
                card: eff_card,
                explicit_list: pe.bind_kind == Some(BindKind::List),
                leaves: glr.leaves.clone().collect(),
            });
        } else if !is_bound && (g4_toks.len() > 1 || eff_card != ContextCard::One) {
            unaccounted.push(UnaccountedElem {
                description: describe_g4_block_tokens(&g4_toks, grammar),
                g4_span: block.span,
                pat_span: pe.span,
            });
        }
        return Ok(AlignOk { binds, unaccounted });
    }

    if grp.alts.len() != block.alternatives.len() {
        return Err(AlignMismatch::MismatchAt {
            pat_span: pe.span,
            g4_elem_desc: format!("block with {} alternatives", block.alternatives.len()),
            g4_span: block.span,
            reason: format!(
                "group has {} alternative(s), grammar block has {}",
                grp.alts.len(),
                block.alternatives.len()
            ),
        });
    }

    let mut binds = Vec::new();
    let mut unaccounted = Vec::new();
    let multi_branch = block.alternatives.len() > 1;
    let branch_card = if multi_branch && eff_card == ContextCard::One {
        ContextCard::Optional
    } else {
        eff_card
    };

    for ((pat_alt, g4_alt), alt_ranges) in grp
        .alts
        .iter()
        .zip(block.alternatives.iter())
        .zip(glr.block_alts.iter())
    {
        let sub = align_sequence(
            &pat_alt.elems,
            &g4_alt.elements,
            alt_ranges,
            branch_card,
            is_bound,
            grammar,
        )
        .map_err(|(_, m)| m)?;
        binds.extend(sub.binds);
        unaccounted.extend(sub.unaccounted);
    }

    if let Some(binding) = active_binding(pe) {
        binds.push(RawBind {
            name: binding.as_str().to_owned(),
            span: pe.span,
            kind: RawBindKind::PresenceGroup,
            card: eff_card,
            explicit_list: pe.bind_kind == Some(BindKind::List),
            leaves: glr.leaves.clone().collect(),
        });
    } else if !is_bound
        && binds.is_empty()
        && (eff_card != ContextCard::One || block.alternatives.len() > 1)
    {
        unaccounted.push(UnaccountedElem {
            description: if block.alternatives.len() > 1 {
                "choice group".to_owned()
            } else {
                "optional/repeated group".to_owned()
            },
            g4_span: block.span,
            pat_span: pe.span,
        });
    }

    Ok(AlignOk { binds, unaccounted })
}

fn infer_g4_bind_kind(kind: &ElementKind) -> RawBindKind {
    match kind {
        ElementKind::RuleCall(rc) => RawBindKind::Rule(rc.rule_index),
        ElementKind::Terminal(_) | ElementKind::Eof | ElementKind::Wildcard => RawBindKind::Token,
        ElementKind::Set {
            inverted: false,
            tokens,
        } => RawBindKind::TokenSet(tokens.iter().map(|t| t.token.token_type).collect()),
        ElementKind::Set { inverted: true, .. } => RawBindKind::Token,
        ElementKind::Block(b) => extract_g4_block_token_set(b)
            .map_or(RawBindKind::PresenceGroup, |ts| {
                RawBindKind::TokenSet(ts.into_iter().collect())
            }),
        ElementKind::Action | ElementKind::Predicate | ElementKind::Epsilon => {
            RawBindKind::PresenceGroup
        }
    }
}

fn extract_token_set_from_group(
    grp: &crate::ast::owned::ebnf_atom::EbnfGroup,
    grammar: &GrammarSchema,
) -> Option<BTreeSet<i32>> {
    let mut set = BTreeSet::new();
    for alt in &grp.alts {
        if alt.elems.len() != 1
            || alt.elems[0].binding.is_some()
            || alt.elems[0].quant != AstQuant::One
        {
            return None;
        }
        let sub = extract_token_set_from_atom(&alt.elems[0].atom, grammar)?;
        set.extend(sub);
    }
    Some(set)
}

fn extract_token_set_from_atom(atom: &EbnfAtom, grammar: &GrammarSchema) -> Option<BTreeSet<i32>> {
    match atom {
        EbnfAtom::EbnfIdent(id) => {
            let tok_id = grammar.token_id(id.name.as_str())?;
            let mut s = BTreeSet::new();
            s.insert(tok_id);
            Some(s)
        }
        EbnfAtom::EbnfGroup(grp) => extract_token_set_from_group(grp, grammar),
        _ => None,
    }
}

fn extract_g4_block_token_set(block: &dbt_antlr_codegen::inspect::Block) -> Option<BTreeSet<i32>> {
    let mut set = BTreeSet::new();
    for alt in &block.alternatives {
        let ids = single_token_alt_ids(alt)?;
        set.extend(ids);
    }
    Some(set)
}

fn finalize_bindings(
    raw_binds: Vec<RawBind>,
    arm_span: Span,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) -> Vec<BoundSlot> {
    let mut order: Vec<String> = Vec::new();
    let mut grouped: HashMap<String, Vec<RawBind>> = HashMap::new();

    for b in raw_binds {
        if !grouped.contains_key(&b.name) {
            order.push(b.name.clone());
        }
        grouped.entry(b.name.clone()).or_default().push(b);
    }

    let mut slots = Vec::with_capacity(order.len());
    for name in order {
        let items = &grouped[&name];
        let first = &items[0];
        let mut leaves = Vec::new();
        let mut is_list = items.len() > 1 || first.explicit_list || first.card == ContextCard::List;
        let mut is_opt = first.card == ContextCard::Optional;
        let mut merged_kind = first.kind.clone();

        for item in items {
            if item.explicit_list || item.card == ContextCard::List {
                is_list = true;
            }
            if item.card == ContextCard::Optional {
                is_opt = true;
            }
            leaves.extend_from_slice(&item.leaves);
            if item.kind != merged_kind {
                match (&merged_kind, &item.kind) {
                    (RawBindKind::TokenSet(a), RawBindKind::TokenSet(b)) => {
                        let mut union: BTreeSet<i32> = a.iter().copied().collect();
                        union.extend(b.iter().copied());
                        merged_kind = RawBindKind::TokenSet(union.into_iter().collect());
                    }
                    (
                        RawBindKind::Token | RawBindKind::TokenSet(_),
                        RawBindKind::Token | RawBindKind::TokenSet(_),
                    ) => {
                        merged_kind = RawBindKind::Token;
                    }
                    _ => {
                        diags.error(
                            "dbt_lower::E104",
                            item.span,
                            format!(
                                "binding `{name}` merges incompatible EBNF elements in the same arm"
                            ),
                            "incompatible repeated binding",
                        );
                    }
                }
            }
        }
        leaves.sort_unstable();
        leaves.dedup();

        let (ty, capture) = match merged_kind {
            RawBindKind::Rule(rule_index) => {
                if is_list {
                    (
                        Ty::List(Box::new(Ty::CstRule(rule_index))),
                        SlotCapture::ListRule { rule_index, leaves },
                    )
                } else if is_opt {
                    (
                        Ty::Option(Box::new(Ty::CstRule(rule_index))),
                        SlotCapture::OptionalRule { rule_index, leaves },
                    )
                } else {
                    (
                        Ty::CstRule(rule_index),
                        SlotCapture::SingleRule { rule_index, leaves },
                    )
                }
            }
            RawBindKind::Token => {
                if is_list {
                    (
                        Ty::List(Box::new(Ty::Token)),
                        SlotCapture::ListToken { leaves },
                    )
                } else if is_opt {
                    (
                        Ty::Option(Box::new(Ty::Token)),
                        SlotCapture::OptionalToken { leaves },
                    )
                } else {
                    (Ty::Token, SlotCapture::SingleToken { leaves })
                }
            }
            RawBindKind::TokenSet(tokens) => {
                let base = Ty::TokenSet(tokens);
                if is_list {
                    (Ty::List(Box::new(base)), SlotCapture::ListToken { leaves })
                } else if is_opt {
                    (
                        Ty::Option(Box::new(base)),
                        SlotCapture::OptionalToken { leaves },
                    )
                } else {
                    (base, SlotCapture::SingleToken { leaves })
                }
            }
            RawBindKind::PresenceGroup => {
                if is_opt || is_list {
                    (
                        Ty::Option(Box::new(Ty::Unit)),
                        SlotCapture::PresenceGroup {
                            trigger_leaves: leaves,
                        },
                    )
                } else {
                    (
                        Ty::Unit,
                        SlotCapture::PresenceGroup {
                            trigger_leaves: leaves,
                        },
                    )
                }
            }
        };

        let _ = (arm_span, grammar);
        slots.push(BoundSlot {
            name,
            span: first.span,
            ty,
            capture,
        });
    }

    slots
}

fn check_bare_alt_unaccounted(
    rule: &ParserRule,
    alt: &Alternative,
    arm_span: Span,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) {
    for elem in &alt.elements {
        if is_transparent(&elem.kind) {
            continue;
        }
        let semantic = match &elem.kind {
            ElementKind::RuleCall(_)
            | ElementKind::Wildcard
            | ElementKind::Set { .. }
            | ElementKind::Block(_) => true,
            ElementKind::Terminal(t) => {
                grammar.is_value_token(t.token_type) || !matches!(elem.quantifier, G4Quant::One)
            }
            ElementKind::Eof
            | ElementKind::Action
            | ElementKind::Predicate
            | ElementKind::Epsilon => false,
        };
        if semantic {
            let desc = describe_g4_elem(elem, grammar);
            let diag = diags.error(
                "dbt_lower::E202",
                arm_span,
                format!(
                    "unconsumed grammar element `{desc}` in alternative of rule `{}`",
                    rule.name
                ),
                format!("`{desc}` is not bound or discarded"),
            );
            diag.with_help(
                "bind the element in the pattern, discard it with `_` / `..`, or return `unsupported!(...)`",
            );
            if let Some(rel) = grammar.related_span(
                elem.span,
                format!("element `{desc}` appears here in the grammar"),
                "unconsumed element",
            ) {
                diag.with_related(rel);
            }
        }
    }
}

fn report_unaccounted(
    unaccounted: &[UnaccountedElem],
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) {
    for u in unaccounted {
        let diag = diags.error(
            "dbt_lower::E202",
            u.pat_span,
            format!(
                "grammar element `{}` is neither bound nor explicitly discarded",
                u.description
            ),
            "bind this element or discard it with `_`",
        );
        diag.with_help("prefix with a variable name (for example `x=...`), replace with `_`, or return `unsupported!(...)`");
        if let Some(rel) = grammar.related_span(
            u.g4_span,
            format!("`{}` is defined here in the grammar", u.description),
            "unconsumed element",
        ) {
            diag.with_related(rel);
        }
    }
}

fn report_align_mismatch(
    rule_name: &str,
    alt_label: Option<&str>,
    arm_span: Span,
    mismatch: &AlignMismatch,
    grammar: &GrammarSchema,
    diags: &mut DiagCollector,
) {
    let alt_desc = alt_label.map_or_else(
        || format!("rule `{rule_name}`"),
        |l| format!("`#{l}` in rule `{rule_name}`"),
    );
    match mismatch {
        AlignMismatch::MissingG4Elem {
            g4_elem_desc,
            g4_span,
        } => {
            let diag = diags.error(
                "dbt_lower::E202",
                arm_span,
                format!(
                    "pattern for {alt_desc} leaves grammar element `{g4_elem_desc}` unconsumed"
                ),
                format!("missing `{g4_elem_desc}`"),
            );
            diag.with_help("account for every element in the `.g4` alternative, or discard trailing elements with `..`");
            if let Some(rel) = grammar.related_span(
                *g4_span,
                format!("unconsumed element `{g4_elem_desc}` in `.g4`"),
                "unconsumed here",
            ) {
                diag.with_related(rel);
            }
        }
        AlignMismatch::ExtraPatElem { pat_span } => {
            diags.error(
                "dbt_lower::E103",
                *pat_span,
                format!(
                    "pattern for {alt_desc} has an extra element not present in the `.g4` grammar"
                ),
                "unexpected pattern element",
            );
        }
        AlignMismatch::MismatchAt {
            pat_span,
            g4_elem_desc,
            g4_span,
            reason,
        } => {
            let diag = diags.error(
                "dbt_lower::E202",
                *pat_span,
                format!("pattern mismatch in {alt_desc}: {reason}"),
                reason.clone(),
            );
            if let Some(rel) = grammar.related_span(
                *g4_span,
                format!("grammar expects `{g4_elem_desc}` here"),
                "grammar element",
            ) {
                diag.with_related(rel);
            }
        }
    }
}

/// Formats one `.g4` [`Element`] concisely for diagnostics.
#[must_use]
pub(crate) fn describe_g4_elem(elem: &Element, grammar: &GrammarSchema) -> String {
    let base = match &elem.kind {
        ElementKind::Terminal(t) => grammar.token_label(t.token_type),
        ElementKind::Eof => "EOF".to_owned(),
        ElementKind::RuleCall(rc) => rc.name.clone(),
        ElementKind::Wildcard => ".".to_owned(),
        ElementKind::Set { inverted, tokens } => {
            let names: Vec<String> = tokens
                .iter()
                .map(|t| grammar.token_label(t.token.token_type))
                .collect();
            if *inverted {
                format!("~({})", names.join(" | "))
            } else {
                format!("({})", names.join(" | "))
            }
        }
        ElementKind::Block(b) => {
            let alts: Vec<String> = b
                .alternatives
                .iter()
                .map(|a| {
                    a.elements
                        .iter()
                        .filter(|e| !is_transparent(&e.kind))
                        .map(|e| describe_g4_elem(e, grammar))
                        .collect::<Vec<_>>()
                        .join(" ")
                })
                .collect();
            format!("({})", alts.join(" | "))
        }
        ElementKind::Action => "{action}".to_owned(),
        ElementKind::Predicate => "{pred}?".to_owned(),
        ElementKind::Epsilon => "<empty>".to_owned(),
    };
    match elem.quantifier {
        G4Quant::One => base,
        G4Quant::Optional { .. } => format!("{base}?"),
        G4Quant::ZeroOrMore { .. } => format!("{base}*"),
        G4Quant::OneOrMore { .. } => format!("{base}+"),
    }
}
