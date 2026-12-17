//! EBNF-to-`children_slice()` deterministic child-automaton projection pass.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;
use std::ops::Range;

use dbt_antlr_codegen::inspect::{
    Alternative, Element, ElementKind, ParserRule, Quantifier, SourceSpan as G4SourceSpan,
};

use crate::schemas::{GrammarSchema, TOKEN_EOF};

/// Runtime child tag observed in `ctx.children_slice()`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ChildTag {
    /// Child parser rule context with its zero-based rule index.
    Rule(usize),
    /// Child terminal token with its ANTLR token type ID (`-1` for `EOF`).
    Token(i32),
}

impl fmt::Display for ChildTag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rule(r) => write!(f, "Rule({r})"),
            Self::Token(t) => write!(f, "Tok({t})"),
        }
    }
}

/// Predicate matched by one Glushkov leaf position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SymbolMatcher {
    /// Matches a child rule with the given `rule_index`.
    Rule(usize),
    /// Matches a single terminal token type ID.
    Token(i32),
    /// Matches a positive (`A | B`) or negated (`~(A | B)`) token set.
    TokenSet {
        /// `true` when negated (`~`).
        inverted: bool,
        /// Member token type IDs.
        tokens: Vec<i32>,
    },
    /// Matches any non-EOF token (`.`).
    AnyToken,
}

impl SymbolMatcher {
    /// Returns `true` when `sym` satisfies this leaf predicate.
    #[must_use]
    pub fn matches_class(&self, sym: SymClass) -> bool {
        match (self, sym) {
            (Self::Rule(r1), SymClass::Rule(r2)) => r1 == &r2,
            (Self::Token(t1), SymClass::Token(t2)) => t1 == &t2,
            (Self::TokenSet { inverted, tokens }, SymClass::Token(t)) => {
                if *inverted {
                    t != TOKEN_EOF && !tokens.contains(&t)
                } else {
                    tokens.contains(&t)
                }
            }
            (Self::TokenSet { inverted, .. }, SymClass::OtherToken) => *inverted,
            (Self::AnyToken, SymClass::Token(t)) => t != TOKEN_EOF,
            (Self::AnyToken, SymClass::OtherToken) => true,
            _ => false,
        }
    }

    /// Returns `true` when a runtime [`ChildTag`] satisfies this leaf predicate.
    #[must_use]
    pub fn matches_tag(&self, tag: ChildTag) -> bool {
        match (self, tag) {
            (Self::Rule(r1), ChildTag::Rule(r2)) => r1 == &r2,
            (Self::Token(t1), ChildTag::Token(t2)) => t1 == &t2,
            (Self::TokenSet { inverted, tokens }, ChildTag::Token(t)) => {
                if *inverted {
                    t != TOKEN_EOF && !tokens.contains(&t)
                } else {
                    tokens.contains(&t)
                }
            }
            (Self::AnyToken, ChildTag::Token(t)) => t != TOKEN_EOF,
            _ => false,
        }
    }
}

/// Partitioned equivalence class in a rule or alternative alphabet.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum SymClass {
    /// Specific child parser rule index.
    Rule(usize),
    /// Explicitly mentioned token type ID.
    Token(i32),
    /// Any non-EOF token not explicitly listed in this alphabet.
    OtherToken,
}

/// Finite symbol-class alphabet partitioning all child tags relevant to an automaton.
#[derive(Clone, Debug)]
pub struct Alphabet {
    /// Ordered equivalence classes indexed by `sym_idx`.
    pub symbols: Vec<SymClass>,
    /// Whether `SymClass::OtherToken` is present (for wildcards or negated sets).
    pub has_other_token: bool,
    rule_to_class: HashMap<usize, usize>,
    token_to_class: HashMap<i32, usize>,
    other_class: Option<usize>,
}

impl Alphabet {
    /// Builds a minimal equivalence-class alphabet for `matchers`.
    #[must_use]
    pub fn from_matchers(matchers: &[SymbolMatcher]) -> Self {
        let mut rules = BTreeSet::new();
        let mut tokens = BTreeSet::new();
        let mut has_other_token = false;

        for m in matchers {
            match m {
                SymbolMatcher::Rule(r) => {
                    rules.insert(*r);
                }
                SymbolMatcher::Token(t) => {
                    tokens.insert(*t);
                }
                SymbolMatcher::TokenSet {
                    inverted,
                    tokens: ts,
                } => {
                    for &t in ts {
                        tokens.insert(t);
                    }
                    if *inverted {
                        has_other_token = true;
                    }
                }
                SymbolMatcher::AnyToken => {
                    has_other_token = true;
                }
            }
        }

        let mut symbols =
            Vec::with_capacity(rules.len() + tokens.len() + usize::from(has_other_token));
        let mut rule_to_class = HashMap::with_capacity(rules.len());
        let mut token_to_class = HashMap::with_capacity(tokens.len());

        for r in rules {
            let idx = symbols.len();
            symbols.push(SymClass::Rule(r));
            rule_to_class.insert(r, idx);
        }
        for t in tokens {
            let idx = symbols.len();
            symbols.push(SymClass::Token(t));
            token_to_class.insert(t, idx);
        }
        let other_class = if has_other_token {
            let idx = symbols.len();
            symbols.push(SymClass::OtherToken);
            Some(idx)
        } else {
            None
        };

        Self {
            symbols,
            has_other_token,
            rule_to_class,
            token_to_class,
            other_class,
        }
    }

    /// Maps a runtime [`ChildTag`] to its alphabet class index, if accepted by the alphabet.
    #[must_use]
    pub fn classify(&self, tag: ChildTag) -> Option<usize> {
        match tag {
            ChildTag::Rule(r) => self.rule_to_class.get(&r).copied(),
            ChildTag::Token(t) => {
                if let Some(&idx) = self.token_to_class.get(&t) {
                    Some(idx)
                } else if t != TOKEN_EOF {
                    self.other_class
                } else {
                    None
                }
            }
        }
    }
}

/// One leaf slot in a Glushkov NFA.
#[derive(Clone, Debug)]
pub struct LeafSlot {
    /// Zero-based leaf position index.
    pub pos: usize,
    /// Predicate matched by this leaf.
    pub matcher: SymbolMatcher,
    /// Human-readable symbol label for diagnostics.
    pub display: String,
    /// Source span of the originating `.g4` element.
    pub span: G4SourceSpan,
}

/// Leaf-index range mirroring one `.g4` [`Element`] (and nested block alternatives).
#[derive(Clone, Debug)]
pub struct ElemLeafRange {
    /// Contiguous range of leaf positions emitted for this element.
    pub leaves: Range<usize>,
    /// For `ElementKind::Block`, leaf ranges for each alternative inside the block.
    pub block_alts: Vec<Vec<ElemLeafRange>>,
    /// For `ElementKind::Block`, internal Glushkov follow lists per leaf (`leaf - leaves.start`)
    /// recorded before outer quantifier back-edges are added.
    pub internal_follow: Vec<Vec<usize>>,
}

/// Glushkov position NFA compiled from one `.g4` alternative.
#[derive(Clone, Debug)]
pub struct GlushkovNfa {
    /// Leaf positions `0..leaves.len()`.
    pub leaves: Vec<LeafSlot>,
    /// Whether the alternative can match an empty child sequence.
    pub nullable: bool,
    /// Leaf positions reachable on the first child.
    pub first: Vec<usize>,
    /// Accepting leaf positions.
    pub last: Vec<usize>,
    /// Outgoing leaf-to-leaf transitions.
    pub follow: Vec<Vec<usize>>,
    /// Any nullable loop constructs detected while building the NFA.
    pub nullable_loops: Vec<String>,
    /// Leaf ranges aligned 1:1 with `Alternative::elements`.
    pub elem_leaves: Vec<ElemLeafRange>,
}

/// Classification of intra-alternative child-to-leaf binding determinism.
#[derive(Clone, Debug)]
pub enum AltBindingKind {
    /// 1-unambiguous Glushkov NFA: binds every child in a single greedy pass.
    OneUnambiguous,
    /// Unambiguous with finite lookahead: binds via forward reachability + backward trace.
    UnambiguousNeedsLookahead {
        /// Number of non-deterministic `(state, sym)` edges in the Glushkov NFA.
        conflict_count: usize,
        /// `true` when `leaves.len() <= 64`, enabling stack-only `u64` bitmask tables.
        fits_u64: bool,
    },
    /// Two distinct leaf paths accept the exact same child sequence.
    InternallyAmbiguous {
        /// Shortest ambiguous child-symbol sequence.
        witness_syms: Vec<SymClass>,
        /// First accepting leaf-position path.
        path_a: Vec<usize>,
        /// Second accepting leaf-position path.
        path_b: Vec<usize>,
        /// Any nullable loops encountered.
        nullable_loops: Vec<String>,
    },
}

/// Deterministic transition table for a 1-unambiguous alternative.
#[derive(Clone, Debug)]
pub struct OneUnambiguousTable {
    /// Alternative-local alphabet.
    pub alphabet: Alphabet,
    /// `transitions[state][sym_idx] = Some(next_leaf)`, where `state == leaves.len()` is START.
    pub transitions: Vec<Vec<Option<usize>>>,
}

/// Compact `u64`-bitmask tables for a finite-lookahead alternative with `<= 64` leaves.
#[derive(Clone, Debug)]
pub struct U64LookaheadTables {
    /// Alternative-local alphabet.
    pub alphabet: Alphabet,
    /// Bitmask of `first` leaf positions.
    pub first_mask: u64,
    /// Bitmask of `last` (accepting) leaf positions.
    pub last_mask: u64,
    /// `follow_masks[u]`: bitmask of leaf positions reachable from leaf `u`.
    pub follow_masks: Vec<u64>,
    /// `pred_masks[v]`: bitmask of leaf positions `u` with `v in follow[u]`.
    pub pred_masks: Vec<u64>,
    /// `sym_leaf_masks[sym_idx]`: bitmask of leaves matching `alphabet.symbols[sym_idx]`.
    pub sym_leaf_masks: Vec<u64>,
}

/// Projected model of one authored outer alternative in a parser rule.
#[derive(Clone, Debug)]
pub struct ProjectedAlt {
    /// Zero-based alternative index in `ParserRule::alternatives`.
    pub alt_index: usize,
    /// Optional `#altLabel` name.
    pub alt_label: Option<String>,
    /// Glushkov NFA for this alternative.
    pub nfa: GlushkovNfa,
    /// Determinism classification for child-to-leaf binding.
    pub binding_kind: AltBindingKind,
}

/// One state in a rule's outer-alternative dispatch DFA.
#[derive(Clone, Debug)]
pub struct DfaState {
    /// Next state per `sym_idx` in `CompiledRuleAutomaton::alphabet`.
    pub transitions: Vec<Option<usize>>,
    /// Sorted list of alternative indices accepting at this state.
    pub accepting_alts: Vec<usize>,
}

/// Ambiguity witness where two or more outer alternatives accept the same child sequence.
#[derive(Clone, Debug)]
pub struct OuterAmbiguity {
    /// Colliding alternative indices.
    pub alts: Vec<usize>,
    /// Shortest shared child-symbol sequence.
    pub witness_syms: Vec<SymClass>,
}

/// Compiled child-slice automaton for one parser rule.
#[derive(Clone, Debug)]
pub struct CompiledRuleAutomaton {
    /// Zero-based rule index.
    pub rule_index: usize,
    /// Rule name.
    pub rule_name: String,
    /// Whether the rule was rewritten for immediate left recursion.
    pub left_recursive: bool,
    /// Whether the rule uses `@alt` `#altLabel` contexts in the generated Rust parser.
    pub has_alt_labels: bool,
    /// Projected outer alternatives in source order.
    pub alts: Vec<ProjectedAlt>,
    /// Rule-level alphabet for outer-alternative dispatch.
    pub alphabet: Alphabet,
    /// Outer-alternative dispatch DFA states (`0` is START).
    pub dfa_states: Vec<DfaState>,
    /// Detected outer-alternative overlaps.
    pub outer_ambiguities: Vec<OuterAmbiguity>,
}

/// Projected child-slice automata for every rule in a grammar.
#[derive(Debug)]
pub struct ProjectedCst {
    /// One compiled automaton per parser rule, indexed by `rule_index`.
    pub rules: Vec<CompiledRuleAutomaton>,
}

impl ProjectedCst {
    /// Compiles child-slice automata for every rule in `grammar`.
    #[must_use]
    pub fn compile(grammar: &GrammarSchema) -> Self {
        let rule_names: Vec<String> = grammar
            .parser
            .rules
            .iter()
            .map(|r| r.name.clone())
            .collect();
        let rules = grammar
            .parser
            .rules
            .iter()
            .map(|rule| {
                CompiledRuleAutomaton::compile(
                    rule,
                    grammar.has_alt_labels(rule.index),
                    &rule_names,
                    &grammar.token_name_by_id,
                )
            })
            .collect();
        Self { rules }
    }

    /// Returns the compiled automaton for `rule_index`.
    #[must_use]
    pub fn rule(&self, rule_index: usize) -> &CompiledRuleAutomaton {
        &self.rules[rule_index]
    }
}

struct GlushkovFrag {
    nullable: bool,
    first: Vec<usize>,
    last: Vec<usize>,
}

struct GlushkovBuilder<'a> {
    leaves: Vec<LeafSlot>,
    follow: Vec<BTreeSet<usize>>,
    nullable_loops: Vec<String>,
    rule_names: &'a [String],
    token_names: &'a HashMap<i32, String>,
}

impl<'a> GlushkovBuilder<'a> {
    fn new(rule_names: &'a [String], token_names: &'a HashMap<i32, String>) -> Self {
        Self {
            leaves: Vec::new(),
            follow: Vec::new(),
            nullable_loops: Vec::new(),
            rule_names,
            token_names,
        }
    }

    fn add_leaf(&mut self, matcher: SymbolMatcher, display: String, span: G4SourceSpan) -> usize {
        let pos = self.leaves.len();
        self.leaves.push(LeafSlot {
            pos,
            matcher,
            display,
            span,
        });
        self.follow.push(BTreeSet::new());
        pos
    }

    fn token_label(&self, t: i32) -> String {
        if t == TOKEN_EOF {
            return "EOF".to_owned();
        }
        self.token_names
            .get(&t)
            .cloned()
            .unwrap_or_else(|| format!("TOK({t})"))
    }

    fn build_seq(&mut self, elements: &[Element]) -> (GlushkovFrag, Vec<ElemLeafRange>) {
        let mut acc = GlushkovFrag {
            nullable: true,
            first: Vec::new(),
            last: Vec::new(),
        };
        let mut ranges = Vec::with_capacity(elements.len());

        for elem in elements {
            let (frag, range) = self.build_elem(elem);
            ranges.push(range);
            for &l in &acc.last {
                for &f in &frag.first {
                    self.follow[l].insert(f);
                }
            }
            if acc.nullable {
                extend_unique(&mut acc.first, &frag.first);
            }
            if frag.nullable {
                extend_unique(&mut acc.last, &frag.last);
            } else {
                acc.last = frag.last;
            }
            acc.nullable = acc.nullable && frag.nullable;
        }

        (acc, ranges)
    }

    fn build_elem(&mut self, elem: &Element) -> (GlushkovFrag, ElemLeafRange) {
        let leaf_start = self.leaves.len();
        let mut block_alts = Vec::new();

        let base = match &elem.kind {
            ElementKind::Terminal(t) => {
                let display = self.token_label(t.token_type);
                let pos = self.add_leaf(SymbolMatcher::Token(t.token_type), display, elem.span);
                single_leaf_frag(pos)
            }
            ElementKind::Eof => {
                let pos =
                    self.add_leaf(SymbolMatcher::Token(TOKEN_EOF), "EOF".to_owned(), elem.span);
                single_leaf_frag(pos)
            }
            ElementKind::RuleCall(rc) => {
                let display = self
                    .rule_names
                    .get(rc.rule_index)
                    .cloned()
                    .unwrap_or_else(|| rc.name.clone());
                let pos = self.add_leaf(SymbolMatcher::Rule(rc.rule_index), display, elem.span);
                single_leaf_frag(pos)
            }
            ElementKind::Set { inverted, tokens } => {
                let ts: Vec<i32> = tokens.iter().map(|t| t.token.token_type).collect();
                let names: Vec<String> = ts.iter().map(|&t| self.token_label(t)).collect();
                let display = if *inverted {
                    format!("~({})", names.join("|"))
                } else {
                    format!("({})", names.join("|"))
                };
                let pos = self.add_leaf(
                    SymbolMatcher::TokenSet {
                        inverted: *inverted,
                        tokens: ts,
                    },
                    display,
                    elem.span,
                );
                single_leaf_frag(pos)
            }
            ElementKind::Wildcard => {
                let pos = self.add_leaf(SymbolMatcher::AnyToken, ".".to_owned(), elem.span);
                single_leaf_frag(pos)
            }
            ElementKind::Block(block) => {
                let mut nullable = false;
                let mut first = Vec::new();
                let mut last = Vec::new();
                let mut nullable_alts = 0usize;
                for alt in &block.alternatives {
                    let (f, alt_ranges) = self.build_seq(&alt.elements);
                    block_alts.push(alt_ranges);
                    if f.nullable {
                        nullable_alts += 1;
                    }
                    nullable |= f.nullable;
                    extend_unique(&mut first, &f.first);
                    extend_unique(&mut last, &f.last);
                }
                if nullable_alts > 1 {
                    self.nullable_loops
                        .push(format!("multi-nullable block at {:?}", elem.span));
                }
                GlushkovFrag {
                    nullable,
                    first,
                    last,
                }
            }
            ElementKind::Action | ElementKind::Predicate | ElementKind::Epsilon => GlushkovFrag {
                nullable: true,
                first: Vec::new(),
                last: Vec::new(),
            },
        };

        let leaf_end = self.leaves.len();
        let internal_follow = if matches!(elem.kind, ElementKind::Block(_)) {
            (leaf_start..leaf_end)
                .map(|u| self.follow[u].iter().copied().collect())
                .collect()
        } else {
            Vec::new()
        };
        let frag = self.apply_quantifier(base, elem.quantifier, elem.span);
        (
            frag,
            ElemLeafRange {
                leaves: leaf_start..leaf_end,
                block_alts,
                internal_follow,
            },
        )
    }

    fn apply_quantifier(
        &mut self,
        base: GlushkovFrag,
        quant: Quantifier,
        span: G4SourceSpan,
    ) -> GlushkovFrag {
        match quant {
            Quantifier::One => base,
            Quantifier::Optional { .. } => GlushkovFrag {
                nullable: true,
                first: base.first,
                last: base.last,
            },
            Quantifier::ZeroOrMore { .. } => {
                if base.nullable {
                    self.nullable_loops
                        .push(format!("nullable (...)* at {span:?}"));
                }
                for &l in &base.last {
                    for &f in &base.first {
                        self.follow[l].insert(f);
                    }
                }
                GlushkovFrag {
                    nullable: true,
                    first: base.first,
                    last: base.last,
                }
            }
            Quantifier::OneOrMore { .. } => {
                if base.nullable {
                    self.nullable_loops
                        .push(format!("nullable (...)+ at {span:?}"));
                }
                for &l in &base.last {
                    for &f in &base.first {
                        self.follow[l].insert(f);
                    }
                }
                base
            }
        }
    }

    fn finish(self, frag: GlushkovFrag, elem_leaves: Vec<ElemLeafRange>) -> GlushkovNfa {
        let follow = self
            .follow
            .into_iter()
            .map(|s| s.into_iter().collect())
            .collect();
        GlushkovNfa {
            leaves: self.leaves,
            nullable: frag.nullable,
            first: frag.first,
            last: frag.last,
            follow,
            nullable_loops: self.nullable_loops,
            elem_leaves,
        }
    }
}

fn single_leaf_frag(pos: usize) -> GlushkovFrag {
    GlushkovFrag {
        nullable: false,
        first: vec![pos],
        last: vec![pos],
    }
}

fn extend_unique(dst: &mut Vec<usize>, src: &[usize]) {
    for &x in src {
        if !dst.contains(&x) {
            dst.push(x);
        }
    }
}

impl GlushkovNfa {
    /// Builds a Glushkov position NFA from one authored `.g4` alternative.
    #[must_use]
    pub fn from_alternative(
        alt: &Alternative,
        rule_names: &[String],
        token_names: &HashMap<i32, String>,
    ) -> Self {
        let mut b = GlushkovBuilder::new(rule_names, token_names);
        let (frag, elem_leaves) = b.build_seq(&alt.elements);
        b.finish(frag, elem_leaves)
    }

    fn build_transitions(&self) -> (Alphabet, Vec<Vec<Vec<usize>>>) {
        let matchers: Vec<SymbolMatcher> = self.leaves.iter().map(|l| l.matcher.clone()).collect();
        let alphabet = Alphabet::from_matchers(&matchers);
        let n_leaves = self.leaves.len();
        let start = n_leaves;
        let n_states = n_leaves + 1;
        let n_syms = alphabet.symbols.len();
        let mut trans = vec![vec![Vec::new(); n_syms]; n_states];

        for (sym_idx, &sym) in alphabet.symbols.iter().enumerate() {
            for &pos in &self.first {
                if self.leaves[pos].matcher.matches_class(sym) {
                    trans[start][sym_idx].push(pos);
                }
            }
            for u in 0..n_leaves {
                for &v in &self.follow[u] {
                    if self.leaves[v].matcher.matches_class(sym) {
                        trans[u][sym_idx].push(v);
                    }
                }
            }
        }
        (alphabet, trans)
    }

    /// Classifies whether child-to-leaf binding is 1-unambiguous, finite-lookahead, or ambiguous.
    #[must_use]
    pub fn analyze_binding(&self) -> AltBindingKind {
        let (alphabet, trans) = self.build_transitions();
        let n_leaves = self.leaves.len();
        let n_states = n_leaves + 1;
        let n_syms = alphabet.symbols.len();

        let mut conflict_count = 0usize;
        for row in &trans {
            for targets in row {
                if targets.len() > 1 {
                    conflict_count += 1;
                }
            }
        }

        if conflict_count == 0 && self.nullable_loops.is_empty() {
            return AltBindingKind::OneUnambiguous;
        }

        if let Some(ambig) = self.find_internal_ambiguity(&alphabet, &trans, n_states, n_syms) {
            return ambig;
        }

        if !self.nullable_loops.is_empty() {
            return AltBindingKind::InternallyAmbiguous {
                witness_syms: Vec::new(),
                path_a: Vec::new(),
                path_b: Vec::new(),
                nullable_loops: self.nullable_loops.clone(),
            };
        }

        AltBindingKind::UnambiguousNeedsLookahead {
            conflict_count,
            fits_u64: n_leaves <= 64,
        }
    }

    fn find_internal_ambiguity(
        &self,
        alphabet: &Alphabet,
        trans: &[Vec<Vec<usize>>],
        n_states: usize,
        n_syms: usize,
    ) -> Option<AltBindingKind> {
        let start = self.leaves.len();
        let mut is_accept = vec![false; n_states];
        is_accept[start] = self.nullable;
        for &l in &self.last {
            is_accept[l] = true;
        }

        let live = compute_coreachable(&is_accept, trans, n_states);
        type ProdState = (usize, usize, bool);
        let init: ProdState = (start, start, false);
        let mut visited: HashMap<ProdState, Option<(ProdState, SymClass)>> = HashMap::new();
        visited.insert(init, None);
        let mut queue = VecDeque::new();
        queue.push_back(init);

        while let Some(cur @ (u, v, div)) = queue.pop_front() {
            if div && is_accept[u] && is_accept[v] {
                let mut syms = Vec::new();
                let mut path_a = Vec::new();
                let mut path_b = Vec::new();
                let mut walk = cur;
                while let Some((prev, sym)) = visited[&walk] {
                    syms.push(sym);
                    path_a.push(walk.0);
                    path_b.push(walk.1);
                    walk = prev;
                }
                syms.reverse();
                path_a.reverse();
                path_b.reverse();
                return Some(AltBindingKind::InternallyAmbiguous {
                    witness_syms: syms,
                    path_a,
                    path_b,
                    nullable_loops: self.nullable_loops.clone(),
                });
            }

            for sym_idx in 0..n_syms {
                let next_u = &trans[u][sym_idx];
                let next_v = &trans[v][sym_idx];
                if next_u.is_empty() || next_v.is_empty() {
                    continue;
                }
                for &nu in next_u {
                    if !live[nu] {
                        continue;
                    }
                    for &nv in next_v {
                        if !live[nv] {
                            continue;
                        }
                        let next_state = (nu, nv, div || (nu != nv));
                        if let std::collections::hash_map::Entry::Vacant(e) =
                            visited.entry(next_state)
                        {
                            e.insert(Some((cur, alphabet.symbols[sym_idx])));
                            queue.push_back(next_state);
                        }
                    }
                }
            }
        }
        None
    }

    /// Builds a deterministic single-pass transition table when this NFA is 1-unambiguous.
    #[must_use]
    pub fn one_unambiguous_table(&self) -> Option<OneUnambiguousTable> {
        let (alphabet, trans) = self.build_transitions();
        let mut det = Vec::with_capacity(trans.len());
        for row in trans {
            let mut det_row = Vec::with_capacity(row.len());
            for targets in row {
                if targets.len() > 1 {
                    return None;
                }
                det_row.push(targets.first().copied());
            }
            det.push(det_row);
        }
        Some(OneUnambiguousTable {
            alphabet,
            transitions: det,
        })
    }

    /// Builds compact `u64` bitmask tables for two-pass lookahead binding when `leaves.len() <= 64`.
    #[must_use]
    pub fn u64_lookahead_tables(&self) -> Option<U64LookaheadTables> {
        let n_leaves = self.leaves.len();
        if n_leaves > 64 {
            return None;
        }
        let matchers: Vec<SymbolMatcher> = self.leaves.iter().map(|l| l.matcher.clone()).collect();
        let alphabet = Alphabet::from_matchers(&matchers);

        let mut first_mask = 0u64;
        for &p in &self.first {
            first_mask |= 1u64 << p;
        }
        let mut last_mask = 0u64;
        for &p in &self.last {
            last_mask |= 1u64 << p;
        }

        let mut follow_masks = vec![0u64; n_leaves];
        let mut pred_masks = vec![0u64; n_leaves];
        for (u, outs) in self.follow.iter().enumerate() {
            for &v in outs {
                follow_masks[u] |= 1u64 << v;
                pred_masks[v] |= 1u64 << u;
            }
        }

        let mut sym_leaf_masks = vec![0u64; alphabet.symbols.len()];
        for (sym_idx, &sym) in alphabet.symbols.iter().enumerate() {
            let mut mask = 0u64;
            for (pos, leaf) in self.leaves.iter().enumerate() {
                if leaf.matcher.matches_class(sym) {
                    mask |= 1u64 << pos;
                }
            }
            sym_leaf_masks[sym_idx] = mask;
        }

        Some(U64LookaheadTables {
            alphabet,
            first_mask,
            last_mask,
            follow_masks,
            pred_masks,
            sym_leaf_masks,
        })
    }

    /// Reference runtime slot binder over a child-tag slice (used for testing and validation).
    pub fn bind_children(&self, tags: &[ChildTag]) -> Result<Vec<usize>, String> {
        let n = tags.len();
        if n == 0 {
            return if self.nullable {
                Ok(Vec::new())
            } else {
                Err("empty children slice not accepted by alternative".to_owned())
            };
        }

        let mut active: Vec<Vec<usize>> = Vec::with_capacity(n);
        let cur: Vec<usize> = self
            .first
            .iter()
            .copied()
            .filter(|&p| self.leaves[p].matcher.matches_tag(tags[0]))
            .collect();
        if cur.is_empty() {
            return Err(format!("child 0 ({:?}) rejected by alternative", tags[0]));
        }
        active.push(cur);

        for (i, &tag) in tags.iter().enumerate().skip(1) {
            let mut next = Vec::new();
            for &u in &active[i - 1] {
                for &v in &self.follow[u] {
                    if self.leaves[v].matcher.matches_tag(tag) && !next.contains(&v) {
                        next.push(v);
                    }
                }
            }
            if next.is_empty() {
                return Err(format!("child {i} ({tag:?}) rejected by alternative"));
            }
            active.push(next);
        }

        let final_pos = active[n - 1]
            .iter()
            .copied()
            .find(|p| self.last.contains(p))
            .ok_or_else(|| "alternative did not reach an accepting position".to_owned())?;

        let mut preds = vec![Vec::new(); self.leaves.len()];
        for (u, outs) in self.follow.iter().enumerate() {
            for &v in outs {
                preds[v].push(u);
            }
        }

        let mut assigned = vec![0usize; n];
        assigned[n - 1] = final_pos;
        for i in (1..n).rev() {
            let cur_pos = assigned[i];
            let prev = active[i - 1]
                .iter()
                .copied()
                .find(|u| preds[cur_pos].contains(u))
                .ok_or_else(|| format!("backward trace failed at index {i}"))?;
            assigned[i - 1] = prev;
        }

        Ok(assigned)
    }
}

fn compute_coreachable(
    is_accept: &[bool],
    trans: &[Vec<Vec<usize>>],
    n_states: usize,
) -> Vec<bool> {
    let mut rev_adj = vec![Vec::new(); n_states];
    for (u, row) in trans.iter().enumerate() {
        for targets in row {
            for &v in targets {
                rev_adj[v].push(u);
            }
        }
    }
    let mut live = vec![false; n_states];
    let mut q = VecDeque::new();
    for (u, &acc) in is_accept.iter().enumerate() {
        if acc {
            live[u] = true;
            q.push_back(u);
        }
    }
    while let Some(v) = q.pop_front() {
        for &u in &rev_adj[v] {
            if !live[u] {
                live[u] = true;
                q.push_back(u);
            }
        }
    }
    live
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
enum RuleNfaState {
    Start,
    Leaf(usize, usize),
}

impl CompiledRuleAutomaton {
    /// Compiles one [`ParserRule`] into an outer-alternative dispatch DFA plus per-alt Glushkov NFAs.
    #[must_use]
    pub fn compile(
        rule: &ParserRule,
        has_alt_labels: bool,
        rule_names: &[String],
        token_names: &HashMap<i32, String>,
    ) -> Self {
        let alts: Vec<ProjectedAlt> = rule
            .alternatives
            .iter()
            .enumerate()
            .map(|(alt_index, alt)| {
                let nfa = GlushkovNfa::from_alternative(alt, rule_names, token_names);
                let binding_kind = nfa.analyze_binding();
                ProjectedAlt {
                    alt_index,
                    alt_label: alt.label.clone(),
                    nfa,
                    binding_kind,
                }
            })
            .collect();

        let all_matchers: Vec<SymbolMatcher> = alts
            .iter()
            .flat_map(|a| a.nfa.leaves.iter().map(|l| l.matcher.clone()))
            .collect();
        let alphabet = Alphabet::from_matchers(&all_matchers);
        let (dfa_states, outer_ambiguities) = build_outer_dfa(&alts, &alphabet);

        Self {
            rule_index: rule.index,
            rule_name: rule.name.clone(),
            left_recursive: rule.left_recursive,
            has_alt_labels,
            alts,
            alphabet,
            dfa_states,
            outer_ambiguities,
        }
    }

    /// Dispatches a runtime `children_slice()` tag sequence to `(alt_index, leaf_positions)`.
    pub fn match_children(&self, tags: &[ChildTag]) -> Result<(usize, Vec<usize>), String> {
        let mut state = 0usize;
        for (i, &tag) in tags.iter().enumerate() {
            let Some(sym_idx) = self.alphabet.classify(tag) else {
                return Err(format!(
                    "rule `{}`: child {i} ({tag:?}) not in rule alphabet",
                    self.rule_name
                ));
            };
            let Some(next) = self.dfa_states[state].transitions[sym_idx] else {
                return Err(format!(
                    "rule `{}`: DFA dead transition at child {i} ({tag:?}) from state {state}",
                    self.rule_name
                ));
            };
            state = next;
        }

        let accepting = &self.dfa_states[state].accepting_alts;
        if accepting.is_empty() {
            return Err(format!(
                "rule `{}`: ended in non-accepting DFA state {state} after {} children",
                self.rule_name,
                tags.len()
            ));
        }

        let alt_idx = accepting[0];
        let positions = self.alts[alt_idx].nfa.bind_children(tags)?;
        Ok((alt_idx, positions))
    }
}

fn build_outer_dfa(
    alts: &[ProjectedAlt],
    alphabet: &Alphabet,
) -> (Vec<DfaState>, Vec<OuterAmbiguity>) {
    let n_syms = alphabet.symbols.len();
    let start_accepts: Vec<usize> = alts
        .iter()
        .enumerate()
        .filter_map(|(i, a)| a.nfa.nullable.then_some(i))
        .collect();

    let mut start_trans: Vec<Vec<RuleNfaState>> = vec![Vec::new(); n_syms];
    let mut leaf_trans: Vec<Vec<Vec<Vec<RuleNfaState>>>> = Vec::with_capacity(alts.len());

    for (alt_idx, alt) in alts.iter().enumerate() {
        let nfa = &alt.nfa;
        for (sym_idx, &sym) in alphabet.symbols.iter().enumerate() {
            for &pos in &nfa.first {
                if nfa.leaves[pos].matcher.matches_class(sym) {
                    start_trans[sym_idx].push(RuleNfaState::Leaf(alt_idx, pos));
                }
            }
        }
        let mut per_leaf = vec![vec![Vec::new(); n_syms]; nfa.leaves.len()];
        for u in 0..nfa.leaves.len() {
            for (sym_idx, &sym) in alphabet.symbols.iter().enumerate() {
                for &v in &nfa.follow[u] {
                    if nfa.leaves[v].matcher.matches_class(sym) {
                        per_leaf[u][sym_idx].push(RuleNfaState::Leaf(alt_idx, v));
                    }
                }
            }
        }
        leaf_trans.push(per_leaf);
    }

    let mut state_map: BTreeMap<Vec<RuleNfaState>, usize> = BTreeMap::new();
    let mut dfa_states: Vec<DfaState> = Vec::new();
    let mut queue: VecDeque<Vec<RuleNfaState>> = VecDeque::new();
    let mut parent: Vec<Option<(usize, SymClass)>> = vec![None];

    let init_set = vec![RuleNfaState::Start];
    state_map.insert(init_set.clone(), 0);
    dfa_states.push(DfaState {
        transitions: vec![None; n_syms],
        accepting_alts: start_accepts,
    });
    queue.push_back(init_set);

    while let Some(subset) = queue.pop_front() {
        let cur_id = state_map[&subset];
        for sym_idx in 0..n_syms {
            let mut next_set: BTreeSet<RuleNfaState> = BTreeSet::new();
            for &s in &subset {
                match s {
                    RuleNfaState::Start => {
                        for &ns in &start_trans[sym_idx] {
                            next_set.insert(ns);
                        }
                    }
                    RuleNfaState::Leaf(alt_idx, pos) => {
                        for &ns in &leaf_trans[alt_idx][pos][sym_idx] {
                            next_set.insert(ns);
                        }
                    }
                }
            }
            if next_set.is_empty() {
                continue;
            }
            let next_vec: Vec<RuleNfaState> = next_set.into_iter().collect();
            let next_id = if let Some(&existing) = state_map.get(&next_vec) {
                existing
            } else {
                let id = dfa_states.len();
                let mut accepting = Vec::new();
                for &s in &next_vec {
                    if let RuleNfaState::Leaf(alt_idx, pos) = s
                        && alts[alt_idx].nfa.last.contains(&pos)
                        && !accepting.contains(&alt_idx)
                    {
                        accepting.push(alt_idx);
                    }
                }
                accepting.sort_unstable();
                state_map.insert(next_vec.clone(), id);
                dfa_states.push(DfaState {
                    transitions: vec![None; n_syms],
                    accepting_alts: accepting,
                });
                parent.push(Some((cur_id, alphabet.symbols[sym_idx])));
                queue.push_back(next_vec);
                id
            };
            dfa_states[cur_id].transitions[sym_idx] = Some(next_id);
        }
    }

    let outer_ambiguities = collect_outer_ambiguities(&dfa_states, &parent);
    (dfa_states, outer_ambiguities)
}

fn collect_outer_ambiguities(
    dfa_states: &[DfaState],
    parent: &[Option<(usize, SymClass)>],
) -> Vec<OuterAmbiguity> {
    let mut ambig_by_alts: BTreeMap<Vec<usize>, Vec<SymClass>> = BTreeMap::new();
    for (state_id, st) in dfa_states.iter().enumerate() {
        if st.accepting_alts.len() > 1 {
            let mut witness = Vec::new();
            let mut walk = state_id;
            while let Some((p, sym)) = parent[walk] {
                witness.push(sym);
                walk = p;
            }
            witness.reverse();
            ambig_by_alts
                .entry(st.accepting_alts.clone())
                .and_modify(|existing| {
                    if witness.len() < existing.len() {
                        *existing = witness.clone();
                    }
                })
                .or_insert(witness);
        }
    }
    ambig_by_alts
        .into_iter()
        .map(|(alts, witness_syms)| OuterAmbiguity { alts, witness_syms })
        .collect()
}

/// Formats one [`SymClass`] for diagnostics.
#[must_use]
pub fn format_sym(sym: SymClass, grammar: &GrammarSchema) -> String {
    match sym {
        SymClass::Rule(r) => grammar
            .parser
            .rules
            .get(r)
            .map_or_else(|| format!("rule#{r}"), |rule| rule.name.clone()),
        SymClass::Token(t) => grammar.token_label(t),
        SymClass::OtherToken => "<other token>".to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::schemas::{AsdlSchema, GrammarSchema};

    #[test]
    fn projects_lowering_grammar_and_asdl() {
        let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let grammar =
            GrammarSchema::load(&manifest.join("grammars/Lowering.g4"), &[], Some(&manifest))
                .expect("load Lowering.g4");
        let asdl = AsdlSchema::load(
            &manifest.join("schema/lowering.asdl"),
            Some("Lowering"),
            Some(&manifest),
        )
        .expect("load lowering.asdl");
        assert!(asdl.has_span_type);

        let projected = ProjectedCst::compile(&grammar);
        assert_eq!(projected.rules.len(), grammar.parser.rules.len());
        for rule in &projected.rules {
            assert!(
                rule.outer_ambiguities.is_empty(),
                "unexpected outer ambiguity in rule `{}`: {:?}",
                rule.rule_name,
                rule.outer_ambiguities
            );
            for alt in &rule.alts {
                assert!(
                    !matches!(alt.binding_kind, AltBindingKind::InternallyAmbiguous { .. }),
                    "unexpected internal ambiguity in `{}` alt #{}",
                    rule.rule_name,
                    alt.alt_index
                );
            }
        }

        let decl_idx = grammar.rule_by_name["decl"];
        assert!(projected.rule(decl_idx).has_alt_labels);
        let spec_idx = grammar.rule_by_name["spec"];
        assert!(!projected.rule(spec_idx).has_alt_labels);
    }
}
