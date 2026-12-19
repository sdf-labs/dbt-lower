//! Typed semantic representations for `dbt-lower`.

use std::collections::{BTreeSet, HashSet};
use std::fmt;

use crate::ast::{BinOp, Span, UnaryOp};
use crate::schemas::{CtorTarget, GrammarSchema};

/// Index of a declared lowering rule in [`TypedSpec::rules`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct RuleId(pub usize);

/// Index of a declared `extern fn` in [`TypedSpec::extern_fns`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct ExternFnId(pub usize);

/// Index of a declared local `fn` helper in [`TypedSpec::local_fns`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct LocalFnId(pub usize);

/// Built-in ASDL primitive types.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum BuiltinTy {
    /// `byte` (`u8`).
    Byte,
    /// `int` (`i32`).
    Int,
    /// `long` (`i64`).
    Long,
    /// `bool`.
    Bool,
    /// `identifier` (`dbt_asdl::Identifier`).
    Identifier,
    /// `string` (`&'a str`).
    String,
}

impl BuiltinTy {
    /// Parses an ASDL built-in type name.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "byte" => Some(Self::Byte),
            "int" => Some(Self::Int),
            "long" => Some(Self::Long),
            "bool" => Some(Self::Bool),
            "identifier" => Some(Self::Identifier),
            "string" => Some(Self::String),
            _ => None,
        }
    }

    /// Returns the ASDL name of this built-in.
    #[must_use]
    pub const fn asdl_name(self) -> &'static str {
        match self {
            Self::Byte => "byte",
            Self::Int => "int",
            Self::Long => "long",
            Self::Bool => "bool",
            Self::Identifier => "identifier",
            Self::String => "string",
        }
    }

    /// Returns `true` for integer scalar built-ins (`byte`, `int`, `long`).
    #[must_use]
    pub const fn is_integer(self) -> bool {
        matches!(self, Self::Byte | Self::Int | Self::Long)
    }
}

/// Static semantic type in the `.lower` type system.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Ty {
    /// Named user-defined ASDL type (product, simple sum, or compound sum).
    Asdl(String),
    /// Built-in ASDL scalar/string/identifier type.
    Builtin(BuiltinTy),
    /// Unrefined CST terminal token (`&'p CommonToken<'i>`).
    Token,
    /// Refined finite set of terminal token type IDs (subtype of [`Ty::Token`]).
    TokenSet(Vec<i32>),
    /// Raw CST rule context (`@rule_name`).
    CstRule(usize),
    /// Optional value (`T?` / `Option<T>`).
    Option(Box<Ty>),
    /// Sequence value (`T*` / `T+` / `Vec<T>`).
    List(Box<Ty>),
    /// Tuple value `(T1, T2, ...)`.
    Tuple(Vec<Ty>),
    /// Unit type `()` (also used for presence-only optional EBNF groups).
    Unit,
    /// Diverging type (`unsupported!(...)`).
    Never,
    /// Error-recovery sentinel type.
    Error,
}

impl Ty {
    /// Formats this type for human-readable diagnostics.
    #[must_use]
    pub fn display(&self, grammar: &GrammarSchema) -> String {
        match self {
            Self::Asdl(name) => name.clone(),
            Self::Builtin(b) => b.asdl_name().to_owned(),
            Self::Token => "token".to_owned(),
            Self::TokenSet(ids) => {
                let names: Vec<String> = ids.iter().map(|&id| grammar.token_label(id)).collect();
                format!("({})", names.join(" | "))
            }
            Self::CstRule(idx) => format!("@{}", grammar.rule(*idx).name),
            Self::Option(inner) => format!("{}?", inner.display(grammar)),
            Self::List(inner) => format!("{}*", inner.display(grammar)),
            Self::Tuple(elems) => {
                let parts: Vec<String> = elems.iter().map(|e| e.display(grammar)).collect();
                format!("({})", parts.join(", "))
            }
            Self::Unit => "()".to_owned(),
            Self::Never => "!".to_owned(),
            Self::Error => "<error>".to_owned(),
        }
    }

    /// Returns `true` when `Ty::Never` appears anywhere inside this type.
    #[must_use]
    pub fn contains_any_never(&self) -> bool {
        match self {
            Self::Never => true,
            Self::Option(inner) | Self::List(inner) => inner.contains_any_never(),
            Self::Tuple(elems) => elems.iter().any(Self::contains_any_never),
            _ => false,
        }
    }

    /// Returns `true` when `Ty::Never` appears inside a container (`Option`, `List`, or `Tuple`).
    #[must_use]
    pub fn contains_unbound_never(&self) -> bool {
        match self {
            Self::Option(inner) | Self::List(inner) => inner.contains_any_never(),
            Self::Tuple(elems) => elems.iter().any(Self::contains_any_never),
            _ => false,
        }
    }

    /// Returns `true` when `Ty::Error` appears anywhere inside this type.
    #[must_use]
    pub fn contains_error(&self) -> bool {
        match self {
            Self::Error => true,
            Self::Option(inner) | Self::List(inner) => inner.contains_error(),
            Self::Tuple(elems) => elems.iter().any(Self::contains_error),
            _ => false,
        }
    }

    /// Collects the ASDL type names referenced by this type expression.
    pub fn collect_asdl_type_names(&self, out: &mut BTreeSet<String>) {
        match self {
            Self::Asdl(name) => {
                out.insert(name.clone());
            }
            Self::Option(inner) | Self::List(inner) => inner.collect_asdl_type_names(out),
            Self::Tuple(elems) => {
                for elem in elems {
                    elem.collect_asdl_type_names(out);
                }
            }
            Self::Builtin(_)
            | Self::Token
            | Self::TokenSet(_)
            | Self::CstRule(_)
            | Self::Unit
            | Self::Never
            | Self::Error => {}
        }
    }
}

impl fmt::Display for BuiltinTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.asdl_name())
    }
}

/// Implicit type-directed coercion inserted by `sema`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Coercion {
    /// No conversion required.
    Identity,
    /// Implicit 0-extra-argument lowering rule invocation (`@rule -> T`).
    LowerRule {
        /// Target lowering rule.
        rule_id: RuleId,
    },
    /// Lifts an inner coercion across `Option<A> -> Option<B>`.
    MapOption(Box<Coercion>),
    /// Lifts an inner coercion across `List<A> -> List<B>`.
    MapList(Box<Coercion>),
    /// Lifts element coercions across a tuple `(A1, A2, ...) -> (B1, B2, ...)`.
    MapTuple(Vec<Coercion>),
    /// Wraps a non-optional value into `Some(...)` after applying an inner coercion.
    WrapSome(Box<Coercion>),
    /// Widens a finite [`Ty::TokenSet`] to [`Ty::Token`].
    WidenToken,
    /// Converts an integer scalar to another integer built-in (`byte`, `int`, `long`).
    IntCast(BuiltinTy),
}

/// Quantifier cardinality of a structured tuple-capturing EBNF group.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GroupCard {
    /// Required single group (`(a=A b=B)`).
    One,
    /// Optional group (`opt=(a=A b=B)?`).
    Optional,
    /// Repeated group (`items+=(a=A b=B)*` or `+`).
    List,
}

/// Disjoint-choice uninhabited-row constraints indexed by variable name.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ChoiceConstraints {
    /// Sets of optional binding names that cannot all be `None` simultaneously.
    pub non_all_none: Vec<Vec<String>>,
    /// Pairs of optional binding names that cannot both be `Some` simultaneously.
    pub mutually_exclusive: Vec<(String, String)>,
}

/// Disjoint-choice uninhabited-row constraints indexed by tuple column position.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TupleChoiceConstraints {
    /// Sets of tuple column indices (`Option<_>`) that cannot all be `None`.
    pub non_all_none: Vec<Vec<usize>>,
    /// Pairs of tuple column indices (`Option<_>`) that cannot both be `Some`.
    pub mutually_exclusive: Vec<(usize, usize)>,
}

impl TupleChoiceConstraints {
    /// Returns `true` when no uninhabited constraints are recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.non_all_none.is_empty() && self.mutually_exclusive.is_empty()
    }
}
/// How one EBNF-pattern variable captures children from Glushkov leaf hits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SlotCapture {
    /// Required single child rule context.
    SingleRule {
        /// Grammar rule index of the captured child.
        rule_index: usize,
        /// Glushkov leaf indices that bind this variable.
        leaves: Vec<usize>,
    },
    /// Optional child rule context.
    OptionalRule {
        /// Grammar rule index of the captured child.
        rule_index: usize,
        /// Glushkov leaf indices that bind this variable.
        leaves: Vec<usize>,
    },
    /// Repeated child rule contexts.
    ListRule {
        /// Grammar rule index of the captured children.
        rule_index: usize,
        /// Glushkov leaf indices that append to this variable.
        leaves: Vec<usize>,
    },
    /// Required single terminal token.
    SingleToken {
        /// Glushkov leaf indices that bind this variable.
        leaves: Vec<usize>,
    },
    /// Optional terminal token.
    OptionalToken {
        /// Glushkov leaf indices that bind this variable.
        leaves: Vec<usize>,
    },
    /// Repeated terminal tokens.
    ListToken {
        /// Glushkov leaf indices that append to this variable.
        leaves: Vec<usize>,
    },
    /// Presence-only optional group (`Option<()>`), set to `Some(())` when any trigger leaf hits.
    PresenceGroup {
        /// Glushkov leaf indices that mark the group present.
        trigger_leaves: Vec<usize>,
    },
    /// Required heterogeneous rule choice (`x=(RuleA | RuleB)` or `(x=RuleA | x=RuleB)`),
    /// lowered eagerly during cursor binding to a common target type.
    SingleRuleUnion {
        /// `(grammar_rule_index, callee_rule_id, leaves)` per rule variant.
        entries: Vec<(usize, RuleId, Vec<usize>)>,
    },
    /// Optional heterogeneous rule choice.
    OptionalRuleUnion {
        /// `(grammar_rule_index, callee_rule_id, leaves)` per rule variant.
        entries: Vec<(usize, RuleId, Vec<usize>)>,
    },
    /// Repeated heterogeneous rule choice.
    ListRuleUnion {
        /// `(grammar_rule_index, callee_rule_id, leaves)` per rule variant.
        entries: Vec<(usize, RuleId, Vec<usize>)>,
    },
    /// Structured tuple-capturing EBNF group (`items+=(e=expr (_=AS? al=id_)?)*`, `opt=(a=A b=B)?`).
    TupleGroup {
        /// Outer quantifier cardinality of the group.
        card: GroupCard,
        /// Inclusive start leaf index of this block in the alternative's Glushkov NFA.
        leaf_start: usize,
        /// Exclusive end leaf index of this block in the alternative's Glushkov NFA.
        leaf_end: usize,
        /// Internal Glushkov follow edges per leaf (`leaf - leaf_start`) within a single iteration.
        internal_follow: Vec<Vec<usize>>,
        /// Per-iteration inner field slots in authored order.
        fields: Vec<BoundSlot>,
        /// Intra-iteration disjoint-choice constraints over tuple field indices.
        constraints: TupleChoiceConstraints,
    },
}

/// One local variable bound by an EBNF arm pattern.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundSlot {
    /// Bound variable name.
    pub name: String,
    /// Source span of the binding in `.lower`.
    pub span: Span,
    /// Inferred semantic type of the binding.
    pub ty: Ty,
    /// Glushkov leaf capture descriptor.
    pub capture: SlotCapture,
}

/// One resolved shallow entry inside `#[produces(...)]`.
#[derive(Clone, Debug)]
pub enum ProducesItemSpec {
    /// Marks `target` inhabited with either all non-`span` fields (`None`) or an explicit field subset (`Some`).
    Ctor {
        /// Resolved ASDL product or sum constructor.
        target: CtorTarget,
        /// Explicit populated field subset, or `None` for all non-`span` fields.
        fields: Option<BTreeSet<String>>,
    },
    /// Marks no new constructors inhabited and adds `fields` to already-inhabited variants of sum `type_name`.
    WildcardFields {
        /// ASDL sum type name.
        type_name: String,
        /// Populated fields to apply across inhabited variants.
        fields: BTreeSet<String>,
    },
}

/// Resolved shallow contract declared by `#[produces(...)]`.
#[derive(Clone, Debug)]
pub struct ProducesSpec {
    /// Resolved shallow entries that the escape hatch can construct or mutate.
    pub items: Vec<ProducesItemSpec>,
    /// Source span of the `#[produces(...)]` attribute.
    pub span: Span,
}

/// Declared `extern fn` signature.
#[derive(Clone, Debug)]
pub struct TypedExternFn {
    /// Identifier of the `extern fn`.
    pub id: ExternFnId,
    /// Function name.
    pub name: String,
    /// Formal parameters `(name, ty)`.
    pub params: Vec<(String, Ty)>,
    /// Unwrapped return type (with `Result<T>` peeled off).
    pub ret_ty: Ty,
    /// Whether the `extern fn` returns `Result<T, Self::Error>`.
    pub fallible: bool,
    /// Optional resolved `#[produces(...)]` constructor subset.
    pub produces: Option<ProducesSpec>,
    /// Declaration span.
    pub span: Span,
}

/// Declared private `fn` helper.
#[derive(Clone, Debug)]
pub struct TypedLocalFn {
    /// Unique local function ID.
    pub id: LocalFnId,
    /// Function name.
    pub name: String,
    /// Formal parameters `(name, ty)`.
    pub params: Vec<(String, Ty)>,
    /// Unwrapped semantic return type.
    pub ret_ty: Ty,
    /// Computed fallibility bit (after fixed-point propagation).
    pub fallible: bool,
    /// Typed body expression.
    pub body: TypedExpr,
    /// Direct lowering rules called by this helper.
    pub callees: HashSet<RuleId>,
    /// Direct local `fn` helpers called by this helper.
    pub local_callees: HashSet<LocalFnId>,
    /// Raw `@rule` grammar indices passed to `extern fn`.
    pub extern_cst_leaves: HashSet<usize>,
    /// Inline CST `match` sites recorded inside this helper.
    pub inline_cst_matches: Vec<InlineCstMatchSite>,
    /// Source span of the declaration.
    pub span: Span,
}

/// Kind of a declared lowering rule.
#[derive(Clone, Debug)]
pub enum TypedRuleKind {
    /// `extern rule name(ctx, params...) -> ret;`
    Extern {
        /// Name of the CST context parameter.
        ctx_param: String,
        /// Whether the declared return type is `Result<T>`.
        declared_fallible: bool,
        /// Optional resolved `#[produces(...)]` constructor subset.
        produces: Option<ProducesSpec>,
    },
    /// `unwrap rule R -> T;`
    Unwrap {
        /// Per-alternative child delegation `(alt_index, child_leaf_pos, child_rule_idx, callee_rule_id)`.
        delegations: Vec<UnwrapAlt>,
    },
    /// `rule R(...) -> T = body;` or `rule R -> T { arms... }`
    Arms {
        /// Typed arms in authored order.
        arms: Vec<TypedRuleArm>,
    },
    /// `rule R -> T = token_map { ... };`
    TokenMap {
        /// Typed token-map arms in authored order.
        arms: Vec<TypedTokenMapArm>,
    },
}

/// One alternative delegation inside an `unwrap rule`.
#[derive(Clone, Debug)]
pub struct UnwrapAlt {
    /// Grammar alternative index.
    pub alt_index: usize,
    /// Leaf position of the single delegated child rule call.
    pub child_leaf_pos: usize,
    /// Grammar rule index of the delegated child.
    pub child_rule_index: usize,
    /// Resolved target lowering rule for the delegated child.
    pub callee_rule_id: RuleId,
}

/// One typed arm inside a `rule` or inline CST `match`.
#[derive(Clone, Debug)]
pub struct TypedRuleArm {
    /// Optional `#altLabel` specified in the pattern.
    pub alt_label: Option<String>,
    /// Grammar alternative indices matched by this arm (1 for normal arms, >= 0 for catch-all arms).
    pub matched_alts: Vec<usize>,
    /// Whether this arm is a single-token wildcard (`tok @ _` or `_`).
    pub is_token_wildcard: bool,
    /// Bound token variable name when `is_token_wildcard` uses `tok @ _`.
    pub wildcard_binding: Option<String>,
    /// Whether this arm is a general catch-all (`_` or `..`) covering all remaining alternatives.
    pub is_catch_all: bool,
    /// EBNF-pattern variable bindings (per matched alternative; empty for token wildcards/catch-all).
    pub slots: Vec<BoundSlot>,
    /// Typed RHS expression.
    pub body: TypedExpr,
    /// Source span of the arm.
    pub span: Span,
}

/// One typed arm inside a `token_map` rule.
#[derive(Clone, Debug)]
pub struct TypedTokenMapArm {
    /// Token pattern choices matched by this arm.
    pub patterns: Vec<TypedTokenPat>,
    /// Typed RHS expression.
    pub body: TypedExpr,
    /// Source span of the arm.
    pub span: Span,
}

/// Resolved token pattern inside a `token_map`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypedTokenPat {
    /// Specific token type ID.
    Token(i32),
    /// Wildcard `_`.
    Any,
    /// Bound wildcard `tok @ _`.
    BindAny(String),
}

/// One typed lowering rule declaration.
#[derive(Clone, Debug)]
pub struct TypedRule {
    /// Unique rule ID.
    pub id: RuleId,
    /// Declared rule name (matches a `.g4` parser rule name).
    pub name: String,
    /// Target `.g4` parser rule index.
    pub grammar_rule_index: usize,
    /// Whether marked `entry`.
    pub is_entry: bool,
    /// Whether marked `default`.
    pub is_default: bool,
    /// Extra inherited parameters `(name, ty)`.
    pub params: Vec<(String, Ty)>,
    /// Unwrapped semantic return type.
    pub ret_ty: Ty,
    /// Computed fallibility bit (after fixed-point propagation).
    pub fallible: bool,
    /// Rule implementation body.
    pub kind: TypedRuleKind,
    /// Direct lowering rules called by this rule (for reachability & fallibility).
    pub callees: HashSet<RuleId>,
    /// Direct local `fn` helpers called by this rule (for reachability & fallibility).
    pub local_callees: HashSet<LocalFnId>,
    /// Raw `@rule` grammar indices passed to `extern fn` (explicit Rust boundary leaves).
    pub extern_cst_leaves: HashSet<usize>,
    /// Inline CST `match` sites recorded inside this rule (for Level-1 / Level-2 checking).
    pub inline_cst_matches: Vec<InlineCstMatchSite>,
    /// Whether any arm failed EBNF alignment during `sema` (suppresses cascading Level-1 noise).
    pub had_arm_alignment_error: bool,
    /// Source span of the declaration.
    pub span: Span,
}

/// Record of an inline `match` over a `@rule` CST value.
#[derive(Clone, Debug)]
pub struct InlineCstMatchSite {
    /// Matched `.g4` parser rule index.
    pub grammar_rule_index: usize,
    /// Covered alternative indices across the `match` arms.
    pub covered_alts: Vec<usize>,
    /// Whether a catch-all `_` arm was present.
    pub has_wildcard: bool,
    /// Source span of the `match` expression.
    pub span: Span,
}

/// Typed expression node with inferred type and optional implicit coercion.
#[derive(Clone, Debug)]
pub struct TypedExpr {
    /// Semantic type BEFORE `coercion` is applied.
    pub ty: Ty,
    /// Semantic type AFTER `coercion` is applied.
    pub coerced_ty: Ty,
    /// Implicit coercion to apply to the evaluated value.
    pub coercion: Coercion,
    /// Expression payload.
    pub kind: TypedExprKind,
    /// Source span.
    pub span: Span,
}

/// Typed expression payload.
#[derive(Clone, Debug)]
pub enum TypedExprKind {
    /// Local variable or parameter reference.
    Var(String),
    /// `None` literal for `Option<T>`.
    NoneLit,
    /// 0-ary ASDL constructor (simple sum or attribute-only compound sum).
    UnitCtor {
        /// Resolved ASDL constructor target.
        target: CtorTarget,
        /// Auto-filled default fields (for example `span` on attribute-only compound sum).
        defaults: Vec<(String, DefaultFieldValue)>,
    },
    /// Token-ID comparison (`tok == TOK` or `tok != TOK`).
    TokenTypeEq {
        /// Token expression (`&'p CommonToken<'i>`).
        tok: Box<TypedExpr>,
        /// Grammar token type constant ID to compare against.
        token_id: i32,
        /// `true` for `!=`, `false` for `==`.
        negated: bool,
    },
    /// String literal.
    StrLit(String),
    /// Integer literal.
    IntLit(i64),
    /// Boolean literal.
    BoolLit(bool),
    /// `@span` expression.
    CurrentSpan,
    /// ASDL struct or compound-sum constructor literal.
    StructLit {
        /// Resolved ASDL constructor or product target.
        target: CtorTarget,
        /// Explicitly initialized fields `(asdl_field_name, expr)`.
        fields: Vec<(String, TypedExpr)>,
        /// Omitted fields filled with canonical ASDL elision defaults.
        defaults: Vec<(String, DefaultFieldValue)>,
    },
    /// ASDL product record update (`Product { field: val, ..base }`).
    StructUpdate {
        /// Resolved ASDL product target.
        target: CtorTarget,
        /// Base product expression cloned for omitted fields.
        base: Box<TypedExpr>,
        /// Explicitly overridden fields `(asdl_field_name, expr)`.
        fields: Vec<(String, TypedExpr)>,
    },
    /// ASDL compound-sum shared-attribute update (`SumType { attr: val, ..base }`).
    SumAttrUpdate {
        /// ASDL compound-sum type name.
        type_name: String,
        /// Base sum expression matched across all variants.
        base: Box<TypedExpr>,
        /// Explicitly overridden shared attributes `(asdl_attr_name, expr)`.
        fields: Vec<(String, TypedExpr)>,
    },
    /// List literal `[e1, e2, ...]`.
    ListLit(Vec<TypedExpr>),
    /// Tuple literal `(e1, e2, ...)` or unit `()`.
    TupleLit(Vec<TypedExpr>),
    /// `Some(expr)` wrapper.
    SomeWrap(Box<TypedExpr>),
    /// `span_of(expr)` helper call.
    SpanOf {
        /// Target expression (`@rule`, `token`, or ASDL node with `span` attribute).
        target: Box<TypedExpr>,
        /// Kind of `span_of` target.
        target_kind: SpanOfKind,
    },
    /// `zip(a, b)` helper call.
    Zip(Box<TypedExpr>, Box<TypedExpr>),
    /// `fold_left(init, iter, |acc, item| body)`.
    FoldLeft {
        /// Initial accumulator expression.
        init: Box<TypedExpr>,
        /// Sequence expression to fold over.
        iter: Box<TypedExpr>,
        /// Accumulator binding pattern.
        acc_pat: TypedClosurePat,
        /// Element binding pattern.
        item_pat: TypedClosurePat,
        /// Fold body expression.
        body: Box<TypedExpr>,
    },
    /// `map(iter, |item| body)`.
    MapList {
        /// Sequence expression to map over.
        iter: Box<TypedExpr>,
        /// Element binding pattern.
        item_pat: TypedClosurePat,
        /// Mapping body expression.
        body: Box<TypedExpr>,
    },
    /// `flat_map(iter, |item| list_body)`.
    FlatMapList {
        /// Sequence expression to map and flatten over.
        iter: Box<TypedExpr>,
        /// Element binding pattern.
        item_pat: TypedClosurePat,
        /// Mapping body returning a list.
        body: Box<TypedExpr>,
    },
    /// `opt.map(|x| body)`.
    OptionMap {
        /// Optional receiver expression.
        receiver: Box<TypedExpr>,
        /// Inner value binding pattern.
        param_pat: TypedClosurePat,
        /// Mapping body expression.
        body: Box<TypedExpr>,
    },
    /// `opt.and_then(|x| opt_body)`.
    OptionAndThen {
        /// Optional receiver expression.
        receiver: Box<TypedExpr>,
        /// Inner value binding pattern.
        param_pat: TypedClosurePat,
        /// Mapping body returning an optional value.
        body: Box<TypedExpr>,
    },
    /// Call to a declared `extern fn`.
    ExternCall {
        /// Callee `extern fn` ID.
        fn_id: ExternFnId,
        /// Evaluated arguments.
        args: Vec<TypedExpr>,
    },
    /// Call to a declared private `fn` helper.
    LocalFnCall {
        /// Callee local `fn` ID.
        fn_id: LocalFnId,
        /// Evaluated arguments.
        args: Vec<TypedExpr>,
    },
    /// Built-in method call (`.is_some()`, `.is_none()`, `.is_empty()`, `.len()`, `.text()`, `.trim()`, `.unwrap_or(...)`).
    MethodCall {
        /// Receiver expression.
        receiver: Box<TypedExpr>,
        /// Method kind.
        method: BuiltinMethod,
        /// Method arguments.
        args: Vec<TypedExpr>,
    },
    /// Read-only ASDL product field or compound-sum shared attribute access (`expr.field`).
    FieldAccess {
        /// Receiver ASDL expression.
        receiver: Box<TypedExpr>,
        /// ASDL field or shared attribute name.
        field: String,
        /// `true` when projecting a shared attribute from a `CompoundSum`.
        is_compound_sum: bool,
    },
    /// Read-only tuple element access (`expr.0`, `expr.1`, ...).
    TupleIndex {
        /// Receiver tuple expression.
        receiver: Box<TypedExpr>,
        /// Zero-based tuple slot index.
        index: usize,
    },
    /// Explicit or implicit call to a lowering rule.
    LowerCall {
        /// Resolved lowering rule ID.
        rule_id: RuleId,
        /// Target CST node expression.
        target: Box<TypedExpr>,
        /// Extra inherited arguments in callee parameter order.
        args: Vec<TypedExpr>,
    },
    /// `unsupported!(...)` bail-out.
    Unsupported {
        /// Format string or single message expression + optional format args.
        args: Vec<TypedExpr>,
    },
    /// `matches!(scrutinee, pat)` predicate.
    Matches {
        /// Scrutinee expression.
        scrutinee: Box<TypedExpr>,
        /// Typed pattern.
        pattern: TypedPat,
    },
    /// Binary operator expression (`++`, `||`, `&&`, `==`, `!=`).
    Binary {
        /// Operator.
        op: BinOp,
        /// Left operand.
        left: Box<TypedExpr>,
        /// Right operand.
        right: Box<TypedExpr>,
    },
    /// Unary operator expression (`!`).
    Unary {
        /// Operator.
        op: UnaryOp,
        /// Operand.
        operand: Box<TypedExpr>,
    },
    /// Value/AST `match` expression.
    Match {
        /// Scrutinee expression.
        scrutinee: Box<TypedExpr>,
        /// Typed value/AST arms.
        arms: Vec<TypedMatchArm>,
        /// Uninhabited tuple rows derived from required/disjoint EBNF choices.
        uninhabited: TupleChoiceConstraints,
    },
    /// Inline CST `@rule` `match` expression (uses child-slice automaton dispatch).
    CstMatch {
        /// Scrutinee expression of type `Ty::CstRule(grammar_rule_index)`.
        scrutinee: Box<TypedExpr>,
        /// Target grammar rule index.
        grammar_rule_index: usize,
        /// Typed CST rule arms.
        arms: Vec<TypedRuleArm>,
    },
    /// `if cond { then } else { else }`.
    If {
        /// Condition expression (`bool`).
        cond: Box<TypedExpr>,
        /// Then branch.
        then_branch: Box<TypedExpr>,
        /// Else branch.
        else_branch: Box<TypedExpr>,
    },
    /// `{ let ...; tail }`.
    Block {
        /// Local bindings.
        stmts: Vec<(TypedClosurePat, TypedExpr)>,
        /// Tail expression.
        tail: Box<TypedExpr>,
    },
    /// Error-recovery placeholder.
    Error,
}

/// Canonical default value synthesized for an omitted ASDL field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DefaultFieldValue {
    /// Current CST context span (`ctx.span_of(...)`).
    CurrentSpan,
    /// `false` for `bool`.
    False,
    /// `None` for `T?`.
    None,
    /// `bumpalo::collections::Vec::new_in(ctx.bump())` for `T*`.
    EmptyVec,
}

/// Kind of value passed to `span_of(...)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpanOfKind {
    /// CST rule context (`&dyn ParserRuleContext`).
    CstRule,
    /// CST terminal token (`&CommonToken`).
    Token,
    /// ASDL node carrying a `span` attribute.
    AsdlNode {
        /// `true` when the ASDL node is a compound sum (uses accessor / match).
        is_compound_sum: bool,
    },
}

/// Supported built-in methods in `.lower`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuiltinMethod {
    /// `Option::is_some`.
    IsSome,
    /// `Option::is_none`.
    IsNone,
    /// `Vec::is_empty` or `str::is_empty`.
    IsEmpty,
    /// `Vec::len` or `str::len` (cast to `i32`).
    Len,
    /// `.text()` on `@rule` or `token` (`&'a str` allocated in bump or borrowed from token).
    Text,
    /// `str::trim`.
    Trim,
    /// `Option::unwrap_or`.
    UnwrapOr,
    /// `Option::flatten`.
    Flatten,
}

/// Destructuring pattern for `let` bindings and closure parameters.
#[derive(Clone, Debug)]
pub enum TypedClosurePat {
    /// Named binding `(name, ty, span)`.
    Ident(String, Ty, Span),
    /// Wildcard `_`.
    Wildcard,
    /// Tuple destructuring `(p1, p2, ...)`.
    Tuple(Vec<TypedClosurePat>),
}

/// One typed arm inside a value/AST `match` expression.
#[derive(Clone, Debug)]
pub struct TypedMatchArm {
    /// OR-separated patterns matched by this arm.
    pub patterns: Vec<TypedPat>,
    /// Typed body expression.
    pub body: TypedExpr,
    /// Source span of the arm.
    pub span: Span,
}

/// Typed pattern inside value/AST `match` or `matches!`.
#[derive(Clone, Debug)]
pub enum TypedPat {
    /// Wildcard `_`.
    Wildcard,
    /// Variable binding `name` of type `ty`.
    Bind {
        /// Variable name.
        name: String,
        /// Bound type.
        ty: Ty,
        /// Source span of the binding.
        span: Span,
    },
    /// `None` variant of `Option<T>`.
    None,
    /// `Some(inner)` variant of `Option<T>`.
    Some(Box<TypedPat>),
    /// Terminal token constant ID.
    Token(i32),
    /// Boolean literal.
    Bool(bool),
    /// Integer literal.
    Int(i64),
    /// String literal.
    Str(String),
    /// Fixed-length list pattern `[p1, p2, ...]`.
    List(Vec<TypedPat>),
    /// Tuple pattern `(p1, p2, ...)`.
    Tuple(Vec<TypedPat>),
    /// ASDL constructor or product pattern.
    AsdlCtor {
        /// Resolved ASDL constructor target.
        target: CtorTarget,
        /// Field patterns `(asdl_field_name, pat)`.
        fields: Vec<(String, TypedPat)>,
        /// Whether `..` was specified.
        has_rest: bool,
    },
    /// Nested OR-pattern `p1 | p2 | ...`.
    Or(Vec<TypedPat>),
    /// Error-recovery placeholder.
    Error,
}

/// Fully type-checked lowering specification ready for exhaustiveness checking and IR lowering.
#[derive(Debug)]
pub struct TypedSpec {
    /// Spec name (for example `Snowflake`, `MiniSql`).
    pub name: String,
    /// Target ASDL module name (for example `Sql`, `MiniSql`).
    pub asdl_module: String,
    /// Declared `extern fn` signatures.
    pub extern_fns: Vec<TypedExternFn>,
    /// Declared private `fn` helpers.
    pub local_fns: Vec<TypedLocalFn>,
    /// Declared lowering rules (including expanded `unwrap rule` targets).
    pub rules: Vec<TypedRule>,
    /// `RuleId`s marked `entry`.
    pub entry_rules: Vec<RuleId>,
    /// Whether any rule or `extern fn` is fallible (controls `type Error` emission).
    pub any_fallible: bool,
}
