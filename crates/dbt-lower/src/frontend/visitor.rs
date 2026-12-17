//! Stage-0 CST-to-`lowering.asdl` visitor (replaced by self-hosted `lowering.lower` in Phase 4).

use std::sync::Arc;

use dbt_antlr_runtime::parser_rule_context::ParserRuleContext;
use dbt_antlr_runtime::token::Token;
use dbt_asdl::Identifier;
use miette::{NamedSource, SourceSpan};

use super::exclusive_end_byte;
use super::parser_gen::loweringlexer;
use super::parser_gen::loweringparser::*;
use crate::ast::owned::*;
use crate::ast::{BinOp, BindKind, Quantifier, Span, UnaryOp};
use crate::diag::SyntaxDiagnostic;

pub(crate) struct AstBuilder<'s> {
    src: &'s str,
    named_src: Arc<NamedSource<String>>,
    diagnostics: Vec<SyntaxDiagnostic>,
}

impl<'s> AstBuilder<'s> {
    pub(crate) fn new(src: &'s str, named_src: Arc<NamedSource<String>>) -> Self {
        Self {
            src,
            named_src,
            diagnostics: Vec::new(),
        }
    }

    pub(crate) fn into_diagnostics(self) -> Vec<SyntaxDiagnostic> {
        self.diagnostics
    }

    fn span_of<'i: 'a, 'a>(&self, ctx: &dyn ParserRuleContext<'i, 'a>) -> Span {
        let start = ctx.start().get_start_index().max(0) as i32;
        let end = exclusive_end_byte(self.src, ctx.stop().get_stop_index()) as i32;
        Span {
            start,
            end: end.max(start),
        }
    }

    fn token_span(&self, tok: &dyn Token) -> Span {
        let start = tok.get_start_index().max(0) as i32;
        let end = exclusive_end_byte(self.src, tok.get_stop_index()) as i32;
        Span {
            start,
            end: end.max(start),
        }
    }

    fn push_error(&mut self, span: Span, message: impl Into<String>, label: impl Into<String>) {
        let start = span.start.max(0) as usize;
        let end = (span.end.max(0) as usize).max(start);
        self.diagnostics.push(SyntaxDiagnostic {
            message: message.into(),
            src: Arc::clone(&self.named_src),
            span: SourceSpan::new(start.into(), end - start),
            label: label.into(),
            help: None,
        });
    }

    fn ident_of<'i: 'a, 'a>(&self, ctx: &dyn ParserRuleContext<'i, 'a>) -> Identifier {
        Identifier::from(ctx.start().get_text())
    }

    fn decode_string_token(&mut self, tok: &dyn Token) -> Box<str> {
        let raw = tok.get_text();
        let span = self.token_span(tok);
        let Some(inner) = raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            self.push_error(span, "malformed string literal", "expected quoted string");
            return raw.to_owned().into_boxed_str();
        };
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch != '\\' {
                out.push(ch);
                continue;
            }
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('0') => out.push('\0'),
                Some(other) => {
                    self.push_error(
                        span,
                        format!("invalid escape sequence `\\{other}` in string literal"),
                        format!("unknown escape `\\{other}`"),
                    );
                }
                None => {
                    self.push_error(
                        span,
                        "unterminated escape sequence in string literal",
                        "trailing backslash",
                    );
                }
            }
        }
        out.into_boxed_str()
    }

    fn parse_int_token(&mut self, tok: &dyn Token) -> i64 {
        let text = tok.get_text();
        match text.parse::<i64>() {
            Ok(v) => v,
            Err(_) => {
                let span = self.token_span(tok);
                self.push_error(
                    span,
                    format!("integer literal `{text}` overflows signed 64-bit integer"),
                    "integer out of range",
                );
                0
            }
        }
    }

    pub(crate) fn build_spec(&mut self, ctx: &SpecContext<'_, '_>) -> Spec {
        let span = self.span_of(ctx);
        let name = self.ident_of(ctx.name.expect("spec name"));
        let grammar_path = self.decode_string_token(ctx.grammar_path.expect("grammar_path"));
        let asdl_module = self.ident_of(ctx.asdl_module.expect("asdl_module"));
        let asdl_path = self.decode_string_token(ctx.asdl_path.expect("asdl_path"));
        let decls = ctx
            .decl_all()
            .into_iter()
            .map(|d| self.build_decl(d))
            .collect();
        Spec {
            name,
            grammar_path,
            asdl_module,
            asdl_path,
            decls,
            span,
        }
    }

    fn collect_rule_mods(&self, mods: &[&Rule_modContextAll<'_, '_>]) -> (bool, bool) {
        let mut is_entry = false;
        let mut is_default = false;
        for m in mods {
            match m {
                Rule_modContextAll::ModEntryContext(_) => is_entry = true,
                Rule_modContextAll::ModDefaultContext(_) => is_default = true,
                Rule_modContextAll::Error(_) => {}
            }
        }
        (is_entry, is_default)
    }

    fn build_decl(&mut self, ctx: &DeclContextAll<'_, '_>) -> Decl {
        match ctx {
            DeclContextAll::ExternFnDeclContext(c) => {
                let span = self.span_of(c);
                let name = self.ident_of(c.name.expect("extern fn name"));
                let params = c
                    .param_list()
                    .map(|pl| {
                        pl.param_all()
                            .into_iter()
                            .map(|p| self.build_param(p))
                            .collect()
                    })
                    .unwrap_or_default();
                let ret = Box::new(self.build_type_ref(c.ret.expect("extern fn ret")));
                Decl::ExternFn(Box::new(decl::ExternFn {
                    name,
                    params,
                    ret,
                    span,
                }))
            }
            DeclContextAll::LocalFnDeclContext(c) => {
                let span = self.span_of(c);
                let name = self.ident_of(c.name.expect("fn name"));
                let params = c
                    .param_list()
                    .map(|pl| {
                        pl.param_all()
                            .into_iter()
                            .map(|p| self.build_param(p))
                            .collect()
                    })
                    .unwrap_or_default();
                let ret = Box::new(self.build_type_ref(c.ret.expect("fn ret")));
                let body = Box::new(self.build_expr(c.body.expect("fn body")));
                Decl::LocalFn(Box::new(decl::LocalFn {
                    name,
                    params,
                    ret,
                    body,
                    span,
                }))
            }
            DeclContextAll::ExternRuleDeclContext(c) => {
                let span = self.span_of(c);
                let mods = c.rule_mod_all();
                let (is_entry, is_default) = self.collect_rule_mods(&mods);
                let name = self.ident_of(c.name.expect("extern rule name"));
                let ctx_param = self.ident_of(c.ctx_param.expect("extern rule ctx_param"));
                let params = c
                    .param_all()
                    .into_iter()
                    .map(|p| self.build_param(p))
                    .collect();
                let ret = Box::new(self.build_type_ref(c.ret.expect("extern rule ret")));
                Decl::ExternRule(Box::new(decl::ExternRule {
                    is_entry,
                    is_default,
                    name,
                    ctx_param,
                    params,
                    ret,
                    span,
                }))
            }
            DeclContextAll::UnwrapRuleDeclContext(c) => {
                let span = self.span_of(c);
                let mods = c.rule_mod_all();
                let (is_entry, is_default) = self.collect_rule_mods(&mods);
                let rules = match c.target.expect("unwrap target") {
                    Unwrap_targetContextAll::UnwrapSingleContext(s) => {
                        vec![self.ident_of(s.ident().expect("unwrap ident"))]
                    }
                    Unwrap_targetContextAll::UnwrapGroupContext(g) => g
                        .ident_all()
                        .into_iter()
                        .map(|id| self.ident_of(id))
                        .collect(),
                    Unwrap_targetContextAll::Error(_) => Vec::new(),
                };
                let ret = Box::new(self.build_type_ref(c.ret.expect("unwrap ret")));
                Decl::UnwrapRule(Box::new(decl::UnwrapRule {
                    is_entry,
                    is_default,
                    rules,
                    ret,
                    span,
                }))
            }
            DeclContextAll::RuleDeclContext(c) => {
                let span = self.span_of(c);
                let mods = c.rule_mod_all();
                let (is_entry, is_default) = self.collect_rule_mods(&mods);
                let names = match c.target.expect("rule target") {
                    Unwrap_targetContextAll::UnwrapSingleContext(s) => {
                        vec![self.ident_of(s.ident().expect("rule ident"))]
                    }
                    Unwrap_targetContextAll::UnwrapGroupContext(g) => g
                        .ident_all()
                        .into_iter()
                        .map(|id| self.ident_of(id))
                        .collect(),
                    Unwrap_targetContextAll::Error(_) => Vec::new(),
                };
                let params = c
                    .rule_params()
                    .map(|rp| {
                        rp.param_all()
                            .into_iter()
                            .map(|p| self.build_param(p))
                            .collect()
                    })
                    .unwrap_or_default();
                let (ret, body) = self.build_rule_tail(c.rule_tail().expect("rule tail"));
                if names.len() == 1 {
                    Decl::Rule(Box::new(decl::Rule {
                        is_entry,
                        is_default,
                        name: names[0],
                        params,
                        ret: Box::new(ret),
                        body: Box::new(body),
                        span,
                    }))
                } else {
                    Decl::RuleGroup(Box::new(decl::RuleGroup {
                        is_entry,
                        is_default,
                        names,
                        params,
                        ret: Box::new(ret),
                        body: Box::new(body),
                        span,
                    }))
                }
            }
            DeclContextAll::Error(c) => unreachable!("error decl context: {}", c.get_text()),
        }
    }

    fn build_param(&mut self, ctx: &ParamContext<'_, '_>) -> Param {
        let span = self.span_of(ctx);
        let name = self.ident_of(ctx.name.expect("param name"));
        let ty = Box::new(self.build_type_ref(ctx.ty.expect("param type")));
        Param { name, ty, span }
    }

    fn build_rule_tail(&mut self, ctx: &Rule_tailContextAll<'_, '_>) -> (TypeRef, RuleBody) {
        match ctx {
            Rule_tailContextAll::InlineRuleTailContext(c) => {
                let span = self.span_of(c);
                let pattern = c
                    .ebnf_seq()
                    .map(|s| self.build_ebnf_seq(s))
                    .unwrap_or_default();
                let ret = self.build_type_ref(c.ret.expect("inline rule ret"));
                let body = Box::new(self.build_expr(c.body.expect("inline rule body")));
                (
                    ret,
                    RuleBody::Inline(Box::new(rule_body::Inline {
                        pattern,
                        body,
                        span,
                    })),
                )
            }
            Rule_tailContextAll::BareInlineRuleTailContext(c) => {
                let span = self.span_of(c);
                let ret = self.build_type_ref(c.ret.expect("bare inline rule ret"));
                let body = Box::new(self.build_expr(c.body.expect("bare inline rule body")));
                (
                    ret,
                    RuleBody::Inline(Box::new(rule_body::Inline {
                        pattern: Vec::new(),
                        body,
                        span,
                    })),
                )
            }
            Rule_tailContextAll::ArmsRuleTailContext(c) => {
                let span = self.span_of(c);
                let ret = self.build_type_ref(c.ret.expect("arms rule ret"));
                let arms = c
                    .rule_arm_all()
                    .into_iter()
                    .map(|a| self.build_rule_arm(a))
                    .collect();
                (
                    ret,
                    RuleBody::Arms(Box::new(rule_body::Arms { arms, span })),
                )
            }
            Rule_tailContextAll::TokenMapRuleTailContext(c) => {
                let span = self.span_of(c);
                let ret = self.build_type_ref(c.ret.expect("token_map ret"));
                let arms = c
                    .token_map_arm_all()
                    .into_iter()
                    .map(|a| self.build_token_map_arm(a))
                    .collect();
                (
                    ret,
                    RuleBody::TokenMap(Box::new(rule_body::TokenMap { arms, span })),
                )
            }
            Rule_tailContextAll::Error(c) => {
                unreachable!("error rule_tail context: {}", c.get_text())
            }
        }
    }

    fn build_rule_arm(&mut self, ctx: &Rule_armContext<'_, '_>) -> RuleArm {
        let span = self.span_of(ctx);
        let pats: Vec<(Option<Identifier>, Vec<EbnfElem>, Span)> = ctx
            .rule_arm_pat_all()
            .into_iter()
            .map(|p| match p {
                Rule_arm_patContextAll::LabeledRuleArmPatContext(c) => {
                    let pspan = self.span_of(c);
                    let alt_label = Some(self.ident_of(c.alt_label.expect("alt label")));
                    let pattern = c
                        .ebnf_seq()
                        .map(|s| self.build_ebnf_seq(s))
                        .unwrap_or_default();
                    (alt_label, pattern, pspan)
                }
                Rule_arm_patContextAll::UnlabeledRuleArmPatContext(c) => {
                    let pspan = self.span_of(c);
                    let pattern = self.build_ebnf_seq(c.pattern.expect("arm pattern"));
                    (None, pattern, pspan)
                }
                Rule_arm_patContextAll::Error(c) => {
                    unreachable!("error rule_arm_pat context: {}", c.get_text())
                }
            })
            .collect();
        let mut iter = pats.into_iter();
        let (alt_label, pattern, _) = iter.next().unwrap_or_else(|| (None, Vec::new(), span));
        let extra_patterns: Vec<RuleArmAlt> = iter
            .map(|(al, pat, pspan)| RuleArmAlt {
                alt_label: al,
                pattern: pat,
                span: pspan,
            })
            .collect();
        let body = Box::new(self.build_expr(ctx.body.expect("arm body")));
        RuleArm {
            alt_label,
            pattern,
            extra_patterns,
            body,
            span,
        }
    }

    fn build_token_map_arm(&mut self, ctx: &Token_map_armContext<'_, '_>) -> TokenMapArm {
        let span = self.span_of(ctx);
        let tokens = ctx
            .token_pat_all()
            .into_iter()
            .map(|p| self.build_token_pat(p))
            .collect();
        let body = Box::new(self.build_expr(ctx.body.expect("token_map body")));
        TokenMapArm { tokens, body, span }
    }

    fn build_token_pat(&self, ctx: &Token_patContextAll<'_, '_>) -> TokenPat {
        match ctx {
            Token_patContextAll::BindAnyTokenPatContext(c) => {
                TokenPat::BindAnyToken(Box::new(token_pat::BindAnyToken {
                    name: self.ident_of(c.name.expect("token_pat name")),
                    span: self.span_of(c),
                }))
            }
            Token_patContextAll::AnyTokenPatContext(c) => {
                TokenPat::AnyToken(Box::new(token_pat::AnyToken {
                    span: self.span_of(c),
                }))
            }
            Token_patContextAll::NamedTokenPatContext(c) => {
                TokenPat::NamedToken(Box::new(token_pat::NamedToken {
                    name: self.ident_of(c.name.expect("token_pat name")),
                    span: self.span_of(c),
                }))
            }
            Token_patContextAll::Error(c) => {
                unreachable!("error token_pat context: {}", c.get_text())
            }
        }
    }

    fn build_type_ref(&mut self, ctx: &Type_refContext<'_, '_>) -> TypeRef {
        let span = self.span_of(ctx);
        let base = self.build_type_atom(ctx.atom.expect("type atom"));
        match ctx.quant {
            Some(tok) => TypeRef::QuantType(Box::new(type_ref::QuantType {
                inner: Box::new(base),
                quant: self.quantifier_of(tok.get_token_type()),
                span,
            })),
            None => base,
        }
    }

    fn build_type_atom(&mut self, ctx: &Type_atomContextAll<'_, '_>) -> TypeRef {
        match ctx {
            Type_atomContextAll::ResultTypeAtomContext(c) => {
                TypeRef::ResultType(Box::new(type_ref::ResultType {
                    inner: Box::new(self.build_type_ref(c.inner.expect("Result inner type"))),
                    span: self.span_of(c),
                }))
            }
            Type_atomContextAll::CstTypeAtomContext(c) => {
                TypeRef::CstType(Box::new(type_ref::CstType {
                    rule_name: self.ident_of(c.rule_name.expect("CST type rule name")),
                    span: self.span_of(c),
                }))
            }
            Type_atomContextAll::TupleTypeAtomContext(c) => {
                let span = self.span_of(c);
                let elems: Vec<TypeRef> = c
                    .type_ref_all()
                    .into_iter()
                    .map(|t| self.build_type_ref(t))
                    .collect();
                if elems.len() == 1 && c.COMMA_all().is_empty() {
                    elems.into_iter().next().expect("single elem")
                } else {
                    TypeRef::TupleType(Box::new(type_ref::TupleType { elems, span }))
                }
            }
            Type_atomContextAll::NamedTypeAtomContext(c) => {
                TypeRef::NamedType(Box::new(type_ref::NamedType {
                    name: self.ident_of(c.name.expect("named type")),
                    span: self.span_of(c),
                }))
            }
            Type_atomContextAll::Error(c) => {
                unreachable!("error type_atom context: {}", c.get_text())
            }
        }
    }

    fn quantifier_of(&self, token_type: i32) -> Quantifier {
        match token_type {
            loweringlexer::QUEST => Quantifier::Optional,
            loweringlexer::STAR => Quantifier::ZeroOrMore,
            loweringlexer::PLUS => Quantifier::OneOrMore,
            _ => Quantifier::One,
        }
    }

    fn build_ebnf_seq(&mut self, ctx: &Ebnf_seqContext<'_, '_>) -> Vec<EbnfElem> {
        ctx.ebnf_elem_all()
            .into_iter()
            .map(|e| self.build_ebnf_elem(e))
            .collect()
    }

    fn build_ebnf_elem(&mut self, ctx: &Ebnf_elemContext<'_, '_>) -> EbnfElem {
        let span = self.span_of(ctx);
        let binding = ctx
            .binding
            .map(|b| self.ident_of(b))
            .or_else(|| ctx.discard.map(|_| Identifier::from("_")));
        let bind_kind = ctx.op.map(|tok| match tok.get_token_type() {
            loweringlexer::EQ => BindKind::Single,
            loweringlexer::PLUS_EQ => BindKind::List,
            loweringlexer::AT => BindKind::At,
            other => unreachable!("unexpected bind op token {other}"),
        });
        let atom = Box::new(self.build_ebnf_atom(ctx.atom.expect("ebnf atom")));
        let quant = ctx
            .quant
            .map_or(Quantifier::One, |t| self.quantifier_of(t.get_token_type()));
        EbnfElem {
            binding,
            bind_kind,
            atom,
            quant,
            span,
        }
    }

    fn build_ebnf_atom(&mut self, ctx: &Ebnf_atomContextAll<'_, '_>) -> EbnfAtom {
        match ctx {
            Ebnf_atomContextAll::EbnfNegateAtomContext(c) => {
                EbnfAtom::EbnfNegate(Box::new(ebnf_atom::EbnfNegate {
                    inner: Box::new(self.build_ebnf_atom(c.inner.expect("negated atom"))),
                    span: self.span_of(c),
                }))
            }
            Ebnf_atomContextAll::EbnfGroupAtomContext(c) => {
                let span = self.span_of(c);
                let alts = c
                    .ebnf_alt_all()
                    .into_iter()
                    .map(|alt| EbnfAlt {
                        span: self.span_of(alt),
                        elems: alt
                            .ebnf_elem_all()
                            .into_iter()
                            .map(|e| self.build_ebnf_elem(e))
                            .collect(),
                    })
                    .collect();
                EbnfAtom::EbnfGroup(Box::new(ebnf_atom::EbnfGroup { alts, span }))
            }
            Ebnf_atomContextAll::EbnfWildcardAtomContext(c) => {
                EbnfAtom::EbnfWildcard(Box::new(ebnf_atom::EbnfWildcard {
                    span: self.span_of(c),
                }))
            }
            Ebnf_atomContextAll::EbnfRestAtomContext(c) => {
                EbnfAtom::EbnfRest(Box::new(ebnf_atom::EbnfRest {
                    span: self.span_of(c),
                }))
            }
            Ebnf_atomContextAll::EbnfIdentAtomContext(c) => {
                EbnfAtom::EbnfIdent(Box::new(ebnf_atom::EbnfIdent {
                    name: self.ident_of(c.name.expect("ebnf ident")),
                    span: self.span_of(c),
                }))
            }
            Ebnf_atomContextAll::Error(c) => {
                unreachable!("error ebnf_atom context: {}", c.get_text())
            }
        }
    }

    fn build_expr(&mut self, ctx: &ExprContextAll<'_, '_>) -> Expr {
        match ctx {
            ExprContextAll::ClosureExprContext(c) => {
                let span = self.span_of(c);
                let params = c
                    .closure_param_all()
                    .into_iter()
                    .map(|p| self.build_closure_param(p))
                    .collect();
                let body = Box::new(self.build_expr(c.body.expect("closure body")));
                Expr::Closure(Box::new(expr::Closure { params, body, span }))
            }
            ExprContextAll::CoalesceExprWrapContext(c) => {
                self.build_coalesce_expr(c.coalesce_expr().expect("coalesce_expr"))
            }
            ExprContextAll::Error(c) => unreachable!("error expr context: {}", c.get_text()),
        }
    }

    fn fold_binary(&self, mut items: Vec<Expr>, ops: Vec<BinOp>) -> Expr {
        let mut iter = items.drain(..);
        let mut acc = iter.next().expect("non-empty binary chain");
        for (op, rhs) in ops.into_iter().zip(iter) {
            let span = Span {
                start: expr_span(&acc).start,
                end: expr_span(&rhs).end,
            };
            acc = Expr::Binary(Box::new(expr::Binary {
                op,
                left: Box::new(acc),
                right: Box::new(rhs),
                span,
            }));
        }
        acc
    }

    fn build_coalesce_expr(&mut self, ctx: &Coalesce_exprContext<'_, '_>) -> Expr {
        let left = self.build_or_expr(ctx.or_expr().expect("coalesce left"));
        if let Some(rhs_ctx) = ctx.coalesce_expr() {
            let right = self.build_coalesce_expr(rhs_ctx);
            let span = Span {
                start: expr_span(&left).start,
                end: expr_span(&right).end,
            };
            Expr::Binary(Box::new(expr::Binary {
                op: BinOp::Coalesce,
                left: Box::new(left),
                right: Box::new(right),
                span,
            }))
        } else {
            left
        }
    }
    fn build_or_expr(&mut self, ctx: &Or_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .and_expr_all()
            .into_iter()
            .map(|c| self.build_and_expr(c))
            .collect();
        let ops = vec![BinOp::Or; items.len().saturating_sub(1)];
        self.fold_binary(items, ops)
    }

    fn build_and_expr(&mut self, ctx: &And_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .eq_expr_all()
            .into_iter()
            .map(|c| self.build_eq_expr(c))
            .collect();
        let ops = vec![BinOp::And; items.len().saturating_sub(1)];
        self.fold_binary(items, ops)
    }

    fn build_eq_expr(&mut self, ctx: &Eq_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .concat_expr_all()
            .into_iter()
            .map(|c| self.build_concat_expr(c))
            .collect();
        let ops: Vec<BinOp> = ctx
            .children_slice()
            .iter()
            .filter_map(|ch| {
                let term = ch.as_terminal_node()?;
                match term.symbol.get_token_type() {
                    loweringlexer::EQ_EQ => Some(BinOp::Eq),
                    loweringlexer::BANG_EQ => Some(BinOp::NotEq),
                    _ => None,
                }
            })
            .collect();
        self.fold_binary(items, ops)
    }

    fn build_concat_expr(&mut self, ctx: &Concat_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .unary_expr_all()
            .into_iter()
            .map(|c| self.build_unary_expr(c))
            .collect();
        let ops = vec![BinOp::Concat; items.len().saturating_sub(1)];
        self.fold_binary(items, ops)
    }

    fn build_unary_expr(&mut self, ctx: &Unary_exprContextAll<'_, '_>) -> Expr {
        match ctx {
            Unary_exprContextAll::NotExprContext(c) => Expr::Unary(Box::new(expr::Unary {
                op: UnaryOp::Not,
                operand: Box::new(self.build_unary_expr(c.unary_expr().expect("not operand"))),
                span: self.span_of(c),
            })),
            Unary_exprContextAll::PostfixExprWrapContext(c) => {
                self.build_postfix_expr(c.postfix_expr().expect("postfix"))
            }
            Unary_exprContextAll::Error(c) => {
                unreachable!("error unary_expr context: {}", c.get_text())
            }
        }
    }

    fn build_postfix_expr(&mut self, ctx: &Postfix_exprContext<'_, '_>) -> Expr {
        let base = self.build_primary_expr(ctx.primary_expr().expect("primary"));
        self.apply_postfix_ops(base, &ctx.postfix_op_all())
    }

    fn apply_postfix_ops(&mut self, mut acc: Expr, ops: &[&Postfix_opContextAll<'_, '_>]) -> Expr {
        for op in ops {
            match op {
                Postfix_opContextAll::MethodCallOpContext(c) => {
                    let op_span = self.span_of(c);
                    let method = self.ident_of(c.method.expect("method name"));
                    let args = c
                        .arg_list()
                        .map(|al| self.build_arg_list(al))
                        .unwrap_or_default();
                    let span = Span {
                        start: expr_span(&acc).start,
                        end: op_span.end,
                    };
                    acc = Expr::MethodCall(Box::new(expr::MethodCall {
                        receiver: Box::new(acc),
                        method,
                        args,
                        span,
                    }));
                }
                Postfix_opContextAll::FieldAccessOpContext(c) => {
                    let op_span = self.span_of(c);
                    let field = self.ident_of(c.field.expect("field name"));
                    let span = Span {
                        start: expr_span(&acc).start,
                        end: op_span.end,
                    };
                    acc = Expr::FieldAccess(Box::new(expr::FieldAccess {
                        receiver: Box::new(acc),
                        field,
                        span,
                    }));
                }
                Postfix_opContextAll::TupleIndexOpContext(c) => {
                    let op_span = self.span_of(c);
                    let tok = c.index.expect("tuple index");
                    let raw = self.parse_int_token(tok);
                    let index = i32::try_from(raw).unwrap_or_else(|_| {
                        self.push_error(
                            self.token_span(tok),
                            format!("tuple index `{raw}` overflows 32-bit integer"),
                            "index out of range",
                        );
                        0
                    });
                    let span = Span {
                        start: expr_span(&acc).start,
                        end: op_span.end,
                    };
                    acc = Expr::TupleIndex(Box::new(expr::TupleIndex {
                        receiver: Box::new(acc),
                        index,
                        span,
                    }));
                }
                Postfix_opContextAll::Error(c) => {
                    unreachable!("error postfix_op context: {}", c.get_text())
                }
            }
        }
        acc
    }

    fn build_primary_expr(&mut self, ctx: &Primary_exprContextAll<'_, '_>) -> Expr {
        match ctx {
            Primary_exprContextAll::MatchExprContext(c) => Expr::Match(Box::new(expr::Match {
                scrutinee: Box::new(self.build_cond_expr(c.scrutinee.expect("match scrutinee"))),
                arms: c
                    .match_arm_all()
                    .into_iter()
                    .map(|a| self.build_match_arm(a))
                    .collect(),
                span: self.span_of(c),
            })),
            Primary_exprContextAll::IfExprContext(c) => Expr::If(Box::new(expr::If {
                cond: Box::new(self.build_cond_expr(c.cond.expect("if cond"))),
                then_branch: Box::new(self.build_block_body(c.then_body.expect("if then"))),
                else_branch: Box::new(self.build_block_body(c.else_body.expect("if else"))),
                span: self.span_of(c),
            })),
            Primary_exprContextAll::ImplicitLowerExprContext(c) => {
                Expr::LowerCall(Box::new(expr::LowerCall {
                    rule_name: None,
                    target: Box::new(self.build_expr(c.target.expect("lower target"))),
                    args: Vec::new(),
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::ExplicitLowerExprContext(c) => {
                Expr::LowerCall(Box::new(expr::LowerCall {
                    rule_name: Some(self.ident_of(c.rule_name.expect("lower rule_name"))),
                    target: Box::new(self.build_expr(c.target.expect("lower target"))),
                    args: c
                        .named_arg_all()
                        .into_iter()
                        .map(|a| self.build_named_arg(a))
                        .collect(),
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::UnsupportedExprContext(c) => {
                Expr::Unsupported(Box::new(expr::Unsupported {
                    args: c
                        .arg_list()
                        .map(|al| self.build_arg_list(al))
                        .unwrap_or_default(),
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::MatchesExprContext(c) => {
                Expr::Matches(Box::new(expr::Matches {
                    scrutinee: Box::new(self.build_expr(c.scrutinee.expect("matches! scrutinee"))),
                    pattern: Box::new(self.build_match_pat(c.pat.expect("matches! pat"))),
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::CurrentSpanExprContext(c) => {
                Expr::CurrentSpan(Box::new(expr::CurrentSpan {
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::TrueExprContext(c) => Expr::BoolLit(Box::new(expr::BoolLit {
                value: true,
                span: self.span_of(c),
            })),
            Primary_exprContextAll::FalseExprContext(c) => Expr::BoolLit(Box::new(expr::BoolLit {
                value: false,
                span: self.span_of(c),
            })),
            Primary_exprContextAll::IntExprContext(c) => {
                let tok = c.INT().expect("int token");
                let value = self.parse_int_token(tok.symbol);
                Expr::IntLit(Box::new(expr::IntLit {
                    value,
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::StrExprContext(c) => {
                let tok = c.STRING().expect("string token");
                let value = self.decode_string_token(tok.symbol);
                Expr::StrLit(Box::new(expr::StrLit {
                    value,
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::ListExprContext(c) => Expr::ListLit(Box::new(expr::ListLit {
                elems: c
                    .arg_list()
                    .map(|al| self.build_arg_list(al))
                    .unwrap_or_default(),
                span: self.span_of(c),
            })),
            Primary_exprContextAll::ParenOrTupleExprContext(c) => {
                let span = self.span_of(c);
                let elems: Vec<Expr> = c
                    .expr_all()
                    .into_iter()
                    .map(|e| self.build_expr(e))
                    .collect();
                if elems.len() == 1 && c.COMMA_all().is_empty() {
                    elems.into_iter().next().expect("paren expr")
                } else {
                    Expr::TupleLit(Box::new(expr::TupleLit { elems, span }))
                }
            }
            Primary_exprContextAll::BlockExprContext(c) => {
                self.build_block_body(c.block_body().expect("block body"))
            }
            Primary_exprContextAll::StructLitExprContext(c) => {
                let (fields, base) = match c.field_init_list() {
                    Some(Field_init_listContextAll::FieldInitOnlyBaseContext(b)) => (
                        Vec::new(),
                        Some(Box::new(self.build_expr(b.rest_base.expect("base expr")))),
                    ),
                    Some(Field_init_listContextAll::FieldInitEntriesContext(e)) => {
                        let fields = e
                            .field_init_all()
                            .into_iter()
                            .map(|f| self.build_field_init(f))
                            .collect();
                        let base = e.rest_base.map(|b| Box::new(self.build_expr(b)));
                        (fields, base)
                    }
                    Some(Field_init_listContextAll::Error(_)) | None => (Vec::new(), None),
                };
                Expr::StructLit(Box::new(expr::StructLit {
                    ctor: self.ident_of(c.ctor.expect("struct ctor")),
                    fields,
                    base,
                    span: self.span_of(c),
                }))
            }
            Primary_exprContextAll::CallExprContext(c) => Expr::Call(Box::new(expr::Call {
                callee: self.ident_of(c.callee.expect("callee")),
                args: c
                    .arg_list()
                    .map(|al| self.build_arg_list(al))
                    .unwrap_or_default(),
                span: self.span_of(c),
            })),
            Primary_exprContextAll::VarExprContext(c) => Expr::Var(Box::new(expr::Var {
                name: self.ident_of(c.name.expect("var name")),
                span: self.span_of(c),
            })),
            Primary_exprContextAll::Error(c) => {
                unreachable!("error primary_expr context: {}", c.get_text())
            }
        }
    }

    fn build_cond_expr(&mut self, ctx: &Cond_exprContext<'_, '_>) -> Expr {
        let left = self.build_cond_or_expr(ctx.cond_or_expr().expect("cond coalesce left"));
        if let Some(rhs_ctx) = ctx.cond_expr() {
            let right = self.build_cond_expr(rhs_ctx);
            let span = Span {
                start: expr_span(&left).start,
                end: expr_span(&right).end,
            };
            Expr::Binary(Box::new(expr::Binary {
                op: BinOp::Coalesce,
                left: Box::new(left),
                right: Box::new(right),
                span,
            }))
        } else {
            left
        }
    }

    fn build_cond_or_expr(&mut self, ctx: &Cond_or_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .cond_and_expr_all()
            .into_iter()
            .map(|c| self.build_cond_and_expr(c))
            .collect();
        let ops = vec![BinOp::Or; items.len().saturating_sub(1)];
        self.fold_binary(items, ops)
    }

    fn build_cond_and_expr(&mut self, ctx: &Cond_and_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .cond_eq_expr_all()
            .into_iter()
            .map(|c| self.build_cond_eq_expr(c))
            .collect();
        let ops = vec![BinOp::And; items.len().saturating_sub(1)];
        self.fold_binary(items, ops)
    }

    fn build_cond_eq_expr(&mut self, ctx: &Cond_eq_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .cond_concat_expr_all()
            .into_iter()
            .map(|c| self.build_cond_concat_expr(c))
            .collect();
        let ops: Vec<BinOp> = ctx
            .children_slice()
            .iter()
            .filter_map(|ch| {
                let term = ch.as_terminal_node()?;
                match term.symbol.get_token_type() {
                    loweringlexer::EQ_EQ => Some(BinOp::Eq),
                    loweringlexer::BANG_EQ => Some(BinOp::NotEq),
                    _ => None,
                }
            })
            .collect();
        self.fold_binary(items, ops)
    }

    fn build_cond_concat_expr(&mut self, ctx: &Cond_concat_exprContext<'_, '_>) -> Expr {
        let items: Vec<Expr> = ctx
            .cond_unary_expr_all()
            .into_iter()
            .map(|c| self.build_cond_unary_expr(c))
            .collect();
        let ops = vec![BinOp::Concat; items.len().saturating_sub(1)];
        self.fold_binary(items, ops)
    }

    fn build_cond_unary_expr(&mut self, ctx: &Cond_unary_exprContextAll<'_, '_>) -> Expr {
        match ctx {
            Cond_unary_exprContextAll::CondNotExprContext(c) => {
                Expr::Unary(Box::new(expr::Unary {
                    op: UnaryOp::Not,
                    operand: Box::new(
                        self.build_cond_unary_expr(c.cond_unary_expr().expect("cond not operand")),
                    ),
                    span: self.span_of(c),
                }))
            }
            Cond_unary_exprContextAll::CondPostfixWrapContext(c) => {
                let post = c.cond_postfix_expr().expect("cond postfix");
                let base =
                    self.build_cond_primary_expr(post.cond_primary_expr().expect("cond primary"));
                self.apply_postfix_ops(base, &post.postfix_op_all())
            }
            Cond_unary_exprContextAll::Error(c) => {
                unreachable!("error cond_unary_expr context: {}", c.get_text())
            }
        }
    }

    fn build_cond_primary_expr(&mut self, ctx: &Cond_primary_exprContextAll<'_, '_>) -> Expr {
        match ctx {
            Cond_primary_exprContextAll::CondImplicitLowerContext(c) => {
                Expr::LowerCall(Box::new(expr::LowerCall {
                    rule_name: None,
                    target: Box::new(self.build_expr(c.target.expect("lower target"))),
                    args: Vec::new(),
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondExplicitLowerContext(c) => {
                Expr::LowerCall(Box::new(expr::LowerCall {
                    rule_name: Some(self.ident_of(c.rule_name.expect("lower rule_name"))),
                    target: Box::new(self.build_expr(c.target.expect("lower target"))),
                    args: c
                        .named_arg_all()
                        .into_iter()
                        .map(|a| self.build_named_arg(a))
                        .collect(),
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondUnsupportedContext(c) => {
                Expr::Unsupported(Box::new(expr::Unsupported {
                    args: c
                        .arg_list()
                        .map(|al| self.build_arg_list(al))
                        .unwrap_or_default(),
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondMatchesContext(c) => {
                Expr::Matches(Box::new(expr::Matches {
                    scrutinee: Box::new(self.build_expr(c.scrutinee.expect("matches! scrutinee"))),
                    pattern: Box::new(self.build_match_pat(c.pat.expect("matches! pat"))),
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondCurrentSpanContext(c) => {
                Expr::CurrentSpan(Box::new(expr::CurrentSpan {
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondTrueContext(c) => {
                Expr::BoolLit(Box::new(expr::BoolLit {
                    value: true,
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondFalseContext(c) => {
                Expr::BoolLit(Box::new(expr::BoolLit {
                    value: false,
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondIntContext(c) => {
                let tok = c.INT().expect("int token");
                let value = self.parse_int_token(tok.symbol);
                Expr::IntLit(Box::new(expr::IntLit {
                    value,
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondStrContext(c) => {
                let tok = c.STRING().expect("string token");
                let value = self.decode_string_token(tok.symbol);
                Expr::StrLit(Box::new(expr::StrLit {
                    value,
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondListContext(c) => {
                Expr::ListLit(Box::new(expr::ListLit {
                    elems: c
                        .arg_list()
                        .map(|al| self.build_arg_list(al))
                        .unwrap_or_default(),
                    span: self.span_of(c),
                }))
            }
            Cond_primary_exprContextAll::CondParenOrTupleContext(c) => {
                let span = self.span_of(c);
                let elems: Vec<Expr> = c
                    .expr_all()
                    .into_iter()
                    .map(|e| self.build_expr(e))
                    .collect();
                if elems.len() == 1 && c.COMMA_all().is_empty() {
                    elems.into_iter().next().expect("paren expr")
                } else {
                    Expr::TupleLit(Box::new(expr::TupleLit { elems, span }))
                }
            }
            Cond_primary_exprContextAll::CondCallContext(c) => Expr::Call(Box::new(expr::Call {
                callee: self.ident_of(c.callee.expect("callee")),
                args: c
                    .arg_list()
                    .map(|al| self.build_arg_list(al))
                    .unwrap_or_default(),
                span: self.span_of(c),
            })),
            Cond_primary_exprContextAll::CondVarContext(c) => Expr::Var(Box::new(expr::Var {
                name: self.ident_of(c.name.expect("var name")),
                span: self.span_of(c),
            })),
            Cond_primary_exprContextAll::Error(c) => {
                unreachable!("error cond_primary_expr context: {}", c.get_text())
            }
        }
    }

    fn build_block_body(&mut self, ctx: &Block_bodyContext<'_, '_>) -> Expr {
        let span = self.span_of(ctx);
        let stmts: Vec<LetStmt> = ctx
            .let_stmt_all()
            .into_iter()
            .map(|ls| LetStmt {
                pat: Box::new(self.build_closure_param(ls.pat.expect("let pat"))),
                ty: ls.ty.map(|t| Box::new(self.build_type_ref(t))),
                value: Box::new(self.build_expr(ls.value.expect("let value"))),
                span: self.span_of(ls),
            })
            .collect();
        let tail = self.build_expr(ctx.tail.expect("block tail"));
        if stmts.is_empty() {
            tail
        } else {
            Expr::Block(Box::new(expr::Block {
                stmts,
                tail: Box::new(tail),
                span,
            }))
        }
    }

    fn build_arg_list(&mut self, ctx: &Arg_listContext<'_, '_>) -> Vec<Expr> {
        ctx.expr_all()
            .into_iter()
            .map(|e| self.build_expr(e))
            .collect()
    }

    fn build_named_arg(&mut self, ctx: &Named_argContext<'_, '_>) -> NamedArg {
        NamedArg {
            name: self.ident_of(ctx.name.expect("named arg name")),
            value: Box::new(self.build_expr(ctx.value.expect("named arg value"))),
            span: self.span_of(ctx),
        }
    }

    fn build_field_init(&mut self, ctx: &Field_initContextAll<'_, '_>) -> FieldInit {
        match ctx {
            Field_initContextAll::ExplicitFieldInitContext(c) => FieldInit {
                name: self.ident_of(c.name.expect("field name")),
                value: Box::new(self.build_expr(c.value.expect("field value"))),
                shorthand: false,
                span: self.span_of(c),
            },
            Field_initContextAll::ShorthandFieldInitContext(c) => {
                let span = self.span_of(c);
                let name = self.ident_of(c.name.expect("field shorthand name"));
                FieldInit {
                    name,
                    value: Box::new(Expr::Var(Box::new(expr::Var { name, span }))),
                    shorthand: true,
                    span,
                }
            }
            Field_initContextAll::Error(c) => {
                unreachable!("error field_init context: {}", c.get_text())
            }
        }
    }

    fn build_closure_param(&self, ctx: &Closure_paramContextAll<'_, '_>) -> ClosureParam {
        match ctx {
            Closure_paramContextAll::ClosureParamWildcardContext(c) => {
                ClosureParam::ParamWildcard(Box::new(closure_param::ParamWildcard {
                    span: self.span_of(c),
                }))
            }
            Closure_paramContextAll::ClosureParamTupleContext(c) => {
                ClosureParam::ParamTuple(Box::new(closure_param::ParamTuple {
                    elems: c
                        .closure_param_all()
                        .into_iter()
                        .map(|p| self.build_closure_param(p))
                        .collect(),
                    span: self.span_of(c),
                }))
            }
            Closure_paramContextAll::ClosureParamIdentContext(c) => {
                ClosureParam::ParamIdent(Box::new(closure_param::ParamIdent {
                    name: self.ident_of(c.name.expect("closure param ident")),
                    span: self.span_of(c),
                }))
            }
            Closure_paramContextAll::Error(c) => {
                unreachable!("error closure_param context: {}", c.get_text())
            }
        }
    }

    fn build_match_arm(&mut self, ctx: &Match_armContext<'_, '_>) -> MatchArm {
        let span = self.span_of(ctx);
        let patterns = ctx
            .match_pat_all()
            .into_iter()
            .map(|p| self.build_match_pat(p))
            .collect();
        let body = Box::new(self.build_expr(ctx.body.expect("match arm body")));
        MatchArm {
            patterns,
            body,
            span,
        }
    }

    fn build_match_pat(&mut self, ctx: &Match_patContextAll<'_, '_>) -> MatchPat {
        match ctx {
            Match_patContextAll::PatLabeledCstContext(c) => {
                MatchPat::PatCstAlt(Box::new(match_pat::PatCstAlt {
                    alt_label: Some(self.ident_of(c.alt_label.expect("pat alt label"))),
                    pattern: c
                        .ebnf_seq()
                        .map(|s| self.build_ebnf_seq(s))
                        .unwrap_or_default(),
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatSomeContext(c) => {
                MatchPat::PatSome(Box::new(match_pat::PatSome {
                    inner: Box::new(self.build_match_pat(c.inner.expect("Some inner pat"))),
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatStructContext(c) => {
                let span = self.span_of(c);
                let ctor = self.ident_of(c.ctor.expect("struct pat ctor"));
                let (fields, has_rest) = match c.field_pat_list() {
                    None => (Vec::new(), false),
                    Some(Field_pat_listContextAll::FieldPatOnlyRestContext(_)) => {
                        (Vec::new(), true)
                    }
                    Some(Field_pat_listContextAll::FieldPatEntriesContext(e)) => {
                        let fields = e
                            .field_pat_all()
                            .into_iter()
                            .map(|fp| self.build_field_pat(fp))
                            .collect();
                        let has_rest = e.DOT_DOT().is_some();
                        (fields, has_rest)
                    }
                    Some(Field_pat_listContextAll::Error(_)) => (Vec::new(), false),
                };
                MatchPat::PatStruct(Box::new(match_pat::PatStruct {
                    ctor,
                    fields,
                    has_rest,
                    span,
                }))
            }
            Match_patContextAll::PatListContext(c) => {
                MatchPat::PatList(Box::new(match_pat::PatList {
                    elems: c
                        .match_pat_all()
                        .into_iter()
                        .map(|p| self.build_match_pat(p))
                        .collect(),
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatTupleContext(c) => {
                MatchPat::PatTuple(Box::new(match_pat::PatTuple {
                    elems: c
                        .match_pat_all()
                        .into_iter()
                        .map(|p| self.build_match_pat(p))
                        .collect(),
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatTrueContext(c) => {
                MatchPat::PatBool(Box::new(match_pat::PatBool {
                    value: true,
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatFalseContext(c) => {
                MatchPat::PatBool(Box::new(match_pat::PatBool {
                    value: false,
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatIntContext(c) => {
                let tok = c.INT().expect("pat int token");
                let value = self.parse_int_token(tok.symbol);
                MatchPat::PatInt(Box::new(match_pat::PatInt {
                    value,
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatStrContext(c) => {
                let tok = c.STRING().expect("pat str token");
                let value = self.decode_string_token(tok.symbol);
                MatchPat::PatStr(Box::new(match_pat::PatStr {
                    value,
                    span: self.span_of(c),
                }))
            }
            Match_patContextAll::PatEbnfOrAtomContext(c) => {
                let span = self.span_of(c);
                let elems = self.build_ebnf_seq(c.ebnf_seq().expect("pat ebnf_seq"));
                if elems.len() == 1
                    && elems[0].binding.is_none()
                    && elems[0].quant == Quantifier::One
                {
                    match elems[0].atom.as_ref() {
                        EbnfAtom::EbnfWildcard(_) => {
                            return MatchPat::PatWildcard(Box::new(match_pat::PatWildcard {
                                span,
                            }));
                        }
                        EbnfAtom::EbnfIdent(id) => {
                            return MatchPat::PatIdent(Box::new(match_pat::PatIdent {
                                name: id.name,
                                span,
                            }));
                        }
                        _ => {}
                    }
                }
                MatchPat::PatCstAlt(Box::new(match_pat::PatCstAlt {
                    alt_label: None,
                    pattern: elems,
                    span,
                }))
            }
            Match_patContextAll::Error(c) => {
                unreachable!("error match_pat context: {}", c.get_text())
            }
        }
    }

    fn build_field_pat(&mut self, ctx: &Field_patContextAll<'_, '_>) -> FieldPat {
        match ctx {
            Field_patContextAll::ExplicitFieldPatContext(c) => FieldPat {
                name: self.ident_of(c.name.expect("field pat name")),
                pat: Some(Box::new(self.build_match_pat(c.pat.expect("field pat")))),
                span: self.span_of(c),
            },
            Field_patContextAll::ShorthandFieldPatContext(c) => FieldPat {
                name: self.ident_of(c.name.expect("field pat shorthand")),
                pat: None,
                span: self.span_of(c),
            },
            Field_patContextAll::Error(c) => {
                unreachable!("error field_pat context: {}", c.get_text())
            }
        }
    }
}

fn expr_span(expr: &Expr) -> Span {
    match expr {
        Expr::Var(b) => b.span,
        Expr::StrLit(b) => b.span,
        Expr::IntLit(b) => b.span,
        Expr::BoolLit(b) => b.span,
        Expr::CurrentSpan(b) => b.span,
        Expr::StructLit(b) => b.span,
        Expr::ListLit(b) => b.span,
        Expr::TupleLit(b) => b.span,
        Expr::Call(b) => b.span,
        Expr::MethodCall(b) => b.span,
        Expr::FieldAccess(b) => b.span,
        Expr::TupleIndex(b) => b.span,
        Expr::LowerCall(b) => b.span,
        Expr::Unsupported(b) => b.span,
        Expr::Matches(b) => b.span,
        Expr::Binary(b) => b.span,
        Expr::Unary(b) => b.span,
        Expr::Closure(b) => b.span,
        Expr::Match(b) => b.span,
        Expr::If(b) => b.span,
        Expr::Block(b) => b.span,
    }
}
