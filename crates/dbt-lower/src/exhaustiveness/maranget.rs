//! Maranget pattern-matrix usefulness, exhaustiveness, and counterexample generation.

use std::collections::{BTreeSet, HashMap};

use dbt_asdl::codegen::rust::InfoKind;

use crate::schemas::{CtorTarget, SchemaEnv};
use crate::sema::pat::asdl_field_ty;
use crate::sema::types::{TupleChoiceConstraints, Ty, TypedPat};

/// Constructor head in a Maranget pattern matrix.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) enum Ctor {
    Bool(bool),
    OptionNone,
    OptionSome,
    Token(i32),
    Int(i64),
    Str(String),
    Tuple(usize),
    ListLen(usize),
    Asdl {
        type_name: String,
        ctor_index: Option<usize>,
    },
}

/// Normalized pattern cell inside a Maranget matrix.
#[derive(Clone, Debug)]
enum MPat {
    Wild,
    App(Ctor, Vec<MPat>),
    Or(Vec<MPat>),
}

/// Counterexample witness reconstructed when a `match` is non-exhaustive.
#[derive(Clone, Debug)]
pub(crate) enum Witness {
    Wild,
    App(Ctor, Vec<Witness>),
    MissingTokenSet(Vec<i32>),
}

impl Witness {
    /// Formats a witness pattern for human-readable diagnostics.
    #[must_use]
    pub(crate) fn format(&self, schemas: &SchemaEnv) -> String {
        match self {
            Self::Wild => "_".to_owned(),
            Self::MissingTokenSet(ids) => {
                if ids.len() == 1 {
                    schemas.grammar.token_label(ids[0])
                } else {
                    ids.iter()
                        .map(|&id| schemas.grammar.token_label(id))
                        .collect::<Vec<_>>()
                        .join(" | ")
                }
            }
            Self::App(ctor, args) => match ctor {
                Ctor::Bool(b) => b.to_string(),
                Ctor::OptionNone => "None".to_owned(),
                Ctor::OptionSome => format!("Some({})", args[0].format(schemas)),
                Ctor::Token(id) => schemas.grammar.token_label(*id),
                Ctor::Int(n) => n.to_string(),
                Ctor::Str(s) => format!("{s:?}"),
                Ctor::Tuple(_) => {
                    let parts: Vec<String> = args.iter().map(|a| a.format(schemas)).collect();
                    format!("({})", parts.join(", "))
                }
                Ctor::ListLen(_) => {
                    let parts: Vec<String> = args.iter().map(|a| a.format(schemas)).collect();
                    format!("[{}]", parts.join(", "))
                }
                Ctor::Asdl {
                    type_name,
                    ctor_index,
                } => {
                    let info = &schemas.asdl.layout.types[type_name];
                    let ctor_name = match ctor_index {
                        None => info.rust.as_str(),
                        Some(idx) => info.constructors[*idx].name.as_str(),
                    };
                    if args.is_empty() {
                        ctor_name.to_owned()
                    } else if args.iter().all(|w| matches!(w, Self::Wild)) {
                        format!("{ctor_name} {{ .. }}")
                    } else {
                        let fields = data_fields_of(schemas, type_name, *ctor_index);
                        let parts: Vec<String> = fields
                            .iter()
                            .zip(args.iter())
                            .map(|(f, w)| {
                                let fname = f.name.as_deref().unwrap_or("_");
                                format!("{fname}: {}", w.format(schemas))
                            })
                            .collect();
                        format!("{ctor_name} {{ {} }}", parts.join(", "))
                    }
                }
            },
        }
    }
}

/// Checks one `match` expression: returns `(dead_arm_indices, optional_missing_witness)`.
pub(crate) fn check_match_matrix(
    scrutinee_ty: &Ty,
    arm_patterns: &[Vec<TypedPat>],
    uninhabited: &TupleChoiceConstraints,
    schemas: &SchemaEnv,
) -> (Vec<usize>, Option<Witness>) {
    if matches!(scrutinee_ty, Ty::Error | Ty::Never) {
        return (Vec::new(), None);
    }

    let mut matrix: Vec<Vec<MPat>> = Vec::new();
    let mut dead_arms = Vec::new();
    let col_tys = [scrutinee_ty.clone()];

    if let Ty::Tuple(elems) = scrutinee_ty
        && !uninhabited.is_empty()
    {
        let arity = elems.len();
        for cols in &uninhabited.non_all_none {
            let row = (0..arity)
                .map(|i| {
                    if cols.contains(&i) {
                        MPat::App(Ctor::OptionNone, Vec::new())
                    } else {
                        MPat::Wild
                    }
                })
                .collect();
            matrix.push(vec![MPat::App(Ctor::Tuple(arity), row)]);
        }
        for &(ca, cb) in &uninhabited.mutually_exclusive {
            if ca < arity && cb < arity {
                let row = (0..arity)
                    .map(|i| {
                        if i == ca || i == cb {
                            MPat::App(Ctor::OptionSome, vec![MPat::Wild])
                        } else {
                            MPat::Wild
                        }
                    })
                    .collect();
                matrix.push(vec![MPat::App(Ctor::Tuple(arity), row)]);
            }
        }
    }
    for (arm_idx, pats) in arm_patterns.iter().enumerate() {
        let mut any_useful = false;
        let mut arm_rows = Vec::with_capacity(pats.len());
        for pat in pats {
            let mpat = lower_pat(pat, scrutinee_ty, schemas);
            if is_useful(&matrix, std::slice::from_ref(&mpat), &col_tys, schemas) {
                any_useful = true;
            }
            arm_rows.push(vec![mpat]);
        }
        if !any_useful {
            dead_arms.push(arm_idx);
        }
        matrix.extend(arm_rows);
    }

    let witness =
        find_witness(&matrix, &col_tys, schemas).map(|mut ws| ws.pop().unwrap_or(Witness::Wild));
    (dead_arms, witness)
}

fn lower_pat(pat: &TypedPat, ty: &Ty, schemas: &SchemaEnv) -> MPat {
    match pat {
        TypedPat::Wildcard | TypedPat::Bind { .. } | TypedPat::Error => MPat::Wild,
        TypedPat::None => MPat::App(Ctor::OptionNone, Vec::new()),
        TypedPat::Some(inner) => {
            let inner_ty = match ty {
                Ty::Option(t) => t.as_ref(),
                _ => &Ty::Error,
            };
            MPat::App(Ctor::OptionSome, vec![lower_pat(inner, inner_ty, schemas)])
        }
        TypedPat::Token(id) => MPat::App(Ctor::Token(*id), Vec::new()),
        TypedPat::Bool(b) => MPat::App(Ctor::Bool(*b), Vec::new()),
        TypedPat::Int(n) => MPat::App(Ctor::Int(*n), Vec::new()),
        TypedPat::Str(s) => MPat::App(Ctor::Str(s.clone()), Vec::new()),
        TypedPat::Tuple(elems) => {
            let elem_tys = match ty {
                Ty::Tuple(ts) => ts.as_slice(),
                _ => &[],
            };
            let sub = elems
                .iter()
                .enumerate()
                .map(|(i, p)| lower_pat(p, elem_tys.get(i).unwrap_or(&Ty::Error), schemas))
                .collect();
            MPat::App(Ctor::Tuple(elems.len()), sub)
        }
        TypedPat::List(elems) => {
            let elem_ty = match ty {
                Ty::List(t) => t.as_ref(),
                _ => &Ty::Error,
            };
            let sub = elems
                .iter()
                .map(|p| lower_pat(p, elem_ty, schemas))
                .collect();
            MPat::App(Ctor::ListLen(elems.len()), sub)
        }
        TypedPat::AsdlCtor {
            target:
                CtorTarget {
                    type_name,
                    ctor_index,
                },
            fields,
            ..
        } => {
            let data_fields = data_fields_of(schemas, type_name, *ctor_index);
            let provided: HashMap<&str, &TypedPat> =
                fields.iter().map(|(n, p)| (n.as_str(), p)).collect();
            let sub = data_fields
                .iter()
                .map(|f| {
                    let fty = asdl_field_ty(f);
                    f.name
                        .as_deref()
                        .and_then(|n| provided.get(n))
                        .map_or(MPat::Wild, |p| lower_pat(p, &fty, schemas))
                })
                .collect();
            MPat::App(
                Ctor::Asdl {
                    type_name: type_name.clone(),
                    ctor_index: *ctor_index,
                },
                sub,
            )
        }
        TypedPat::Or(alts) => MPat::Or(alts.iter().map(|a| lower_pat(a, ty, schemas)).collect()),
    }
}

fn data_fields_of(
    schemas: &SchemaEnv,
    type_name: &str,
    ctor_index: Option<usize>,
) -> Vec<dbt_asdl::schema::Field> {
    let Some(info) = schemas.asdl.type_info(type_name) else {
        return Vec::new();
    };
    match ctor_index {
        None => info.fields.clone(),
        Some(idx) => info.constructors[idx].fields.clone(),
    }
}

fn ctor_arg_tys(ctor: &Ctor, col_ty: &Ty, schemas: &SchemaEnv) -> Vec<Ty> {
    match ctor {
        Ctor::Bool(_) | Ctor::OptionNone | Ctor::Token(_) | Ctor::Int(_) | Ctor::Str(_) => {
            Vec::new()
        }
        Ctor::OptionSome => match col_ty {
            Ty::Option(inner) => vec![(**inner).clone()],
            _ => vec![Ty::Error],
        },
        Ctor::Tuple(n) => match col_ty {
            Ty::Tuple(ts) => ts.clone(),
            Ty::Unit => Vec::new(),
            _ => vec![Ty::Error; *n],
        },
        Ctor::ListLen(n) => match col_ty {
            Ty::List(inner) => vec![(**inner).clone(); *n],
            _ => vec![Ty::Error; *n],
        },
        Ctor::Asdl {
            type_name,
            ctor_index,
        } => data_fields_of(schemas, type_name, *ctor_index)
            .iter()
            .map(asdl_field_ty)
            .collect(),
    }
}

/// Finite domain of constructors for `ty`, or `None` when the domain is infinite.
fn finite_domain(ty: &Ty, schemas: &SchemaEnv) -> Option<Vec<Ctor>> {
    match ty {
        Ty::Builtin(crate::sema::types::BuiltinTy::Bool) => {
            Some(vec![Ctor::Bool(true), Ctor::Bool(false)])
        }
        Ty::Option(_) => Some(vec![Ctor::OptionNone, Ctor::OptionSome]),
        Ty::TokenSet(ids) => Some(ids.iter().map(|&id| Ctor::Token(id)).collect()),
        Ty::Tuple(ts) => Some(vec![Ctor::Tuple(ts.len())]),
        Ty::Unit => Some(vec![Ctor::Tuple(0)]),
        Ty::Asdl(name) => {
            let info = schemas.asdl.type_info(name)?;
            match info.kind {
                InfoKind::Product => Some(vec![Ctor::Asdl {
                    type_name: name.clone(),
                    ctor_index: None,
                }]),
                InfoKind::SimpleSum | InfoKind::CompoundSum => Some(
                    (0..info.constructors.len())
                        .map(|i| Ctor::Asdl {
                            type_name: name.clone(),
                            ctor_index: Some(i),
                        })
                        .collect(),
                ),
            }
        }
        _ => None,
    }
}

fn collect_head_ctors(pat: &MPat, set: &mut BTreeSet<Ctor>) {
    match pat {
        MPat::App(c, _) => {
            set.insert(c.clone());
        }
        MPat::Or(alts) => {
            for a in alts {
                collect_head_ctors(a, set);
            }
        }
        MPat::Wild => {}
    }
}

fn head_ctors(matrix: &[Vec<MPat>]) -> BTreeSet<Ctor> {
    let mut set = BTreeSet::new();
    for row in matrix {
        if let Some(first) = row.first() {
            collect_head_ctors(first, &mut set);
        }
    }
    set
}

fn specialize_row(
    first: &MPat,
    rest: &[MPat],
    ctor: &Ctor,
    arity: usize,
    out: &mut Vec<Vec<MPat>>,
) {
    match first {
        MPat::App(c, args) if c == ctor => {
            let mut next = Vec::with_capacity(arity + rest.len());
            next.extend(args.iter().cloned());
            next.extend(rest.iter().cloned());
            out.push(next);
        }
        MPat::Wild => {
            let mut next = Vec::with_capacity(arity + rest.len());
            next.extend(std::iter::repeat_n(MPat::Wild, arity));
            next.extend(rest.iter().cloned());
            out.push(next);
        }
        MPat::Or(alts) => {
            for alt in alts {
                specialize_row(alt, rest, ctor, arity, out);
            }
        }
        MPat::App(_, _) => {}
    }
}

fn specialize_matrix(matrix: &[Vec<MPat>], ctor: &Ctor, arity: usize) -> Vec<Vec<MPat>> {
    let mut out = Vec::new();
    for row in matrix {
        if let Some((first, rest)) = row.split_first() {
            specialize_row(first, rest, ctor, arity, &mut out);
        }
    }
    out
}

fn is_wild_pat(pat: &MPat) -> bool {
    match pat {
        MPat::Wild => true,
        MPat::Or(alts) => alts.iter().any(is_wild_pat),
        MPat::App(_, _) => false,
    }
}

fn default_matrix(matrix: &[Vec<MPat>]) -> Vec<Vec<MPat>> {
    matrix
        .iter()
        .filter(|row| row.first().is_some_and(is_wild_pat))
        .map(|row| row[1..].to_vec())
        .collect()
}

fn is_useful(matrix: &[Vec<MPat>], row: &[MPat], col_tys: &[Ty], schemas: &SchemaEnv) -> bool {
    if row.is_empty() {
        return matrix.is_empty();
    }
    if matrix.is_empty() {
        return true;
    }

    match &row[0] {
        MPat::App(ctor, args) => {
            let arg_tys = ctor_arg_tys(ctor, &col_tys[0], schemas);
            let spec_m = specialize_matrix(matrix, ctor, arg_tys.len());
            let mut next_row = Vec::with_capacity(args.len() + row.len() - 1);
            next_row.extend(args.iter().cloned());
            next_row.extend(row[1..].iter().cloned());
            let mut next_tys = Vec::with_capacity(arg_tys.len() + col_tys.len() - 1);
            next_tys.extend(arg_tys);
            next_tys.extend(col_tys[1..].iter().cloned());
            is_useful(&spec_m, &next_row, &next_tys, schemas)
        }
        MPat::Wild => {
            let present = head_ctors(matrix);
            if let Some(domain) = finite_domain(&col_tys[0], schemas)
                && domain.iter().all(|c| present.contains(c))
            {
                for ctor in domain {
                    let arg_tys = ctor_arg_tys(&ctor, &col_tys[0], schemas);
                    let spec_m = specialize_matrix(matrix, &ctor, arg_tys.len());
                    let mut next_row = Vec::with_capacity(arg_tys.len() + row.len() - 1);
                    next_row.extend(std::iter::repeat_n(MPat::Wild, arg_tys.len()));
                    next_row.extend(row[1..].iter().cloned());
                    let mut next_tys = Vec::with_capacity(arg_tys.len() + col_tys.len() - 1);
                    next_tys.extend(arg_tys);
                    next_tys.extend(col_tys[1..].iter().cloned());
                    if is_useful(&spec_m, &next_row, &next_tys, schemas) {
                        return true;
                    }
                }
                false
            } else {
                let def_m = default_matrix(matrix);
                is_useful(&def_m, &row[1..], &col_tys[1..], schemas)
            }
        }
        MPat::Or(alts) => alts.iter().any(|alt| {
            let mut next_row = Vec::with_capacity(row.len());
            next_row.push(alt.clone());
            next_row.extend(row[1..].iter().cloned());
            is_useful(matrix, &next_row, col_tys, schemas)
        }),
    }
}

fn find_witness(matrix: &[Vec<MPat>], col_tys: &[Ty], schemas: &SchemaEnv) -> Option<Vec<Witness>> {
    if col_tys.is_empty() {
        return if matrix.is_empty() {
            Some(Vec::new())
        } else {
            None
        };
    }

    let present = head_ctors(matrix);
    if let Some(domain) = finite_domain(&col_tys[0], schemas) {
        let missing: Vec<Ctor> = domain
            .iter()
            .filter(|c| !present.contains(*c))
            .cloned()
            .collect();

        if missing.is_empty() {
            for ctor in domain {
                let arg_tys = ctor_arg_tys(&ctor, &col_tys[0], schemas);
                let arity = arg_tys.len();
                let spec_m = specialize_matrix(matrix, &ctor, arity);
                let mut next_tys = Vec::with_capacity(arity + col_tys.len() - 1);
                next_tys.extend(arg_tys);
                next_tys.extend(col_tys[1..].iter().cloned());
                if let Some(mut sub) = find_witness(&spec_m, &next_tys, schemas) {
                    let rest = sub.split_off(arity);
                    let mut out = Vec::with_capacity(1 + rest.len());
                    out.push(Witness::App(ctor, sub));
                    out.extend(rest);
                    return Some(out);
                }
            }
            None
        } else {
            let def_m = default_matrix(matrix);
            let rest = find_witness(&def_m, &col_tys[1..], schemas)?;
            let head_witness = if matches!(col_tys[0], Ty::TokenSet(_)) {
                let ids: Vec<i32> = missing
                    .iter()
                    .filter_map(|c| match c {
                        Ctor::Token(id) => Some(*id),
                        _ => None,
                    })
                    .collect();
                Witness::MissingTokenSet(ids)
            } else {
                let first_missing = missing[0].clone();
                let arity = ctor_arg_tys(&first_missing, &col_tys[0], schemas).len();
                Witness::App(first_missing, vec![Witness::Wild; arity])
            };
            let mut out = Vec::with_capacity(1 + rest.len());
            out.push(head_witness);
            out.extend(rest);
            Some(out)
        }
    } else {
        let def_m = default_matrix(matrix);
        let rest = find_witness(&def_m, &col_tys[1..], schemas)?;
        let head_witness = if let Ty::List(_) = col_tys[0]
            && !present.is_empty()
        {
            let max_len = present
                .iter()
                .filter_map(|c| match c {
                    Ctor::ListLen(n) => Some(*n),
                    _ => None,
                })
                .max()
                .unwrap_or(0);
            let missing_len = (0..=max_len + 1)
                .find(|&k| !present.contains(&Ctor::ListLen(k)))
                .unwrap_or(max_len + 1);
            Witness::App(Ctor::ListLen(missing_len), vec![Witness::Wild; missing_len])
        } else {
            Witness::Wild
        };
        let mut out = Vec::with_capacity(1 + rest.len());
        out.push(head_witness);
        out.extend(rest);
        Some(out)
    }
}
