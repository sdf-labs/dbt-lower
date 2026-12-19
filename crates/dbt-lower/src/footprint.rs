//! Static ASDL output footprint extraction for `.lower` specifications.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;

use dbt_asdl::codegen::rust::InfoKind;
use dbt_asdl::schema::Field;
use serde::ser::SerializeMap;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::exhaustiveness::compute_reachable;
use crate::schemas::{CtorTarget, SchemaEnv};
use crate::sema::types::{
    Coercion, ExternFnId, ProducesItemSpec, ProducesSpec, Ty, TypedExpr, TypedExprKind,
    TypedLocalFn, TypedRule, TypedRuleKind, TypedSpec,
};

/// Stable identifier for one ASDL constructor in an [`AsdlFootprint`].
///
/// A product type uses only `type_name`. A sum constructor uses both `type_name`
/// and `ctor_name`. The textual form is `type` for products and `type::Ctor`
/// for sum constructors.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct CtorId {
    /// ASDL type name.
    pub type_name: String,
    /// Sum constructor name. This field is `None` for a product type.
    pub ctor_name: Option<String>,
}

impl CtorId {
    /// Creates a product constructor identifier.
    #[must_use]
    pub fn product(type_name: impl Into<String>) -> Self {
        Self {
            type_name: type_name.into(),
            ctor_name: None,
        }
    }

    /// Creates a sum constructor identifier.
    #[must_use]
    pub fn variant(type_name: impl Into<String>, ctor_name: impl Into<String>) -> Self {
        Self {
            type_name: type_name.into(),
            ctor_name: Some(ctor_name.into()),
        }
    }

    /// Parses a textual identifier from [`CtorId::key`].
    #[must_use]
    pub fn parse(raw: &str) -> Option<Self> {
        if let Some((type_name, ctor_name)) = raw.split_once("::") {
            if type_name.is_empty() || ctor_name.is_empty() || ctor_name.contains("::") {
                None
            } else {
                Some(Self::variant(type_name, ctor_name))
            }
        } else if raw.is_empty() {
            None
        } else {
            Some(Self::product(raw))
        }
    }

    /// Returns the canonical textual key of this identifier.
    #[must_use]
    pub fn key(&self) -> String {
        self.to_string()
    }
}

impl fmt::Display for CtorId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.ctor_name {
            Some(ctor_name) => write!(f, "{}::{ctor_name}", self.type_name),
            None => f.write_str(&self.type_name),
        }
    }
}

impl Serialize for CtorId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for CtorId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct CtorIdVisitor;

        impl serde::de::Visitor<'_> for CtorIdVisitor {
            type Value = CtorId;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("an ASDL constructor identifier (`type` or `type::Ctor`)")
            }

            fn visit_str<E>(self, value: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                CtorId::parse(value).ok_or_else(|| {
                    E::custom(format!("invalid ASDL constructor identifier `{value}`"))
                })
            }
        }

        deserializer.deserialize_str(CtorIdVisitor)
    }
}

/// Static summary of the ASDL constructors and fields that a `.lower` spec can produce.
#[derive(Clone, Debug, Default, Eq, PartialEq, Deserialize)]
pub struct AsdlFootprint {
    /// Target ASDL module name.
    pub asdl_module: String,
    /// All constructors that reachable lowering code can produce.
    pub inhabited_ctors: BTreeSet<CtorId>,
    /// Populated fields for each inhabited constructor.
    ///
    /// Diagnostic `span` attribute fields are not listed. Omitted fields hold
    /// the canonical ASDL default value.
    pub populated_fields: BTreeMap<CtorId, BTreeSet<String>>,
}

impl AsdlFootprint {
    /// Returns `true` when the footprint contains a product constructor for `type_name`.
    #[must_use]
    pub fn contains_product(&self, type_name: &str) -> bool {
        self.inhabited_ctors.contains(&CtorId::product(type_name))
    }

    /// Returns `true` when the footprint contains a sum constructor for `type_name`.
    #[must_use]
    pub fn contains_variant(&self, type_name: &str, ctor_name: &str) -> bool {
        self.inhabited_ctors
            .contains(&CtorId::variant(type_name, ctor_name))
    }

    /// Returns the populated fields of a product constructor.
    #[must_use]
    pub fn populated_product_fields(&self, type_name: &str) -> Option<&BTreeSet<String>> {
        self.populated_fields.get(&CtorId::product(type_name))
    }

    /// Returns the populated fields of a sum constructor.
    #[must_use]
    pub fn populated_variant_fields(
        &self,
        type_name: &str,
        ctor_name: &str,
    ) -> Option<&BTreeSet<String>> {
        self.populated_fields
            .get(&CtorId::variant(type_name, ctor_name))
    }

    /// Serializes this footprint to compact deterministic JSON.
    #[must_use]
    pub fn to_json(&self) -> String {
        serde_json::to_string(self).expect("footprint JSON serialization")
    }

    /// Serializes this footprint to deterministic pretty JSON.
    #[must_use]
    pub fn to_json_pretty(&self) -> String {
        serde_json::to_string_pretty(self).expect("footprint JSON serialization")
    }

    /// Deserializes a footprint from JSON produced by [`AsdlFootprint::to_json`] or
    /// [`AsdlFootprint::to_json_pretty`].
    pub fn from_json(json: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(json)
    }
}

impl Serialize for AsdlFootprint {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut map = serializer.serialize_map(Some(3))?;
        map.serialize_entry("asdl_module", &self.asdl_module)?;
        map.serialize_entry("inhabited_ctors", &self.inhabited_ctors)?;
        let fields: BTreeMap<String, &BTreeSet<String>> = self
            .populated_fields
            .iter()
            .map(|(ctor, names)| (ctor.key(), names))
            .collect();
        map.serialize_entry("populated_fields", &fields)?;
        map.end()
    }
}

/// Extracts the static ASDL output footprint from a checked [`TypedSpec`].
#[must_use]
pub fn extract_footprint(typed: &TypedSpec, schemas: &SchemaEnv) -> AsdlFootprint {
    let mut builder = FootprintBuilder::new(typed, schemas);
    builder.run();
    builder.finish()
}

struct FootprintBuilder<'a> {
    typed: &'a TypedSpec,
    schemas: &'a SchemaEnv,
    inhabited_ctors: BTreeSet<CtorId>,
    populated_fields: BTreeMap<CtorId, BTreeSet<String>>,
    sum_attr_fields: BTreeMap<String, BTreeSet<String>>,
    wildcard_fields: BTreeMap<String, BTreeSet<String>>,
    visited_extern_fns: HashSet<ExternFnId>,
}

impl<'a> FootprintBuilder<'a> {
    fn new(typed: &'a TypedSpec, schemas: &'a SchemaEnv) -> Self {
        Self {
            typed,
            schemas,
            inhabited_ctors: BTreeSet::new(),
            populated_fields: BTreeMap::new(),
            sum_attr_fields: BTreeMap::new(),
            wildcard_fields: BTreeMap::new(),
            visited_extern_fns: HashSet::new(),
        }
    }

    fn run(&mut self) {
        let typed = self.typed;
        let (reachable_rules, reachable_fns) = compute_reachable(typed);
        for &rule_id in &reachable_rules {
            let rule = &typed.rules[rule_id.0];
            if rule.is_entry {
                for (_, ty) in &rule.params {
                    self.mark_ty_closure(ty);
                }
            }
            self.walk_rule(rule);
        }
        for &fn_id in &reachable_fns {
            let local_fn = &typed.local_fns[fn_id.0];
            self.walk_local_fn(local_fn);
        }
    }

    fn finish(&mut self) -> AsdlFootprint {
        let inhabited: Vec<CtorId> = self.inhabited_ctors.iter().cloned().collect();
        for (type_name, attrs) in std::mem::take(&mut self.sum_attr_fields) {
            for ctor in &inhabited {
                if ctor.type_name == type_name {
                    let entry = self.populated_fields.entry(ctor.clone()).or_default();
                    for attr in &attrs {
                        entry.insert(attr.clone());
                    }
                }
            }
        }
        for (type_name, field_names) in std::mem::take(&mut self.wildcard_fields) {
            let Some(info) = self.schemas.asdl.type_info(&type_name) else {
                continue;
            };
            for ctor in &inhabited {
                if ctor.type_name != type_name {
                    continue;
                }
                let Some(ctor_name) = ctor.ctor_name.as_deref() else {
                    continue;
                };
                let Some(ctor_index) = info.constructors.iter().position(|c| c.name == ctor_name)
                else {
                    continue;
                };
                let target = CtorTarget {
                    type_name: type_name.clone(),
                    ctor_index: Some(ctor_index),
                };
                let all_fields = self.schemas.asdl.fields_of(&target);
                let entry = self.populated_fields.entry(ctor.clone()).or_default();
                for fname in &field_names {
                    let Some(field) = all_fields
                        .iter()
                        .find(|field| field.name.as_deref() == Some(fname.as_str()))
                    else {
                        continue;
                    };
                    if is_span_metadata_field(field, self.schemas) {
                        continue;
                    }
                    entry.insert(fname.clone());
                }
            }
        }
        self.populated_fields.retain(|_, fields| !fields.is_empty());
        AsdlFootprint {
            asdl_module: self.typed.asdl_module.clone(),
            inhabited_ctors: std::mem::take(&mut self.inhabited_ctors),
            populated_fields: std::mem::take(&mut self.populated_fields),
        }
    }

    fn walk_rule(&mut self, rule: &TypedRule) {
        match &rule.kind {
            TypedRuleKind::Extern { produces, .. } => {
                self.apply_extern_return(&rule.ret_ty, produces.as_ref());
            }
            TypedRuleKind::Unwrap { .. } => {}
            TypedRuleKind::Arms { arms } => {
                for arm in arms {
                    self.walk_expr(&arm.body);
                }
            }
            TypedRuleKind::TokenMap { arms } => {
                for arm in arms {
                    self.walk_expr(&arm.body);
                }
            }
        }
    }

    fn walk_local_fn(&mut self, local_fn: &TypedLocalFn) {
        self.walk_expr(&local_fn.body);
    }

    fn handle_extern_fn(&mut self, fn_id: ExternFnId) {
        if !self.visited_extern_fns.insert(fn_id) {
            return;
        }
        let typed = self.typed;
        let extern_fn = &typed.extern_fns[fn_id.0];
        self.apply_extern_return(&extern_fn.ret_ty, extern_fn.produces.as_ref());
    }

    fn apply_extern_return(&mut self, ret_ty: &Ty, produces: Option<&ProducesSpec>) {
        if let Some(spec) = produces {
            for item in &spec.items {
                match item {
                    ProducesItemSpec::Ctor { target, fields } => {
                        self.mark_ctor_shallow(target, fields.as_ref());
                    }
                    ProducesItemSpec::WildcardFields { type_name, fields } => {
                        let entry = self.wildcard_fields.entry(type_name.clone()).or_default();
                        for fname in fields {
                            entry.insert(fname.clone());
                        }
                    }
                }
            }
            return;
        }
        let mut asdl_types = BTreeSet::new();
        ret_ty.collect_asdl_type_names(&mut asdl_types);
        if asdl_types.is_empty() {
            return;
        }
        let mut visited = HashSet::new();
        for type_name in &asdl_types {
            self.mark_asdl_closure(type_name, &mut visited);
        }
    }

    fn mark_ctor_shallow(&mut self, target: &CtorTarget, fields: Option<&BTreeSet<String>>) {
        let schemas = self.schemas;
        let ctor = ctor_id(target, schemas);
        self.inhabited_ctors.insert(ctor.clone());
        let all_fields = schemas.asdl.fields_of(target);
        match fields {
            None => {
                for field in &all_fields {
                    if is_span_metadata_field(field, schemas) {
                        continue;
                    }
                    if let Some(name) = field.name.as_deref() {
                        self.populated_fields
                            .entry(ctor.clone())
                            .or_default()
                            .insert(name.to_owned());
                    }
                }
            }
            Some(selected) => {
                for fname in selected {
                    let Some(field) = all_fields
                        .iter()
                        .find(|field| field.name.as_deref() == Some(fname.as_str()))
                    else {
                        continue;
                    };
                    if is_span_metadata_field(field, schemas) {
                        continue;
                    }
                    self.populated_fields
                        .entry(ctor.clone())
                        .or_default()
                        .insert(fname.clone());
                }
            }
        }
    }

    fn mark_ty_closure(&mut self, ty: &Ty) {
        let mut asdl_types = BTreeSet::new();
        ty.collect_asdl_type_names(&mut asdl_types);
        let mut visited = HashSet::new();
        for type_name in &asdl_types {
            self.mark_asdl_closure(type_name, &mut visited);
        }
    }

    fn mark_asdl_closure(&mut self, type_name: &str, visited: &mut HashSet<String>) {
        if !visited.insert(type_name.to_owned()) {
            return;
        }
        let schemas = self.schemas;
        let Some(info) = schemas.asdl.type_info(type_name) else {
            return;
        };
        let targets: Vec<CtorTarget> = match info.kind {
            InfoKind::Product => vec![CtorTarget {
                type_name: type_name.to_owned(),
                ctor_index: None,
            }],
            InfoKind::SimpleSum | InfoKind::CompoundSum => (0..info.constructors.len())
                .map(|idx| CtorTarget {
                    type_name: type_name.to_owned(),
                    ctor_index: Some(idx),
                })
                .collect(),
        };
        for target in &targets {
            self.mark_ctor_full(target, visited);
        }
    }

    fn mark_ctor_full(&mut self, target: &CtorTarget, visited: &mut HashSet<String>) {
        let schemas = self.schemas;
        let ctor = ctor_id(target, schemas);
        self.inhabited_ctors.insert(ctor.clone());
        let fields = schemas.asdl.fields_of(target);
        for field in &fields {
            if is_span_metadata_field(field, schemas) {
                continue;
            }
            if let Some(name) = field.name.as_deref() {
                self.populated_fields
                    .entry(ctor.clone())
                    .or_default()
                    .insert(name.to_owned());
            }
            if schemas.asdl.type_info(&field.ty).is_some() {
                self.mark_asdl_closure(&field.ty, visited);
            }
        }
    }

    fn record_ctor(&mut self, target: &CtorTarget) {
        let ctor = ctor_id(target, self.schemas);
        self.inhabited_ctors.insert(ctor);
    }

    fn insert_populated(&mut self, target: &CtorTarget, field_name: &str) {
        let ctor = ctor_id(target, self.schemas);
        self.populated_fields
            .entry(ctor)
            .or_default()
            .insert(field_name.to_owned());
    }

    fn walk_struct_fields(&mut self, target: &CtorTarget, fields: &[(String, TypedExpr)]) {
        let schemas = self.schemas;
        let all_fields = schemas.asdl.fields_of(target);
        for (field_name, value) in fields {
            self.walk_expr(value);
            if is_default_value_expr(value) {
                continue;
            }
            let Some(field) = all_fields
                .iter()
                .find(|field| field.name.as_deref() == Some(field_name.as_str()))
            else {
                continue;
            };
            if is_span_metadata_field(field, schemas) {
                continue;
            }
            self.insert_populated(target, field_name);
        }
    }

    fn walk_sum_attr_fields(&mut self, type_name: &str, fields: &[(String, TypedExpr)]) {
        let schemas = self.schemas;
        let attributes = schemas
            .asdl
            .type_info(type_name)
            .map(|info| info.attributes.clone())
            .unwrap_or_default();
        for (field_name, value) in fields {
            self.walk_expr(value);
            if is_default_value_expr(value) {
                continue;
            }
            let is_span = attributes
                .iter()
                .find(|field| field.name.as_deref() == Some(field_name.as_str()))
                .is_some_and(|field| is_span_metadata_field(field, schemas));
            if is_span {
                continue;
            }
            self.sum_attr_fields
                .entry(type_name.to_owned())
                .or_default()
                .insert(field_name.clone());
        }
    }

    #[allow(clippy::too_many_lines)]
    fn walk_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Var(_)
            | TypedExprKind::NoneLit
            | TypedExprKind::StrLit(_)
            | TypedExprKind::IntLit(_)
            | TypedExprKind::BoolLit(_)
            | TypedExprKind::CurrentSpan
            | TypedExprKind::Error => {}
            TypedExprKind::UnitCtor { target, .. } => self.record_ctor(target),
            TypedExprKind::TokenTypeEq { tok, .. } => self.walk_expr(tok),
            TypedExprKind::StructLit { target, fields, .. } => {
                self.record_ctor(target);
                self.walk_struct_fields(target, fields);
            }
            TypedExprKind::StructUpdate {
                target,
                base,
                fields,
            } => {
                self.record_ctor(target);
                self.walk_expr(base);
                self.walk_struct_fields(target, fields);
            }
            TypedExprKind::SumAttrUpdate {
                type_name,
                base,
                fields,
            } => {
                self.walk_expr(base);
                self.walk_sum_attr_fields(type_name, fields);
            }
            TypedExprKind::ListLit(elems) | TypedExprKind::TupleLit(elems) => {
                for elem in elems {
                    self.walk_expr(elem);
                }
            }
            TypedExprKind::SomeWrap(inner) => self.walk_expr(inner),
            TypedExprKind::SpanOf { target, .. } => self.walk_expr(target),
            TypedExprKind::Zip(left, right) => {
                self.walk_expr(left);
                self.walk_expr(right);
            }
            TypedExprKind::FoldLeft {
                init, iter, body, ..
            } => {
                self.walk_expr(init);
                self.walk_expr(iter);
                self.walk_expr(body);
            }
            TypedExprKind::MapList { iter, body, .. }
            | TypedExprKind::FlatMapList { iter, body, .. } => {
                self.walk_expr(iter);
                self.walk_expr(body);
            }
            TypedExprKind::OptionMap { receiver, body, .. }
            | TypedExprKind::OptionAndThen { receiver, body, .. } => {
                self.walk_expr(receiver);
                self.walk_expr(body);
            }
            TypedExprKind::ExternCall { fn_id, args } => {
                self.handle_extern_fn(*fn_id);
                for arg in args {
                    self.walk_expr(arg);
                }
            }
            TypedExprKind::LocalFnCall { args, .. } => {
                for arg in args {
                    self.walk_expr(arg);
                }
            }
            TypedExprKind::MethodCall { receiver, args, .. } => {
                self.walk_expr(receiver);
                for arg in args {
                    self.walk_expr(arg);
                }
            }
            TypedExprKind::FieldAccess { receiver, .. }
            | TypedExprKind::TupleIndex { receiver, .. } => self.walk_expr(receiver),
            TypedExprKind::LowerCall { target, args, .. } => {
                self.walk_expr(target);
                for arg in args {
                    self.walk_expr(arg);
                }
            }
            TypedExprKind::Unsupported { args } => {
                for arg in args {
                    self.walk_expr(arg);
                }
            }
            TypedExprKind::Matches { scrutinee, .. } => self.walk_expr(scrutinee),
            TypedExprKind::Binary { left, right, .. } => {
                self.walk_expr(left);
                self.walk_expr(right);
            }
            TypedExprKind::Unary { operand, .. } => self.walk_expr(operand),
            TypedExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.walk_expr(scrutinee);
                for arm in arms {
                    self.walk_expr(&arm.body);
                }
            }
            TypedExprKind::CstMatch {
                scrutinee, arms, ..
            } => {
                self.walk_expr(scrutinee);
                for arm in arms {
                    self.walk_expr(&arm.body);
                }
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.walk_expr(cond);
                self.walk_expr(then_branch);
                self.walk_expr(else_branch);
            }
            TypedExprKind::Block { stmts, tail } => {
                for (_, value) in stmts {
                    self.walk_expr(value);
                }
                self.walk_expr(tail);
            }
        }
    }
}

fn ctor_id(target: &CtorTarget, schemas: &SchemaEnv) -> CtorId {
    let info = &schemas.asdl.layout.types[&target.type_name];
    match target.ctor_index {
        Some(index) => CtorId::variant(&target.type_name, &info.constructors[index].name),
        None => CtorId::product(&target.type_name),
    }
}

fn is_span_metadata_field(field: &Field, schemas: &SchemaEnv) -> bool {
    schemas.asdl.has_span_type && field.name.as_deref() == Some("span") && field.ty == "span"
}

fn is_default_value_expr(expr: &TypedExpr) -> bool {
    if expr.coercion != Coercion::Identity {
        return false;
    }
    match &expr.kind {
        TypedExprKind::BoolLit(false) | TypedExprKind::NoneLit => true,
        TypedExprKind::ListLit(elems) => elems.is_empty(),
        _ => false,
    }
}
