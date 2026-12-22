use crate::error::Error;
use crate::model::model::{
    self, Hazard, HazardCode, HazardSeverity, LockLevel, MigrationOp, Schema,
};
use crate::parser::parse_schema;
use crate::render::render_op_in;

#[derive(Debug, Clone, PartialEq)]
pub struct Step {
    pub order: usize,
    pub op: MigrationOp,
    pub statements: Vec<String>,
    pub lock_level: LockLevel,
    pub transactional: bool,
    pub hazards: Vec<Hazard>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Plan {
    pub online: bool,
    pub steps: Vec<Step>,
    pub max_lock_level: Option<LockLevel>,
    pub destructive: bool,
}

impl Plan {
    pub fn hazard_count(&self) -> usize {
        self.steps.iter().map(|s| s.hazards.len()).sum()
    }

    pub fn statement_count(&self) -> usize {
        self.steps.iter().map(|s| s.statements.len()).sum()
    }
}

pub fn compute_diff(from: &str, to: &str, online: bool) -> Result<Plan, Error> {
    let before = parse_schema(from)?;
    let after = parse_schema(to)?;
    plan_between(&before, &after, online)
}

fn is_serial_type(data_type: &str) -> bool {
    matches!(data_type, "serial" | "bigserial" | "smallserial")
}

fn array_dims(mut data_type: &str) -> usize {
    let mut dims = 0;
    while let Some(rest) = data_type.strip_suffix("[]") {
        dims += 1;
        data_type = rest;
    }
    dims
}

fn check_supported_type_changes(before: &Schema, after: &Schema) -> Result<(), Error> {
    for bt in &before.tables {
        let Some(at) = after
            .tables
            .iter()
            .find(|t| t.schema == bt.schema && t.name == bt.name)
        else {
            continue;
        };
        for bc in &bt.columns {
            let Some(ac) = at.columns.iter().find(|c| c.name == bc.name) else {
                continue;
            };
            if bc.data_type != ac.data_type
                && (is_serial_type(&bc.data_type) || is_serial_type(&ac.data_type))
            {
                return Err(Error::Unsupported(format!(
                    "changing column \"{}.{}.{}\" type from {} to {}",
                    bt.schema, bt.name, bc.name, bc.data_type, ac.data_type
                )));
            }
            if (!bc.type_ref.is_empty() || !ac.type_ref.is_empty())
                && array_dims(&bc.data_type) != array_dims(&ac.data_type)
            {
                return Err(Error::Unsupported(format!(
                    "changing column \"{}.{}.{}\" type from {} to {}",
                    bt.schema, bt.name, bc.name, bc.data_type, ac.data_type
                )));
            }
        }
    }
    Ok(())
}

pub fn plan_between(before: &Schema, after: &Schema, online: bool) -> Result<Plan, Error> {
    check_supported_type_changes(before, after)?;
    let planned = model::plan_migration(before.clone(), after.clone(), online);
    let ops: Vec<MigrationOp> = planned.iter().map(|s| s.op.clone()).collect();
    match model::apply_plan(before.clone(), ops) {
        Ok(result) if &result == after => {}
        Ok(_) => {
            return Err(Error::Internal(
                "the plan does not reach the target schema".into(),
            ));
        }
        Err(e) => return Err(Error::Internal(format!("the plan does not apply: {e}"))),
    }
    let max_lock_level = if planned.is_empty() {
        None
    } else {
        Some(model::max_lock_level(planned.clone()))
    };
    let destructive = planned
        .iter()
        .any(|s| model::is_destructive_op(s.op.clone()));
    let steps = planned
        .into_iter()
        .enumerate()
        .map(|(i, s)| Step {
            order: i + 1,
            statements: render_op_in(&s.op, &[before, after]),
            op: s.op,
            lock_level: s.lock_level,
            transactional: s.transactional,
            hazards: s.hazards,
        })
        .collect();
    Ok(Plan {
        online,
        steps,
        max_lock_level,
        destructive,
    })
}

pub fn trace_plan(before: &Schema, steps: &[Step]) -> Vec<String> {
    let mut lines = Vec::new();
    let mut state = before.clone();
    for (i, step) in steps.iter().enumerate() {
        let op = &step.op;
        match model::apply_op(state.clone(), op.clone()) {
            Ok(next) => {
                lines.push(format!(
                    "step {} applies: {op:?} (lock {})",
                    i + 1,
                    lock_level_name(step.lock_level)
                ));
                state = next;
            }
            Err(e) => {
                lines.push(format!("step {} fails: {e}", i + 1));
                break;
            }
        }
    }
    lines
}

pub fn creation_ops(schema: &Schema) -> Vec<MigrationOp> {
    let empty = Schema {
        schemas: vec![],
        enums: vec![],
        sequences: vec![],
        tables: vec![],
        indexes: vec![],
        functions: vec![],
        views: vec![],
        triggers: vec![],
    };
    model::diff_schema(empty, schema.clone(), false)
}

pub fn lock_level_name(level: LockLevel) -> &'static str {
    match level {
        LockLevel::AccessShare => "ACCESS SHARE",
        LockLevel::RowShare => "ROW SHARE",
        LockLevel::RowExclusive => "ROW EXCLUSIVE",
        LockLevel::ShareUpdateExclusive => "SHARE UPDATE EXCLUSIVE",
        LockLevel::Share => "SHARE",
        LockLevel::ShareRowExclusive => "SHARE ROW EXCLUSIVE",
        LockLevel::Exclusive => "EXCLUSIVE",
        LockLevel::AccessExclusive => "ACCESS EXCLUSIVE",
    }
}

pub fn hazard_code_name(code: HazardCode) -> &'static str {
    match code {
        HazardCode::DropSchema => "DropSchema",
        HazardCode::DropEnum => "DropEnum",
        HazardCode::DropTable => "DropTable",
        HazardCode::DropColumn => "DropColumn",
        HazardCode::DropConstraint => "DropConstraint",
        HazardCode::DropIndex => "DropIndex",
        HazardCode::ColumnTypeRewrite => "ColumnTypeRewrite",
        HazardCode::NotNullWithoutDefault => "NotNullWithoutDefault",
        HazardCode::NotNullRequiresBackfill => "NotNullRequiresBackfill",
        HazardCode::ConstraintValidationLock => "ConstraintValidationLock",
        HazardCode::BlockingIndexBuild => "BlockingIndexBuild",
        HazardCode::BlockingIndexDrop => "BlockingIndexDrop",
        HazardCode::EnumRecreationRequired => "EnumRecreationRequired",
        HazardCode::GeneratedColumnRewrite => "GeneratedColumnRewrite",
        HazardCode::GeneratedExpressionDropped => "GeneratedExpressionDropped",
        HazardCode::DropSequence => "DropSequence",
        HazardCode::DropFunction => "DropFunction",
        HazardCode::DropView => "DropView",
        HazardCode::DropTrigger => "DropTrigger",
    }
}

pub fn severity_name(severity: HazardSeverity) -> &'static str {
    match severity {
        HazardSeverity::Info => "Info",
        HazardSeverity::Warning => "Warning",
        HazardSeverity::Danger => "Danger",
    }
}
