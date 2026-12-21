use crate::model::model::{ConstraintKind, Schema};
use crate::plan::{Plan, hazard_code_name, lock_level_name, severity_name};
use crate::render::render_op;
use serde::Serialize;

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct DiffJson<'a> {
    dialect: &'a str,
    online: bool,
    summary: SummaryJson,
    statements: Vec<StatementJson>,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct SummaryJson {
    statement_count: usize,
    hazard_count: usize,
    max_lock_level: Option<&'static str>,
    destructive: bool,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct StatementJson {
    order: usize,
    sql: String,
    lock_level: &'static str,
    transactional: bool,
    hazards: Vec<HazardJson>,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct HazardJson {
    code: &'static str,
    severity: &'static str,
    object: String,
    message: String,
}

pub fn diff_json(plan: &Plan) -> String {
    let doc = DiffJson {
        dialect: "postgres",
        online: plan.online,
        summary: SummaryJson {
            statement_count: plan.steps.len(),
            hazard_count: plan.hazard_count(),
            max_lock_level: plan.max_lock_level.map(lock_level_name),
            destructive: plan.destructive,
        },
        statements: plan
            .steps
            .iter()
            .map(|s| StatementJson {
                order: s.order,
                sql: s.statements.join("\n"),
                lock_level: lock_level_name(s.lock_level),
                transactional: s.transactional,
                hazards: s
                    .hazards
                    .iter()
                    .map(|h| HazardJson {
                        code: hazard_code_name(h.code),
                        severity: severity_name(h.severity),
                        object: h.object.clone(),
                        message: h.message.clone(),
                    })
                    .collect(),
            })
            .collect(),
    };
    let mut text = serde_json::to_string_pretty(&doc).expect("plan serializes");
    text.push('\n');
    text
}

pub fn diff_text(plan: &Plan) -> String {
    let mut blocks = Vec::new();
    for s in &plan.steps {
        let mut lines = Vec::new();
        for h in &s.hazards {
            lines.push(format!(
                "-- [{}] {}: {}",
                hazard_code_name(h.code),
                single_line(&h.object),
                single_line(&h.message)
            ));
        }
        if !s.transactional {
            lines.push("-- run outside a transaction block".to_string());
        }
        lines.extend(s.statements.iter().cloned());
        blocks.push(lines.join("\n"));
    }
    if blocks.is_empty() {
        String::new()
    } else {
        let mut text = blocks.join("\n\n");
        text.push('\n');
        text
    }
}

const MAX_TABLE_SQL_WIDTH: usize = 80;

fn single_line(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\r' => out.push_str("\\r"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => out.push_str(&format!("\\u{{{:04x}}}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

fn char_display_width(c: char) -> usize {
    if c.is_control() {
        return 0;
    }
    match c {
        '\u{0300}'..='\u{036F}'
        | '\u{0483}'..='\u{0489}'
        | '\u{0591}'..='\u{05BD}'
        | '\u{05BF}'
        | '\u{05C1}'..='\u{05C2}'
        | '\u{05C4}'..='\u{05C5}'
        | '\u{05C7}'
        | '\u{0610}'..='\u{061A}'
        | '\u{064B}'..='\u{065F}'
        | '\u{0670}'
        | '\u{06D6}'..='\u{06DC}'
        | '\u{06DF}'..='\u{06E4}'
        | '\u{06E7}'..='\u{06E8}'
        | '\u{06EA}'..='\u{06ED}'
        | '\u{1AB0}'..='\u{1AFF}'
        | '\u{1DC0}'..='\u{1DFF}'
        | '\u{200B}'..='\u{200F}'
        | '\u{202A}'..='\u{202E}'
        | '\u{2060}'..='\u{2064}'
        | '\u{206A}'..='\u{206F}'
        | '\u{20D0}'..='\u{20FF}'
        | '\u{3099}'..='\u{309A}'
        | '\u{FE00}'..='\u{FE0F}'
        | '\u{FE20}'..='\u{FE2F}'
        | '\u{FEFF}'
        | '\u{FFF9}'..='\u{FFFB}' => 0,
        '\u{1100}'..='\u{115F}'
        | '\u{2329}'..='\u{232A}'
        | '\u{2E80}'..='\u{303E}'
        | '\u{3041}'..='\u{3096}'
        | '\u{309B}'..='\u{30FF}'
        | '\u{3105}'..='\u{33FF}'
        | '\u{3400}'..='\u{4DBF}'
        | '\u{4E00}'..='\u{A4CF}'
        | '\u{A960}'..='\u{A97C}'
        | '\u{AC00}'..='\u{D7A3}'
        | '\u{F900}'..='\u{FAFF}'
        | '\u{FE10}'..='\u{FE19}'
        | '\u{FE30}'..='\u{FE6F}'
        | '\u{FF01}'..='\u{FF60}'
        | '\u{FFE0}'..='\u{FFE6}'
        | '\u{1B000}'..='\u{1B2FF}'
        | '\u{1F004}'
        | '\u{1F0CF}'
        | '\u{1F18E}'
        | '\u{1F191}'..='\u{1F19A}'
        | '\u{1F200}'..='\u{1F251}'
        | '\u{1F300}'..='\u{1F64F}'
        | '\u{1F680}'..='\u{1F6FF}'
        | '\u{1F900}'..='\u{1FAFF}'
        | '\u{20000}'..='\u{3FFFD}' => 2,
        _ => 1,
    }
}

pub fn display_width(text: &str) -> usize {
    text.chars().map(char_display_width).sum()
}

fn compact_sql_statement(sql: &str) -> String {
    let mut out = String::with_capacity(sql.len());
    let mut chars = sql.chars().peekable();
    let mut in_single = false;
    let mut in_double = false;
    let mut pending_space = false;
    let mut saw_newline = false;
    while let Some(c) = chars.next() {
        if in_single {
            out.push(c);
            if c == '\'' {
                if chars.peek() == Some(&'\'') {
                    out.push(chars.next().unwrap());
                } else {
                    in_single = false;
                }
            }
        } else if in_double {
            out.push(c);
            if c == '"' {
                if chars.peek() == Some(&'"') {
                    out.push(chars.next().unwrap());
                } else {
                    in_double = false;
                }
            }
        } else if c.is_ascii_whitespace() {
            pending_space = true;
            if c == '\n' || c == '\r' {
                saw_newline = true;
            }
        } else {
            if pending_space {
                let tight_paren = saw_newline && (out.ends_with('(') || c == ')' || c == ';');
                if !out.is_empty() && !tight_paren {
                    out.push(' ');
                }
                pending_space = false;
                saw_newline = false;
            }
            if c == '\'' {
                in_single = true;
            } else if c == '"' {
                in_double = true;
            }
            out.push(c);
        }
    }
    out
}

fn truncate_display_width(text: &str, max_width: usize) -> String {
    if display_width(text) <= max_width {
        return text.to_string();
    }
    if max_width <= 3 {
        return ".".repeat(max_width);
    }
    let limit = max_width - 3;
    let mut out = String::new();
    let mut used = 0usize;
    for c in text.chars() {
        let w = char_display_width(c);
        if used + w > limit {
            break;
        }
        out.push(c);
        used += w;
    }
    out.push_str("...");
    out
}

fn compact_sql(statements: &[String], max_width: usize) -> String {
    let joined = statements
        .iter()
        .map(|q| compact_sql_statement(q))
        .collect::<Vec<_>>()
        .join(" ");
    let sanitized = single_line(&joined);
    truncate_display_width(&sanitized, max_width)
}

pub fn diff_table(plan: &Plan) -> String {
    let summary = table(
        "ComputeDiff",
        &[
            "Dialect",
            "Online",
            "StatementCount",
            "HazardCount",
            "MaxLockLevel",
            "Destructive",
        ],
        &[vec![
            "postgres".to_string(),
            plan.online.to_string(),
            plan.steps.len().to_string(),
            plan.hazard_count().to_string(),
            plan.max_lock_level
                .map(lock_level_name)
                .unwrap_or("-")
                .to_string(),
            plan.destructive.to_string(),
        ]],
    );
    if plan.steps.is_empty() {
        return summary;
    }
    let rows: Vec<Vec<String>> = plan
        .steps
        .iter()
        .map(|s| {
            vec![
                s.order.to_string(),
                lock_level_name(s.lock_level).to_string(),
                s.transactional.to_string(),
                if s.hazards.is_empty() {
                    "-".to_string()
                } else {
                    s.hazards
                        .iter()
                        .map(|h| hazard_code_name(h.code))
                        .collect::<Vec<_>>()
                        .join(", ")
                },
                compact_sql(&s.statements, MAX_TABLE_SQL_WIDTH),
            ]
        })
        .collect();
    format!(
        "{summary}{}",
        table(
            "Statements",
            &["Order", "LockLevel", "Transactional", "Hazards", "Sql"],
            &rows
        )
    )
}

fn table(title: &str, headers: &[&str], rows: &[Vec<String>]) -> String {
    let title = single_line(title);
    let headers: Vec<String> = headers.iter().map(|h| single_line(h)).collect();
    let rows: Vec<Vec<String>> = rows
        .iter()
        .map(|r| r.iter().map(|c| single_line(c)).collect())
        .collect();
    let mut widths: Vec<usize> = headers.iter().map(|h| display_width(h)).collect();
    for row in &rows {
        for (i, cell) in row.iter().enumerate() {
            widths[i] = widths[i].max(display_width(cell));
        }
    }
    let mut inner: usize = widths
        .iter()
        .map(|w| w + 3)
        .sum::<usize>()
        .saturating_sub(1);
    let title_width = display_width(&title);
    if title_width > inner
        && let Some(last) = widths.last_mut()
    {
        *last += title_width - inner;
        inner = title_width;
    }
    let pad = |s: &str, w: usize| format!("{s}{}", " ".repeat(w - display_width(s)));
    let rule = format!(
        "+{}+",
        widths
            .iter()
            .map(|w| "-".repeat(w + 2))
            .collect::<Vec<_>>()
            .join("+")
    );
    let line = |cells: &[String]| {
        format!(
            "| {} |",
            cells
                .iter()
                .enumerate()
                .map(|(i, c)| pad(c, widths[i]))
                .collect::<Vec<_>>()
                .join(" | ")
        )
    };
    let width = inner.max(title_width);
    let left = (width - title_width) / 2;
    let mut out = vec![
        format!("+{}+", "-".repeat(width)),
        format!(
            "|{}{}{}|",
            " ".repeat(left),
            title,
            " ".repeat(width - title_width - left)
        ),
        rule.clone(),
        line(&headers),
        rule.clone(),
    ];
    for row in &rows {
        out.push(line(row));
    }
    out.push(rule);
    let mut text = out.join("\n");
    text.push('\n');
    text
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct SchemaJson<'a> {
    dialect: &'a str,
    schemas: Vec<String>,
    enums: Vec<EnumJson>,
    sequences: Vec<SequenceJson>,
    tables: Vec<TableJson>,
    indexes: Vec<IndexJson>,
    functions: Vec<FunctionJson>,
    views: Vec<ViewJson>,
    triggers: Vec<TriggerJson>,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct SequenceJson {
    schema: String,
    name: String,
    options: String,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct FunctionJson {
    schema: String,
    name: String,
    arguments: String,
    after_tables: bool,
    definition: String,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct ViewJson {
    schema: String,
    name: String,
    definition: String,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct TriggerJson {
    schema: String,
    table: String,
    name: String,
    definition: String,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct EnumJson {
    schema: String,
    name: String,
    values: Vec<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct TableJson {
    schema: String,
    name: String,
    columns: Vec<ColumnJson>,
    constraints: Vec<ConstraintJson>,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct ColumnJson {
    name: String,
    data_type: String,
    nullable: bool,
    default: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    generated: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct ConstraintJson {
    name: String,
    r#type: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    columns: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    references: Option<ReferenceJson>,
    #[serde(skip_serializing_if = "Option::is_none")]
    expression: Option<String>,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct ReferenceJson {
    schema: String,
    table: String,
    columns: Vec<String>,
    on_delete: String,
    on_update: String,
}

#[derive(Serialize)]
#[serde(rename_all = "PascalCase")]
struct IndexJson {
    schema: String,
    table: String,
    name: String,
    unique: bool,
    method: String,
    items: Vec<String>,
    r#where: Option<String>,
}

pub fn schema_json(schema: &Schema) -> String {
    let doc = SchemaJson {
        dialect: "postgres",
        schemas: schema.schemas.clone(),
        enums: schema
            .enums
            .iter()
            .map(|e| EnumJson {
                schema: e.schema.clone(),
                name: e.name.clone(),
                values: e.values.clone(),
            })
            .collect(),
        sequences: schema
            .sequences
            .iter()
            .map(|q| SequenceJson {
                schema: q.schema.clone(),
                name: q.name.clone(),
                options: q.options.clone(),
            })
            .collect(),
        tables: schema
            .tables
            .iter()
            .map(|t| TableJson {
                schema: t.schema.clone(),
                name: t.name.clone(),
                columns: t
                    .columns
                    .iter()
                    .map(|c| ColumnJson {
                        name: c.name.clone(),
                        data_type: c.data_type.clone(),
                        nullable: c.nullable,
                        default: c.default_expr.clone(),
                        generated: c.generated.clone(),
                    })
                    .collect(),
                constraints: t
                    .constraints
                    .iter()
                    .map(|c| match &c.kind {
                        ConstraintKind::PrimaryKey { columns } => ConstraintJson {
                            name: c.name.clone(),
                            r#type: "PrimaryKey",
                            columns: Some(columns.clone()),
                            references: None,
                            expression: None,
                        },
                        ConstraintKind::Unique { columns } => ConstraintJson {
                            name: c.name.clone(),
                            r#type: "Unique",
                            columns: Some(columns.clone()),
                            references: None,
                            expression: None,
                        },
                        ConstraintKind::ForeignKey {
                            columns,
                            ref_schema,
                            ref_table,
                            ref_columns,
                            on_delete,
                            on_update,
                        } => ConstraintJson {
                            name: c.name.clone(),
                            r#type: "ForeignKey",
                            columns: Some(columns.clone()),
                            references: Some(ReferenceJson {
                                schema: ref_schema.clone(),
                                table: ref_table.clone(),
                                columns: ref_columns.clone(),
                                on_delete: on_delete.clone(),
                                on_update: on_update.clone(),
                            }),
                            expression: None,
                        },
                        ConstraintKind::Check { expr } => ConstraintJson {
                            name: c.name.clone(),
                            r#type: "Check",
                            columns: None,
                            references: None,
                            expression: Some(expr.clone()),
                        },
                    })
                    .collect(),
            })
            .collect(),
        indexes: schema
            .indexes
            .iter()
            .map(|i| IndexJson {
                schema: i.schema.clone(),
                table: i.table.clone(),
                name: i.name.clone(),
                unique: i.unique,
                method: i.method.clone(),
                items: i.items.clone(),
                r#where: i.where_clause.clone(),
            })
            .collect(),
        functions: schema
            .functions
            .iter()
            .map(|f| FunctionJson {
                schema: f.schema.clone(),
                name: f.name.clone(),
                arguments: f.args.clone(),
                after_tables: f.after_tables,
                definition: f.definition.clone(),
            })
            .collect(),
        views: schema
            .views
            .iter()
            .map(|v| ViewJson {
                schema: v.schema.clone(),
                name: v.name.clone(),
                definition: v.definition.clone(),
            })
            .collect(),
        triggers: schema
            .triggers
            .iter()
            .map(|t| TriggerJson {
                schema: t.schema.clone(),
                table: t.table.clone(),
                name: t.name.clone(),
                definition: t.definition.clone(),
            })
            .collect(),
    };
    let mut text = serde_json::to_string_pretty(&doc).expect("schema serializes");
    text.push('\n');
    text
}

pub fn schema_text(ops: &[crate::model::model::MigrationOp]) -> String {
    let statements: Vec<String> = ops.iter().flat_map(render_op).collect();
    if statements.is_empty() {
        String::new()
    } else {
        let mut text = statements.join("\n\n");
        text.push('\n');
        text
    }
}

pub fn schema_table(schema: &Schema) -> String {
    let mut rows = Vec::new();
    for s in &schema.schemas {
        rows.push(vec!["Schema".to_string(), s.clone(), "-".to_string()]);
    }
    for e in &schema.enums {
        rows.push(vec![
            "Enum".to_string(),
            format!("{}.{}", e.schema, e.name),
            e.values.join(", "),
        ]);
    }
    for t in &schema.tables {
        rows.push(vec![
            "Table".to_string(),
            format!("{}.{}", t.schema, t.name),
            format!(
                "{} columns, {} constraints",
                t.columns.len(),
                t.constraints.len()
            ),
        ]);
    }
    for i in &schema.indexes {
        rows.push(vec![
            "Index".to_string(),
            format!("{}.{}", i.schema, i.name),
            format!("on {}.{} using {}", i.schema, i.table, i.method),
        ]);
    }
    for q in &schema.sequences {
        rows.push(vec![
            "Sequence".to_string(),
            format!("{}.{}", q.schema, q.name),
            q.options.clone(),
        ]);
    }
    for f in &schema.functions {
        rows.push(vec![
            "Function".to_string(),
            format!("{}.{}({})", f.schema, f.name, f.args),
            if f.after_tables {
                "after tables".to_string()
            } else {
                "before tables".to_string()
            },
        ]);
    }
    for v in &schema.views {
        rows.push(vec![
            "View".to_string(),
            format!("{}.{}", v.schema, v.name),
            "-".to_string(),
        ]);
    }
    for t in &schema.triggers {
        rows.push(vec![
            "Trigger".to_string(),
            format!("{}.{}", t.schema, t.name),
            format!("on {}.{}", t.schema, t.table),
        ]);
    }
    table("InspectSchema", &["Kind", "Name", "Detail"], &rows)
}

#[cfg(test)]
mod tests {
    use super::{display_width, table};

    #[test]
    fn title_wider_than_columns_expands_last_column_to_keep_borders_aligned() {
        let rendered = table(
            "WideTitleExceedingNarrowColumns",
            &["A", "B"],
            &[vec!["1".into(), "日本語\n行".into()]],
        );
        let widths: Vec<usize> = rendered.lines().map(display_width).collect();
        assert_eq!(widths.len(), 7);
        assert!(widths.iter().all(|&w| w == widths[0]), "{rendered}");
    }
}
