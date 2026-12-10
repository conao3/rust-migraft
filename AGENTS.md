# AGENTS.md

`migraft` (`conao3/rust-migraft`) is an offline DDL-to-migration SQL generator with static lock/hazard checks and a Lean 4 verified diff core.

## Primary Purpose

A CLI for PostgreSQL developers to generate safe, verified migration SQL and static lock/destructive-change diagnostics from two local DDL files without starting a database.

## Stack and Layout

- Rust edition 2024 (`rustfmt.toml` `style_edition = "2024"`), Nix flake (`nixpkgs-unstable` + `flake-parts` + `treefmt-nix`).
- Lean 4 core (`leanprover/lean4:v4.35.0`) embedded via `leanfran` (`=0.17.0`) and audited via `leanassay` in `audit/`.
- PostgreSQL official parser via `pg_query` (`18.1.0`).
- CLI follows AWS CLI grammar (`<cli> <command> <subcommand> --kebab-case`, `file://` input loading, default `--output json`, PascalCase JSON keys, exit codes 0 / 252 / 254 / 255).

## Lean vs Rust Boundary

- **Lean 4 (`src/model.rs` via `leanfran::lean!`):** Dialect-independent `SchemaIR`, normalization, `apply(schema, ops)`, `diff(from, to, online)`, topological dependency ordering, lock-level & static hazard classification, and universal proofs (`apply_diff_eq`, `diff_self_empty`, dependency order, hazard soundness).
- **Rust (`src/`):** CLI argument parsing (`clap`), `file://` / stdin reading, `pg_query` PostgreSQL DDL -> `SchemaIR` frontend, `SchemaIR` / `MigrationOp` -> PostgreSQL SQL renderer, JSON/text/table output formatting, and real PostgreSQL differential/property-based integration tests.

## Commands

- Full check (format, clippy, Lean proof build, leanfran sync check, PostgreSQL tests):
  ```bash
  nix develop --command make check
  ```
- Theorem mutation audit (run locally whenever Lean functions or theorems change):
  ```bash
  nix develop --command make audit
  ```
- Package build:
  ```bash
  nix build
  ```
