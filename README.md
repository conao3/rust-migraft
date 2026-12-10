<p align="center">
  <img src="docs/assets/banner.png" alt="migraft: Offline DDL-to-migration SQL generator with static lock checks and a Lean 4 verified core" width="880">
</p>

<p align="center"><strong>Offline DDL-to-migration SQL generator with static lock/hazard checks and a Lean 4 verified diff core</strong></p>

<p align="center">
  <a href="https://github.com/conao3/rust-migraft/actions/workflows/ci.yml"><img src="https://github.com/conao3/rust-migraft/actions/workflows/ci.yml/badge.svg?branch=master" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/github/license/conao3/rust-migraft" alt="License: Apache-2.0"></a>
  <a href="Cargo.toml"><img src="https://img.shields.io/badge/Rust-edition%202024-orange" alt="Rust edition 2024"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-v4.35.0-blue" alt="Lean v4.35.0"></a>
  <a href="https://github.com/conao3/rust-migraft/stargazers"><img src="https://img.shields.io/github/stars/conao3/rust-migraft?style=flat" alt="GitHub stars"></a>
</p>

<p align="center">
  <a href="#install">Install</a> |
  <a href="#usage">Usage</a> |
  <a href="#what-is-proved">Proofs</a> |
  <a href="#development">Development</a>
</p>

<h1>migraft</h1>

`migraft` is a CLI for PostgreSQL developers to generate safe, verified migration SQL and static lock/destructive-change diagnostics from two local DDL files without starting a database.

The name `migraft` blends `migration` and `graft`: grafting a target schema onto an existing schema cleanly and safely.

## Install

```bash
nix run github:conao3/rust-migraft -- --version
```

## Usage

```bash
migraft migration compute-diff \
  --from file://schema_before.sql \
  --to file://schema_after.sql \
  --dialect postgres \
  --online
```

## What is proved

The diff engine, schema transition semantics, and hazard classifier live in Lean 4 and compile to Rust via [leanfran](https://github.com/conao3/lean-leanfran).

## Development

```bash
nix develop --command make check
nix develop --command make audit
```
