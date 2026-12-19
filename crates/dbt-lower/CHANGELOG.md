# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [2.0.0](https://github.com/sdf-labs/dbt-lower/compare/dbt-lower-v1.0.0...dbt-lower-v2.0.0) - 2026-12-19

### Added

- add static ASDL footprint extraction and #[produces] narrowing ([#3](https://github.com/sdf-labs/dbt-lower/pull/3))

## [1.0.0](https://github.com/sdf-labs/dbt-lower/compare/dbt-lower-v0.1.0...dbt-lower-v1.0.0) - 2026-12-17

### Other

- promote `dbt-lower` to 1.0.0 stable release

## [0.1.0](https://github.com/sdf-labs/dbt-lower/releases/tag/dbt-lower-v0.1.0) - 2026-12-17

### Added

- implement Phase 5 DSL polish, dbt-lower-runtime, self-hosting, and docs
- implement Phase 4 DSL ergonomics v2 and codegen optimizations
- implement Phase 2 projection, sema, exhaustiveness, minijinja Rust emitter, and MiniSql witness suites
- initialize dbt-lower workspace, lowering.asdl, Lowering.g4, and Stage-0 frontend

### Fixed

- address Phase 2 sema, pattern, emit_rust, and exhaustiveness review findings

### Other

- add cross-platform CI, release-plz workflows, and crates.io metadata
- adopt dbt-antlr workspace lints and extract snowflake_sketch.lower fixture
