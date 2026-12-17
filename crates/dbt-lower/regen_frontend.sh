#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORKSPACE_DIR="$(cd "${SCRIPT_DIR}/../.." && pwd)"

cargo run --manifest-path "${WORKSPACE_DIR}/Cargo.toml" -p dbt-lower -- \
    generate \
    "${SCRIPT_DIR}/grammars/lowering.lower" \
    "${SCRIPT_DIR}/src/frontend/lowering_lower_gen.rs" \
    --parser-mod crate::frontend::parser_gen::loweringparser \
    --asdl-mod crate::ast::arena
