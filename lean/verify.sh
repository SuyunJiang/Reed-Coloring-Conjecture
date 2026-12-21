#!/usr/bin/env bash
# Verify the modular proof, show the statements, and replay all local declarations.
set -euo pipefail
cd "$(dirname "$0")"

lake --version
lake "$@" --wfail build
lake "$@" env lean --version
lake "$@" env lean -DwarningAsError=true Audit.lean
lake "$@" env lean -DwarningAsError=true --run Replay.lean
