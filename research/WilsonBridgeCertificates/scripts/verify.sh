#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp)
trap 'rm -f "$out"' EXIT
lake --wfail build WilsonBridge
lake env lean -DwarningAsError=true Audit.lean | tee "$out"
python3 scripts/audit.py "$out"
