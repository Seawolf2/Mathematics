#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
logs=hodlr-query/logs
mkdir -p "$logs"
lake build RE03 >"$logs/lean.txt" 2>&1 || { cat "$logs/lean.txt"; exit 1; }
lake env lean hodlr-query/lean/RE03.lean >"$logs/axioms.txt"
lake env lean hodlr-query/Audit.lean >"$logs/audit.txt"
cat "$logs/audit.txt"
if grep -Enr '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide)([^[:alnum:]_]|$)' hodlr-query/lean; then
  echo "Review flagged proof source lines" >&2
  exit 1
fi
