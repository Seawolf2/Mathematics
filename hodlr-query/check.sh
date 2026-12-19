#!/bin/sh
set -eu
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
export OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sh build.sh
"$PYTHON" experiments/check.py
"$PYTHON" experiments/summarize.py
"$PYTHON" experiments/game.py
temp=$(mktemp -d "${TMPDIR:-/tmp}/re03-test.XXXXXX")
if [ "${FULL:-0}" = "1" ]; then
    "$PYTHON" experiments/benchmark.py --out "$temp"
    "$PYTHON" experiments/check.py "$temp/runs.csv"
    "$PYTHON" experiments/scaling.py >"$temp/scaling.csv"
    "$PYTHON" experiments/summarize.py "$temp/scaling.csv"
else
    "$PYTHON" experiments/benchmark.py --small --trials 1 --out "$temp"
fi
echo "Fresh numerical data in $temp"
sh paper.sh
