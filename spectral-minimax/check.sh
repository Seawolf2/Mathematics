#!/bin/sh
# Run from any working directory. Set RUN_SEARCH=1 to repeat the heuristic search.
set -eu
cd "$(dirname "$0")/.."
p=spectral-minimax
mkdir -p "$p/build"
python3 "$p/code/certify.py" --check
lake build
lake env lean Audit.lean
lake env lean "$p/lean/Nystrom.lean" >"$p/build/nystrom-axioms.txt"
diff -u "$p/logs/nystrom-axioms.txt" "$p/build/nystrom-axioms.txt"
lake env lean "$p/lean/TR03.lean" >"$p/build/axioms.txt"
diff -u "$p/logs/axioms.txt" "$p/build/axioms.txt"
cd "$p"
python3 code/discover.py >build/discovery.txt
python3 code/verify.py >build/exact.txt
python3 code/gaps.py >build/gaps.txt
for name in discovery exact gaps; do
  diff -u "logs/$name.txt" "build/$name.txt"
done
echo "Verified both Lean reports, two-level discovery, exact examples and gap bounds."
python3 code/check.py >build/check.txt
# The last line is a floating-point diagnostic only.
sed '$d' logs/check.txt >build/reference.txt
sed '$d' build/check.txt >build/integers.txt
diff -u build/reference.txt build/integers.txt
python3 code/exchange.py >build/exchange.txt
diff -u logs/exchange.txt build/exchange.txt
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build minimax.tex
if grep -E 'LaTeX Warning:|Overfull|Undefined control sequence' build/minimax.log; then
  exit 1
fi
if [ "${RUN_SEARCH:-0}" = 1 ]; then
  "${CXX:-c++}" -std=c++17 -O3 -ffp-contract=off code/search.cpp -o build/search
  build/search >build/search.csv
  test "$(wc -l <build/search.csv)" -eq 246
  echo "Reran 245 numerical searches. Results are in build/search.csv."
fi
echo "Verified the Lean build, audit, theorem statements, certificates, exact tests and paper."
