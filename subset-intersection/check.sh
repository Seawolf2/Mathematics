#!/bin/sh
# Run in an environment with the pinned dependencies.
set -eu
cd "$(dirname "$0")/.."
p=subset-intersection
mkdir -p "$p/build"
lake build
lake env lean Audit.lean
lake env lean "$p/lean/Check.lean"
lake env lean "$p/lean/PF01.lean" > "$p/build/axioms.txt"
diff -u "$p/logs/axioms.txt" "$p/build/axioms.txt"
lake env leanchecker -v PF01
cd "$p"
python3 code/generate.py build/expected
diff -ru certificates build/expected
python3 code/verify.py
python3 code/algebra.py
python3 code/counts.py > build/counts.txt
diff -u logs/counts.txt build/counts.txt
python3 code/tables.py > build/table.txt
diff -u logs/table.txt build/table.txt
latexmk -pdf -outdir=build -interaction=nonstopmode -halt-on-error subset-intersection-psd-rank.tex
if grep -E 'Overfull|LaTeX Warning: (Reference|Citation|There were undefined)' build/subset-intersection-psd-rank.log; then
  exit 1
fi
