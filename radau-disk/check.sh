#!/bin/sh
# Run inside the pinned Python environment, from any working directory.
set -eu
cd "$(dirname "$0")/.."
p=radau-disk
mkdir -p "$p/build"
lake build
lake env lean Audit.lean
lake env lean "$p/lean/IE27.lean" > "$p/build/axioms.txt"
diff -u "$p/logs/axioms.txt" "$p/build/axioms.txt"
lake env leanchecker -v IE27
cd "$p"
python3 code/exact.py > build/exact.txt
diff -u logs/exact.txt build/exact.txt
python3 code/certificates.py 3 65 79 128 160 256 > build/witnesses.txt
cat build/witnesses.txt
python3 code/verify.py $(seq 2 160) 192 224 256 > build/interval.txt
python3 - <<'PY'
from pathlib import Path
for sub in ['logs','build']:
    lines=Path(sub,'interval.txt').read_text().splitlines()
    assert [int(s.split()[0]) for s in lines]==[*range(2,161),192,224,256]
    assert all(s.endswith(' PASS') for s in lines)
print('All 162 all-shift certificates verified.')
PY
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build radau.tex
if grep -E 'LaTeX Warning:|Overfull|Undefined control sequence' build/radau.log; then
    exit 1
fi
if [ "${RUN_SEARCH:-0}" = 1 ]; then
    python3 code/search.py 2 3 4 8 16 32 64 $(seq 65 79) 96 128 160 192 256 384 512 >build/search.csv
    python3 code/precision.py >build/precision.txt
    python3 code/structure.py >build/structure.csv
    python3 code/windows.py >build/windows.csv
    echo 'Numerical exploration repeated in build/.'
fi
echo 'IE-27 checks complete.'
