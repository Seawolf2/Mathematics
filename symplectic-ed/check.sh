#!/bin/sh
# Run from the workspace root. Set SP03_DATA to a folder containing archived
# files, or an empty directory for the optional download and full root test.
set -eu
lake build SP03
lake env lean symplectic-ed/lean/Dependencies.lean
cd symplectic-ed
mkdir -p build
if [ -n "${SP03_DATA:-}" ]; then
    python3 code/check_equations.py
    python3 code/inputs.py "$SP03_DATA"
    python3 code/verify.py "$SP03_DATA"/rank[1234].npz > build/roots.txt
    cat build/roots.txt
    grep -q '^distinct simple 31183 ' build/roots.txt
    python3 code/extend.py "$SP03_DATA/rank4.npz" certificates/extra.npz > build/extra.txt
    cat build/extra.txt
    grep -q '^separated 31186 ' build/extra.txt
fi
python3 code/systems.py
python3 code/check_joint.py
python3 code/check_flags.py
python3 code/general.py 1 2 3 >build/rational.txt
cat build/rational.txt
grep -q '^degree 3 544$' build/rational.txt
python3 code/degree.py >build/degree.txt
cat build/degree.txt
grep -Fq 'degrees [4, 24, 544, 31392]' build/degree.txt
sh code/recheck.sh >build/direct.txt
cat build/direct.txt
diff -u certificates/direct.expected build/direct.txt
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build symplectic.tex
if grep -E 'Overfull|undefined references|undefined citations' build/symplectic.log; then
    exit 1
fi
