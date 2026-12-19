#!/bin/sh
set -eu
tmpdir=build/direct-check
mkdir -p "$tmpdir"
c++ -std=c++17 -O3 code/direct.cpp -o "$tmpdir/direct"
for m in 1 2 3 4; do
    for r in $(seq 1 "$m"); do
        python3 code/joint.py "$m" "$r" 247803 > "$tmpdir/in"
        "$tmpdir/direct" < "$tmpdir/in"
    done
done
