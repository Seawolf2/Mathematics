"""Check new proposals against the entire pinned rank-four data set."""

import hashlib
import resource
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from verify import check, exact, separate

source, extra = map(Path, sys.argv[1:])
stamp = time.perf_counter()
a, b = np.load(source), np.load(extra)
if (
    hashlib.sha256(source.read_bytes()).hexdigest()
    != "2126da41dabc9e2bf92993dba888bc855c45ab9178177feb3e65a79d383c7768"
):
    raise ValueError("unpinned data")
if not np.array_equal(a["U"], b["U"]):
    raise ValueError("different data")
u = exact(a["U"])
balls = []


def add(x, r):
    z = Fraction(float(x.real[0]))
    balls.append((z - r, z + r, x.view(np.float64), r))


for x, e in zip(a["roots"], a["radius_exponents"]):
    add(x, Fraction(1, 1 << int(-e)))
print("new candidates", len(b["roots"]))
for i, x in enumerate(b["roots"]):
    r = check(8, u, x, None)
    print("contracted", i, "radius", r)
    add(x, r)
separate(balls)
print(
    "separated",
    len(balls),
    "seconds",
    time.perf_counter() - stamp,
    "maxrss",
    resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
)
