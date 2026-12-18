"""Emit compact graph certificates in the difference-pole coordinates of Holden."""

import json
import sys
from itertools import combinations, product
from math import isqrt
from pathlib import Path


def factor_certificate(n):
    r = isqrt(4 * (n - 2) - 1) + 1
    a = r // 2
    points = []
    for I in combinations(range(n), n // 2):
        x = [int(i in I) for i in range(n)]
        points.append([x[0] - x[1]] + [sum(x[:j]) - j * x[j] for j in range(2, n)])
    return {"n": n, "shape": [a, r - a], "data": points}


def spectral_certificate():
    rows = []
    for c in product(range(-1, 2), repeat=4):
        if min(c) == max(c) == 0:
            continue
        z = c.count(0)
        rows.append([*c, z * (z + 1) // 2, z * (z + 1) // 2 + c.count(1) * c.count(-1)])
    return rows


if __name__ == "__main__":
    dest = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("certificates")
    dest.mkdir(exist_ok=True, parents=True)
    for n in range(5, 10):
        (dest / f"graph{n}.json").write_text(json.dumps(factor_certificate(n)) + "\n")
    (dest / "support.json").write_text(json.dumps(spectral_certificate()) + "\n")
