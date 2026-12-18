"""Independent finite checks. Python integers only. See the paper for the symbolic factor format."""

import json
import sys
from itertools import combinations, combinations_with_replacement, product
from math import lcm
from pathlib import Path


def check(cond):
    if not cond:
        raise ValueError("certificate mismatch")


def graph(n, cert):
    check(cert["n"] == n)
    a, b = cert["shape"]
    rows = cert["data"]
    k = n // 2
    sets = list(map(set, combinations(range(n), k)))
    check(all(type(t) is int and t > 0 for t in (a, b)))
    check(a * b >= n - 2 and (a + b - 1) ** 2 < 4 * (n - 2))
    check(len(rows) == len(sets))
    # s^2 = P/n. Slot j>=2 is numerator/sqrt(j(j+1)).
    P = 2 * k * (n - k)
    for row in rows:
        check(len(row) == n - 1 and all(type(z) is int for z in row))
        check(row[0] <= 0 or n * row[0] ** 2 < P)
    ds = [j * (j + 1) for j in range(2, n)]
    L = lcm(*ds)
    for I, (u, *x) in zip(sets, rows, strict=True):
        for K, (v, *y) in zip(sets, rows, strict=True):
            # Reduce sum_j ((s-v)x_j-(s-u)y_j)^2/d_j
            # minus 2|I\K|(s-u)(s-v), modulo n s^2-P.
            t = 2 * len(I - K) * L
            const = -t * (P + n * u * v)
            linear = t * (u + v)
            for h, i, j in zip(ds, x, y, strict=True):
                p, q = i - j, u * j - v * i
                const += (L // h) * (P * p * p + n * q * q)
                linear += (L // h) * 2 * p * q
            check(const == linear == 0)
    print(
        f"n={n} size={a + b} positive scales, {len(rows) ** 2} exact trace equations passed"
    )


def support(rows):
    cases = set(product((-1, 0, 1), repeat=4)) - {(0, 0, 0, 0)}
    entries = list(combinations_with_replacement(range(4), 2))
    for *c, z, t in rows:
        cases.remove(tuple(c))
        check(z == sum(c[i] == c[j] == 0 for i, j in entries))
        check(t == sum(c[i] + c[j] == 0 for i, j in entries))
        check(z <= 6)
        if min(c) < 0 < max(c):
            check(z <= 3 and t <= 4)
    check(not cases)
    print("80 nonzero sign patterns passed; support bounds 6, 3 and 4")
    print(
        "The implication for all real factors is proved by PF01.no_four_nine in Lean."
    )


if __name__ == "__main__":
    base = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("certificates")
    for n in range(5, 10):
        graph(n, json.loads((base / f"graph{n}.json").read_text()))
    support(json.loads((base / "support.json").read_text()))
