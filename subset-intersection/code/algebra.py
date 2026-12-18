"""Symbolic consistency checks. --export writes the complete sparse Gram equalities."""

import json
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from sympy import Matrix, simplify, symbols, zeros


def check():
    z, u, v, p, q = (Matrix(4, 4, symbols(f"{s}:16")) for s in "zuvpq")

    def defect(t):
        return t * t - t

    assert (
        defect(z + p + q) - defect(z + p) - defect(z + q) + defect(z) - p * q - q * p
    ).expand() == zeros(4)
    # (A+A') B = A(B+B') follows from A'B=AB'=0.
    assert ((z + u) * v - z * (v + p) - (u * v - z * p)).expand() == zeros(4)
    r, t, w, d = symbols("R t w d")
    assert (
        simplify(((r - t) * (r + w) + (r - w) * (r + t)) / 2 - (r * r - t * w - d) - d)
        == 0
    )
    x = Matrix(4, 2, symbols("x:8"))
    y = Matrix(4, 2, symbols("y:8"))
    assert ((x * x.T * y * y.T).trace() - sum(t * t for t in x.T * y)).expand() == 0
    print(
        "Symbolic checks passed for the rectangle, complementary sum, graph scaling and Gram identities."
    )


def export(path, n, r):
    # Variable IDs for X_i, Y_j, row-major, zero-based. Each repeated
    # four-tuple contributes one copy of the monomial.
    rows = list(map(set, combinations(range(n), n // 2)))

    def root(i, a, p):
        return (i * r + a) * r + p

    with path.open("w") as f:
        f.write(json.dumps({"n": n, "r": r, "variables": 2 * len(rows) * r * r}) + "\n")
        for i, I in enumerate(rows):
            for j, J in enumerate(rows):
                m = len(rows) + j
                terms = [
                    [root(i, a, p), root(i, b, p), root(m, a, q), root(m, b, q)]
                    for a in range(r)
                    for b in range(r)
                    for p in range(r)
                    for q in range(r)
                ]
                f.write(
                    json.dumps([i, j, len(I - J), terms], separators=(",", ":")) + "\n"
                )
    print(n, r, len(rows) ** 2, "quartic equations,", len(rows) ** 2 * r**4, "terms")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--n", type=int, default=7)
    parser.add_argument("--r", type=int, default=4)
    args = parser.parse_args()
    check()
    if args.export:
        export(args.export, args.n, args.r)
