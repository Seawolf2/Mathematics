"""Exploratory pair-incidence and exchange counts. See RESEARCH.md."""

from itertools import combinations
from math import comb

from sympy import Matrix

for n in (7, 8):
    subs = list(map(frozenset, combinations(range(n), n // 2)))
    pairs = list(map(frozenset, combinations(range(n), 2)))
    W = Matrix([[int(p <= s) for p in pairs] for s in subs])
    inv = (W.T * W).inv()
    projector = W * inv * W.T
    assert W.rank() == len(pairs)
    assert projector * projector == projector
    assert all(diag * len(subs) == len(pairs) for diag in projector.diagonal())
    print(
        f"n={n} rank={len(pairs)} diagonal={projector[0, 0]}",
        "limits from leverage alone for evaluation dimensions 16,25:",
        [min(len(subs), r * len(subs) // len(pairs)) for r in (16, 25)],
    )
    if n == 7:
        checked = 0
        for p, q in combinations(pairs, 2):
            if p & q:
                continue
            fixed = sum(len(p & s) != 1 and len(q & s) != 1 for s in subs)
            assert fixed == 7
            checked += 1
        assert checked == 105 and comb(6, 3) == 20
        print(
            "105 matchings with 7 fixed triples each; at most 7+28/2=21 hyperplane triples"
        )
