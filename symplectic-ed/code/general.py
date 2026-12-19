"""Finite formula in any rank using Python integers and rational numbers.

This is a small-instance reference implementation. Cost grows very fast.
Two sets of disjoint powers of ten avoid every tangent weight hyperplane.
"""

import resource
import sys
import time
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from joint import planes


def orders(A, i, B, j):
    # Leftward gaps in A and rightward gaps in B, measured from (i,j).
    length = i + len(B) - 1 - j
    for left in combinations(range(length), i):
        last, den = 0, 1
        u, v = i, j
        earlier = set()
        for k in range(length):
            if k in left:
                u -= 1
                gap = A[i][0] - A[u][0]
                earlier.update((u, b) for b in range(j + 1, v + 1))
            else:
                v += 1
                gap = B[v][0] - B[j][0]
            den *= gap - last
            last = gap
        yield earlier, den


def coefficient(numer, denom, d):
    if d < 0:
        return 0
    c = [1] + [0] * d
    for w in numer:
        for k in range(d, 0, -1):
            c[k] += w * c[k - 1]
    for w in denom:
        for k in range(1, d + 1):
            c[k] -= w * c[k - 1]
    return c[d]


def pair(left, right):
    P, A, L, _ = left
    N, B, M, _ = right
    d = len(A) + len(B) + len(L) + len(M)
    weights = [x + y for x in P for y in N]
    base = prod(L + M) * A[0][0] * B[0][0]
    cells = {}
    active = set()
    for i, (_, X) in enumerate(A):
        for j, (_, Y) in enumerate(B):
            cell = [(x, y) for x in X for y in Y]
            if cell:
                cells[i, j] = cell
                active.update(cell)
    radical = [x + y for x in P for y in N if (x, y) not in active]
    answer = Fraction(0)
    for (i, j), cell in cells.items():
        first = {(a, b) for a, b in cells if a <= i and b <= j and (a, b) != (i, j)}
        for (u, xden), (v, yden) in product(orders(A, i, B, j), orders(B, j, A, i)):
            before = first | u | {(b, a) for a, b in v}
            prior = []
            after = radical.copy()
            for key, entries in cells.items():
                if key != (i, j):
                    (prior if key in before else after).extend(
                        a + b for a, b in entries
                    )
            for t, (x, y) in enumerate(reversed(cell)):
                tail = after + [a + b for a, b in cell[: len(cell) - t - 1]]
                top = coefficient(L + M + prior, weights, d - len(tail))
                answer += Fraction(
                    (-1) ** len(prior) * prod(tail) * top, base * xden * yden
                )
                # The partner in a scalar/hyperbolic tensor cell reverses both indices.
                prior.append(sum(cell[t]))
    return answer


def degree(m):
    strata = []
    total = 2**m
    for r in range(1, m + 1):
        sides = []
        for k in (0, m):
            eps = [10 ** (k + i) for i in range(m)]
            sides.append(
                [
                    entry
                    for entry in planes(m, r, eps)
                    if any(ids for _, ids in entry[1])
                ]
            )
        value = sum(pair(left, right) for left, right in product(*sides))
        assert value.denominator == 1
        C = int(value) - sum(
            4 ** (r - k) * comb(m - k, r - k) ** 2 * c for k, c in enumerate(strata, 1)
        )
        strata.append(C)
        E = (-1) ** (r - 1) * sum(
            2 ** (r - k) * comb(m - k, r - k) * c for k, c in enumerate(strata, 1)
        )
        assert E >= 0
        total += 2 ** (m - r) * E
        print(
            "m",
            m,
            "r",
            r,
            "pairs",
            prod(map(len, sides)),
            "B",
            value,
            "C",
            C,
            "E",
            E,
            flush=True,
        )
    assert total == 2**m + (-1) ** (m - 1) * strata[-1]
    return total


if __name__ == "__main__":
    start = time.perf_counter()
    for arg in sys.argv[1:] or ["1", "2", "3"]:
        rank = int(arg)
        assert rank >= 1
        print("degree", rank, degree(rank), flush=True)
    print(
        "seconds",
        time.perf_counter() - start,
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )
