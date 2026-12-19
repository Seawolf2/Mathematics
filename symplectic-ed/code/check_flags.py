"""Exact rational tests for both chart constructions, including zero ranks."""

import math
import resource
import time
from fractions import Fraction
from itertools import combinations_with_replacement

from flags import bases
from joint import planes


def series(numerators, denominators, degree):
    a = [1] + [0] * degree
    for x in numerators:
        for j in range(degree, 0, -1):
            a[j] += x * a[j - 1]
    for x in denominators:
        for j in range(1, degree + 1):
            a[j] -= x * a[j - 1]
    return a


def check(m, r, eps, generator):
    dim = 2 * m * r - r * r - r * (r - 1) // 2
    classes = {}
    integral = 0
    count = 0
    for w, chain, ordinary, extra in generator(m, r, eps):
        count += 1
        log = list(extra)
        previous = 0
        active = []
        for h, block in chain:
            log.append(h - previous)
            previous = h
            active.extend((x, y) for x, y in zip(block, reversed(block)))
        d = len(ordinary) + len(log)
        assert d <= dim
        delta = math.prod(ordinary) * math.prod(log)
        acc = classes.setdefault(w, [0] * (dim + 1))
        for j, c in enumerate(series(ordinary, [], len(ordinary))):
            acc[dim - d + j] += Fraction(c, delta)
        # One tautological bundle, no tensor of two flags.
        omitted = [x for x in w if x not in [y[0] for y in active]]
        for i in range(len(active)):
            tail = omitted + [x for x, y in active[i + 1 :]]
            factors = omitted + [y for x, y in active[i:]]
            k = d - len(tail)
            if k >= 0:
                coef = series(ordinary, factors, k)[k]
                integral += Fraction((-1) ** i * math.prod(tail) * coef, delta)
    assert len(classes) == math.comb(m, r) * 2**r
    for w, got in classes.items():
        other = [x for x in eps if x not in w and -x not in w]
        full = [x + y for x, y in combinations_with_replacement(w, 2)]
        full.extend(x + s * z for x in w for z in other for s in [-1, 1])
        expected = [Fraction(c, math.prod(full)) for c in series(full, [], dim)]
        assert got == expected, (m, r, w)
    answer = -(2 ** (r - 1)) * math.comb(m - 1, r - 1)
    assert integral == answer, (m, r, integral, answer)
    print(
        m,
        r,
        "total records",
        count,
        "local classes passed",
        len(classes),
        "single-plane integral",
        integral,
    )


if __name__ == "__main__":
    start = time.perf_counter()
    for generator, bound in ((bases, 4), (planes, 5)):
        print(generator.__module__, "through rank", bound, flush=True)
        for m in range(1, bound + 1):
            for r in range(1, m + 1):
                check(m, r, [1, 13, 151, 2039, 23041][:m], generator)
    print(
        "seconds",
        time.perf_counter() - start,
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )
