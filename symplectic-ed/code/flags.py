"""Fixed flags on the local isotropic-Grassmann charts. Weights are dual plane weights."""

from itertools import combinations, product
from random import Random


def pairs(g):
    for i, x in enumerate(g):
        for y in g[i:]:
            yield (x,) if x == y else (x, y)


def scale(pair):
    return pair[0] + pair[-1]


def remove(g, p):
    return tuple(x for x in g if x not in p)


def symmetric(groups, prev=0):
    # Output a list of (scale, pivot), tangent weights and extra log weights.
    yield (), (), ()
    for g in groups:
        for p in pairs(g):
            h = scale(p)
            tangent = tuple(
                scale(e) - h for e in pairs(g) if e != p and set(e) & set(p)
            )
            for chain, t, d in symmetric([remove(k, p) for k in groups], h):
                yield ((h, p),) + chain, tangent + t, d


def coupled(x, g, u, prev=0):
    # Matrix [[S,u V],[u V^t,T]], S scalar. Keep u nonzero.
    if not g:
        for chain, t, d in symmetric([(x,)], prev):
            yield chain, t, d + (u - prev,)
        return
    # Blow up (u,S,T). In the u-chart the remaining matrix is unrestricted.
    for chain, t, d in symmetric([(x,) + g], u):
        yield ((u, ()),) + chain, t, d
    # S-chart
    h = 2 * x
    for chain, t, d in symmetric([g], h):
        yield ((h, (x,)),) + chain, t + tuple(x + y - u for y in g), d + (u - h,)
    # T-chart
    for p in pairs(g):
        h = scale(p)
        a = tuple(scale(e) - h for e in pairs(g) if e != p and set(e) & set(p))
        for chain, t, d in coupled(x, remove(g, p), u, h):
            yield ((h, p),) + chain, t + a + tuple(x + y - u for y in p), d


def bases(m, r, weights):
    for indices in combinations(range(m), r):
        others = [weights[i] for i in range(m) if i not in indices]
        for signs in product([1, -1], repeat=r):
            plus = tuple(weights[i] for i, s in zip(indices, signs) if s == 1)
            minus = tuple(-weights[i] for i, s in zip(indices, signs) if s == -1)
            w = plus + minus
            common = tuple(a + b for a in plus for b in minus)
            if not (plus and minus and others):
                free = tuple(x + s * z for x in w for z in others for s in [1, -1])
                for chain, t, d in symmetric([plus, minus]):
                    yield w, chain, common + free + t, d
            else:
                # choose the singleton sign. The cross term is a row of dot products.
                assert min(len(plus), len(minus)) == 1
                if len(plus) == 1:
                    (x,), g, rest = plus, minus, [-z for z in others]
                else:
                    (x,), g, rest = minus, plus, others
                # U=0, V arbitrary. Each U_i has weight x-z_i.
                free = tuple(x + z for z in rest) + tuple(
                    y - z for y in g for z in rest
                )
                for chain, t, d in symmetric([plus, minus]):
                    yield (
                        w,
                        chain,
                        common + free + tuple(y + z for y in g for z in rest) + t,
                        d,
                    )
                # U!=0. Blow up U and replace the pivot column of V by the dot product.
                for z in rest:
                    u = x - z
                    a = tuple(z - b for b in rest if b != z) + tuple(
                        y + b for y in g for b in rest if b != z
                    )
                    for chain, t, d in coupled(x, g, u):
                        yield w, chain, common + free + a + t, d


def records(m, r, weights):
    for w, c, t, d in bases(m, r, weights):
        if not any(p for _, p in c):
            continue
        gaps = [h - k for (h, _), k in zip(c, [0] + [h for h, _ in c])]
        assert all(gaps) and all(t) and all(d)
        yield [
            *w,
            len(c),
            *(v for h, p in c for v in [h, len(p), *p]),
            len(t),
            *t,
            len(d),
            *d,
        ]
    # rank-zero terms do not meet q != 0


if __name__ == "__main__":
    import sys

    m, r, seed = map(int, sys.argv[1:])
    gen = Random(seed)
    print(m, r)
    for side in range(2):
        rows = list(records(m, r, gen.sample(range(10000, 900000), m)))
        print(len(rows))
        for row in rows:
            print(*row)
