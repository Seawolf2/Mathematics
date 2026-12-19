"""All-rank joint blowup recursion. The weights are specialized to integers.

P, N are the two sides of the cross block UV^t. A indexes rows with
unrestricted pairings, Z indexes columns in U and V. No import of flags.py.
The serializer for the C++ fourth-prime replay is restricted to m <= 4.
"""

from itertools import combinations_with_replacement, product
from random import Random
from sys import argv


def positions(p, n, a, z):
    # Ordered so the P or N label precedes A in a mixed pivot.
    free = [
        (x, y)
        for x, y in combinations_with_replacement(p + n + a, 2)
        if not (x in p and y in n)
    ]
    return free, list(product(p, z)), list(product(n, z))


def residual(p, n, a, z, pivot):
    x, y = pivot
    if y in z:
        # The U pivot removes one column. Its row becomes unrestricted.
        return [i for i in p if i != x], n, a + [x], [i for i in z if i != y]
    # Schur complement. Entries in Z are labels for surviving bilinear factors.
    new = []
    if x in a:
        new = [x] if x == y else [x, y]
    elif y in a:
        new = [x] if x in p else [y]
    return tuple([i for i in group if i not in pivot] for group in (p, n, a)) + (
        z + new,
    )


def charts(state, chain, ordinary):
    p, n, a, z = state
    prev = chain[-1][0] if chain else 0
    free, u, v = positions(*state)
    if not p or not n:
        # The form is unrestricted. The factors have no further effect.
        ordinary = ordinary + [i + j - prev for i, j in u] + [i - j for i, j in v]
        u, v, z = [], [], []
        state = p, n, a, z
    # Closed center, where the residual form vanishes.
    yield chain, ordinary + [i - j for i, j in v]
    # On the complement blow up (all free entries,U). V is never divided.
    for pivot in free + u:
        h = sum(pivot)
        assert h not in (k for k, _ in chain) and h != 0
        tangent = [i + j - h for i, j in free + u if (i, j) != pivot] + [
            i - j for i, j in v
        ]
        assert all(tangent)
        target = residual(*state, pivot)
        f1, u1, v1 = positions(*target)
        for i, j in f1 + u1:
            tangent.remove(i + j - h)
        for i, j in v1:
            tangent.remove(i - j)
        x, y = pivot
        node = () if y in z else ((x,) if x == y else pivot)
        yield from charts(target, chain + [(h, node)], ordinary + tangent)


def planes(m, r, weights):
    for sign in product((-1, 0, 1), repeat=m):
        if sign.count(0) != m - r:
            continue
        w = tuple(e * a for e, a in zip(sign, weights) if e)
        unused = [a for e, a in zip(sign, weights) if not e]
        f = [i for i in w if i > 0]
        e = [i for i in w if i < 0]
        # Prefer the smaller side for P. Use the selected e in a tie.
        p, n, z = (e, f, [-a for a in unused]) if len(e) <= len(f) else (f, e, unused)
        tangent = [i + j for i in e for j in f]
        tangent.extend(x - b for x in p for b in z)
        tangent.extend(y + b for y in n for b in z)
        for chain, ordinary in charts((p, n, [], z), [], tangent):
            assert len(chain) + len(ordinary) <= r * (2 * m - r) - r * (r - 1) // 2
            yield w, chain, ordinary, ()


def serialize(m, r, weights):
    assert 1 <= r <= m <= 4
    for w, chain, ordinary, _ in planes(m, r, weights):
        if not any(block for _, block in chain):
            continue
        assert len(chain) <= 4
        line = [*w, len(chain)]
        for height, block in chain:
            line.extend((height, len(block), *block))
        yield [*line, len(ordinary), *ordinary, 0]


if __name__ == "__main__":
    m, r, seed = map(int, argv[1:])
    rng = Random(seed)
    print(m, r)
    for _ in range(2):
        rows = list(serialize(m, r, rng.sample(range(10000, 900000), m)))
        print(len(rows))
        for row in rows:
            print(*row)
