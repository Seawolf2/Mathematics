"""Independent dyadic verification for ordinary-coordinate SP-03 centers."""

import hashlib
import resource
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import fmpz_mat as Mat


def exact(x):
    a = x.view(np.float64).reshape(-1, 2)
    vals = [float(t).as_integer_ratio() for t in a.flat]
    d = max(q for p, q in vals)
    b = [p * (d // q) for p, q in vals]
    return d, b[::2], b[1::2]


def system(n, u, x):
    # F, F' scaled by d^2 and d. J[i,swap(i)]=sign(i).
    m = n // 2
    N = n * n
    dx, r, s = exact(x)
    du, a, b = u
    d = max(dx, du)
    r = [v * (d // dx) for v in r]
    s = [v * (d // dx) for v in s]
    a = [v * (d // du) - t for v, t in zip(a, r)]
    b = [v * (d // du) - t for v, t in zip(b, s)]
    P, Q, F, G = [], [], [], []
    for group in (0, 1):
        for i in range(n):
            for j in range(i + 1 - group, n):
                p, q = [0] * N, [0] * N
                f = g = 0
                if not group:
                    if i + m == j:
                        f = -d * d
                    for k in range(n):
                        l = k * n + i
                        h = ((k + m) % n) * n + j
                        t = 1 if k < m else -1
                        f += t * (r[l] * r[h] - s[l] * s[h])
                        g += t * (s[l] * r[h] + r[l] * s[h])
                        p[l] += t * r[h]
                        q[l] += t * s[h]
                        p[h] += t * r[l]
                        q[h] += t * s[l]
                else:
                    for v, w in ((i, j), (j, i)):
                        t = -1 if w < m else 1
                        for k in range(n):
                            l = k * n + v
                            h = k * n + (w + m) % n
                            f += t * (a[l] * r[h] - b[l] * s[h])
                            g += t * (a[l] * s[h] + b[l] * r[h])
                            p[l] -= t * r[h]
                            q[l] -= t * s[h]
                            p[h] += t * a[l]
                            q[h] += t * b[l]
                P.append(p)
                Q.append(q)
                F.append(f)
                G.append(g)
    return d, P, Q, F, G


def check(n, u, x, ex):
    N = n * n
    d, P, Q, F, G = system(n, u, x)
    # Only a proposal. The decisions below are all integer inequalities.
    inv = np.ascontiguousarray(
        np.linalg.inv((np.array(P, float) + 1j * np.array(Q, float)) / float(d))
    )
    e, a, b = exact(inv)
    B, C = Mat(N, N, a), Mat(N, N, b)
    A, H = Mat(P), Mat(Q)
    Z = B * A - C * H
    W = B * H + C * A
    for i in range(N):
        Z[i, i] -= e * d
    f, g = Mat(N, 1, F), Mat(N, 1, G)

    def norm(a, b, k):
        c = [abs(v) + abs(w) for v, w in zip(a.entries(), b.entries())]
        return int(max(sum(c[i : i + k]) for i in range(0, len(c), k)))

    eta = norm(B * f - C * g, B * g + C * f, 1)
    z = norm(Z, W, N)
    h = 4 * n * norm(B, C, N)
    for j in [int(ex)] if ex is not None else range(-54, 0):
        D = 1 << (-j)
        if (
            2 * eta * D * D + 2 * z * d * D + h * d * d < 2 * e * d * d * D
            and z * D + h * d < e * d * D
        ):
            return Fraction(1, D)
    raise ValueError(("failed contraction", ex, eta, z, h, d, e))


def separate(rows):
    rows.sort(key=lambda t: t[0])
    active = []
    for lo, hi, x, r in rows:
        active = [a for a in active if a[1] >= lo]
        for _, _, y, s in active:
            j = int(np.argmax(abs(x - y)))
            if abs(Fraction(float(x[j])) - Fraction(float(y[j]))) <= r + s:
                raise ValueError("separation failed")
        active.append((lo, hi, x, r))


def verify(path):
    start = time.perf_counter()
    data = np.load(path, allow_pickle=False)
    U = data["U"]
    roots = data["roots"]
    n = int(len(U) ** 0.5)
    if (
        n * n != len(U)
        or n % 2
        or roots.shape != (len(roots), n * n)
        or U.dtype != np.complex128
        or roots.dtype != U.dtype
    ):
        raise ValueError("bad dimensions or dtype")
    u = exact(U)
    radii = data.get("radius_exponents", [None] * len(roots))
    print(
        path.name,
        hashlib.sha256(path.read_bytes()).hexdigest(),
        len(roots),
        "candidates",
        flush=True,
    )
    rows = []
    for i, x in enumerate(roots):
        rad = check(n, u, x, radii[i])
        center = Fraction(float(x.real[0]))
        rows.append((center - rad, center + rad, x.view(np.float64), rad))
        if (i + 1) % 2500 == 0:
            print("contracted", i + 1, flush=True)
    separate(rows)
    print(
        "distinct simple",
        len(rows),
        "seconds",
        round(time.perf_counter() - start, 3),
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        flush=True,
    )


if __name__ == "__main__":
    for p in sys.argv[1:]:
        verify(Path(p))
