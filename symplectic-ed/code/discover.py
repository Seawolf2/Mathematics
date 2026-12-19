"""Exploratory parameter monodromy. Nothing returned here counts as a certificate."""

import itertools
import resource
import sys
import time

import numpy as np
from verify import exact, system


class Equations:
    def __init__(self, n):
        self.n = n
        self.J = np.kron([[0.0, 1.0], [-1.0, 0.0]], np.eye(n // 2))
        self.i, self.j = np.triu_indices(n, 1)
        self.u, self.v = np.triu_indices(n)
        self.I = np.eye(n)

    def full(self, x, U, direction=None):
        n = self.n
        x = x.reshape(n, n)
        i, j, u, v = self.i, self.j, self.u, self.v
        a = self.J @ x
        b = x @ self.J
        c = U - x
        r = c.T @ b
        f = np.concatenate(((x.T @ a - self.J)[i, j], (r + r.T)[u, v]))

        def outer(A, B):
            return A.T[:, :, None] * B[:, None, :]

        top = outer(a[:, j], self.I[i]) - outer(a[:, i], self.I[j])
        bot = (
            outer(c[:, u], self.J.T[v])
            + outer(c[:, v], self.J.T[u])
            - outer(b[:, v], self.I[u])
            - outer(b[:, u], self.I[v])
        )
        M = np.concatenate((top, bot)).reshape(n * n, n * n)
        if direction is None:
            return f, M
        q = direction.T @ b
        f[: len(i)] = 0
        f[len(i) :] = (q + q.T)[u, v]
        return f, M

    def step(self, x, u, du):
        f, M = self.full(x, u, du)
        y = x - np.linalg.solve(M, f)
        for k in range(6):
            f, M = self.full(y, u + du)
            z = np.linalg.solve(M, f)
            y -= z
            if not np.all(np.isfinite(y)):
                break
            if max(abs(z)) < 1e-8 * (1 + max(abs(y))):
                return y, k
        return None, 6

    def track(self, x, path):
        steps = 0
        for a, b in itertools.pairwise(path):
            t, h = 0.0, 0.06
            while t < 1.0:
                h = min(h, 1.0 - t)
                try:
                    y, k = self.step(x, a + t * (b - a), h * (b - a))
                except np.linalg.LinAlgError:
                    return None
                steps += 1
                if y is None:
                    h *= 0.37
                else:
                    t += h
                    x = y
                    h = min(0.16, h * (1.55 if k <= 2 else 1.07 if k <= 4 else 0.75))
                if h < 1e-8 or steps > 800:
                    return None
        return x


def refine(n, u, x):
    du = exact(u)
    for _ in range(6):
        d, P, Q, F, G = system(n, du, x)
        R = (np.array(F, float) + 1j * np.array(G, float)) / float(d * d)
        M = (np.array(P, float) + 1j * np.array(Q, float)) / float(d)
        x = x - np.linalg.solve(M, R)
    return x


if __name__ == "__main__":
    start = time.perf_counter()
    path, count, out = sys.argv[1:]
    data = np.load(path)
    U = data["U"]
    n = int(len(U) ** 0.5)
    eq = Equations(n)
    u = U.reshape(n, n)
    gen = np.random.default_rng(301291)
    known = data["roots"].copy()
    first = len(known)

    # cheap proposal filter only
    def simple(x):
        return x[:4]

    proj = known[:, :4].copy()
    fail = 0
    for i in range(int(count)):
        x = known[gen.integers(first)].copy()
        a, b = (gen.normal(size=(2, n, n)) + 1j * gen.normal(size=(2, n, n))) * 0.40
        y = eq.track(x, [u, u + a, u + b, u])
        if y is None:
            fail += 1
            continue
        if np.min(np.max(abs(proj - simple(y)), axis=1)) < 1e-6 * (1 + max(abs(y))):
            continue
        y = refine(n, U, y)
        if np.min(np.max(abs(proj - simple(y)), axis=1)) < 1e-8 * (1 + max(abs(y))):
            continue
        proj = np.vstack((proj, simple(y)))
        known = np.vstack((known, y))
        print("proposal", i, "norm", max(abs(y)), flush=True)
    np.savez(out, U=U, roots=known[first:])
    print(
        "seed 301291 binary64 paths",
        count,
        "failed",
        fail,
        "new proposals",
        len(known) - first,
        "seconds",
        time.perf_counter() - start,
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )
