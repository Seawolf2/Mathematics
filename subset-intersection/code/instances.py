"""Order the rows lexicographically. Column j is the complement of row j."""

from itertools import combinations
from math import comb, isqrt

import numpy as np


def incidence(n):
    w = np.zeros((comb(n, n // 2), n), dtype=np.int64)
    for i, s in enumerate(combinations(range(n), n // 2)):
        w[i, list(s)] = 1
    return w


def matrix(n):
    w = incidence(n)
    return w @ (1 - w).T


def shape(d):
    r = isqrt(4 * d - 1) + 1
    return r // 2, r - r // 2


def helmert(w):
    j = np.arange(1, w.shape[1])
    return (np.cumsum(w, axis=1)[:, :-1] - j * w[:, 1:]) / np.sqrt(j * (j + 1))


def graph(z, alpha, beta):
    m, a, b = z.shape
    x = np.concatenate([z, np.tile(np.eye(b), (m, 1, 1))], axis=1)
    y = np.concatenate([np.tile(np.eye(a), (m, 1, 1)), -z.transpose(0, 2, 1)], axis=1)
    return x * np.sqrt(alpha)[:, None, None], y * np.sqrt(beta)[:, None, None]


def holden(n):
    w = incidence(n)
    t = helmert(w)
    lam = np.sqrt((n // 2) * (n - n // 2) / n) - t[:, 0]
    a, b = shape(n - 2)
    z = np.pad(t[:, 1:] / lam[:, None], ((0, 0), (0, a * b - n + 2))).reshape(-1, a, b)
    return graph(z, lam, lam / 2)


def colbrook(n):
    w = incidence(n)
    if n % 2:
        z = helmert(w) / np.sqrt(2)
        scales = np.ones(len(w))
    else:
        layer = w[:, -1] == 1
        base = np.where(layer[:, None], w[:, :-1], 1 - w[:, :-1])
        z = helmert(base) / np.sqrt(2)
        q = (n // 2 - 1) * (n // 2) / (2 * (n - 1))
        c = n / 2 / q - 2
        t = (c + np.sqrt(c * c - 4)) / 2
        scales = np.where(layer, 1.0, t)
        z = z * np.where(layer, 1.0, -1 / t)[:, None]
    d = z.shape[1]
    a, b = shape(d)
    z = np.pad(z, ((0, 0), (0, a * b - d))).reshape(-1, a, b)
    return graph(z, scales, scales)


def values(x, y):
    a, b = x @ x.transpose(0, 2, 1), y @ y.transpose(0, 2, 1)
    return a.reshape(len(x), -1) @ b.reshape(len(y), -1).T


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("output", help="compressed NumPy file")
    args = parser.parse_args()
    n = args.n
    w = incidence(n)
    d = matrix(n)
    data = {"rows": w, "columns": 1 - w, "M": d}
    for make in (holden, colbrook):
        x, y = make(n)
        print(n, make.__name__, x.shape[1], np.max(abs(values(x, y) - d)))
        data[make.__name__ + "_X"] = x
        data[make.__name__ + "_Y"] = y
    np.savez_compressed(args.output, **data)
