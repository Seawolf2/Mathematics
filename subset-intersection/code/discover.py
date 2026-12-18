"""Local Gram searches. Re-run in the project directory. No numerical result certifies a rank."""

import csv
import json
import platform
from pathlib import Path

import numpy as np
import scipy
from instances import colbrook, holden, matrix, values
from scipy.optimize import minimize


def loss(z, m, r, q):
    x, y = z.reshape(2, len(m), r, q)
    a, b = x @ x.transpose(0, 2, 1), y @ y.transpose(0, 2, 1)
    af, bf = a.reshape(len(m), -1), b.reshape(len(m), -1)
    e = af @ bf.T - m
    scale = np.sum(m * m)
    dx = (e @ bf).reshape(a.shape) @ x
    dy = (e.T @ af).reshape(b.shape) @ y
    return np.sum(e * e) / scale, (4 / scale) * np.stack([dx, dy]).ravel()


def pad(x, r):
    return np.pad(x, ((0, 0), (0, 0), (0, r - x.shape[-1])))


def search(n, r, q, seed, start):
    m = matrix(n).astype(float)
    rng = np.random.default_rng(seed)
    if start == "random":
        z = rng.normal(size=(2, len(m), r, q)) * (m.mean() / (r * q * q)) ** 0.25
    else:
        x, y = holden(n)
        # Random common orthogonal change of coordinates followed by truncation.
        u = np.linalg.qr(rng.normal(size=(x.shape[1],) * 2))[0][:r]
        z = np.stack([pad(u @ x, q), pad(u @ y, q)])
        z += rng.normal(size=z.shape) * 0.02
    z = z.ravel()

    def f(z):
        return loss(z, m, r, q)

    val, grad = f(z)
    v = rng.normal(size=z.shape)
    fd = (f(z + 1e-6 * v)[0] - f(z - 1e-6 * v)[0]) / 2e-6
    assert abs(fd - grad @ v) < 1e-6 * max(1, abs(fd))
    trace = [[0, val]]
    iteration = 0

    def record(intermediate_result):
        nonlocal iteration
        iteration += 1
        if iteration in (1, 10, 50, 100, 250, 500, 1000, 2000):
            trace.append([int(iteration), float(intermediate_result.fun)])

    res = minimize(
        f,
        z,
        jac=True,
        method="L-BFGS-B",
        callback=record,
        options={"maxiter": 2500, "ftol": 1e-15, "gtol": 1e-11, "maxcor": 10},
    )
    x, y = res.x.reshape(2, len(m), r, q)
    err = values(x, y) - m
    info = {
        "n": n,
        "r": r,
        "q": q,
        "seed": seed,
        "start": start,
        "iterations": int(res.nit),
        "loss": float(res.fun),
        "maximum": float(abs(err).max()),
        "diagonal": float(np.diag(err).max()),
        "gradient_inf": float(abs(res.jac).max()),
        "reason": str(res.message),
    }
    extra = {"history": trace}
    for name, w in [("A", x), ("B", y)]:
        ev = np.linalg.eigvalsh(w @ w.transpose(0, 2, 1))
        extra[name + "_eigenvalues"] = ev.tolist()
        ranks = (ev > (1e-7 * ev[:, -1:])).sum(axis=1)
        extra[name + "_rank_hist"] = np.bincount(ranks, minlength=r + 1).tolist()
    return info, extra


def main():
    out = Path("logs")
    print(
        platform.python_version(),
        platform.platform(),
        np.__version__,
        scipy.__version__,
    )
    data = []
    for n in range(5, 10):
        for make in (colbrook, holden):
            x, y = make(n)
            e = values(x, y) - matrix(n)
            assert abs(e).max() < 1e-12
            print("control", n, make.__name__, x.shape[1], abs(e).max())
        pairs = [(4, 4), (4, 2)] + ([(5, 5), (5, 3)] if n >= 7 else [])
        for r, q in pairs:
            starts = [(seed, "random") for seed in range(3)]
            if q == r:
                starts.append((3, "graph"))
            for seed, mode in starts:
                info, extra = search(n, r, q, seed, mode)
                data.append(dict(**info, **extra))
                print(n, r, q, seed, mode, info["loss"], info["maximum"], flush=True)
    (out / "details.json").write_text(json.dumps(data, separators=(",", ":")) + "\n")
    with (out / "runs.csv").open("w", newline="") as f:
        w = csv.DictWriter(
            f, fieldnames=list(info), extrasaction="ignore", lineterminator="\n"
        )
        w.writeheader()
        w.writerows(data)


if __name__ == "__main__":
    main()
