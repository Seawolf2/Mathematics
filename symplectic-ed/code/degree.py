"""Replay the full finite sum and recover the count using affine Bezout."""

import hashlib
import math
import platform
import random
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from flags import records

here = Path(__file__).resolve().parent


def run(command, **opts):
    return subprocess.run(command, check=True, capture_output=True, **opts).stdout


def calc(tmp, p, seed):
    assert all(p % i for i in range(2, math.isqrt(p) + 1))
    exe = tmp / "localize"
    run(
        [
            "c++",
            "-std=c++17",
            "-O3",
            "-DPRIME=" + str(p),
            str(here / "localize.cpp"),
            "-o",
            str(exe),
        ]
    )
    vals = []
    gen = random.Random(seed)
    weights = [gen.sample(range(10000, 900000), 4) for _ in range(2)]
    print("prime", p, "seed", seed, "torus", weights, flush=True)
    for m in range(1, 5):
        chi = []
        for r in range(1, m + 1):
            start = time.perf_counter()
            rows = [[m, r]]
            for side in weights:
                flags = list(records(m, r, side[:m]))
                rows += [[len(flags)]] + flags
            inp = ("".join(" ".join(map(str, row)) + "\n" for row in rows)).encode()
            mm, rr, pp, total, n = map(int, run([str(exe)], input=inp).split())
            assert (m, r, p) == (mm, rr, pp)
            v = (
                total
                - sum(
                    4 ** (r - k) * math.comb(m - k, r - k) ** 2 * z
                    for k, z in enumerate(chi, 1)
                )
            ) % p
            chi.append(v)
            print(
                "m,r",
                m,
                r,
                "pairs",
                n,
                "input-sha256",
                hashlib.sha256(inp).hexdigest(),
                "bundle",
                total,
                "stratum",
                v,
                "seconds",
                round(time.perf_counter() - start, 3),
                flush=True,
            )
        vals.append((2**m + (-1) ** (m - 1) * chi[-1]) % p)
    print(
        "residues",
        vals,
        "maxrss children",
        resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        flush=True,
    )
    return vals


if __name__ == "__main__":
    print(platform.platform(), sys.version, run(["c++", "--version"]).decode())
    P = 1
    ans = [0] * 4
    with tempfile.TemporaryDirectory() as tmp:
        for p, seed in [(100000007, 1234), (200000033, 57601), (90000049, 8219)]:
            vals = calc(Path(tmp), p, seed)
            ans = [a + P * ((v - a) * pow(P, -1, p) % p) for a, v in zip(ans, vals)]
            P *= p
    assert P > 2**64 and all(0 < d <= 2 ** (4 * m * m) for m, d in enumerate(ans, 1))
    print("modulus", P, "degrees", ans)
    print("claimed formula", [2 ** (m * m) + 2 ** (2 * m - 1) for m in range(1, 5)])
