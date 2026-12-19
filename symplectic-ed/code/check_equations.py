"""Compare verifier polynomials to symbolic differentiation and test rejection."""

import resource
import time
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import numpy as np
import sympy as s
import verify
from discover import Equations
from systems import mat, original

start = time.perf_counter()
for n in range(2, 9, 2):
    U, X = mat("u", n), mat("x", n)
    f = s.Matrix(original(U, X))
    j = f.jacobian(list(X))
    # Use independent indeterminates in the real channel of the verifier.
    # The systems use only addition and multiplication. Testing the real
    # channel with zero imaginary parts already determines the polynomial.
    z = [0] * (n * n)
    with patch.object(verify, "exact", lambda data, zeros=z: (1, list(data), zeros)):
        d, P, Q, F, G = verify.system(n, (1, list(U), z), X)
    assert d == 1 and all(s.expand(a - b) == 0 for a, b in zip(f, F))
    assert all(s.expand(a - b) == 0 for a, b in zip(j, s.Matrix(P)))
    assert not any(G) and not any(s.Matrix(Q))
    # A unit-basis check of both channels of the affine Jacobian.
    zero = np.zeros(n * n, dtype=np.complex128)
    ref = Equations(n)
    for k in range(2 * n * n + 1):
        for base in (1, 1j):
            u, x = zero.copy(), zero.copy()
            if k < n * n:
                x[k] = base / 4
            elif k < 2 * n * n:
                u[k - n * n] = base / 4
            d, P, Q, F, G = verify.system(n, verify.exact(u), x)
            a, b = ref.full(x, u.reshape(n, n))
            assert np.array_equal(a * d**2, np.array(F) + 1j * np.array(G))
            assert np.array_equal(b * d, np.array(P) + 1j * np.array(Q))
    print(
        "rank", n // 2, "symbolic equations", n * n, "Jacobian entries", n**4, "passed"
    )

data = np.load(Path(__file__).resolve().parents[1] / "certificates" / "extra.npz")
x = data["roots"][0]
r = Fraction(1, 1 << 50)
c = Fraction(float(x[0].real))
entry = (c - r, c + r, x.view(np.float64), r)
try:
    verify.separate([entry, entry])
except ValueError:
    print("duplicate rejected")
else:
    raise RuntimeError("duplicate accepted")
try:
    verify.check(8, verify.exact(data["U"]), x + 0.01, -50)
except ValueError:
    print("perturbed center rejected")
else:
    raise RuntimeError("bad center accepted")
print(
    "seconds",
    time.perf_counter() - start,
    "maxrss",
    resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
)
