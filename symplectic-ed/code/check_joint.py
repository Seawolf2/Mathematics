"""Check the cross-rectangle substitutions of Proposition 6.1 symbolically.

One arbitrary surviving row on each side suffices for an entry identity.
The other variables in the old dot product are unchanged, so two columns
also check all nonlocal terms. Run with assertions enabled.
"""

import resource
import time

import sympy as sp


def vector(name):
    return sp.Matrix(1, 2, sp.symbols(name + "0:2"))


def dot(a, b):
    return (a * b.T)[0]


def test(start, name, actual, expected):
    assert sp.cancel(actual - expected) == 0
    print(name, "symbolic identity passed", round(time.perf_counter() - start, 3))


def check():
    start = time.perf_counter()
    u, v, s, t = map(vector, ("u", "v", "s", "t"))
    b, c = sp.symbols("b c")
    l = 1 - b * c
    for size in [1, 2]:
        inv = sp.eye(1) if size == 1 else sp.Matrix([[b, 1], [1, c]]).inv()
        x, y = s[:, :size], t[:, :size]
        H = sp.Matrix(size, 2, sp.symbols("h0:" + str(2 * size)))
        test(
            start,
            "P,P size " + str(size),
            dot(u, v) - (x * inv * H * v.T)[0],
            dot(u - x * inv * H, v),
        )
        test(
            start,
            "N,N size " + str(size),
            dot(u, v) - (u * H.T * inv * y.T)[0],
            dot(u, v - y * inv * H),
        )
        test(
            start,
            "A,A size " + str(size),
            dot(u, v) - (x * inv * y.T)[0],
            dot(u.row_join(x), v.row_join(-y * inv)),
        )
    for sign in ("P", "N"):
        w = vector("w")
        d = sp.Symbol("d")
        inv = sp.Matrix([[b, 1], [1, c]]).inv()
        if sign == "P":
            x, y = s, sp.Matrix([[d, dot(w, v)]])
            U = (u - ((s[0] - b * s[1]) / l) * w).row_join(
                sp.Matrix([[(c * s[0] - s[1]) / l]])
            )
            V = v.row_join(sp.Matrix([[d]]))
        else:
            x, y = sp.Matrix([[d, dot(u, w)]]), t
            U = u.row_join(sp.Matrix([[d]]))
            V = (v - ((t[0] - b * t[1]) / l) * w).row_join(
                sp.Matrix([[(c * t[0] - t[1]) / l]])
            )
        test(start, "A," + sign, dot(u, v) - (x * inv * y.T)[0], dot(U, V))
    # U_pivot = 1. The pivot row is free after replacing one V column.
    a = sp.Symbol("a")
    pivot = sp.Matrix([[1, a]])
    test(
        start, "U residual", dot(u, v) - u[0] * dot(pivot, v), (u[1] - u[0] * a) * v[1]
    )
    print(
        "SymPy",
        sp.__version__,
        "seconds",
        time.perf_counter() - start,
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )


if __name__ == "__main__":
    check()
