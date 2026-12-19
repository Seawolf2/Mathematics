"""Polynomial generators and exact checks. Use --emit M FILE for a text system."""

import itertools as it
import random
import resource
import sys
import time

import sympy as s


def mat(name, n):
    return s.Matrix(n, n, lambda i, j: s.Symbol(f"{name}_{i}_{j}"))


def J(m):
    return s.kronecker_product(s.Matrix([[0, 1], [-1, 0]]), s.eye(m))


def upper(A, diagonal=False):
    return [A[i, j] for i in range(A.rows) for j in range(i + (not diagonal), A.cols)]


def original(U, X):
    j = J(X.rows // 2)
    R = (U - X).T * X * j
    return upper(X.T * j * X - j) + upper(R + R.T, True)


def skew_system(U, K):
    j = J(U.rows // 2)
    Q = s.eye(U.rows) + K * K
    R = U.T * j * U
    G = U.T * U
    return upper(R + G * K + K * G - K * R * K - Q * j * Q), Q


def basis(n, sign=1):
    for i in range(n):
        for j in range(i + (sign < 0), n):
            e = s.zeros(n)
            e[i, j] = 1
            e[j, i] = sign
            yield e


def congruence(C, sign=1):
    return s.Matrix.hstack(
        *(s.Matrix(upper(C * e * C.T, sign > 0)) for e in basis(C.rows, sign))
    )


def stein(b, c, d, C, S, T, Y):
    # The auxiliary Y=(C+I)^(-T) and z*Delta=1 keep everything polynomial.
    A = C + s.eye(C.rows)
    L = congruence(C)
    return (
        upper(C * S * C.T - S - A * b.T - b * A.T, True)
        + upper(C.T * T * C - T - c.T * A - A.T * c, True)
        + list(A.T * Y - s.eye(C.rows))
        + list(T * C * S - c * S - T * b + 16 * Y * Y - d)
    ), L - s.eye(L.rows)


def emit(m, file):
    U, X = mat("U", 2 * m), mat("X", 2 * m)
    k = mat("k", 2 * m)
    K = k - k.T
    T = mat("t", m)
    S = mat("s", m)
    b, c, d, C, Y = [mat(x, m) for x in "bcdCY"]
    f, Q = skew_system(U, K)
    g, L = stein(b, c, d, C, S + S.T, T + T.T, Y)
    with open(file, "w") as out:
        for name, eq in [
            ("ordinary", original(U, X)),
            ("normal", list(U - X - J(m) * X * K)),
            ("quartic", f),
            ("normalized Stein", g),
        ]:
            print("#", name, file=out)
            for x in eq:
                print(x, file=out)
            if name in ("quartic", "normalized Stein"):
                M = Q if name == "quartic" else L
                print("z*det(", M, ")-1", file=out)


def check():
    start = time.perf_counter()
    t, z = s.symbols("t z")
    U = s.diag(2, 3)
    f, Q = skew_system(U, t * J(1))
    q = -s.expand(f[0])
    assert s.discriminant(q, t) == -16075 and q.subs(t, 1) == -25 and q.subs(t, -1) == 1
    G = s.groebner([q, z * Q.det() - 1], z, t, order="lex", domain=s.QQ)
    assert [g.LM(order=G.order).exponents for g in G.polys] == [(1, 0), (0, 4)]
    print(
        "m=1", q, "discriminant", s.discriminant(q, t), "saturated basis", G, "length 4"
    )
    mat("X", 2)
    u = mat("U", 2)
    P = u - J(1) * u * t * J(1)
    exp = (P.T * J(1) * P - Q * J(1) * Q)[0, 1]
    assert s.expand(exp - skew_system(u, t * J(1))[0][0]) == 0
    rng = random.Random(2309)
    for m in range(1, 5):
        C = mat("C", m) if m <= 2 else s.Matrix(m, m, lambda i, j: rng.randrange(-8, 9))
        B = list(basis(m))
        L = congruence(C)
        A = (C + s.eye(m)) / 4
        d = s.expand((L - s.eye(L.rows)).det())
        K = congruence(C, -1) if m > 1 else s.zeros(0)
        assert (
            s.expand(
                d
                - (C - s.eye(m)).det()
                * (C + s.eye(m)).det()
                * (K - s.eye(K.rows)).det()
            )
            == 0
        )
        assert s.expand(L.det() - C.det() ** (m + 1)) == 0
        G = s.Matrix(
            [[(2 * A * X * A.T * Y - Y * A * X).trace() for Y in B] for X in B]
        )
        assert s.expand(2 ** (m * (m + 2)) * G.det() - d) == 0
        # Both signs of every regular zero-coupling square root.
        for signs in it.product((-1, 1), repeat=m):
            diag = [s.Integer(signs[i] * (5 + i)) for i in range(m)]
            assert all(
                a + b != 0 and (a - 1) * (b - 1) != 1 for a in diag for b in diag
            )
        print(
            "m",
            m,
            "Stein factors, metric constant and leading determinant OK",
            "symbolic" if m <= 2 else str(C),
            "regular signs",
            2**m,
        )
    a, b, c, d = s.symbols("a b c d")
    psi = (
        -(a + 1) * d / 4
        - 4 / (a + 1)
        - s.Rational(1, 4) * 2 * c * (a + 1) * b / (a - 1)
    )
    assert (
        s.cancel(
            4 * s.diff(psi, a) - (4 * b * c / (a - 1) ** 2 + 16 / (a + 1) ** 2 - d)
        )
        == 0
    )
    for m in range(1, 7):
        delta = s.Matrix(
            m, m, lambda i, j: s.binomial(2 * i + 2 * j + 2, 2 * i + 1)
        ).det()
        bell = sum(
            s.factorial(j) * s.functions.combinatorial.numbers.stirling(m, j, kind=2)
            for j in range(m + 1)
        )
        print(
            "rank",
            m,
            "ordered Bell signed",
            (-1) ** m * bell,
            "prior bound",
            2**m * delta,
            "prediction",
            2 ** (m * m) + 2 ** (2 * m - 1),
        )
    print(
        "seed 2309 exact SymPy",
        s.__version__,
        "seconds",
        time.perf_counter() - start,
        "maxrss",
        resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
    )


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--emit":
        emit(int(sys.argv[2]), sys.argv[3])
    else:
        check()
