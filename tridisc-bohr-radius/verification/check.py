"""Independent exact checks for Section 6. Run with python3 -I -O check.py.

All inputs below are from the manuscript. No project code or data are imported.
See report.tex for the scalar quotient and reciprocal coefficient formulas.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


@dataclass(frozen=True)
class Gaussian:
    x: int
    y: int = 0

    def __add__(self, other):
        return Gaussian(self.x + other.x, self.y + other.y)

    def __neg__(self):
        return Gaussian(-self.x, -self.y)

    def __mul__(self, other):
        if isinstance(other, int):
            return Gaussian(self.x * other, self.y * other)
        return Gaussian(self.x * other.x - self.y * other.y,
                        self.x * other.y + self.y * other.x)

    def square_norm(self):
        return self.x**2 + self.y**2


ZERO, ONE = Gaussian(0), Gaussian(1)


def triples(k):
    for i in range(k + 1):
        for j in range(k - i + 1):
            yield i, j, k - i - j


def lower_bound():
    r, scale = F("0.270082958595"), 10**35
    upper = F(0)
    for k in range(1, 41):
        classes = {tuple(i % k for i in a) for a in triples(k)}
        require(len(classes) == comb(k + 2, 2) - 2, f"residues at {k}")
        radicand = len(classes) * scale**2
        u = isqrt(radicand) + 1
        require((u - 1)**2 <= radicand < u**2, f"upper rounding at {k}")
        upper += F(u, scale) * r**k
    # (1-r)^2 times the tail of sum (k+2) r^k, starting at k=41.
    tail = (43 - 42*r) * r**41 / (1-r)**2
    slack = 1 - 2 * (upper + tail)
    margin = 63081124235773920531088
    require(margin < slack * scale < margin + 1, "lower bound slack")
    print("lower bound, slack >", margin, "/ 10^35")


def layers(tau, degree):
    """Enclose the homogeneous sums of |[z^a]h| by scalar series division.

    If tau=p/q, first substitute 3(q-ip) z for z to clear all denominators.
    The squared norm of the scale is L, so |[z^a]h|^2 = |c_a|^2 / L^k.
    """
    p, q = tau.numerator, tau.denominator
    x, y = Gaussian(q, -p), Gaussian(q, p)
    L = (x * 3).square_norm()
    numerator, denominator = {}, {}
    factors = [ONE, y * (-3), y * y * 9]
    for mask in product(range(2), repeat=3):
        k = sum(mask)
        if k:
            numerator[mask] = (x * k + y * (k - 3)) * factors[k - 1]
            denominator[mask] = (x * (-k) + y * (k - 3)) * factors[k - 1]
    coeff = {(0, 0, 0): ONE}
    S = 10**60
    for k in range(1, degree + 1):
        total = 0
        count = 0
        divisor = L**k
        for a in triples(k):
            c = numerator.get(a, ZERO)
            for mask, d in denominator.items():
                b = tuple(i - j for i, j in zip(a, mask))
                if min(b) >= 0:
                    c = c + (-d) * coeff[b]
            coeff[a] = c
            radicand = c.square_norm() * S**2
            u = isqrt(radicand // divisor)
            require(u**2 * divisor <= radicand < (u+1)**2 * divisor,
                    f"modulus at {a}")
            total += u
            count += 1
        require(count == comb(k+2, 2), f"coefficient count at {k}")
        yield F(total, S), F(total + count, S)


def excess(bounds, radius, side):
    return sum(pair[side] * radius**k for k, pair in enumerate(bounds, 1)) - 1


def upper_bound():
    r, S = F("0.284085564879757"), 10**40
    bounds = list(layers(F("1.0883676"), 34))
    lo, hi = excess(bounds, r, 0), excess(bounds, r, 1)
    reported = 19148206139829064511333906
    require(reported <= lo * S <= hi * S < reported + 1, "degree 34 excess")
    require(comb(37, 3) - 1 == 7769, "degree 34 count")
    require(excess(bounds[:8], r, 1) < 0, "degree 8 control")
    require(excess(bounds, F("0.28408556487975"), 1) < 0, "radius control")
    require(excess(layers(F(1), 34), r, 1) < 0, "parameter control")
    print("upper bound, floor of 10^40 times degree 34 excess =", int(lo * S))
    print("7769 nonconstant coefficients, 3 negative controls passed")


def table():
    # The printed tau values are treated as exact. Test both rounding boundaries.
    for k, t, crossing in [
        (4, "1.13358844", "0.2867857195"),
        (8, "1.08866116", "0.2841124009"),
        (16, "1.08836759", "0.2840855667"),
        (32, "1.08836760", "0.2840855649"),
    ]:
        bounds = list(layers(F(t), k))
        r, h = F(crossing), F(1, 2 * 10**10)
        require(excess(bounds, r-h, 1) < 0 < excess(bounds, r+h, 0),
                f"rounding interval for degree {k}")
        print(f"degree {k}, tau = {t}, crossing rounds to {crossing}")


def bidisc():
    # Expand Q*f(Qz,Qw) using the multinomial formula for 1/(1-A(z+w)+Bzw).
    p, q = 35589544544644027, 10**17
    E, S = 10**30, 10**65
    r = F("0.3028252794909875948219")
    d, c, s = q*q + p*p, q*q - p*p, 2*p*q
    require(c*c + s*s == d*d, "bidisc unitary")
    Q = (E+1)*d
    A = Gaussian(E*c, -s)
    B = (E-1)*d*Q
    powers = [ONE]
    for _ in range(52):
        powers.append(powers[-1] * A)

    def reciprocal(i, j):
        return sum((powers[i+j-2*m] *
                    (comb(i+j-m, m) * comb(i+j-2*m, i-m) * (-B)**m)
                    for m in range(min(i, j) + 1)), ZERO)

    terms = 0
    total, weighted = F(0), 0
    for k in range(53):
        weight = r**k
        for i in range(k + 1):
            j = k-i
            a = (reciprocal(i, j) * ((E-1)*d)
                 + (reciprocal(i-1, j) + reciprocal(i, j-1)) * Gaussian(-E*c, -s) * Q
                 + reciprocal(i-1, j-1) * Q**3)
            radicand = a.square_norm() * S**2
            denom = Q**(k+1)
            total += (isqrt(radicand) // denom) * weight
            weighted += (isqrt(radicand * weight.numerator**2)
                         // (denom * weight.denominator))
            terms += 1
    require(terms == 1431, "bidisc term count")
    require(int(total-S) == 69363932873117, "floor before weighting")
    require(weighted-S == 69363932872400, "floor after weighting")
    print("bidisc, 1431 terms, excess in units of 10^-65")
    print("round coefficients first >=", int(total-S))
    print("round weighted terms first =", weighted-S)


if __name__ == "__main__":
    lower_bound()
    upper_bound()
    table()
    bidisc()
