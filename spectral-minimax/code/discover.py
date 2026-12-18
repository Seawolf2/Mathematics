#!/usr/bin/env python3
"""Deterministic plane grid and rational bisection. Python standard library."""
from fractions import Fraction as Rat
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O to keep all checks enabled.")


def grid(m, ts):
    # Rows (m,0,a,b) and (0,m,c,d); order 01,23,02,13,03,12.
    # Fix signs on three edges. Restrict to the chart with |p01| maximal.
    best = {t: (0, 1, None) for t in ts}
    count = 0
    for a, b, c, d in product(range(m+1), range(m+1), range(m+1), range(-m, m+1)):
        w = (m*m, a*d-b*c, m*c, -m*b, m*d, -m*a)
        if abs(w[1]) > w[0]:
            continue
        count += 1
        sq = [x*x for x in w]
        total = sum(sq)
        for t in ts:
            # All comparisons by integer cross multiplication.
            u, v = t.numerator, t.denominator
            lo, den = None, None
            for i in range(6):
                p, q = sq[i], sq[i ^ 1]
                x = u*((u+v)*total+(u-v)*(p-q))
                y = u*v*total+(u-v)*(u*p-v*q)
                assert y > 0
                if lo is None or x*den < lo*y:
                    lo, den = x, y
            x, y, _ = best[t]
            if lo is None or x*den < lo*y:
                best[t] = lo, den, w
    print(f"grid m={m}, {count} chart points")
    for t, (x, y, w) in best.items():
        print(f"t={str(t):>7}  grid optimum={Rat(x,y)!s:<20} minors={w}")


def crossing(t):
    # Candidate squared minors proportional to (r,0,1,1,1,1).
    # The two competing errors are respectively decreasing and increasing.
    def dec(r):
        return (4*(t+1)+2*t*r)/(4+t*r)

    def inc(r):
        return t*(t+1)*(4+r)/(t*(4+r)+(t-1)**2)

    a, b = Rat(0), Rat(2)
    assert dec(a) > inc(a) and dec(b) < inc(b)
    for _ in range(120):
        mid = (a+b)/2
        if dec(mid) > inc(mid):
            a = mid
        else:
            b = mid
    lower, upper = inc(a), inc(b)
    assert dec(a) >= lower and dec(b) <= upper
    assert 0 < upper-lower < Rat(1, 10**28)
    return lower, upper


def bracket(l, h, digits=12):
    scale = 10**digits
    def decimal(n):
        return f"{n//scale}.{n%scale:0{digits}d}"
    return f"[{decimal(l*scale//1)}, {decimal(-((-h*scale)//1))}]"


if __name__ == "__main__":
    ts = list(map(Rat, ["101/100", "2", "5", "10", "100", "10000"]))
    for m in (6, 14):
        grid(m, ts)
    print("Crossing in the one-parameter family (outward-rounded enclosures)")
    for t in ts:
        l, u = crossing(t)
        v = 6*t*(t+1)/(t*t+4*t+1)
        print(f"t={str(t):>7}  E={bracket(l,u)}  E/V={bracket(l/v,u/v)}")
