#!/usr/bin/env python3
"""Rational evaluation of the dimension-dependent estimates in the paper."""
from fractions import Fraction as F
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run without -O to keep all checks enabled.")


def coeff(r, low, m, t):
    # Value and first derivative of [z^m](1+tz)^r (1+z)^low.
    assert min(r, low) >= 0
    terms = [comb(r,i)*comb(low,m-i)*t**i for i in range(min(m,r)+1)]
    return sum(terms), sum(i*x for i,x in enumerate(terms))/t


def bounds(n,r,k,t):
    assert 1 < k < n-1 and 1 < r < n-1 and t > 1
    t = F(t)
    s = t-1
    m, h = min(k,n-k), min(r,n-r)
    e, de = coeff(r,n-r,k,t)
    volume = (k+1)*coeff(r,n-r,k+1,t)[0]/e
    alpha = F(r,n)
    beta = alpha*(1-alpha)/(n-1)
    L = [F(0)]
    for j in range(1,min(m,h,3)+1):
        deriv = []
        for ell in range(1,j+1):
            p, dp = coeff(r-ell,n-r-j,k-j,t)
            value = s**ell*p/e
            deriv.append(value*(ell/s+dp/p-de/e))
        assert deriv[-1] > 0
        L.append((1+sum(comb(j,i)*abs(deriv[i-1])*L[i]
                        for i in range(1,j)))/deriv[-1])
    B = 2*L[1]+L[2]
    delta = F(0)
    if n > h*(h+1)//2:
        delta = F(h*(h-1),n*(n-1))/(n*B)
    if m >= 3 and h >= 3:
        # Round the square root down at 40 binary places.
        root = F(isqrt((beta/2)*2**80//1),2**40)
        assert root**2 <= beta/2 < (root+F(1,2**40))**2
        delta = max(delta,min(beta/(2*B),beta*root/(L[3]+6*L[1]+3*B)))
    lower_gap = t*s*delta
    lower_opt = n+r*s-k*(t+1)+t*k/(1+s*alpha)
    upper_gap = volume-lower_opt
    assert 0 <= lower_gap <= upper_gap
    return lower_gap, upper_gap


if __name__ == "__main__":
    for n,r,k,t in [(4,2,2,7),(5,2,2,2),(6,3,3,2),(8,4,3,5),(12,4,8,10)]:
        lo,hi = bounds(n,r,k,t)
        print(f"n={n} r={r} k={k} t={t}: {lo} <= V-F <= {hi}")
    lo,hi = bounds(4,2,2,7)
    assert lo <= F(4,13) <= hi
    count = 0
    for n in range(4,13):
        for r in range(2,n-1):
            for k in range(2,n-1):
                for t in (F(11,10),2,10,100):
                    lo,hi = bounds(n,r,k,t)
                    if min(k,n-k) >= 3:
                        assert lo > 0
                    count += 1
    print(count, "rational consistency checks passed")
