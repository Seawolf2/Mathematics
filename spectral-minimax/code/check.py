"""Separate finite checks. Integer grid uses an inward rational approximation."""
from itertools import combinations_with_replacement as grid
from math import sqrt, isqrt
from random import Random
from poly import forms, coeff

# Check both endpoint substitutions after reduction modulo p^2-3p+1.
for i, f in enumerate(forms):
    lower = {}
    for k, x, y, q in coeff(f):
        correction = {'uuz': -125, 'uzz': 500, 'zzz': -500}.get(k, 0) if i==1 else 0
        lower[k] = 1000*x+min(381*y,382*y)+correction
    assert min(lower.values()) >= 0
    z = lower['z'*max(map(len, lower))]
    print(f'form {i}: terms={len(lower)}, least={min(lower.values())}, pure z={z}')

# p0 < p. All residuals are checked by multiplying out positive denominators.
B = 1 << 80
P = (3*B - isqrt(5*B*B)-1)//2
assert 5*B*B < (3*B-2*P)**2
def verify(a,b,c,d):
    T = a+b+c+d
    E = a*b+a*c+a*d+b*c+b*d+c*d
    D = B*a*T-P*E
    assert D > 0
    U = min(b*D,a*P*E)
    V = (b+d)*D-U
    assert d*D <= U <= b*D
    # X=U/D, Y=V/D, and 4 Z^2 = (X-d)(b-X)
    assert U*V-(U-d*D)*(b*D-U) == b*d*D*D
    assert B*T*a*U <= P*E*(a*D+U)
    assert B*T*c*V <= P*E*(c*D+V)
    cross = (a*D+U)*(c*D+V)-(U-d*D)*(b*D-U)
    assert B*cross <= 2*P*E*D*D
    return U==b*D
hits=[0,0]
for d,c,b,a in grid(range(1,41),4):
    hits[verify(a,b,c,d)] += 1
for l in range(1,61):
    a=2**l
    for v in [(a,a,1,1),(a+2,a,2,1),(a**3,a**2,a,1)]:
        hits[verify(*v)] += 1
print('exact rotations checked (unclipped, clipped)', hits, 'total',sum(hits))

# Heuristic search for violations over four real precision eigenvalues.
p=(3-sqrt(5))/2
rng=Random(7)
worst=0.0
for _ in range(500000):
    a,b,c,d=sorted((rng.random()**4 for _ in range(4)), reverse=True)
    T=a+b+c+d
    E=a*(b+c+d)+b*(c+d)+c*d
    H=p*E
    X=min(b,a*H/(a*T-H))
    Y=b+d-X
    assert X >= d
    cost=3*T/E*max(a*X/(a+X),c*Y/(c+Y),(E-a*X-c*Y)/(2*T))
    worst=max(worst,cost)
print('float diagnostic, 500000 rotations: max excess over target %.3g' % (worst-3*p))
