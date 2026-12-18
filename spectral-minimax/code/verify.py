#!/usr/bin/env python3
"""Check exact instances against the defining matrix operations over Q."""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O to keep all checks enabled.")

ALL = tuple(range(4))
I = [[F(i == j) for j in ALL] for i in ALL]


def sub(A, rows, cols):
    return [[A[i][j] for j in cols] for i in rows]


def mul(A, B):
    assert len(A[0]) == len(B)
    return [[sum(a*b for a,b in zip(row,col,strict=True)) for col in zip(*B)]
            for row in A]


def axpy(A, x, B):
    return [[a+x*b for a,b in zip(u,v,strict=True)] for u,v in zip(A,B,strict=True)]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def invert(A):
    (a,b),(c,d) = A
    det = a*d-b*c
    assert det > 0
    return det, [[d/det,-b/det],[-c/det,a/det]]


def verify(q):
    # q^2 = (5t-3)/(t+1) makes the proposed optimum rational.
    assert 1 < q and q*q < 5
    t = (3+q*q)/(5-q*q)
    f = (3+q)*(t+1)/(t+3)
    A = (t-1)*t*(f-1)
    C = (t-1)**2*f
    H = 4*A+C
    Y, Z = C/(2*H), 2*A/H
    assert Y+Z == F(1,2) and min(Y,Z)>0
    # D = diag(1,1,sqrt(YZ),sqrt(YZ)). Store D^{-1} P D for
    # the projection from the last two rows of the frame. This removes
    # square roots. Every residual transforms by the same similarity.
    g, half = Y*Z, F(1,2)
    P = [[Y+half,Y-half,-g,g], [Y-half,Y+half,-g,g],
         [-1,-1,Z,-Z], [1,1,-Z,Z]]
    metric = [1,1,g,g]
    assert all(metric[i]*P[i][j] == metric[j]*P[j][i] for i in ALL for j in ALL)
    assert mul(P,P) == P and trace(P) == 2
    K = axpy(I,t-1,P)
    L = axpy(I,1/t-1,P)
    assert mul(K,L) == I
    errors, weights = {}, {}
    for S in combinations(ALL,2):
        T = tuple(i for i in ALL if i not in S)
        weights[S], B = invert(sub(K,S,S))
        approx = mul(mul(sub(K,ALL,S),B),sub(K,S,ALL))
        residual = axpy(K,-1,approx)
        _, schur = invert(sub(L,T,T))
        assert sub(residual,T,T) == schur
        assert all(residual[i][j] == residual[j][i] == 0 for i in S for j in ALL)
        errors[S] = trace(residual)
    assert min(errors.values()) == f
    assert [S for S in errors if errors[S] > f] == [(2,3)]
    total = sum(weights.values())
    assert total == t*t+4*t+1
    mean = sum(weights[S]*errors[S] for S in errors)/total
    assert f < mean == 6*t*(t+1)/total
    return t, f, mean, errors[2,3]


if __name__ == "__main__":
    for q in map(F, ("1001/1000","4/3","3/2","7/4","2","11/5","2236/1000")):
        t,f,mean,extra = verify(q)
        print(f"t={t}  min={f} (five ties)  E23={extra}  mean={mean}  R={f/mean}")
    print("Exact trace, inverse, Schur and volume checks passed.")
