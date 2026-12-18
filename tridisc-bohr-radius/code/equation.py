"""Literal rational reference implementation of the equation and witness rule.

Exhaustion is intentionally opt-in. Even n=2 is prohibitive. No floats and
no optimization oracle are used. The executable default checks small cases.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import argparse


def mesh(n):
    return 12*n**5


def lattice(m, radius=1):
    for a in range(-radius*m, radius*m+1):
        lim = isqrt((radius*m)**2 - a*a)
        for b in range(-lim, lim+1):
            yield a,b


def times(z,w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c


def evaluate(b, z, m):
    """Real part for Gaussian integer numerators with common denominator m."""
    value = F(0)
    for idx,coef in b.items():
        u = coef
        for v,k in zip(z,idx,strict=True):
            for _ in range(k):
                u = times(u,v)
        value += F(u[0],m**(sum(idx)+1))
    return value


def peak(n,b):
    m = mesh(n)
    active = [any(i[k] for i in b) for k in range(3)]
    def grid(k):
        return lattice(m) if active[k] else [(0,0)]
    D = F(1)
    for z in grid(0):
        for w in grid(1):
            for v in grid(2):
                D = max(D,evaluate(b,(z,w,v),m))
    return D


def score(n,b,r):
    return sum((F(isqrt(x*x+y*y),mesh(n))*r**sum(i)
                for i,(x,y) in b.items()), F(0))


def tables(n):
    """Iterate sparse coefficient dictionaries with zero constant."""
    keys = list(product(range(n),repeat=3))[1:]
    if not keys:
        yield {}
        return
    stack = [iter(lattice(mesh(n),2))]
    b = {}
    while stack:
        idx = keys[len(stack)-1]
        try:
            v = next(stack[-1])
        except StopIteration:
            stack.pop()
            b.pop(idx,None)
            continue
        if v == (0,0):
            b.pop(idx,None)
        else:
            b[idx] = v
        if len(stack)==len(keys):
            yield b.copy()
        else:
            stack.append(iter(lattice(mesh(n),2)))


def panel(n,r):
    return max(score(n,b,r)/(peak(n,b)+F(1,n)) for b in tables(n))


def witness(n,b,D,r):
    d = D+F(1,n)
    q = score(n,b,r)
    if q <= d:
        raise ValueError("test did not fail")
    c = (d+q)/2
    e = 2*(c-d)/((c+2*n**3)**2+1)
    a = {i:(e*x/mesh(n),e*y/mesh(n)) for i,(x,y) in b.items()}
    a[(0,0,0)] = (1-e*c,F(0))
    return a


def enclosure(n,t):
    if n < 1 or not 0 <= t < 1:
        raise ValueError("need n >= 1 and 0 <= t < 1")
    a = None
    for j in range(1,n+1):
        for b in tables(n):
            q = score(n,b,F(j,n))
            if q <= 1+F(1,n):
                continue
            D = peak(n,b)
            if q > D+F(1,n):
                a = witness(n,b,D,F(j,n))
                break
        if a is not None:
            break
    else:
        j = n+1
        a = {(1,0,0):(F(1),F(0))}
    tail = 2*(1-(1-t**n)**3)/(1-t)**3
    loss = 1+2*tail+F(3,n)
    return t*F(j-1,n)/loss, F(j,n), a


def check():
    if panel(1,F(1,3)) != 0 or enclosure(1,F(1,2)) != (F(1,64),2,{(1,0,0):(1,0)}):
        raise ArithmeticError("level 1")
    # Test rational evaluation, lattice and score away from the zero panel.
    m = mesh(2)
    b = {(1,0,0):(m,0),(0,1,1):(3,4)}
    if evaluate(b,((m,0),(0,m),(0,m)),m) != F(m-3,m):
        raise ArithmeticError("evaluation")
    if score(2,b,F(1,2)) != F(1,2)+F(5,4*m):
        raise ArithmeticError("score")
    if peak(2,{(1,0,0):(2*m,0)}) != 2:
        raise ArithmeticError("peak")
    print("PASS level 1 and level 2 component checks")
    for bits in [4,8,16,32]:
        n = 2**bits*(4*bits+6)
        print("b =",bits,"side =",n,"width <=",F(2,2**bits),
              "free coefficients =",n**3-1)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--level",type=int,help="exhaust a full grid (only 1 is practical)")
    ap.add_argument("--t",type=F,default=F(1,2))
    args = ap.parse_args()
    if args.level is None:
        check()
    else:
        print(enclosure(args.level,args.t))
