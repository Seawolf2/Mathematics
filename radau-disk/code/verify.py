"""Proof checks. Every decision uses Arb enclosures. Run without -O."""
import sys
from math import prod
from flint import arb, arb_mat as Mat, ctx
import numpy as np
import scipy.linalg as la
from scipy.special import roots_jacobi

if not __debug__:
    raise RuntimeError("Python assertions are required")

def eye(n):
    m = Mat(n, n)
    for i in range(n):
        m[i, i] = 1
    return m

def nodes(q):
    # Newton only proposes intervals. Verify signs by the Legendre recurrence.
    def pair(x):
        a,b = arb(1),x
        for k in range(2,q+1):
            a,b = b, ((2*k-1)*x*b-(k-1)*a)/k
        return a,b
    out = []
    gap = arb(2)**(-max(160,2*q+60))
    for t in roots_jacobi(q-1,1,0)[0]:
        x = arb(float(t))
        for _ in range(7):
            a,b = pair(x)
            x = (x-(b-a)*(1+x)/(q*(a+b))).mid()
        a,b = pair(x-gap)
        c,d = pair(x+gap)
        assert (a-b)*(c-d)<0
        y = (1+x+arb(0,gap))/2
        assert (out[-1] if out else arb(0))<y<1
        out.append(y)
    return out+[arb(1)]

def factors(q):
    x = nodes(q)
    v = [a*prod(a-b for j,b in enumerate(x) if i!=j) for i,a in enumerate(x)]
    d = [[v[i]/(v[j]*(a-b)) if i!=j else 1/(2*a) for j,b in enumerate(x)] for i,a in enumerate(x)]
    d[-1][-1] += arb(q*q)/2
    n = Mat(q,q)
    for i,row in enumerate(d):
        assert row[i]>0
        for j in range(i+1,q):
            n[i,j] = row[j]/row[i]
        for k in range(i+1,q):
            m = d[k][i]/row[i]
            for j in range(i+1,q):
                d[k][j] -= m*row[j]
        for j in range(i+1,q):
            row[j] = 0
    return Mat(d),n

def floating(a):
    return np.array([[float(z) for z in row] for row in a.tolist()])

def exact(a):
    return Mat(a.tolist())

def positive(a):
    # A strict row dominance check after a real congruence.
    # Positive definiteness of F A F^T also implies nonsingularity of F.
    m = floating(a)
    f = exact(la.solve_triangular(la.cholesky((m+m.T)/2,lower=True),np.eye(len(m)),lower=True))
    rows = (f*a*f.transpose()).tolist()
    for i,row in enumerate(rows):
        assert row[i] > sum(abs(z) for j,z in enumerate(row) if j!=i)

def verify(q,witness=None):
    assert q>=2
    ctx.prec = max(384,4*q+160)
    l,n = factors(q)
    I = eye(q)
    g = n*n.transpose()
    # Collatz bounds for the nonzero leading block of |NN^T|.
    # Verify its sign structure independently, without the sign theorem.
    a = Mat([[abs(g[i,j]) for j in range(q-1)] for i in range(q-1)])
    for i in range(q-1):
        for j in range(q-1):
            assert (-1)**(i+j)*g[i,j]>0
    vals,U = la.eigh(floating(a))
    w = exact(abs(U[:,[-1]]))
    w = (eye(q-1)*arb(float(vals[-1]+1e-10))-a).solve(w)
    for _ in range(2):
        w = (w/w[0,0]).mid()
        w = (eye(q-1)*((a*w)[0,0]+arb('1e-35')).mid()-a).solve(w)
    w = (w/w[0,0]).mid()
    aw = a*w
    bounds = []
    for i in range(q-1):
        assert w[i,0]>0
        bounds.append(aw[i,0]/w[i,0])
    rr = bounds[0]
    for b in bounds[1:]:
        rr = rr.union(b)
    assert 0<rr<1
    k = l*(I-g/rr)*l.transpose()
    # Untrusted floating proposal for the symmetric witness.
    m = floating(k)
    if witness is None:
        d,u = la.eigh((m+m.T)/2)
        z = exact(u[:,1:]*(.85**.5*d[1:]**(-.75)))
    else:
        z = exact(witness(m))
    x = z*z.transpose()
    r = x*k
    positive(I-r.transpose()*k*r)
    positive(l+l.transpose()+2*k*r)
    return rr.sqrt()

if __name__ == '__main__':
    for q in map(int,sys.argv[1:]):
        print(q,verify(q).str(14),'PASS',flush=True)
