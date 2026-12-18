"""Floating exploration. No acceptance decision in verify.py relies on this file."""
import sys
import numpy as np
from scipy import linalg as la, special as sp, optimize
from scipy.special import eval_legendre as leg

def data(q):
    t = np.r_[sp.roots_jacobi(q-1,1,0)[0],1.]
    x = (1+t)/2
    v = leg(q-1,t)
    m = 1/(x[:,None]-x+np.eye(q))-np.eye(q)+np.diag(.5/x)
    m[-1,-1] += q*q/2
    for k in range(q-1):
        m[k,k+1:] /= m[k,k]
        m[k+1:,k+1:] -= np.outer(m[k+1:,k],m[k,k+1:])
    return np.tril(m)*v[:,None]/v, np.triu(m,1)*v[:,None]/v

def experiment(q):
    l,n = data(q)
    r = la.svdvals(n)[0]
    f = l@n
    I = np.eye(q)
    def obj(y):
        a = la.solve_triangular(l+np.exp(y)*I,f,lower=True)
        return -abs(la.eigvals(a)).max()/r
    g = np.linspace(-8,2*np.log(q)+4,57)
    v = np.array(list(map(obj,g)))
    candidates = [optimize.minimize_scalar(obj,bounds=(g[k-1],g[k+1]),method='bounded')
        for k in range(1,len(g)-1) if v[k]<=min(v[k-1],v[k+1])]
    best = min(candidates,key=lambda c:c.fun)
    k = l@l.T - f@f.T/r**2
    d,u = la.eigh((k+k.T)/2)
    root = (u[:,1:]*np.sqrt(d[1:]))@u[:,1:].T
    gap = la.eigvalsh(l+l.T+2*root)[0]
    b = la.solve_triangular(l,I,lower=True)
    old = 1/(q*la.svdvals(b)[0])
    cut = 0
    for _ in range(q):
        cut += la.norm(b,'fro')
        b = (n/r)@b
    return [q,r,np.exp(best.x),-best.fun,gap,old,1/cut]

if __name__=='__main__':
    print('q,r,mu,ratio,root_min,old_small,product_frobenius')
    for q in map(int,sys.argv[1:]):
        print(*experiment(q),sep=',',flush=True)
