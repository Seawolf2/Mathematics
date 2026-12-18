"""Independent moment construction with Arb, then approximate high-precision spectra."""
import csv
from flint import arb,arb_mat as Mat,ctx
from verify import eye

def construct(q):
    # Roots by polynomial isolation, independent of SciPy and the Newton iteration.
    from flint import fmpz_poly
    from math import comb
    a = fmpz_poly([(-1)**(q-1-i)*comb(q-1,i)*comb(q+i,i) for i in range(q)])
    roots = a.complex_roots()
    x = sorted([v.real for v,m in roots],key=float)+[arb(1)]
    assert len(x)==q and all(m==1 and v.imag.contains(0) for v,m in roots)
    # A V = W, integrating each monomial.
    V = Mat([[t**i for i in range(q)] for t in x])
    W = Mat([[t**(i+1)/(i+1) for i in range(q)] for t in x])
    A = W*V.inv()
    D = A.inv()
    L,U = Mat(q,q),eye(q)
    for i in range(q):
        for j in range(q):
            e = D[i,j]-sum(L[i,k]*U[k,j] for k in range(min(i,j)))
            if j<=i:
                L[i,j] = e
            else:
                U[i,j] = e/L[i,i]
    return L,U-eye(q)

def test(q,mu):
    ctx.prec = 24*q+512
    l,n = construct(q)
    g = n*n.transpose()
    t = (l+eye(q)*arb(mu)).solve(l*n)
    assert all(e.is_finite() and e.rad()<arb('1e-48') for e in g.entries()+t.entries())
    ctx.prec = 160
    def rho(m):
        return max([abs(z) for z in m.mid().eig(algorithm='approx')],key=float)
    r = rho(g).sqrt()
    print(q,mu,r.str(24), (rho(t)/r).str(24),flush=True)

if __name__=='__main__':
    for row in csv.DictReader(open('logs/search.csv')):
        q = int(row['q'])
        if q in [3,8,32,64,96,128] or 65<=q<=79:
            test(q,row['mu'])
