"""Exact independent integration, Crout and symmetric-square tests in Q(sqrt(6))."""
from sympy import Matrix,eye,zeros,prod,sqrt,integrate,symbols,expand,Poly,simplify,Rational as Q
t,z,m,h = symbols('t z m h')
if not __debug__:
    raise RuntimeError("Assertions required")

def positive(u):
    u = expand(u)
    b = u.coeff(sqrt(6))
    a = expand(u-b*sqrt(6))
    assert a.is_Rational and b.is_Rational
    if b >= 0:
        return a>0 or 6*b**2>a**2
    return a>0 and a**2>6*b**2

for x,bound in [([Q(1,3),1],Q(3,10)),
                ([(4-sqrt(6))/10,(4+sqrt(6))/10,1],Q(2,5))]:
    q = len(x)
    cards = [prod((t-y)/(a-y) for y in x if a!=y) for a in x]
    A = Matrix([[simplify(integrate(f,(t,0,y))) for f in cards] for y in x])
    D = A.inv().applyfunc(simplify)
    L,U = zeros(q),eye(q)
    for k in range(q):
        for i in range(k,q):
            L[i,k] = simplify(D[i,k]-(L*U)[i,k])
        for j in range(k+1,q):
            U[k,j] = simplify((D[k,j]-(L*U)[k,j])/L[k,k])
    assert (L*U-D).applyfunc(simplify)==zeros(q)
    F = L*(U-eye(q))
    p = Poly(expand((z*(L+m*eye(q))-F).det()),z)
    assert p.nth(0)==0
    y = bound**2+h
    if q==2:
        a,b = p.nth(2),p.nth(1)
        H = y*a**2-b**2
        witness = Matrix([0,1])
    else:
        a,b,c = p.nth(3),p.nth(2),p.nth(1)
        H = (a*y-c)*((a*y+c)**2-b*b*y)
        witness = Matrix([0,1,-1])
    v = (U-eye(q))*witness
    gap = simplify(v.dot(v)-bound**2*witness.dot(witness))
    assert positive(gap)
    print('q',q,'A',A,'L',L,'U',U,'target',bound,'Rayleigh gap',gap)
    print('p',p.as_expr())
    g = Poly(expand(H),h,m,extension=True)
    assert all(positive(y) for y in g.coeffs())
    print('positive coefficients',len(g.terms()),'degrees',g.degree_list())
    print(g.as_expr())
