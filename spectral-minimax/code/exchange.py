"""Exact tests of the exchange counts, frame interpretation and dyadic step."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
rng = Random(20260914)

def mat(n,m):
    return [[F(rng.randrange(-6,7)) for _ in range(m)] for _ in range(n)]

def eliminate(a):
    n=len(a)
    b=[row+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    det=F(1)
    for j in range(n):
        i=next((i for i in range(j,n) if b[i][j]),None)
        if i is None:
            return F(0),None
        if i!=j:
            b[i],b[j]=b[j],b[i]
            det=-det
        x=b[j][j]
        det*=x
        b[j]=[v/x for v in b[j]]
        for i in range(n):
            if i!=j:
                b[i]=[u-b[i][j]*v for u,v in zip(b[i],b[j])]
    return det,[row[n:] for row in b]

def test(n,m):
    s=set(range(n))
    a=mat(n,m)
    p={}
    cost={}
    for b in combinations(range(n),m):
        d,inv=eliminate([a[i] for i in b])
        I=frozenset(b)
        p[I]=d*d
        if d:
            # ||A A_I^{-1}||_F^2 is invariant under a change of column basis.
            cost[I]=sum(sum(u*v for u,v in zip(row,col))**2
                        for row in a for col in zip(*inv))
    assert cost
    for I in cost:
        total=sum(p[(I-{i})|{j}] for i in I for j in (s-I)|{i})
        assert total==p[I]*cost[I]
    k=n-m
    second=sum(x*x for x in p.values())
    assert 3*sum(cost[I]*p[I]**2 for I in cost) <= (2*m*k+3*m+min(k,m))*second
    return len(cost),len(p)

def zinverse(a,m):
    # Reciprocal of the *smallest* inverse trace.
    def val(b):
        _,q=eliminate([[a[i][j] for i in b] for j in b])
        return 1/sum(q[i][i] for i in range(m))
    return max(map(val,combinations(range(len(a)),m)))

def lift(n,m,odd):
    # Dense rational SPD core. Next block is diagonal, with all values <= rho.
    b=mat(n,n)
    a=[[sum(x*y for x,y in zip(r,s))+int(i==j) for j,s in enumerate(b)]
       for i,r in enumerate(b)]
    rho=F(1,7)
    h=[[ (a[i%n][j%n]+(rho/(i%n+1) if i%n==j%n else 0)*
          (1 if i//n==j//n else -1))/2 for j in range(2*n)] for i in range(2*n)]
    if odd:
        h=[r+[F(0)] for r in h]+[[F(0)]*(2*n)+[rho/3]]
    assert zinverse(h,m)<=zinverse(a,m)/2+rho

valid=allsets=0
for n in range(4,10):
    for m in range(2,n-1):
        for _ in range(3):
            a,b=test(n,m)
            valid+=a
            allsets+=b
print('exact basis costs:',valid,'of',allsets,'(singular sets skipped only in inversion)')
cases=0
for n in range(2,7):
    for m in range(1,min(4,n)+1):
        for odd in [False,True]:
            lift(n,m,odd)
            cases+=1
print('exact dyadic tests:',cases)
