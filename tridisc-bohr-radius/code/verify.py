"""Independent integer calculation of the auxiliary three-state upper bound."""
from math import isqrt
from fractions import Fraction as F
from collections import defaultdict
import json
from pathlib import Path

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def mul(a,b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]

def dot(a,b):
    s = (0,0)
    for u,v in zip(a,b,strict=True):
        s = add(s,mul(u,v))
    return s

def check(c):
    p,q = c['t']
    R = F(*c['radius'])
    den = 3*(q*q+p*p)
    # U=P+lambda(I-P), P=J/3. Integer numerator matrix.
    U = [[(q*q+p*p + (3*(i==j)-1)*(q*q-p*p), (3*(i==j)-1)*2*p*q)
          for j in range(3)] for i in range(3)]
    for i,row in enumerate(U):
        for j,col in enumerate(U):
            if dot(row,[(x,-y) for x,y in col]) != (den*den*(i==j),0):
                raise ArithmeticError("nonunitary")
    v = {(0,0,0): [(1,0)]*3}
    scale = 10**c['digits']
    total = F(0)
    count = 0
    for k in range(1,c['degree']+1):
        shifted = defaultdict(lambda: [(0,0)]*3)
        for index,vec in v.items():
            for i,x in enumerate(vec):
                j = list(index)
                j[i] += 1
                shifted[tuple(j)][i] = x
        v = {j:[dot(row,u) for row in U] for j,u in shifted.items()}
        lower = 0
        for u in v.values():
            x,y = add(add(u[0],u[1]),u[2])
            lower += isqrt((x*x+y*y)*scale**2)
        count += len(v)
        total += F(2*lower,3*scale*den**k)*R**k
    return count, (total-1)*scale//1

if __name__ == "__main__":
    c = json.loads(Path(__file__).with_name("certificate.json").read_text())
    count, excess = check(c)
    print(count, "nonconstant coefficients")
    print("excess lower bound",excess, "/ 10^",c['digits'])
    if excess <= 0:
        raise ArithmeticError("no violation")
    for key,val in [('degree',8),('radius',[28408556487975,10**14]),('t',[1,1])]:
        if check(dict(c,**{key:val}))[1] > 0:
            raise ArithmeticError("failed negative control")
    print("PASS including 3 negative controls")

