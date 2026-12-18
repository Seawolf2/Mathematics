"""Exact checks for the supplementary lower estimate and bidisc comparison."""
from fractions import Fraction as F
from math import isqrt

def shell_bound():
    r = F(270082958595,10**12)
    s, m = 10**35, 40
    a = sum(F(isqrt(s*s*((k+1)*(k+2)//2-2))+1,s)*r**k
            for k in range(1,m+1))
    tail = r**(m+1)*((m+3)/(1-r)+r/(1-r)**2)
    slack = 1-2*(a+tail)
    if slack <= 0:
        raise ArithmeticError('insufficient slack')
    print("tridisc lower",r,"slack >", (slack*s)//1, "/",s)

def bidisc():
    # Direct division of (E D - N)/(E D + N), N and D from jiuxun9x.
    p,q = 35589544544644027,10**17
    E,S = 10**30,10**65
    R = F(3028252794909875948219,10**22)
    d,c,s = q*q+p*p,q*q-p*p,2*p*q
    Q = (E+1)*d
    def mul(u,v): return u[0]*v[0]-u[1]*v[1], u[0]*v[1]+u[1]*v[0]
    a = {}
    majorant = F(0)
    for k in range(53):
        block = 0
        for j in range(k+1):
            l = k-j
            x,y = { (0,0):((E-1)*d,0),(1,0):(-E*c,-s),
                    (0,1):(-E*c,-s),(1,1):((E+1)*d,0) }.get((j,l),(0,0))
            x,y = x*Q**k,y*Q**k
            for u,v,B in [(1,0,(-E*c,s)),(0,1,(-E*c,s)),(1,1,((E-1)*d,0))]:
                if u<=j and v<=l:
                    h,g = mul(B,a[j-u,l-v])
                    x -= h*Q**(u+v-1)
                    y -= g*Q**(u+v-1)
            a[j,l] = x,y
            block += isqrt((x*x+y*y)*S*S)//Q**(k+1)
        majorant += F(block,S)*R**k
    if majorant <= 1:
        raise ArithmeticError('bidisc replay failed')
    print('bidisc Schur replay',len(a),'coefficients, excess >=',(majorant-1)*S//1,'/',S)

if __name__ == '__main__':
    shell_bound()
    bidisc()
