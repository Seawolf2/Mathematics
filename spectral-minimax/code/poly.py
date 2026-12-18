"""Sparse integer polynomials in the four gaps and p."""
class P(dict):
    def __add__(self,t):
        out = P(self)
        if isinstance(t,int): t=P({'':t})
        for k,v in t.items(): out[k]=out.get(k,0)+v
        return out
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,t):return self+(-t)
    def __rsub__(self,t):return (-self)+t
    def __mul__(self,t):
        if isinstance(t,int): t=P({'':t})
        out=P()
        for k,v in self.items():
            for j,w in t.items():
                key=''.join(sorted(k+j))
                out[key]=out.get(key,0)+v*w
        return out
    __rmul__=__mul__

u,v,w,z,p=[P({s:1}) for s in 'uvwzp']
a,b,c,d=u+v+w+z,v+w+z,w+z,z
T=a+b+c+d
E=a*(b+c+d)+b*(c+d)+c*d
H=p*E
D=a*T-H
forms=[D,a*H-d*D,H*(c+d)-c*d*T,(H-c*T)*((b+d)*D-a*H)+H*c*D,
       (a-c)*a*H+(c*(b+d)-(1-2*p)*E)*D,a*b+c*d-(1-2*p)*E]

def coeff(poly):
    for k in sorted(set(k.lstrip('p') for k in poly)):
        x,y,q=(poly.get('p'*i+k,0) for i in range(3))
        yield k,x-q,y+3*q,q
if __name__=='__main__':
    for i,f in enumerate(forms):
        terms=list(coeff(f))
        print(i,len(terms),[(k,x,y) for k,x,y,_ in terms if x+y*0.38196601125 < -1e-8])
