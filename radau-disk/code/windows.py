"""Numerical diagnostics of the endpoint refinements in Section 5."""
import numpy as np
from scipy import linalg as la
from search import data

def alpha(h):
    return max(0., -la.eigvalsh((h+h.T)/2)[0])

print('q,old_small,eta_small,product_small,signed_small,signed_large,product_large,old_large')
for q in [2,3,4,8,16,32,64,128,256]:
    l,n = data(q)
    g = n/la.svdvals(n)[0]
    b = la.solve_triangular(l,np.eye(q),lower=True)
    u,v = np.eye(q),b
    eta = total = 0.
    for _ in range(q):
        eta += la.svdvals(u)[0]
        total += la.svdvals(v)[0]
        u,v = g@u,g@v
    bn,ln = la.svdvals(b)[0],la.svdvals(l)[0]
    print(q,1/(q*bn),1/(eta*bn),1/total,1/(total-bn+alpha(b)),
          2*alpha(l),la.svdvals(l@g)[0]+ln,2*ln,sep=',')
