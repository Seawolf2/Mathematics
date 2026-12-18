"""Floating diagnostics for bulk estimates. Everything here is exploratory."""
import numpy as np
from scipy.special import roots_jacobi, eval_legendre
from scipy.linalg import solve_triangular
from search import data
print('q,min_s_over_sqrtq,max_p_ratio,bulk_displacement_over_sqrtq,norm_test_loss_sqrtq')
for q in (16,32,64,128,256,512,1024):
    t = np.r_[roots_jacobi(q-1,1,0)[0],1.]
    x = (1+t)/2
    v = eval_legendre(q-1,t)
    l,n = data(q)
    p = -n*v/v[:,None]
    s = solve_triangular((np.eye(q)-p).T,np.ones(q),lower=True)
    bulk = np.where((x>.25)&(x<.75))[0]
    f = np.maximum(0,1-4*abs(x-.5))
    d = p@x-x
    d[-1] = 0
    assert np.allclose(s@d,np.sum(1-x))
    assert np.allclose(s[:-1]**2,2*x[:-1]*l.diagonal()[:-1])
    print(q,min(s[bulk])/q**.5,max(max(p[:j,j+1]/p[:j,j]) for j in bulk),
          sum(d[bulk])/q**.5,q**.5*(1-((v*f)@(v*(p@f)))/sum((v*f)**2)),sep=',')
