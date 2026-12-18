"""Exploratory floating-point search, independent of the radius theorem."""
import numpy as np
from scipy.optimize import minimize, minimize_scalar, brentq

def sums(U, v, N):
    p = v.reshape(1,1,3)
    out = []
    for n in range(1,N+1):
        q = np.zeros((n+1,n+1,3),complex)
        q[1:,:-1,0] = p[:,:,0]
        q[:-1,1:,1] = p[:,:,1]
        q[:-1,:-1,2] = p[:,:,2]
        p = q @ U.T
        out.append(2*np.sum(np.abs(p @ v.conj())))
    return np.array(out)

def root(U,v,N):
    b = sums(U,v,N)
    return brentq(lambda r: b @ (r**np.arange(1,N+1))-1,0,0.8,xtol=1e-15)

def symmetric(t):
    v = np.ones(3)/np.sqrt(3)
    P = np.outer(v,v)
    return P + (1+1j*t)/(1-1j*t)*(np.eye(3)-P), v

def free(x):
    v = np.array([1.,*x[:2]])
    v /= np.linalg.norm(v)
    A = np.diag(x[2:5]).astype(complex)
    A[np.triu_indices(3,1)] = x[5:8] + 1j*x[8:]
    A += np.triu(A,1).conj().T
    return np.linalg.solve(np.eye(3)-1j*A,np.eye(3)+1j*A),v

if __name__ == '__main__':
    for n in [4,8,16,32]:
        opt = minimize_scalar(lambda t: root(*symmetric(t),n),
                  method='bounded',bounds=(0.,5.),options={'xatol':1e-11})
        print('symmetric', n, opt.x, opt.fun,flush=True)
    rng = np.random.default_rng(788)
    for j in range(6):
        opt = minimize(lambda x: root(*free(x),10),rng.normal(size=11),
                       method='BFGS',options={'gtol':1e-7,'maxiter':170})
        U,v = free(opt.x)
        print('general', j, root(U,v,24),np.abs(v),np.round(np.abs(U),5),flush=True)

