"""Dense research implementations. The only input interface is op(vector, transpose).
Experimental widths, SVD cutoffs and number of optimization steps are explicit.
"""
from math import ceil
import numpy as np

def blocks(n, level):
    m = n >> level
    for lo in range(0, n, 2*m):
        a, b = slice(lo, lo+m), slice(lo+m, lo+2*m)
        yield a, b
        yield b, a


def truncate(a, k):
    if min(a.shape) <= k:
        return a.copy()
    u, s, t = np.linalg.svd(a, full_matrices=False)
    return (u[:, :k]*s[:k]) @ t[:k]


def project(a, k, L):
    b = a.copy()
    for level in range(1, L):
        for i, j in blocks(len(a), level):
            b[i, j] = truncate(a[i, j], k)
    return b


def query(op, x, transpose=False):
    return np.column_stack([op(v, transpose) for v in x.T])


def residual(op, b, x, transpose=False):
    return query(op, x, transpose) - (b.T if transpose else b) @ x


def basis(y):
    u, d, _ = np.linalg.svd(y, full_matrices=False)
    return u[:, d > (d[0]*1e-12)] if len(d) else u


def packed(op, b, frames, trans, buckets, rng):
    """Pack disjoint supports and return target slices of the corresponding answers."""
    n, p = len(b), max(f.shape[1] for i,j,f in frames)
    picks = rng.integers(buckets, size=len(frames))
    result = [None] * len(frames)
    for t in np.unique(picks):
        ids = np.flatnonzero(picks == t)
        x = np.zeros((n, p))
        for z in ids:
            i, j, f = frames[z]
            x[i if trans else j, :f.shape[1]] = f
        y = residual(op, b, x, trans) if p else x
        for z in ids:
            i, j, f = frames[z]
            result[z] = y[j if trans else i, :f.shape[1]]
    return result


def step(op, b, level, k, s, t, buckets, rng, rsvd=False):
    """Both orientations see the same b. t and s are per orientation."""
    n = len(b)
    m = n >> level
    patch = np.zeros_like(b)
    spaces = {}
    energy = 0.
    for bit in range(2):
        ij = list(blocks(n, level))[bit::2]
        right = [(i,j,rng.normal(size=(m,s))) for i,j in ij]
        samples = packed(op,b,right,False,buckets,rng)
        energy += sum(np.sum(y*y)/s for y in samples)
        qs = [basis(y) for y in samples]
        left = [(i,j,q if rsvd else rng.normal(size=(m,t))) for (i,j),q in zip(ij,qs)]
        ys = packed(op,b,left,True,buckets,rng)
        for (i,j,f),q,y in zip(left,qs,ys):
            spaces[i.start, j.start, m] = q
            c = y.T if rsvd else np.linalg.pinv(f.T @ q, rcond=1e-12) @ y.T
            patch[i,j] = q @ truncate(c,k)
    return patch, spaces, energy


def diagonal(op,b,m,p,rng,trans=False,signs=False):
    n = len(b)
    x = rng.normal(size=(n,p))
    if signs:
        x = np.repeat(rng.choice([-1.,1.], size=n//m),m)[:,None]*np.tile(np.eye(m),(n//m,1))
    y = residual(op,b,x,trans)
    for z in range(0,n,m):
        i = slice(z,z+m)
        d = y[i] @ np.linalg.pinv(x[i],rcond=1e-12)
        b[i,i] += d.T if trans else d
    return b


def shared(op,b,spaces,k,L,p,rng):
    """One shared regression per distinct column design, followed by proper truncation."""
    n, m = len(b), 2*k
    x = rng.normal(size=(n,p))
    y = query(op,x,True)
    out = np.zeros_like(b)
    for z in range(0,n,m):
        j = slice(z,z+m)
        cols = [np.eye(n)[:,j]]
        for (start,lo,width),q in spaces.items():
            if lo <= z < lo+width:
                u = np.zeros((n,q.shape[1]))
                u[start:start+width,:] = q
                cols.append(u)
        u = np.column_stack(cols)
        out[:,j] = u @ np.linalg.lstsq(x.T @ u, y[j].T, rcond=1e-12)[0]
    return project(out,k,L)


def peel(op,k,L,s,rng,mode):
    n = k << L
    b = np.zeros((n,n))
    spaces = {}
    prev = 0.
    final = mode in ('shared','holden','adaptive')
    for level in range(1,L+1-int(final)):
        buckets = {'perforated':2, 'holden':L-1}.get(mode,1)
        w = s
        if mode == 'adaptive':
            # Independent pilot for this decision, with a deterministic upper limit.
            m = n >> level
            x = np.zeros((n,2))
            for i,j in list(blocks(n,level))[::2]:
                x[j] = rng.normal(size=(m,2))
            y = residual(op,b,x)
            energy = sum(np.sum(y[i]**2) for i,j in list(blocks(n,level))[::2])
            w = 2*s if energy > .75*prev else s
            prev = energy
        update,new,_ = step(op,b,level,k,w,2*w+2,buckets,rng,mode=='rsvd')
        b += update
        spaces.update(new)
    if final:
        return shared(op,b,spaces,k,L,2*k+(L-1)*s*(2 if mode=='adaptive' else 1)+s+2,rng)
    return diagonal(op,b,k,2*s+2,rng,trans=True,signs=mode=='rsvd')


def shells(y):
    u = np.linalg.svd(y,full_matrices=False)[0]
    for d in range(u.shape[1].bit_length()):
        yield u[:,(1 << d)-1:(2 << d)-1]


def bilateral(y,z,f,g):
    """Independent basis sketches y,z and matched block sample means f,g.
    Each shell is paired with the opposite prefix. Tail-tail is discarded.
    """
    left, right = list(shells(y)), list(shells(z))
    a = np.zeros_like(f)
    for i,u in enumerate(left):
        v = np.column_stack(right[:i+1])
        a += u @ (u.T @ f @ v) @ v.T
    for j,v in enumerate(right):
        if j:
            u = np.column_stack(left[:j])
            a += u @ (u.T @ g @ v) @ v.T
    return a


def pair_sketch(op,b,rows,cols,p,rng):
    n = len(b)
    x = np.zeros((n,2*p))
    z = np.zeros_like(x)
    x[cols] = rng.normal(size=(np.count_nonzero(cols),2*p))
    z[rows] = rng.normal(size=(np.count_nonzero(rows),2*p))
    a = residual(op,b,x)
    c = residual(op,b,z,True)
    return a[:,:p],c[:,:p],(a[:,p:]@x[:,p:].T)/p,(z[:,p:]@c[:,p:].T)/p


def refresh(op,b,lo,hi,k,s,rng,colors=2):
    n = len(b)
    m = n >> hi
    tags = np.repeat(rng.integers(colors,size=n//m),m)
    tmp = b.copy()
    p = s*(hi-lo+1)
    for a in range(colors):
        for c in range(colors):
            if c == a or not np.any(tags==a) or not np.any(tags==c):
                continue
            y,z,f,g = pair_sketch(op,b,tags==a,tags==c,p,rng)
            for level in range(lo,hi+1):
                for i,j in blocks(n,level):
                    r = np.flatnonzero(tags[i]==a)+i.start
                    t = np.flatnonzero(tags[j]==c)+j.start
                    if len(r) and len(t):
                        ix = np.ix_(r,t)
                        tmp[ix] += bilateral(y[r],z[t],f[ix],g[ix])
    for level in range(lo,hi+1):
        for i,j in blocks(n,level):
            b[i,j] = truncate(tmp[i,j],k)


def pilot(op,k,L,s,rng,colors=2):
    n = k << L
    b = np.zeros((n,n))
    def solve(lo,hi):
        if lo==hi:
            patch,_,_ = step(op,b,lo,k,s,2*s+2,1,rng)
            b[:] += patch
            return
        mid = (lo+hi)//2
        solve(lo,mid)
        solve(mid+1,hi)
        refresh(op,b,lo,hi,k,s,rng,colors)
    solve(1,L-1)
    return diagonal(op,b,2*k,2*s+2,rng)


def initial_cores(op,b,k,L,p,rng):
    """Make the bilateral approximation, with a core only at potentially tied cutoffs."""
    n = len(b)
    full = np.ones(n,dtype=bool)
    y,z,f,g = pair_sketch(op,b,full,full,p,rng)
    out = b.copy()
    cores = []
    for level in range(1,L):
        for i,j in blocks(n,level):
            d = b[i,j]+bilateral(y[i],z[j],f[i,j],g[i,j])
            u,t,v = np.linalg.svd(d,full_matrices=False)
            r = np.count_nonzero(t >= t[k-1]/2)
            if r <= k*L:
                cores.append((i,j,u[:,:r],v[:r].T))
            out[i,j] = (u[:,:k]*t[:k])@v[:k]
    return out,cores


def refine(op,b,k,L,p,rng):
    """Practical equal split of residual coefficients. No minimax optimization here."""
    out,cores = initial_cores(op,b,k,L,p,rng)
    n = len(b)
    x,z = rng.normal(size=(2,n,p))
    f = residual(op,b,x) @ x.T/p
    g = z @ residual(op,b,z,True).T/p
    for i,j,u,v in cores:
        d = b[i,j]+(f[i,j]+g[i,j])/2
        out[i,j] = u @ truncate(u.T@d@v,k) @ v.T
    return diagonal(op,out,2*k,p,rng)


def global_fit(op,k,L,p,rng,steps=18):
    """Projected gradient with fixed dense left/right data and no pilot."""
    n = k << L
    x,z = rng.normal(size=(2,n,p))
    f = query(op,x)
    g = query(op,z,True)
    rate = 1/(np.linalg.norm(x,2)**2 + np.linalg.norm(z,2)**2)
    b = np.zeros((n,n))
    for _ in range(steps):
        b = project(b+rate*((f-b@x)@x.T + z@(g.T-z.T@b)),k,L)
    return b


METHODS = ('rsvd','gn','perforated','holden','shared','adaptive','global','pilot',
           'refine','holden_cap','exact')


def recover(op,k,L,eps,rng,mode):
    n = k << L
    s = k+1+ceil(k/(4*eps))
    if mode == 'holden_cap':
        # Integer parameters in Holden, two-stage section. No matrix data used by this test.
        from fractions import Fraction
        e = Fraction(eps)/500
        h = L-1
        w = k+1+ceil(k/e)
        t = 1001*w+1
        p = 2*k+w*h+1+ceil(max(100*k*h/e**2,(6*w*h+2*k)/e))
        if 2*h*h*(w+t)+p < n:
            b = np.zeros((n,n))
            spaces = {}
            for ell in range(1,L):
                patch,new,_ = step(op,b,ell,k,w,t,h,rng)
                b += patch
                spaces.update(new)
            return shared(op,b,spaces,k,L,p,rng)
        mode = 'exact'
    if mode == 'exact':
        return project(query(op,np.eye(n)),k,L)
    if mode == 'global':
        return global_fit(op,k,L,s*L,rng)
    if mode in ('pilot','refine'):
        b = pilot(op,k,L,s,rng)
        return b if mode=='pilot' else refine(op,b,k,L,max(2*s+2,s*L),rng)
    if mode not in METHODS:
        raise ValueError(mode)
    return peel(op,k,L,s,rng,mode)
