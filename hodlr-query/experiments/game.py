"""Small finite versions of the covariance game. Grid mode is exhaustive and astronomical.
Actions are built without access to the unknown matrix. Each trial retains the pilot, all
side sketches and all test observations separately. The variance scorer is also used in
the independent checks. No theorem constants are assumed for the experimental sizes.
"""
from itertools import product
import numpy as np
from scipy.optimize import linprog
from algorithms import (pilot, residual, initial_cores, truncate, diagonal)
from benchmark import make, oracle, levels


def grid(n):
    """Enumerate PSD matrix pairs from a common grid of square roots.
    Definition only for replication at unlimited cost. No run reported here uses this grid.
    """
    step = 1/(1024*n**4)
    eye = np.eye(n)/(64*n**2)
    for tup in product(range(-int(2/step),int(2/step)+1),repeat=2*n*n):
        z = (np.array(tup)*step).reshape(2,n,n)
        m = z @ z.transpose(0,2,1) + eye
        if np.trace(m,axis1=1,axis2=2).sum() <= 2:
            yield m


def library(n,rng,count):
    """Practical design. Only the first isotropic and sampled covariance pairs are used."""
    yield np.array([np.eye(n),np.eye(n)])/n
    for i in range(count-1):
        z = rng.normal(size=(2,n,1+i%n))
        m = z@z.transpose(0,2,1)
        yield 1.9*m/np.trace(m,axis1=1,axis2=2).sum()+np.eye(n)/n/20


def directions(n,cores):
    for i,j,u,v in cores:
        r = u.shape[1]
        # Stack the embedded matrices u_a v_b^T in row-major coefficient order.
        t = np.zeros((r*r,n,n))
        t[:,i,j] = np.einsum('ia,jb->abij',u,v).reshape(r*r,len(u),len(v))
        yield t


def split(t,ab,L,k,rounding=True):
    """Represent each test matrix by a forward part and its transpose-query remainder."""
    a,b = ab
    x,u = np.linalg.eigh(a)
    y,v = np.linalg.eigh(b)
    x,y = np.maximum(x,0),np.maximum(y,0)
    r = round(np.sqrt(len(t)))
    w = y[None,:]/np.maximum(1e-290,x[:,None]+y[None,:])
    if rounding:
        # Intervals for these cores are known from their supports. Including the whole
        # sibling interval (via the r-dimensional trace below) only needs projected mass.
        mass = np.sum((a@t)*t+(t@b)*t)/r
        low,high = mass/(r*L), mass*L/k
        base = 1+1/np.sqrt(L)
        if mass<=0:
            w[:] = .5
        else:
            bins = np.floor(np.log(np.maximum(x,low)/low)/np.log(base))
            z = low*base**bins
            w = y[None,:]/(z[:,None]+y[None,:])
            w[x<low] = 1.
            w[x>high] = 0.
    s = u@((u.T@t@v)*w)@v.T
    return s,t-s


def covariance(action,ab):
    s,d = action
    a,b = ab
    p,q = s.reshape(len(s),-1),d.reshape(len(s),-1)
    c = (a@s).reshape(p.shape)@p.T+(d@b).reshape(q.shape)@q.T
    return (c+c.T)/2


def value(covs,k,full=False):
    ans = 0.
    for c in covs:
        r = round(np.sqrt(len(c)))
        ans += (np.trace(c) if full else np.linalg.eigvalsh(c)[-2*k*r:].sum())/r
    return ans


def solve_game(op,b,cores,k,L,p,rounds,rng,atoms,m=None,slack=1e-6):
    n = len(b)
    atoms = list(atoms)
    tests = list(directions(n,cores))
    actions = [[split(t,ab,L,k) for t in tests] for ab in atoms]
    if not tests:
        return [],[]
    # Rows are split actions. Columns are covariance hypotheses.
    cov = [[[covariance(act,ab) for act in row] for ab in atoms] for row in actions]
    costs = np.array([[value(c,k,True) for c in row] for row in cov])
    width = p if m is None else m
    est = residual(op,b,rng.normal(size=(n,width)))
    scale = 4*np.sum(est**2)/width
    if scale==0:
        return [u@truncate(u.T@b[i,j]@v,k)@v.T for i,j,u,v in cores],[]
    kept = np.arange(len(atoms))
    records = []
    for _ in range(rounds):
        if not len(kept):
            kept = np.arange(len(atoms))
        game = costs[:,kept]
        sol = linprog(np.r_[np.zeros(len(actions)),1.],
                      A_ub=np.column_stack((game.T,-np.ones(len(kept)))),
                      b_ub=np.zeros(len(kept)), A_eq=[np.r_[np.ones(len(actions)),0.]],
                      b_eq=[1.],method='highs')
        assert sol.success
        mix = np.maximum(sol.x[:-1],0)
        mix /= mix.sum()
        g,h = rng.normal(size=(2,n,width))
        y = residual(op,b,g)
        z = residual(op,b,h,True)
        sample = [y@y.T/(width*scale),z@z.T/(width*scale)]
        scores = np.zeros(len(atoms))
        observed = 0.
        for m in np.flatnonzero(mix>0):
            for l,act in enumerate(actions[m]):
                c = covariance(act,sample)
                r = round(np.sqrt(len(c)))
                w,v = np.linalg.eigh(c)
                basis = v[:,-2*k*r:]
                proj = (basis@basis.T)*mix[m]/r
                observed += np.sum(proj*c)
                for a in kept:
                    scores[a] += np.sum(proj*cov[m][a][l])
        records.append((mix,len(kept),sol.fun,observed))
        # The small demonstration uses a tighter experimental cut.
        kept = kept[2*scores[kept]+slack>=observed]
    mix = records[rng.integers(rounds)][0]
    acts = actions[rng.choice(len(actions),p=mix)]
    g,h = rng.normal(size=(2,n,p))
    x = residual(op,b,g)@g.T/p
    y = h@residual(op,b,h,True).T/p
    result = []
    for (s,d),(i,j,u,v) in zip(acts,cores):
        f = np.sum(s*x+d*y,axis=(1,2)).reshape(u.shape[1],-1)
        result.append(u@truncate(u.T@b[i,j]@v+f,k)@v.T)
    return result,[(c,val,obs) for mix,c,val,obs in records]


def demonstration():
    k,L,p = 1,3,12
    for idx,kind in enumerate(('exact','ties','coherent','balanced','gaussian','slow')):
        a = make(k,L,kind)
        op,count = oracle(a)
        rng = np.random.default_rng(87100+idx)
        b = pilot(op,k,L,4,rng)
        d,cores = initial_cores(op,b,k,L,p,rng)
        results,log = solve_game(op,b,cores,k,L,p,4,rng,library(len(b),rng,14))
        for (i,j,u,v),block in zip(cores,results):
            d[i,j] = block
        d = diagonal(op,d,2*k,p,rng)
        e = np.sqrt(sum(levels(a,k,L,d)))
        opt = np.sqrt(sum(levels(a,k,L)))
        assert e>=opt-1e-10
        print(kind,count.total(),f'{opt:.8g}',f'{e:.8g}',len(cores),
              [(c,round(val,4),round(float(obs),4)) for c,val,obs in log])


def finite_grid_solver(op,k,L,r0,base_s,base_t,colors,refresh_per_level,leaf_width,
                       p,m,atoms=None,seed=1234):
    """Research reference implementation with parameters supplied explicitly.
    With atoms=None the full grid is astronomical. Budgets >= n fall back to basis queries.
    Reduced budget settings carry no theorem guarantee in floating point.
    """
    from algorithms import project,query,step,refresh
    n = k<<L
    assert k<=r0<=k*L and min(p,m,base_s,base_t,refresh_per_level,leaf_width)>0
    rounds = int(np.ceil(np.log2(2*r0/k)))
    def cost(h):
        if h==1:
            return 2*(base_s+base_t)
        return (cost(h//2)+cost(h-h//2)
                +4*colors*(colors-1)*refresh_per_level*h)
    cap = cost(L-1)+leaf_width+7*p+(2*rounds+1)*m
    if cap>=n:
        return project(query(op,np.eye(n)),k,L)
    rng = np.random.default_rng(seed)
    b = np.zeros((n,n))
    def visit(i,j):
        if i==j:
            patch,_,_ = step(op,b,i,k,base_s,base_t,1,rng)
            b[:] += patch
        else:
            mid = (i+j)//2
            visit(i,mid)
            visit(mid+1,j)
            refresh(op,b,i,j,k,refresh_per_level,rng,colors)
    visit(1,L-1)
    b = diagonal(op,b,2*k,leaf_width,rng)
    out,cores = initial_cores(op,b,k,L,p,rng)
    # Revert the cores larger than r0 to [D]_k (already in out).
    cores = [c for c in cores if c[2].shape[1]<=r0]
    if cores:
        fit,_ = solve_game(op,b,cores,k,L,p,rounds,rng,grid(n) if atoms is None else atoms,
                           m=m,slack=1.)
        for (i,j,u,v),block in zip(cores,fit):
            out[i,j] = block
    leaf = diagonal(op,b.copy(),2*k,p,rng)
    for z in range(0,n,2*k):
        i = slice(z,z+2*k)
        out[i,i] = leaf[i,i]
    return out

if __name__=='__main__':
    demonstration()
    a = make(1,3,'ties')
    op,c = oracle(a)
    b = finite_grid_solver(op,1,3,2,20,2000,128,64,8,100,100)
    assert c.total()==len(a) and abs(sum(levels(a,1,3,b))-sum(levels(a,1,3)))<1e-10
    print('finite-grid solver cap verified',c.total())
