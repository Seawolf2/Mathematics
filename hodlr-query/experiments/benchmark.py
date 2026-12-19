"""Fixed-input experiments. Only this file (the evaluator) sees dense inputs."""
import argparse
import csv
import json
import platform
from collections import Counter
from pathlib import Path
from statistics import median
import numpy as np
from algorithms import blocks, METHODS, recover

KINDS = ('exact','rapid','slow','gaussian','coherent','deficient','coarse',
         'balanced','ill','fine','ties')
SEED = 20261218

def make(k,L,kind):
    n = k << L
    rng = np.random.default_rng([SEED,k,L,KINDS.index(kind)])
    a = np.zeros((n,n))
    for m in range(0,n,2*k):
        a[m:m+2*k,m:m+2*k] = rng.normal(size=(2*k,2*k))
    for level in range(1,L):
        d = n >> level
        for i,j in blocks(n,level):
            u,v = [np.linalg.qr(rng.normal(size=(d,d)))[0] for _ in range(2)]
            t = np.zeros(d)
            t[:k] = 2.
            if kind=='rapid':
                t = 0.35**np.arange(d)
            if kind=='slow':
                t = (1+np.arange(d))**(-.55)
            if kind=='ties':
                t[:2*k] = 1
                t[:k] += .015
            if kind in ('balanced','coarse','fine') and (
                    kind=='balanced' or level==(1 if kind=='coarse' else L-1)):
                t[k:] = 1/np.sqrt((d-k)*(1 << level))
            if kind=='deficient':
                t[k-1:] = np.geomspace(1e-7,1e-10,d-k+1)
            if kind=='ill':
                t[:k] = np.geomspace(1e6,1,k)
                t[k:] = .03
            a[i,j] = (u*t)@v.T
    if kind=='gaussian':
        a += .1*rng.normal(size=a.shape)/np.sqrt(n)
    if kind=='coherent':
        # Constant sibling directions recur in every node. The large root perturbation
        # also has a second pattern, to survive truncation when k=1.
        for level in range(1,L):
            for i,j in blocks(n,level):
                a[i,j] += 2/(i.stop-i.start)
        u = (-1.)**np.arange(n//2)
        a[:n//2,n//2:] += 10*np.outer(u,u)/n
    return a


def oracle(a):
    count = Counter()
    def op(v,trans=False):
        assert v.shape == (len(a),) and np.isfinite(v).all()
        count['transpose' if trans else 'forward'] += 1
        return (a.T if trans else a) @ v
    return op,count


def levels(a,k,L,b=None):
    """Independent recursive evaluator, with one last bin for unrestricted 2k leaves."""
    scores = np.zeros(L)
    def visit(z,m,d):
        if m==2*k:
            if b is not None:
                i = slice(z,z+m)
                scores[d] += np.sum((a[i,i]-b[i,i])**2)
            return
        l,r = slice(z,z+m//2),slice(z+m//2,z+m)
        for i,j in [(l,r),(r,l)]:
            if b is None:
                t = np.linalg.svd(a[i,j],compute_uv=False)
                scores[d] += t[k:] @ t[k:]
            else:
                t = np.linalg.svd(b[i,j],compute_uv=False)
                assert t[k] <= 2e-9*max(1,t[0])
                scores[d] += np.sum((a[i,j]-b[i,j])**2)
        visit(z,m//2,d+1)
        visit(z+m//2,m//2,d+1)
    visit(0,len(a),0)
    return scores


def run(out,trials=8,small=False):
    out.mkdir(parents=True,exist_ok=True)
    rows = []
    settings = [(1,4)] if small else [(1,4),(1,6),(2,5),(3,4)]
    for k,L in settings:
        for kind in KINDS:
            a = make(k,L,kind)
            scale = np.linalg.norm(a)
            baseline = levels(a,k,L)
            opt = 0 if kind=='exact' else np.sqrt(sum(baseline))
            for eps in [.1,.35]:
                for method in METHODS:
                    for trial in range(trials if method not in ('exact','holden_cap') else 1):
                        rng = np.random.default_rng([SEED,k,L,KINDS.index(kind),int(eps*100),
                                                     METHODS.index(method),trial])
                        op,count = oracle(a)
                        b = recover(op,k,L,eps,rng,method)
                        e = levels(a,k,L,b)
                        error = np.linalg.norm(a-b)
                        assert np.isfinite(b).all() and abs(error-np.sqrt(sum(e))) <= 1e-9*max(scale,error)
                        tol = 2e-10*max(1,scale)
                        if method in ('exact','holden_cap'):
                            assert count.total()==len(a) and abs(error-opt)<=tol
                        assert error+tol>=opt
                        rows.append(dict(k=k,L=L,n=len(a),kind=kind,eps=eps,method=method,
                            trial=trial,forward=count['forward'],transpose=count['transpose'],
                            q=count.total(),opt=opt,error=error,relative=error/scale,
                            ratio=error/opt if opt else '',failure=int(error>(1+eps)*opt+tol),
                            tolerance=tol,excess_by_level=json.dumps(list(e-baseline))))
    with (out/'runs.csv').open('w',newline='') as f:
        w = csv.DictWriter(f,list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
    print('python',platform.python_version(),'numpy',np.__version__,'trials',len(rows))
    for m in METHODS:
        v = [r for r in rows if r['method']==m]
        print(m,len(v),sum(r['failure'] for r in v),median(r['q'] for r in v),
              round(median(r['ratio'] for r in v if r['ratio']!=''),5),
              sum(r['failure'] for r in v if r['kind']=='exact'))

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=Path('data'))
    p.add_argument('--trials',type=int,default=8)
    p.add_argument('--small',action='store_true')
    args = p.parse_args()
    run(args.out,args.trials,args.small)
