"""Structural checks and stress tests. No Monte Carlo check certifies a uniform bound."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from statistics import median
import argparse
import csv
import json
import numpy as np
from algorithms import bilateral, truncate
from benchmark import make, KINDS, METHODS
from game import split, covariance

def check_csv(path):
    # Independently partition by the most significant differing bit of row/column.
    with path.open() as stream:
        rows = list(csv.DictReader(stream))
    expected = defaultdict(list)
    seen = set()
    opt = {}
    for row in rows:
        k,L,n = [int(row[x]) for x in ('k','L','n')]
        kind,method,eps = row['kind'],row['method'],float(row['eps'])
        assert method in METHODS and kind in KINDS and n==k<<L
        key = (k,L,kind)
        if key not in opt:
            a = make(*key)
            sq = 0.
            for d in range(1,L):
                size = k<<d
                for pos in range(n//size):
                    i = slice(pos*size,(pos+1)*size)
                    j = slice((pos^1)*size,((pos^1)+1)*size)
                    s = np.linalg.svd(a[i,j],compute_uv=False)
                    sq += s[k:]@s[k:]
            opt[key] = np.sqrt(sq),np.linalg.norm(a)
        base,norm = opt[key]
        tol,x,e = (float(row[i]) for i in ('tolerance','opt','error'))
        assert abs(x-base)<tol and e+tol>=base
        assert abs(float(row['relative'])*norm-e)<tol
        assert len(json.loads(row['excess_by_level']))==L
        assert abs(sum(json.loads(row['excess_by_level']))+base**2-e**2)<=1e-10*max(e**2,base**2,1)
        assert int(row['failure'])==int(e>(1+eps)*x+tol)
        q = int(row['q'])
        assert q==int(row['forward'])+int(row['transpose']) and q>0
        if method in ('exact','holden_cap'):
            assert q==n and abs(e-base)<tol
        index = (*key,method,eps,int(row['trial']))
        assert index not in seen
        seen.add(index)
        expected[method].append((q,int(row['failure']),float(row['ratio']) if x else None))
    assert len(rows)==6512
    assert seen=={(k,l,a,m,e,i) for (k,l),a,m,e in product(
      [(1,4),(1,6),(2,5),(3,4)],KINDS,METHODS,[.1,.35])
      for i in range(1 if m in ('exact','holden_cap') else 8)}
    print('validated',len(rows),'records on',len(opt),'matrices')
    print('method | median q | median ratio on nonexact | failures / runs')
    for m in METHODS:
        v = expected[m]
        print(m,median(z[0] for z in v),round(median(z[2] for z in v if z[2] is not None),5),
              sum(z[1] for z in v),'/',len(v))

def exact():
    count = 0
    for k in [F(1),F(3,2),F(4)]:
        def g(z):
            return z**2 if z<=k else 2*k*z-k**2
        for x,y in product([F(z,4) for z in range(36)],repeat=2):
            assert g(x+y)-g(x)-g(y)>=min(k,x)*min(k,y)
            for r in [max(k,x,y),max(k,x,y)+1]:
                assert k*min(x*y,2*k*r)<=2*r*min(k,x)*min(k,y)
            count += 1
    for a,b in product(range(1,31),repeat=2):
        v = F(b,a+b)
        for u in [F(0),F(7,9),F(2)]:
            assert a*u*u+b*(1-u)**2==F(a*b,a+b)+(a+b)*(u-v)**2
    print('rational mass and cap cases',count,'harmonic identities',2700)

def spectra(rng):
    worst = 0.
    tests = 0
    for k,L in [(1,3),(1,4),(2,3)]:
        n = k<<L
        for trial in range(12):
            p = 1+trial%n
            xs = rng.normal(size=(2,n,p))
            ab = xs@xs.transpose(0,2,1)
            tr = sum(map(np.trace,ab))
            cost,rounded,lead = 0.,0.,0.
            for d in range(1,L):
                size = k<<d
                for i in range(n//size):
                    r = rng.integers(k,min(size,k*L)+1)
                    u,v = [np.linalg.qr(rng.normal(size=(size,r)))[0] for _ in range(2)]
                    t = np.zeros((r*r,n,n))
                    for l in range(r*r):
                        t[l,i*size:(i+1)*size,(i^1)*size:((i^1)+1)*size] = np.outer(u[:,l//r],v[:,l%r])
                    a = split(t,ab,L,k,False)
                    b = split(t,ab,L,k,True)
                    f = covariance(a,ab)
                    h = covariance(b,ab)
                    assert np.allclose(a[0]+a[1],t)
                    assert np.linalg.eigvalsh(h-f)[0]>=-1e-9
                    # Independently form the optimal covariance by its spectral weights.
                    x,P = np.linalg.eigh(ab[0])
                    y,Q = np.linalg.eigh(ab[1])
                    x,y = np.maximum(x[:,None],0),np.maximum(y[None,:],0)
                    weight = (x*y)/np.maximum(1e-200,x+y)
                    T = (P.T@t@Q).reshape(r*r,-1)
                    assert np.allclose((T*weight.ravel())@T.T,f,atol=1e-9)
                    cost += np.trace(f)/r
                    rounded += np.trace(h)/r
                    lead += np.linalg.eigvalsh(f)[-2*k*r:].sum()/r
                    tests += 1
            assert lead<=8*tr and rounded<=cost+3*tr
            worst = max(worst,lead/tr)
    print('split covariance matrices',tests,'max normalized leading trace',f'{worst:.6f}')

def local(rng):
    worst = 0.
    for i in range(1200):
        k = i%5+1
        n = 3*k+1
        u,v = [np.linalg.qr(rng.normal(size=(n,n)))[0] for _ in range(2)]
        s = np.sort(10**rng.uniform(-4,4,size=n))[::-1]
        if i%2:
            s[k-1:2*k] = s[k-1]
        c = (u*s)@v.T
        e = rng.normal(size=c.shape)*10**rng.uniform(-5,3)
        x,w,y = np.linalg.svd(c+e)
        r = sum(w>=w[k-1]/2)
        x,y = x[:,:r],y[:r].T
        m = x.T@c@y
        noise = rng.normal(size=(r,r))*10**rng.uniform(-5,3)
        b = x@truncate(m+noise,k)@y.T
        f = np.linalg.norm(np.linalg.svd(noise,compute_uv=False)[:2*k])
        tau = np.linalg.norm(s[k:])
        bound = k*np.linalg.norm(e,2)**2+f**2+np.sqrt(k/r)*tau*f
        excess = np.sum((b-c)**2)-tau**2
        assert excess<=1000*bound+1e-12*(s@s)
        worst = max(worst,excess/bound)
    print('truncation checks 1200, largest observed quotient',f'{worst:.5f}')

def rectangular(rng):
    for p in [2,4,8,16,32]:
        ratios = []
        for i in range(80):
            x = rng.normal(size=(27,30))
            x[:,0] *= 30
            x[-1,:] *= 20
            rows,cols = slice(0,18),slice(1,14)
            g,h = rng.normal(size=(30,2*p)),rng.normal(size=(27,2*p))
            y,z = x@g,x.T@h
            f = y[rows,p:]@g[cols,p:].T/p
            a = h[rows,p:]@z[cols,p:].T/p
            est = bilateral(y[rows,:p],z[cols,:p],f,a)
            ratios.append(p*np.linalg.norm(est-x[rows,cols],2)**2/
                          (np.sum(x[rows]**2)+np.sum(x[:,cols]**2)))
        assert np.isfinite(ratios).all()
        print('strip width',p,'mean scaled squared operator error',f'{np.mean(ratios):.6f}')

if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('runs',type=Path,nargs='?',default=Path('data/runs.csv'))
    r = np.random.default_rng(172903)
    check_csv(parser.parse_args().runs)
    exact()
    spectra(r)
    local(r)
    rectangular(r)
