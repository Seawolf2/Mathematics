"""Export and replay explicit dyadic square-root test witnesses."""
import argparse
from pathlib import Path
import numpy as np
import scipy.linalg as la
from verify import verify

def propose(k):
    d,u = la.eigh((k+k.T)/2)
    return u[:,1:] * (.85**.5 * d[1:]**(-.75))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--create', action='store_true')
    parser.add_argument('stages', nargs='+',type=int)
    opt = parser.parse_args()
    for q in opt.stages:
        name = Path('certificates')/f'q{q:03}.npy'
        def make(k):
            z = propose(k)
            np.save(name,z,allow_pickle=False)
            return z
        def read(_):
            z = np.load(name,allow_pickle=False)
            assert z.dtype==np.float64 and z.shape==(q,q-1) and np.isfinite(z).all()
            return z
        print(name,verify(q,make if opt.create else read).str(14),'PASS', flush=True)

if __name__=='__main__':
    main()
