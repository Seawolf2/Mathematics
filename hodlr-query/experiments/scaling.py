"""Larger matched grids for the width sensitivity study. Deterministic trial seeds."""
from benchmark import levels,make,oracle,KINDS,METHODS
from algorithms import recover
import numpy as np
import sys
import csv

def run():
    writer = csv.writer(sys.stdout,lineterminator='\n')
    writer.writerow(['k','L','kind','eps','method','trial','n','q','error_ratio','failure','q_lt_n'])
    for k in (1,2):
        for L in (5,6,7):
            for kind in ('gaussian','coherent','ill','balanced','ties'):
                a = make(k,L,kind)
                opt = np.sqrt(sum(levels(a,k,L)))
                for eps in (.10,.35):
                    for method in ('gn','shared','holden','adaptive','global','pilot','refine'):
                        for trial in range(3):
                            op,c = oracle(a)
                            seed = [96813,k,L,KINDS.index(kind),int(eps*100),METHODS.index(method),trial]
                            b = recover(op,k,L,eps,np.random.default_rng(seed),method)
                            error = np.sqrt(sum(levels(a,k,L,b)))
                            assert np.isfinite(error) and error>=opt-2e-10*np.linalg.norm(a)
                            writer.writerow([k,L,kind,eps,method,trial,len(a),c.total(),error/opt,
                                int(error>(1+eps)*opt+2e-10*np.linalg.norm(a)),int(c.total()<len(a))])

if __name__=='__main__':
    run()
