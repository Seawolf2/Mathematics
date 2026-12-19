"""Check the matched grid and summarize counts per size and method."""
import csv
import itertools
import statistics
import sys
from pathlib import Path

def summary(path):
    with path.open() as stream:
        data = list(csv.DictReader(stream))
    methods = ('gn','shared','holden','adaptive','global','pilot','refine')
    keys = set()
    for z in data:
        k,L = int(z['k']),int(z['L'])
        key = (k,L,z['kind'],float(z['eps']),z['method'],int(z['trial']))
        assert key not in keys
        keys.add(key)
        assert int(z['n'])==k<<L and 0<int(z['q'])
        assert int(z['q_lt_n'])==(int(z['q'])<k<<L)
        assert float(z['error_ratio'])>=.99999
        assert abs(float(z['error_ratio'])-1-float(z['eps']))<.001 or (
            int(z['failure'])==(float(z['error_ratio'])>1+float(z['eps'])))
    assert keys==set(itertools.product((1,2),(5,6,7),
               ('gaussian','coherent','ill','balanced','ties'),(.10,.35),methods,range(3)))
    print('validated',len(data),'rows')
    print('method k L eps trials failures q<n median_q median_ratio')
    for m in methods:
        for k,L,eps in [(0,0,0),*itertools.product((1,2),(5,6,7),(.10,.35))]:
            t = [z for z in data if z['method']==m and
                 (not k or (int(z['k']),int(z['L']),float(z['eps']))==(k,L,eps))]
            print(m,k,L,eps,len(t),sum(int(z['failure']) for z in t),
                sum(int(z['q_lt_n']) for z in t),statistics.median(int(z['q']) for z in t),
                round(statistics.median(float(z['error_ratio']) for z in t),6))

if __name__=='__main__':
    summary(Path(sys.argv[1]) if len(sys.argv)>1 else Path('data/scaling.csv'))
