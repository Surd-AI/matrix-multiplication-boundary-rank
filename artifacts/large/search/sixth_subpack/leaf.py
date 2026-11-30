"""Expand an archived integer rank-153 leaf and verify all its exact tensor coefficients."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import gzip
import json
import numpy as np

HERE=Path(__file__).resolve().parent
FINE6=next((HERE.parent/'field_baselines'/'leaves').glob('6x6x6-r153*'))


def check(a):
    d=int(round(a.shape[2]**0.5))
    target=np.zeros((d*d,)*3,dtype=np.int64)
    for i in range(d):
        for j in range(d):
            for k in range(d):
                target[d*i+j,d*j+k,d*i+k]=1
    return np.array_equal(np.einsum('ti,tj,tk->ijk',*a),target)


@cache
def six():
    data=json.loads(gzip.decompress(FINE6.read_bytes()))
    factors=[]
    for name in "uvw":
        output=name=="w"
        base=list(np.eye(153 if output else 36,dtype=np.int64))
        def form(entries):
            assert all(isinstance(v['value'],int) for v in entries)
            return sum((v['value']*base[v['index']] for v in entries),np.zeros_like(base[0]))
        for entries in data[name+'_fresh']:
            base.append(form(entries))
        expanded=np.array([form(entries) for entries in data[name]])
        factors.append(expanded.T.copy() if output else expanded)
    a=np.array(factors,dtype=np.int64)
    if not check(a):
        a[2]=a[2].reshape(153,6,6).transpose(0,2,1).reshape(153,36).copy()
    assert check(a)
    return a


@cache
def two():
    # Standard Strassen factors, with physical output ordered 00,01,10,11.
    a=np.array([[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],
                 [1,1,0,0],[-1,0,1,0],[0,1,0,-1]],
                [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],
                 [0,0,0,1],[1,1,0,0],[0,0,1,1]],
                [[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],
                 [-1,1,0,0],[0,0,0,1],[1,0,0,0]]],dtype=np.int64)
    assert check(a)
    return a


if __name__=='__main__':
    import sys
    sys.path.insert(0,str(HERE.parent/'sixth_bounds'))
    import rational3645 as q
    assert check(q.outer())
    result=dict(small_leaf_shapes=[list(x.shape) for x in (two(),q.outer(),six())],
                integer_tensor_coefficients=sum(d**6 for d in (2,5,6)),
                six_uncompressed_sha256=sha256(gzip.decompress(FINE6.read_bytes())).hexdigest())
    (HERE/'integer-leaves.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
