"""Recompute the actual integer length after every step, from the published certificate alone."""
from collections import Counter
from fractions import Fraction as F
from itertools import chain,repeat
from math import ceil,floor
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
FIFTH=HERE.parent/'fifth'
sys.path.insert(0,str(HERE.parent/'sixth'/'sparse'))
from audit import recount, endpoint, peak_gap, binlog
def verify(z):
    name=z['name'];tau=F(z['target']);C,D,s,W,I,Z,p,e=(z[key] for key in ['C','depth','axes','W','I','Z','bulk','e'])
    start,tail=z['start'],z['tail']
    f=Counter(start+tail);f[C]+=p
    pr={c:recount(c,D,s) for c in f}
    grid=sum(pr[c][3]*num for c,num in f.items());total=sum(pr[c][2]*num for c,num in f.items())
    side=I+Z+total
    assert side==z['side'] and all(v[2]>0 for v in pr.values())
    ci,co=endpoint(name,dict(input_side_log2=I,terminal_side_log2=Z,endpoint_representations=z['endpoint_basis']))
    assert 3*W>=ci and [ci,co]==list(map(F,z['qualified_endpoint_charges']))
    a=b=1
    for step,c in enumerate(chain(start,repeat(C,p),tail)):
        m,u,g,k,req=pr[c];total-=g
        assert W+2*s*step>=m and Z+total>=u and req<=e
        if step%2:a+=(b+2*a+c-2)//c
        else:b+=(a+2*b+c-2)//c
    assert total==0
    L=a+b-1;shift=max(0,L.bit_length()-128)
    lr=shift+binlog(-(-L//(1<<shift)))[1]
    assert L.bit_length()<=e and (e*e-1).bit_length()==z['descent_bits']
    charge=3*W+co+6*s*(step+1)+grid+6*D*lr+z['descent_bits']
    assert tau*side-charge>=F(z['margin'])>0
    bases=json.loads((FIFTH/'uniform-tighter.json').read_bytes())[0]['all_field_dyadic_gap_seeds']
    gap,where=peak_gap(z['gain']-1,[(d,F(t)) for d,t in bases],tau)
    assert gap+tau==F(z['worst_gap_and_crop'])
    extend=F(z['slope'])-2;wait=z['uniform_wait']
    assert extend>0 and wait>=0 and F(z['margin'])+extend*wait>gap+tau
    assert side+wait*z['gain']==z['b']
    return dict(exponent=str(tau),replayed=step+1,single=side,all=z['b'],actual_terminal_bits=L.bit_length(),
                base_field_extension_degree=e,margin_integer_floor=floor(tau*side-charge),
                uniform_margin_integer_floor=floor(F(z['margin'])+wait*extend-gap-tau),worst_gap_at=where)
if __name__=='__main__':
    results=[verify(x) for x in json.loads((HERE/'certificates.json').read_bytes())]
    (HERE/'independent.json').write_text(json.dumps(results,indent=2)+'\n')
    print(results)
