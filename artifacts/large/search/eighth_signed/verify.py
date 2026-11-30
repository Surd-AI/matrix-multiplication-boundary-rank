"""Independent exact checks of the local factors, masks and integer outer scheme."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
import numpy as np
from packet import HERE,ROWS,SPEC,OUTER,NodeIndex,local,factor,outer,coefficient,indexed
from private import count,odd_integral,corrected
from weighted import price,SOURCE


def mixed_and_corrections(slots):
    # Vectorized direct comparison of multiplicities, independently of the local embeddings.
    A,B,C=np.array([ROWS[t] for t in slots],dtype=np.int16).T
    counts=Counter()
    corrections={0}
    for u in A:
        ab=u&B[:,None];ac=u&C[None,:];bc=B[:,None]&C[None,:]
        common=ab&C[None,:]
        single=(ab|ac|bc)^common
        c=np.bincount(((common!=0).astype(int)+2*(single!=0)).ravel(),minlength=4)
        counts.update({str(i):int(v) for i,v in enumerate(c)})
        for m in np.unique(common[single==0]):
            q=int(m)
            while q:
                corrections.add(q);q=(q-1)&int(m)
    assert counts['0']==len(slots) and sum(counts.values())==len(slots)**3
    return dict(triples=counts, correction_nodes_by_cardinality=Counter(z.bit_count() for z in corrections))


def pairing(d,integer):
    identities=0
    for omit in range(3):
        eta,F=local(d,integer,omit)
        weights=np.array(eta,dtype=object)
        first,second=[h for h in range(3) if h!=omit]
        L,R=(np.array(F[h],dtype=object) for h in (first,second))
        assert sum(weights)==0 and not any(weights@L) and not any(weights@R)
        assert np.array_equal(L.T@(weights[:,None]*R),np.eye(d,dtype=int))
        if integer:assert all(Fraction(v).denominator==1 for v in list(L.flat)+list(R.flat))
        # Compare every row's actual nonzero entries to the claimed role-private mask.
        D=len(eta);x=D-3
        for z in range(D):
            for h in (first,second):
                expected=(z<x or (z==x+h if integer and d%2 else z!=x+h))
                assert expected==any(F[h][z])
        identities+=1+2*d+d*d
    return identities


def small_packet():
    # The 105 live d=1 dyadic nodes are cheap enough to expand every factor and
    # every one of the 105^3 physical scalar structure coefficients exactly.
    index=NodeIndex(1,False,tuple(range(105)))
    assert index.ends[-1]==105
    # All coefficients are dyadic. Common-denominator integer arrays use
    # int64 after checking the exact bound for all intermediate products.
    forms=[]
    for h in range(3):
        M=[[Fraction(factor(1,False,s,h,index.coordinates(t),0,0)) for s in range(105)] for t in range(105)]
        den=max(v.denominator for row in M for v in row)
        forms.append((np.array([[int(v*den) for v in row] for row in M],dtype=np.int64),den))
    a,b,c=[p[0] for p in forms];unit=np.prod([p[1] for p in forms])
    assert 105*int(abs(a).max())*int(abs(b).max())*int(abs(c).max())<2**62
    T=np.einsum('ti,tj,tk->ijk',a,b,c,optimize=True)
    rows=np.arange(105)
    assert np.count_nonzero(T)==105 and np.all(T[rows,rows,rows]==unit)
    return dict(d=1,domain='Z[1/2]',all_coefficients=105**3,nonzero=105,
                common_denominators=[q[1] for q in forms])


def main():
    D=json.loads((HERE/'private105.json').read_bytes())
    full=tuple(range(105));some=tuple(SPEC['rows'])
    above=NodeIndex(14,False,full);odd=NodeIndex(3,True,full);part=indexed()
    assert above.poly==D['ordinary_digit_polynomial']==count(ROWS)
    assert odd.poly==D['odd_integral_polynomial_in_d']==odd_integral(ROWS)
    assert part.poly==SPEC['polynomial']==count([ROWS[t] for t in some])
    assert part.ends[-1]==SPEC['rank']
    outer_forms=outer();A=np.einsum('ti,tj,tk->ijk',*outer_forms)
    target=np.zeros((25,25,25),dtype=np.int64)
    for i,j,k in product(range(5),repeat=3):target[5*i+j,5*j+k,5*i+k]=1
    assert np.array_equal(A,target)
    # Construct physical basis probes at first (all-ordinary) node where the local forms are delta_0.
    for h in range(3):
        for i,j in product(range(5),repeat=2):
            assert coefficient(h,0,i*14**4,j*14**4)==int(outer_forms[h,:,5*i+j].sum())
    boundary=next(d for d in range(2,1000) if price(above.poly,d-1)>=corrected(d))
    from math import comb
    expanded=[sum(v*comb(k,i)*2**(k-i) for k,v in ((12,1),(11,12),(10,66),(9,124),(8,3)) if k>=i)
              for i in range(13)]
    delta=[v-p for v,p in zip(expanded,above.poly)]
    assert [int(v>0) for v in delta if v]!=[] and all(v>0 for v in delta[:9]) and delta[9]<0 and not any(delta[10:])
    cfull=mixed_and_corrections(full);cpart=mixed_and_corrections(some)
    original93=sum(n*15**(12-k) for k,n in cpart['correction_nodes_by_cardinality'].items())
    out=dict(sources={k:sha256((SOURCE/(k+'.txt')).read_bytes()).hexdigest() for k in ('ex105','w4e')},
             full=cfull,subset=cpart,local_identities=sum(pairing(d,b) for d in (1,2,3,4,7,8,13,14) for b in (False,True)),
             macro_states_per_polynomial=4**12,independent_polynomials=3,
             direct_small_packet=small_packet(),full105_comparison=dict(delta_in_d_minus_one=delta,first_reversal=boundary),
             full_square=dict(n=192080,rank=part.ends[-1],source_public_full105=corrected(14),
                              corrected_original_on_same93=original93,saving_same93=original93-part.ends[-1],
                              integer_outer_coefficients=5**6,whole_square_array_expanded=False,random_access_probes=75,
                              outer_sha256=sha256(OUTER.read_bytes()).hexdigest()))
    (HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['direct_small_packet'],out['full_square'],boundary)


if __name__=='__main__':main()
