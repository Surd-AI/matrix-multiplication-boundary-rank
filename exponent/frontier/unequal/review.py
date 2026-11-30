"""Independent interval/integer replay. Imports no project verification code."""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import hashlib
import itertools
import json
import math

HERE=Path(__file__).resolve().parent
UNIT=1<<192
def ceiling(x):return -((-x.numerator)//x.denominator)
def floor(x):return x.numerator//x.denominator

def ln_mantissa(a,b):
    # 1 <= a/b <= 2, atanh expansion with a proved one-unit tail.
    assert b<=a<=2*b
    num=a-b;den=a+b
    if not num:return 0,0
    n=80
    assert 2*UNIT*3**2 < 3**(2*n+1)*(2*n+1)*8
    numpow=num;denpow=den;total=0
    for i in range(n):
        total+=(2*UNIT*numpow)//((2*i+1)*denpow)
        numpow*=num*num;denpow*=den*den
    return total,total+n+1

L2LO,L2HI=ln_mantissa(2,1)
@lru_cache(None)
def binlog(m):
    k=m.bit_length()-1
    u,v=ln_mantissa(m,1<<k)
    return k+Fraction(u,L2HI),k+Fraction(v,L2LO)

def terminal(arity_sequence):
    # Keep fixed wire names and alternate which is enlarged; only the sum
    # is needed. First update the second wire, then the first wire, etc.
    a=b=1
    for i,t in enumerate(arity_sequence):
        if i%2==0:b+=(a+2*b+t-2)//t
        else:a+=(b+2*a+t-2)//t
    return a+b-1

def charge_length(length):
    # Reproduce recorded conservative bound, then certify it independently
    # against the exact ceiling using integer exponentiation.
    cut=max(0,length.bit_length()-64)
    head=(length>>cut)+1
    charge=256*cut+(head**256).bit_length()
    actual=(length**256-1).bit_length()
    assert actual<=charge
    return charge,actual

def seed_2321():
    # Archived independent-left seed with c=1, repeat its arithmetic from
    # the scalar base 2-by-2 rank seven, without calling multilabel.verify.
    s=81;d=6317;k=134;ell=1
    balanced=3**(2*d)//(d+1)
    qexp=(balanced.bit_length()-1)//s
    W=qexp*s
    assert 7**10000<2**28074
    exponent=3*W*10000//28074
    logv=exponent+W+k*W
    assert ell*logv==2722324
    length=terminal([1]*k);ll,_=charge_length(length)
    grid=k*(qexp+(36*ell*(d+1)*s+1).bit_length())
    logeff=3*s*k+3*W+Fraction(28074*W,10000)+Fraction(6*d*ll,256)
    gap=Fraction(2321,1000)*ell*logv-(ell*logeff+grid)
    assert gap>0
    return str(gap)

def run(row,kind):
    direct=kind!='laurent'
    C,D,s=row['C'],row['D'],row['s']
    ell=row['ell'];p=row['bulk' if direct else 'bulk_rounds']
    warm=[t for n in range(1,C) for t in (3*n-1,3*n)]
    assert len(warm)==(row['warmup'])
    stages=warm+[C]*p;count=len(stages)
    R=row['ratio' if direct else 'columns_per_axis_per_target_node']
    assert R>0 and R.bit_count()==1
    e=R.bit_length()-1
    dslo,dshi=binlog(D+1)
    profile={};widths={};columns={};edges={}
    for t in set(stages):
        clo,chi=binlog(t+2);ulo,uhi=binlog(t)
        # Bound the true floor and ceil independently from integer log series.
        low_exp=floor((2*D*clo-dshi)/s);high_exp=floor((2*D*chi-dslo)/s)
        assert low_exp==high_exp
        ub_lo=ceiling(2*D*ulo);ub_hi=ceiling(2*D*uhi)
        assert ub_lo==ub_hi
        h=low_exp;w=s*h;col_bits=s*(h+e)
        if direct:
            # (R*2^h)^s/(s*(R*2^h-1)+1) >= (R*2^h)^(s-1)/s.
            col_bits=(s-1)*(h+e)-(s-1).bit_length()
        xgain=col_bits-ub_hi
        assert h>0 and xgain>0
        profile[str(t)]=[h,col_bits,xgain] if direct else [h,xgain]
        widths[t]=w;columns[t]=col_bits;edges[t]=xgain
    assert profile==row['profile' if direct else 'local_log2_q_and_gain']
    W=max(widths.values());Z=max(columns.values())
    assert [W,Z]==([row['log2_W'],row['log2_Z']] if direct else [row['log2_target_batch'],row['log2_terminal_dimension']])
    eb=row['endpoint_log2'];mn,md=row['endpoint_tau'];tn,td=row['tau']
    ip=(3*W*md)//(eb*mn);tp=(Z+eb-1)//eb
    assert [ip,tp]==row['endpoint_powers']
    assert all(W>=widths[t] and Z>=columns[t] for t in set(stages)) # all are powers of two
    v=ip*eb+Z+sum(edges[t] for t in stages)
    assert ell*v==row['log2_side']
    length=terminal(stages);charged,sharp=charge_length(length)
    dup=((1+R)**256-1).bit_length()
    grid=0
    if not direct:
        for t,nrounds in [(j,stages.count(j)) for j in set(stages)]:
            h=profile[str(t)][0]
            # Fully explicit per-axis Laurent support in this witness.
            qb=1<<(h+e);qa=1<<h
            P=s*(qb-1);B=18*(D+1)*(P+1)
            degree_out=s*(qa+qb-2)
            assert degree_out<=2*P
            used=h+e+(36*ell*(D+1)*s+1).bit_length()
            exact_ceil=(2*ell*B).bit_length()
            assert used>=exact_ceil
            grid+=nrounds*used
    measured=Fraction(3*s*count*dup,256)+3*W+Fraction(mn*eb*tp,md)+Fraction(6*D*charged,256)
    gap=Fraction(tn*ell*v,td)-ell*measured-grid
    assert gap==Fraction(row['margin_numerator'],row['margin_denominator']) and gap>0
    assert 10**30103>1<<100000
    dec=(ell*v*30103+99999)//100000
    assert dec==row['log10_side_bound' if direct else 'decimal_log_side_upper']
    return dict(route=kind,endpoint_dimension_bits=eb,endpoint_powers=[ip,tp],ell=ell,
                local_arities_checked=len(set(stages)),warmup=len(warm),bulk=p,
                log2_terminal_side=Z,log2_target_batch=W,log2_v=v,log2_V=ell*v,
                log10_V_cert_upper=dec,accounted_log2_grid=grid,
                terminal_log2_length_times256_bound=charged,terminal_log2_length_times256_exact_ceil=sharp,
                margin_bits_fraction=str(gap),margin_bits_decimal=float(gap))

def main():
    paths=[HERE/'witness.json',HERE/'direct-chain.json',HERE/'exact-witness.json']
    a,b,c=[json.loads(p.read_bytes()) for p in paths]
    parent=b['endpoint_parent']
    assert parent['endpoint_log2']==1 and parent['endpoint_tau']==[28074,10000] and 7**10000<2**28074
    assert (parent['log2_side'],parent['tau'])==(b['endpoint_log2'],b['endpoint_tau'])
    out=dict(original_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},
             log_interval_bits=192,legacy_endpoint_2321_gap=seed_2321(),
             verified=[run(a,'laurent'),run(parent,'all_exact_parent_from_Strassen'),run(b,'all_exact_child')],
             exact_witness_illustration=run(c,'exact_new_steps_external_exact_endpoint'))
    (HERE/'review-results.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print([(r['route'],r['log2_V'],r['margin_bits_decimal']) for r in out['verified']])

if __name__=='__main__':main()
