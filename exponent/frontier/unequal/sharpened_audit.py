"""Rigorous integer audit of candidates. Floating proposals are never proof inputs."""
import json
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from review import binlog,ceiling,floor

HERE=Path(__file__).resolve().parent
BITS=1<<48
TAU=F(2251,1000)

def ceildiv(x,y):return -((-x)//y)

CHECKPOINTS={}
@lru_cache(None)
def length(c,t,p):
    group=CHECKPOINTS.setdefault((c,t),[(t,t)])
    blocks,tail=divmod(p,256)
    while len(group)<=blocks:
        a,b=group[-1]
        for _ in range(256):
            a,b=b+(a+2*b+c-2)//c,a
        group.append((a,b))
    a,b=group[blocks]
    for _ in range(tail):
        a,b=b+(a+2*b+c-2)//c,a
    return a+b-1

@lru_cache(None)
def log_upper(n):
    assert n>0
    shift=max(0,n.bit_length()-80)
    upper=(n+(1<<shift)-1)>>shift
    return F(ceiling((shift+binlog(upper)[1])*BITS),BITS)

@lru_cache(None)
def check_endpoint(mn,md,eb):
    row=next(r for r in json.loads((HERE.parent/'multilabel_results.json').read_bytes())
             if r['tau']==[mn,md] and r['log2_side']==eb)
    c,d,k,s=row['c'],row['d'],row['k'],row['label_dimensions']
    # Exact large integer balanced count, independent of original truncation.
    capacity=(c+2)**(2*d)//(d+1)
    m=(capacity.bit_length()-1)//s*s;q=m//s
    ip=3*m*10000//28074;h=m-2*d*(c.bit_length()-1)
    assert c.bit_count()==1 and 7**10000<1<<28074
    ell=row['extraction_power'];v=ip+m+k*h;assert ell*v==eb
    rr=length(c,1,k)
    grid=k*(q+(36*ell*(d+1)*s+1).bit_length())
    effort=3*s*k+3*m+F(28074*m,10000)+6*d*log_upper(rr)
    slack=F(mn,md)*ell*v-ell*effort-grid
    assert slack>0
    return str(slack)

def exact_floor_bound(lo,hi):
    a,b=floor(lo),floor(hi);assert a==b;return a

def stage_width(t,D):
    # For dyadic powers the logarithm routines return exactly the exponent.
    lo,hi=binlog(t+2);du,dv=binlog(D+1)
    return exact_floor_bound(2*D*lo-dv,2*D*hi-du)

def cost_copy(s,rn,rd):
    count=ceildiv((rn+rd)**s,rd**s)
    return log_upper(count)

def make_support(m,s,rn,rd,ell):
    h,rem=divmod(m,s)
    assert h>=2 and ((1<<h)*rn)%rd==0
    # Sum_l Q_l and Sum_l B_l. The sum of mixed binary alphabets counts
    # rem coordinates of width 2^(h+1), the remainder at 2^h.
    Q=(s+rem)<<h
    B=Q*rn//rd
    right_pole=B-s
    decoder_positive=Q+B-2*s
    return (3*ell*(right_pole+decoder_positive)).bit_length()

def candidates(params,prior_guess):
    C,T,D,s,ell,rn,rd,end=params
    mn,md,eb=end;endpoint=check_endpoint(mn,md,eb);mu=F(mn,md)
    rl,ru=binlog(rn);dl,du=binlog(rd)
    ratio_bits=exact_floor_bound(s*(rl-du),s*(ru-dl))
    warm=[j for a in range(1,T) for j in (3*a-1,3*a)]
    arities=sorted(set(warm+[C]));profile={}
    for t in arities:
        m=stage_width(t,D)
        ulo,uhi=binlog(t)
        u=ceiling(2*D*uhi);assert u==ceiling(2*D*ulo)
        h=m+ratio_bits-u
        assert h>0 and m+ratio_bits>0
        profile[t]=(m,h,make_support(m,s,rn,rd,ell))
    Wmin=max(m for m,_,_ in profile.values());Zmin=Wmin+ratio_bits
    tp=ceildiv(Zmin,eb);Z=tp*eb
    assert Z>=Zmin and Z%eb==0
    ip0=3*Wmin*md//(mn*eb)
    gl=3*cost_copy(s,rn,rd)
    warm_gain=sum(profile[t][1] for t in warm);warm_grid=sum(profile[t][2] for t in warm)
    out=[]
    for ip in set((max(ip0,1),max(ip0+1,1))):
        W=max(Wmin,ceildiv(mn*eb*ip,3*md))
        assert 3*W>=mu*eb*ip and W>=Wmin
        v0=eb*ip+Z+warm_gain
        nominal_base=gl*len(warm)+3*W+mu*Z
        def measure(p):
            v=v0+p*profile[C][1]
            grid=warm_grid+p*profile[C][2]
            elog=nominal_base+p*gl+6*D*log_upper(length(C,T,p))
            return TAU*ell*v-(ell*elog+grid),ell*v,grid,elog
        p=max(1,round((int(prior_guess)//ell-v0)/profile[C][1]))
        if measure(p)[0]>0:
            high=p;low=max(0,p-4)
            stride=4
            while low and measure(low)[0]>0:
                high=low;stride*=2;low=max(0,low-stride)
        else:
            low=p;high=p+4;stride=4
            while measure(high)[0]<=0:
                low=high;stride*=2;high+=stride
                if high>2000000:raise RuntimeError("unexpected candidate range")
        while high-low>1:
            mid=(high+low)//2
            if measure(mid)[0]>0:high=mid
            else:low=mid
        p=high;gap,v,grid,elog=measure(p);assert gap>0
        assert 10**30103>1<<100000
        out.append(dict(C=C,warm_terminal=T,D=D,s=s,ell=ell,ratio=[rn,rd],bulk_steps=p,
            warm_steps=len(warm),endpoint_tau=[mn,md],endpoint_log2=eb,endpoint_powers=[ip,tp],
            legacy_endpoint_log2_slack=endpoint,W_min=Wmin,W=W,Z_min=Zmin,Z=Z,
            min_to_active_output_columns_extra_bits=ratio_bits,decimal_log_side_upper=ceildiv(v*30103,100000),
            log2_v=v//ell,log2_V=v,log2_grid_upper=grid,log2_unpowered_source_rank_bound=str(elog),
            margin=str(gap),margin_decimal=float(gap),profile_log2_w_gain_gridbits=profile))
    return out

def main():
    args=json.loads((HERE/'sharpened-proposals.json').read_bytes())
    allrows=[]
    for predicted,params in args['proposals']:
        allrows.extend(candidates(params,predicted))
    best=min(allrows,key=lambda d:d['log2_V'])
    log10_lo,log10_hi=binlog(10)
    decimal_floor=exact_floor_bound(best['log2_V']/log10_hi,best['log2_V']/log10_lo)
    best['decimal_log_side_ceiling_exact']=decimal_floor+1
    old=json.loads((HERE/'witness.json').read_bytes())
    best.update(previous_log2_V=old['log2_side'],evaluated_float_proposals=args['evaluated'],
                integer_candidates_replayed=len(allrows),integer_finalists_sorted=[r['log2_V'] for r in sorted(allrows,key=lambda d:d['log2_V'])])
    (HERE/'sharpened-witness.json').write_text(json.dumps(best,indent=2)+'\n',encoding='utf8')
    print('certified',best['log2_V'],best['decimal_log_side_upper'],best['margin_decimal'],best['bulk_steps'])

if __name__=='__main__':main()
