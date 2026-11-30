"""All-size threshold by a rational Perron envelope and greedy tensor-product gap filling."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from certify import HERE,OLD,stage,up_log2
from review import ceiling,binlog
import json


def peak_gap(max_gap,coins,tau):
    # Exact maximum of greedy excess cost for every integer deficit 0 <= x <= max_gap.
    @lru_cache(None)
    def maximum(index,limit):
        if limit==0:return F(0),0
        size,rate=coins[index]
        cost=(rate-tau)*size
        assert cost>=0
        if size==1:return limit*cost,limit
        quotient,last=divmod(limit,size)
        actual,witness=maximum(index+1,last)
        choices=[(quotient*cost+actual,quotient*size+witness)]
        if quotient:
            actual,witness=maximum(index+1,size-1)
            choices.append(((quotient-1)*cost+actual,(quotient-1)*size+witness))
        return max(choices)
    return maximum(0,max_gap)


def run():
    cert=json.loads((HERE/"dynamic-witness.json").read_bytes())
    C,D,s,p=(cert[name] for name in ("arity","depth","coordinates","bulk_steps"))
    K=F(max([C]+cert["tail"])-2,3)
    a=b=1
    for c in cert["startup"]+[C]*p:
        a,b=b+(a+2*b+c-2)//c,a
    # lambda=(1+sqrt(1+4c(c+2)))/(2c); round sqrt upwards.
    scale=1<<128
    rad=(1+4*C*(C+2))*scale**2
    root=isqrt(rad)
    lam=F(scale+root+int(root*root<rad),2*C*scale)
    assert C*lam**2-lam-(C+2)>=0
    amp=max((a+K)/lam,b+K)
    A,B=lam,F(1)
    for c in cert["tail"]:
        A,B=B+(A+2*B)/c,A
    length=(A+B)*amp
    # Lower bounds on logarithms of possibly large denominators via top significands.
    def low_log(q):
        shift=max(q.bit_length()-90,0)
        return shift+binlog(q>>shift)[0]
    def logup(q):
        return up_log2(q.numerator)-low_log(q.denominator)
    z=cert["side_log2"]
    tau=F(cert["target"])
    total_stages=len(cert["startup"])+p+len(cert["tail"])
    intercept=(3*cert["W"]+F(cert["terminal_rank_upper_log2"])+6*s*total_stages+
               cert["grid_log2"]+6*D*logup(length))
    margin0=tau*z-intercept
    _,_,g,grid=stage(C,D,s)
    eta=tau*g-6*s-grid-6*D*logup(lam)
    assert margin0>0 and eta>0
    # Archived seeds; Strassen cost is bounded at exponent 2.8074.
    coins=[(230832668,F(228,100)),(2722324,F(2321,1000)),(288958,F(2371,1000)),(1,F(28074,10000))]
    for h,r in coins[1:3]:
        from sharpened_audit import check_endpoint
        check_endpoint(int(r*1000),1000,h)
    from direct_chain import replay
    replay(json.loads((OLD/"direct-chain.json").read_bytes())["endpoint_parent"])
    assert 7**10000<2**28074
    extra,gap_witness=peak_gap(g-1,coins,tau)
    wait=max(0,ceiling((extra+tau+1-margin0)/eta))
    naive=max(0,ceiling((tau*g+tau+1-margin0)/eta))
    assert margin0+wait*eta-extra-tau>0
    ans=dict(single_seed_log2=z,bulk_side_step=g,first_envelope_margin=str(margin0),
             first_envelope_margin_decimal=float(margin0),extra_slack_per_bulk_step=str(eta),
             extra_slack_per_bulk_step_decimal=float(eta),greedy_gap_max_excess=str(extra),
             argmax_deficit=gap_witness,gap_seeds=[(h,str(r)) for h,r in coins],
             extra_steps=wait,extra_steps_using_padding_only=naive,
             all_n_threshold_log2=z+wait*g,padding_only_threshold_log2=z+naive*g,
             final_uniform_slack_lower=str(margin0+wait*eta-extra-tau))
    (HERE/"all-sizes.json").write_text(json.dumps(ans,indent=2))
    print(ans)


if __name__=="__main__":
    run()
