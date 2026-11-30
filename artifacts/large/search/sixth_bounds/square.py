"""Explicit F2 factors for a 3645-square scheme. coefficient(mode,t,row,col)."""
from array import array
from bisect import bisect_right
from functools import cache
from hashlib import sha256
from pathlib import Path
import gzip,json,re,sys

HERE=Path(__file__).resolve().parent
N=3645
BASE=728
PACKET_COST=984228732
CORE_RANK=8307*10388
TAIL_RANK=CORE_RANK+3*BASE**2+2*BASE+1
RANK=6*PACKET_COST+9*TAIL_RANK

@cache
def leaf(n):
    source=HERE/f'leaf{n}.bin.gz';spec=json.loads((HERE/f'leaf{n}.json').read_bytes())
    raw=source.read_bytes();assert sha256(raw).hexdigest()==spec['sha256']
    nums=array('H');nums.frombytes(gzip.decompress(raw))
    if sys.byteorder!='little':nums.byteswap()
    result=[];i=0
    for _ in range(spec['rank']):
        triple=[]
        for _ in range(3):
            sz=nums[i];i+=1
            triple.append(sum(1<<j for j in nums[i:i+sz]));i+=sz
        result.append(tuple(triple))
    assert i==len(nums)
    return result

@cache
def packet():
    rows=[]
    for line in (HERE/'ex14.txt').read_text().splitlines():
        if re.match(r'^\d+\s*\|',line):
            rows.append([tuple(map(int,g.split(','))) for g in re.findall(r'\{([^}]+)\}',line)])
    obj=next(r for r in json.loads((HERE/'orient.json').read_bytes()) if r['source']=='ex14')
    assignment=obj['assignment']
    axes=[];centered=[]
    for t,(u,v,w) in enumerate(rows):
        axes.append((tuple(sorted(v))+tuple(sorted(w)),tuple(sorted(w))+tuple(sorted(u)),tuple(sorted(v))+tuple(sorted(u))))
        choices=[]
        for pos in range(9):
            keep=[h for h,omit in enumerate((u,v,w)) if pos not in omit]
            assert len(keep)==2
            choices.append(keep[0 if assignment.get(str(1+9*t+pos),False) else 1])
        centered.append(tuple(choices))
    return axes,centered

def digits(n,b,length):
    result=[0]*length
    for i in range(length-1,-1,-1):n,result[i]=divmod(n,b)
    return result

@cache
def packet_masks():
    axes,center=packet();masks=[];ends=[]
    for mask in range(512):
        if not all(any(all(not (mask>>f&1) or center[t][f]==h for f in axes[t][h]) for t in range(14)) for h in range(3)):continue
        masks.append(mask)
        ends.append((ends[-1] if ends else 0)+9**(9-mask.bit_count()))
    assert ends[-1]==PACKET_COST
    return masks,ends

def packet_coordinates(term):
    masks,ends=packet_masks();g=bisect_right(ends,term);mask=masks[g]
    free=iter(digits(term-(ends[g-1] if g else 0),9,9-mask.bit_count()))
    return [9 if mask>>f&1 else next(free) for f in range(9)]

def packet_index(z):
    mask=sum(1<<f for f,x in enumerate(z) if x==9)
    masks,ends=packet_masks()
    if mask not in masks:return None
    g=masks.index(mask);sub=0
    for x in z:
        if x!=9:sub=9*sub+x
    return sub+(ends[g-1] if g else 0)

def local_value(leg,t,z,row,col,d=9):
    """Integral {-1,0,1} coefficient of one fine input/output in the packet."""
    axes,center=packet();value=1
    for f,x in zip(axes[t][leg],digits(row,d,3)+digits(col,d,3)):
        if z[f]==d and center[t][f]==leg:value=-value
        elif z[f]!=x:return 0
    return value

def shell_coefficient(leg,t,row,col,s):
    """Binary random access to square decompose(s,s,s) in sixth_boundary/boundary.py."""
    p,q=(col,row) if leg==2 else (row,col)
    def node_value(h):
        return int((p==s and q==s) or (p<s and q==s and h in (2*p,2*p+1))
                   or (p==s and q<s and h>2*q))
    if t<2*s+1:return node_value(t)
    h,ij=divmod(t-2*s-1,s*s);i,j=divmod(ij,s)
    if leg==(h+1)%3:return int(p==j and q==s)
    if leg==(h+2)%3:return int(p==s and q==i)
    value=int(p==i and q==j)
    for node in (2*j,2*j+1):
        if node>2*i:value^=node_value(node)
    return value

def tail_value(leg,t,row,col):
    if t>=CORE_RANK:return shell_coefficient(leg,t-CORE_RANK,row,col,BASE)
    if max(row,col)>=BASE:return 0
    left,right=divmod(t,10388)
    i,x=divmod(row,28);j,y=divmod(col,28)
    return (leaf(26)[left][leg]>>(26*i+j))&(leaf(28)[right][leg]>>(28*x+y))&1

def coefficient(leg,term,row,col):
    """All indexes start at zero. Output mode is standard row-major C[i,k]."""
    if leg not in (0,1,2) or not 0<=term<RANK or not 0<=row<N or not 0<=col<N:raise IndexError
    rb,rr=divmod(row,729);cb,cc=divmod(col,729);outer_bit=5*rb+cb
    outer=leaf(5)
    if term>=6*PACKET_COST:
        group,sub=divmod(term-6*PACKET_COST,TAIL_RANK)
        return (outer[84+group][leg]>>outer_bit)&tail_value(leg,sub,rr,cc)
    group,sub=divmod(term,PACKET_COST);z=packet_coordinates(sub)
    return sum(local_value(leg,j,z,rr,cc) for j in range(14)
               if (outer[14*group+j][leg]>>outer_bit)&1)%2

if __name__=='__main__':
    if len(sys.argv)==1:print(N,RANK)
    else:print(coefficient(*map(int,sys.argv[1:])))
