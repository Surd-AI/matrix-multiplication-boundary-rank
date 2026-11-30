"""Independent physical prefix decoder, exact composition checks and factor access."""
import argparse
from array import array
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
import itertools
ROOT=HERE
BITS=list(itertools.product(range(2),repeat=3))
TAGS=(0,10,75,79,219,223,255,511)
def entries(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit

def test_condition(key,x):
    for i,(a,b) in enumerate(EDGES):
        if x[a] or x[b]:
            f=4 if x[a] and x[b] else 1 if x[a] else 2
            if not (key>>(3*i))&f:
                return False
    return True

def canonical(key):
    active=[x for x in BITS if test_condition(key,x)]
    for tag in TAGS:
        for perm in itertools.permutations(range(3)):
            if all(test_condition(tag,tuple(x[i] for i in perm))==(x in active) for x in BITS):
                return tag,tuple(perm.index(i) for i in range(3))
    raise ValueError(f'Unrecognized type {key}')

def check_tensor(terms,n,accept=lambda i,j,k:True):
    n2=n*n
    actual=[[0]*n2 for _ in range(n2)]
    for a,b,w in terms:
        assert 0<min(a,b,w) and max(a,b,w).bit_length()<=n2
        js=list(entries(b))
        for i in entries(a):
            row=actual[i]
            for j in js:
                row[j]^=w
    for a,row in enumerate(actual):
        i,j=divmod(a,n)
        for b,out in enumerate(row):
            h,k=divmod(b,n)
            expected=(1<<(i*n+k)) if h==j and accept(i,j,k) else 0
            if out!=expected:
                raise ValueError(('coefficient failure',a,b,out,expected))

@lru_cache(None)
def leg_masks(d,a,b):
    return tuple(sum(1<<(i*d+j) for i in range(d) for j in range(d) if cond(i,j)) for cond in
                 (lambda i,j:i<a,lambda i,j:j<b,lambda i,j:i<a and j<b))

def custom_profile(t,d,sizes):
    return sum(1<<(3*m+i) for m,(a,b) in enumerate(((0,1),(1,2),(0,2))) for i,mask in enumerate(
               leg_masks(d,sizes[a],sizes[b])) if mask&t[m])
EDGES=((0,1),(1,2),(0,2))


def wire_specs(node):
    if 'wire_splits' in node:
        return tuple(tuple(x) for x in node['wire_splits'])
    return (tuple(node['split']),)*3


def thresholds(node):
    return tuple(node.get('wire_thresholds',[node['s']]*3))


@lru_cache(None)
def reindex(q,g):
    complete,partial,s = g
    m=q//4
    admitted=[i for i in range(q) if i//m<complete or (i//m<complete+partial and i%m<s)]
    kept=set(admitted)
    ordered=admitted+[i for i in range(q) if i not in kept]
    return tuple(ordered.index(i) for i in range(q))


@lru_cache(None)
def edge_profile(mask,lower,ga,gb):
    def level(t,g):
        return 2 if t<g[0] else 1 if t<g[0]+g[1] else 0
    row=col=corner=False
    for t in entries(mask):
        r,c=level(t//4,ga),level(t%4,gb)
        row |= r==2 or (r==1 and bool(lower&1))
        col |= c==2 or (c==1 and bool(lower&2))
        corner |= bool(r and c and (
            (r==2 and c==2) or (r==1 and c==2 and lower&1) or
            (r==2 and c==1 and lower&2) or (r==c==1 and lower&4)))
    return int(row)+2*int(col)+4*int(corner)


class Formula:
    def __init__(self, spec):
        self.spec=spec
        self.n=spec['n'];self.q=spec['q'];self.width=spec.get('outer_width',16)
        assert self.n==(self.width-1)*self.q+spec['s']
        self.nodes=spec['nodes'];self.formulas=spec['formulas'];self.root=spec['root']
        assert thresholds(self.nodes[self.root])==(spec['s'],)*3
        for terms in self.formulas:
            assert len(terms)==47
            check_tensor(terms,4)
        self.local=[];self.profiles=[]
        for idx,node in enumerate(self.nodes):
            q=node['q'];w=thresholds(node);terms=self.formulas[node['formula']]
            assert q in (4,16,64,256) and all(0<=v<=q for v in w)
            if q==4:
                self.local.append(47)
                self.profiles.append([custom_profile(t,4,w) for t in terms])
                continue
            gs=wire_specs(node);children=node['children'];assert len(children)==47
            for a,(f,p,s) in enumerate(gs):
                assert 0<=f<=4 and 0<=p<=4-f and 0<=s<=q//4 and f*(q//4)+p*s==w[a]
            masks=[]
            for t,child in zip(terms,children):
                assert 0<=child<idx and self.nodes[child]['q']==q//4
                assert thresholds(self.nodes[child])==tuple(g[2] for g in gs)
                keys=self.profiles[child]
                def f(k):
                    return sum(edge_profile(t[m],(k>>(3*m))&7,gs[a],gs[b])<<(3*m)
                               for m,(a,b) in enumerate(EDGES))
                translations={k:f(k) for k in set(keys)}
                masks.extend(translations[k] for k in keys)
            self.local.append(len(masks));self.profiles.append(masks)
        self.group=defaultdict(list)
        for i,k in enumerate(self.profiles[self.root]):
            self.group[k].append(i)
        self.offsets=[0];self.parts=[]
        for k,ids in sorted(self.group.items()):
            tag,perm=canonical(k)
            pin=spec['profile_leaves'][str(tag)]
            outer=other_leaf(self.width,tag,perm,pin['path'],pin['sha256'],pin['rank'])
            self.parts.append((ids,outer))
            self.offsets.append(self.offsets[-1]+len(ids)*len(outer))
        self.rank=self.offsets[-1]
        assert self.rank==spec['rank']

    def inner(self,idx,i):
        node=self.nodes[idx];q=node['q'];bank=self.formulas[node['formula']]
        if q==4:return bank[i]
        children=node['children'];subq=q//4
        # All four-square formulas have 47 products and each child has the same depth.
        h,j=divmod(i,self.local[children[0]])
        coarse=bank[h];fine=self.inner(children[h],j)
        maps=[reindex(q,g) for g in wire_specs(node)]
        out=[]
        for leg,(a,b) in enumerate(EDGES):
            coords=[divmod(s,subq) for s in entries(fine[leg])]
            out.append(sum(1 << (maps[a][r*subq+u]*q+maps[b][c*subq+v])
                           for ix in entries(coarse[leg]) for r,c in [divmod(ix,4)] for u,v in coords))
        return out

    def term(self,i):
        if not 0<=i<self.rank:raise IndexError(i)
        seg=bisect_right(self.offsets,i)-1
        ids,outer=self.parts[seg];j,t=divmod(i-self.offsets[seg],len(outer))
        inside=self.inner(self.root,ids[j])
        out=[]
        for a,b in zip(outer[t],inside):
            sub=[divmod(k,self.q) for k in entries(b)]
            out.append(tuple(R*self.n+C for x in entries(a) for r,c in [divmod(x,self.width)]
                             for u,v in sub for R,C in [(r*self.q+u,c*self.q+v)]
                             if R<self.n and C<self.n))
        return out


@lru_cache(maxsize=2)
def sparse_table(path,digest,rank):
    payload=(ROOT/path).read_bytes()
    if hashlib.sha256(payload).hexdigest()!=digest:
        raise ValueError(f'changed sparse leaf {path}')
    if sys.byteorder!='little':
        arr=array('H');arr.frombytes(gzip.decompress(payload));arr.byteswap()
        data=memoryview(arr)
    else:
        data=memoryview(gzip.decompress(payload)).cast('H')
    offsets=array('I')
    pos=0
    for i in range(rank):
        offsets.append(pos)
        for _ in range(3):
            length=data[pos]
            if not length:raise ValueError('empty leaf factor')
            pos+=length+1
    if pos!=len(data):
        raise ValueError(f'bad sparse certificate length {path}')
    return data,offsets


class SparseLeaf:
    def __init__(self,width,perm,path,digest,rank):
        self.width=width
        self.source=(path,digest,rank)
        self.rank=rank
        self.orientations=[]
        for a,b in EDGES:
            r,c=perm[a],perm[b]
            self.orientations.append((EDGES.index(tuple(sorted((r,c)))),r>c))

    def __len__(self):
        return self.rank

    def __getitem__(self,index):
        data,offsets=sparse_table(*self.source)
        pos=offsets[index]
        support=[]
        for _ in range(3):
            length=data[pos]
            support.append(data[pos+1:pos+1+length])
            pos+=length+1
        width=self.width
        return tuple(sum(1<<((i%width)*width+i//width if rev else i) for i in support[m])
                     for m,rev in self.orientations)


@lru_cache(None)
def other_leaf(width,tag,perm,path,digest,rank):
    if path.endswith('.bin.gz'):
        return SparseLeaf(width,perm,path,digest,rank)
    raw=(ROOT/path).read_bytes();assert hashlib.sha256(raw).hexdigest()==digest
    terms=json.loads(gzip.decompress(raw));assert len(terms)==rank
    check_tensor(terms,width,lambda i,j,k:test_condition(tag,(i==width-1,j==width-1,k==width-1)))
    out=[]
    for row in terms:
        legs=[]
        for a,b in EDGES:
            r,c=perm[a],perm[b]
            v=row[EDGES.index(tuple(sorted((r,c))))]
            if r>c:v=sum(1<<((i%width)*width+i//width) for i in entries(v))
            legs.append(v)
        out.append(tuple(legs))
    return out


def verify(path,export=None,all_profiles=False):
    cert=Formula(json.loads(path.read_bytes()))
    count=cert.local[cert.root];q=cert.q;w=thresholds(cert.nodes[cert.root]);rng=random.Random(cert.n)
    if q<=16:
        inner=[cert.inner(cert.root,i) for i in range(count)]
        check_tensor(inner,q)
        indices=range(count)
    else:
        inner=None
        indices=range(count) if all_profiles else sorted({0,count-1,*rng.sample(range(count),240)})
    for i in indices:
        t=cert.inner(cert.root,i) if inner is None else inner[i]
        assert custom_profile(t,q,w)==cert.profiles[cert.root][i]
    for i in sorted({0,cert.rank-1,*rng.sample(range(cert.rank),24)}):
        terms=cert.term(i)
        assert all(len(k)==len(set(k)) and all(0<=x<cert.n**2 for x in k) for k in terms)
    if export:
        if cert.n**2>65536:
            raise ValueError('16-bit physical export requires side at most 256. Use term(i) for larger schemes.')
        with export.open('wb') as stream:
            array('I',[cert.n,cert.rank]).tofile(stream)
            for i in range(cert.rank):
                for support in cert.term(i):
                    array('H',[len(support),*support]).tofile(stream)
    histogram=Counter()
    for key,members in cert.group.items():
        histogram[canonical(key)[0]]+=len(members)
    return dict(n=cert.n,rank=cert.rank,inner_side=q,inner_terms=count,
                explicit_inner_coefficients=q**6 if inner is not None else None,
                profile_histogram=dict(sorted(histogram.items())),
                physical_profile_checks=len(indices),compositional=True,spec_sha256=hashlib.sha256(path.read_bytes()).hexdigest())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',nargs='+',type=Path)
    p.add_argument('--export',type=Path);p.add_argument('--all-profiles',action='store_true')
    p.add_argument('--receipt',type=Path)
    args=p.parse_args()
    if args.export and len(args.certificate)!=1:raise ValueError('Use --export with a single certificate')
    result=[]
    for src in args.certificate:
        row=verify(src,args.export,args.all_profiles);print(row,flush=True);result.append(row)
    if args.receipt:args.receipt.write_text(json.dumps(result,indent=2)+'\n')
