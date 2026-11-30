"""Random coefficient access for a square certificate with exact outer cancellations."""
from bisect import bisect_right
from functools import cache
import json,sys
from collide import HERE,allowed_count
from square import digits,tail_value,leaf,TAIL_RANK
from split14 import patterns,factor
from assign import WIRES

class Square:
    def __init__(self,filename='certificate-triples.json'):
        self.spec=json.loads((HERE/filename).read_bytes())
        s=self.spec
        self.outer=s.get('outer_rows',leaf(5))
        self.ends=[]
        for g in s['groups']:
            self.ends.append((self.ends[-1] if self.ends else 0)+983102014-g['saving'])
        self.rank=s['rank'];self.n=s['n']
        assert self.ends[-1]+9*TAIL_RANK==self.rank

    @cache
    def blocks(self,g):
        events={k:e for k,_,e in self.spec['groups'][g]['events']}
        ends=[];rows=[]
        for p in patterns():
            key=sum((3-j)*3**i for i,j in enumerate(p) if j)
            ev=events.get(key,[]);n=p.count(0);k=allowed_count(n,8,ev)
            if k:
                rows.append((p,n,ev));ends.append((ends[-1] if ends else 0)+k)
        assert ends[-1]==self.ends[g]-(self.ends[g-1] if g else 0)
        return ends,rows

    def coordinates(self,g,index):
        ends,rows=self.blocks(g)
        if not 0<=index<ends[-1]:raise IndexError
        i=bisect_right(ends,index);p,n,eq=rows[i];sub=index-(ends[i-1] if i else 0)
        if eq:
            prefix=()
            for k in range(n):
                for x in range(8):
                    cnt=allowed_count(n,8,eq,prefix+(x,))
                    if sub<cnt:break
                    sub-=cnt
                else:raise AssertionError('invalid rank')
                prefix+=(x,)
            ds=iter(prefix)
        else:ds=iter(digits(sub,8,n))
        return tuple(next(ds) if j==0 else 10-j for j in p)

    @staticmethod
    def old_index(x,p):
        values=digits(x,9,3);old=[None]*3
        for i,v in zip(p,values):old[i]=v
        return 81*old[0]+9*old[1]+old[2]

    def local(self,g,h,z,rr,cc,coarse):
        group=self.spec['groups'][g];acc=0
        for t,row in enumerate(group['rows']):
            if not self.outer[row][h]>>coarse&1:continue
            p=group['bases'][t];u,v=WIRES[h]
            acc^=factor(h,t,z,self.old_index(rr,p[u]),self.old_index(cc,p[v]))&1
        return acc

    def coefficient(self,h,t,i,j):
        if h not in (0,1,2) or not 0<=t<self.rank or not 0<=i<3645 or not 0<=j<3645:raise IndexError
        ib,ii=divmod(i,729);jb,jj=divmod(j,729);cross=5*ib+jb
        if t>=self.ends[-1]:
            slot,sub=divmod(t-self.ends[-1],TAIL_RANK)
            row=self.spec['tail_rows'][slot]
            return self.outer[row][h]>>cross&tail_value(h,sub,ii,jj)
        g=bisect_right(self.ends,t)
        z=self.coordinates(g,t-(self.ends[g-1] if g else 0))
        return self.local(g,h,z,ii,jj,cross)

if __name__=='__main__':
    s=Square()
    if len(sys.argv)==1:print(s.n,s.rank)
    else:print(s.coefficient(*map(int,sys.argv[1:])))
