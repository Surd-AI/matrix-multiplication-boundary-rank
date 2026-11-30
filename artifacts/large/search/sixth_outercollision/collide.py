"""Detect entire zero products after substituting outer F2 factors in a pruned packet."""
from collections import Counter
from functools import cache
from itertools import product,combinations
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'sixth_bounds'))
from square import packet,leaf
AXES,CENTER=packet()
OUTER=leaf(5)

def components(n,equations):
    p=list(range(n))
    def find(a):
        while p[a]!=a:a=p[a]
        return a
    for a,b in equations:
        a,b=find(a),find(b)
        if a!=b:p[b]=a
    return tuple(find(i) for i in range(n))

def equal_fines(profiles):
    """Profiles use normal coordinate variables >=0; distinct fixed vectors are negative."""
    equations=set()
    a=profiles[0]
    for b in profiles[1:]:
        for x,y in zip(a,b):
            if x==y:continue
            if min(x,y)<0:return None
            equations.add(tuple(sorted((x,y))))
    return tuple(sorted(equations))

def split_pivots():
    import split14
    _,_,center,policy=split14.data()
    return [[9 if policy[t][f]==min(h for h in range(3) if h!=center[f]) else 8 for f in range(9)] for t in range(14)]

def patterns(pivots=None,axes=AXES):
    """Each pivot[t,f] is the extra row of E and the zero row of F (physical d=9)."""
    normal=9 if pivots is None else 8
    pivots=pivots or [[9]*9 for _ in range(14)]
    for kinds in product(range(11-normal),repeat=9):
        if normal==9 and 2 in kinds:continue
        positions=[i for i in range(9) if kinds[i]==0]
        v={f:i for i,f in enumerate(positions)}
        z=[None if j==0 else normal+j-1 for j in kinds]
        rules=[];ok=True;act=[]
        for h in range(3):
            slots=[];profiles=[]
            for t in range(14):
                row=[]
                for f in axes[t][h]:
                    if f in v:row.append(v[f])
                    elif z[f]==pivots[t][f]:
                        if CENTER[t][f]!=h:break
                        row.append(-2) # all-ones
                    else:row.append(-1) # last basis vector e_8 when there are two special values
                else:
                    slots.append(t);profiles.append(row)
            if not slots:ok=False;break
            act.append(tuple(slots))
            eq=equal_fines(profiles)
            if len(slots)>=2 and eq is not None:
                rules.append((h,tuple(slots),eq))
        if ok:yield tuple(kinds),len(positions),rules,act

def prices(pats,base):
    weights=Counter()
    for kind,n,rs,act in pats:
        for h,slots,eq in rs:
            weights[h,slots]+=base**len(set(components(n,eq)))
    return weights

def allzero(rows,h,slots):
    result=0
    for t in slots:result^=OUTER[rows[t]][h]
    return result==0

def allowed_count(n,base,equations,prefix=()):
    """Count completions avoiding all listed equality events, by inclusion-exclusion."""
    val=0
    for j in range(len(equations)+1):
        sign=(-1)**j
        for sub in combinations(equations,j):
            cl=components(n,[eq for event in sub for eq in event])
            given={}
            for k,x in enumerate(prefix):
                if given.setdefault(cl[k],x)!=x:break
            else:val+=sign*base**(len(set(cl))-len(given))
    return val

def inspect(groups,pats,base):
    total=0;packets=[]
    for rows in groups:
        detail=[];old=0;new=0
        for kind,n,options,act in pats:
            eq=[e for h,slots,e in options if allzero(rows,h,slots)]
            size=allowed_count(n,base,eq)
            old+=base**n;new+=size
            if size<base**n:detail.append(dict(kind=kind,variables=n,events=eq,saving=base**n-size))
        total+=old-new;packets.append(dict(rows=rows,old=old,new=new,saving=old-new,details=detail))
    return total,packets

if __name__=='__main__':
    for base,pv in [(9,None),(8,split_pivots())]:
        pats=list(patterns(pv));w=prices(pats,base)
        print(len(pats),sum(base**n for _,n,_,_ in pats),w.most_common(15))
