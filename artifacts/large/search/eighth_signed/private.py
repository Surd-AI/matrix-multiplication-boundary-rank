"""Three globally private special nodes: zero at p_h for each retained physical leg h."""
from math import comb
import json
from weighted import HERE,ROWS,price

def down(masks):
    return [s for s in range(4096) if any(s&m==s for m in masks)]

def count(rows):
    ideals=[down([r[h] for r in rows]) for h in range(3)]
    tab=[[0]*5 for m in range(4096)]
    for z in ideals[2]:tab[z][z.bit_count()]=1
    for p in range(12):
        for mask in range(4096):
            if mask>>p&1:
                a=tab[mask];b=tab[mask^(1<<p)]
                for k in range(5):a[k]+=b[k]
    out=[0]*13
    for x in ideals[0]:
        for y in ideals[1]:
            if x&y:continue
            comp=4095^x^y;a=comp.bit_count()
            for k,w in enumerate(tab[comp]):
                if w:out[a-k]+=w
    return out

def odd_integral(rows):
    # At private special p_h, only retained role h has a nonzero row; the omitted role is constant.
    ideals=[set(down([r[h] for r in rows])) for h in range(3)]
    out=[0]*13
    def visit(f,x,y,z,n):
        if (y|z) not in ideals[0] or (x|z) not in ideals[1] or (x|y) not in ideals[2]:return
        if f==12:out[n]+=1;return
        b=1<<f
        visit(f+1,x,y,z,n+1)
        visit(f+1,x|b,y,z,n);visit(f+1,x,y|b,z,n);visit(f+1,x,y,z|b,n)
    visit(0,0,0,0,0)
    return out

def corrected(d):
    x=d+1
    return x**12+12*x**11+66*x**10+124*x**9+3*x**8

if __name__=='__main__':
    p=count(ROWS);odd=odd_integral(ROWS)
    data=dict(slots=105,coordinates=12,ordinary_digit_polynomial=p,ordinary_digits='d-1',
              odd_integral_polynomial_in_d=odd,samples={d:dict(private=price(p,d-1),corrected=corrected(d),
              integral=(price(p,d-1) if d%2==0 else price(odd,d))) for d in range(2,21)})
    (HERE/'private105.json').write_text(json.dumps(data,indent=2)+'\n')
    print(p,[(d,price(p,d-1)) for d in range(4,13)])
