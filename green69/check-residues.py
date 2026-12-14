"""Arithmetic of recurrent rounding defects and nine more exact examples.

Run python3 -I check-residues.py. This program requires check-small-caps.py,
check-six.py and check-fractions.py. Computations use integers and fractions.
The necessary geometric estimates are hypotheses of the arithmetic test.
"""
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
tools = runpy.run_path(str(here/'check-small-caps.py'))
require, incidence = tools['require'], tools['incidence']
small = {4,8,12,13,14,16,20}
full = {3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,22}
special = {3:{-9,-8,-7},4:{-8,-7,-5,-4,-3},5:{-5,-1},6:{-1,0,1},
           7:{0},8:{0},10:{9}}


def screen(cap,allowed):
    result = {}
    for (p,q),cases in allowed.items():
        require(q==1,'A second unit in the smaller group')
        for h,j,l,d,D,F in cases:
            for w in range(ceil(D-d)):
                require(d+w<D,'Not a strict drop')
                avail = (24 if p%2 else 27)+3*(l<=0)
                if F>(avail if w==0 else 33 if p%2 else 36):
                    continue
                if cap<6 and F>(18 if h==w==0 else 24):
                    for o in range(4):
                        if o+l>3 or (o==3 and l>=-1 and h==0 and p%3==0):
                            continue
                        if F<=6*o+(12 if p%4==0 else 6)+6*(w>0):
                            break
                    else:
                        continue
                    if p==7:
                        require((h,j,l,w,o,F)==(0,0,0,0,3,24),'Equality case')
                        continue  # Eighteen-pair theorem.
                z = p*(h+j+l)-(p+1)*h+(p+1)*w
                require(z==(p+1)*(d+w),'Discrepancy')
                result.setdefault(p,set()).add(z)
    return result


def table():
    allowed = tools['classify']()
    for cap,P in ((4,small),(6,full)):
        found = screen(cap,allowed)
        require(found=={p:special.get(p,{p}) for p in P},'Unexpected spectrum')
        print('Cap',cap,'possible numerators',sum(map(len,found.values())))
        print('p, spectrum, then exceptional residue : chosen numerator / marks saved')
        seen = []
        for p in sorted(found):
            t = p+1
            D = Q(3,2)-Q(6,p-1)
            rows = []
            for b in range(t):
                base = t*ceil(Q(p*b,t)+D)-p*b
                hits = sorted(z for z in found[p] if (z+p*b)%t==0)
                require(all(z<base for z in hits),'No saving')
                if hits:
                    z = hits[0]
                    savings = (base-z)//t
                    require(1<=savings<=2,'Range of savings')
                    if len(hits)>1 or savings>1:
                        seen.append((p,b,hits,savings))
                    rows.append(f'{b}:{z}/{savings}')
            print(p,sorted(found[p]),' '.join(rows))
        require(seen==[(4,2,[-8,-3],2)],'Nonunique or double drops')


# Additional rows (p,h,l,w,g). Each uses three exterior centers and
# no deletion on the second cubic. Generic extras are counted symbolically.
edits = [(3,0,-4,1,132),(3,1,-2,0,108),(4,0,-2,0,51),(4,0,-3,1,123),
         (4,1,-1,0,21),(4,0,-2,1,21),(5,1,0,0,36),(6,1,0,0,60),(6,0,-1,1,36)]


def examples():
    for p,h,l,w,g in edits:
        order,cap = (6,4) if p==4 else (2,6)
        if p==4:
            require(g//3 in (7,17,41) and g%3==0,'Prime multiplier')
        else:
            require(g%24==12,'Reflected orders')
        L = h+l
        t = p+1
        z = p*L-t*h+t*w
        F = 3*(t+p*h)-2*Q(p*p+1,t)*L
        B = (27 if p%2 else 30)+6*w
        require(z in special[p] and B>F,'Strict margin')
        N,P,T,hist,R,slack,gap = incidence(p,g,order,3,left=h,node=w,extra=-l-w)
        m = p*g-h+w
        require(N==t*g-L and t*m-p*N==z and gap>0,'Size and discrepancy')
        require(slack>=0 and max(hist)<=cap,'Incidence example')
        print(f'p={p}, h={h}, l={l}, w={w}, g={g}, z={z}, B-F={B-F}')
        print(f'  n={N}, m={m}, prime={P}, primitive root of order {p*g} is {T}')
        print(f'  lines {hist}, rich ordered pairs {R}, surplus {slack}, rounding gap {gap}')


if __name__=='__main__':
    table()
    print('Nine edited configurations')
    examples()
