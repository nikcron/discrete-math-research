"""Finite checks independent of the large enumerators. No third-party modules needed."""
from collections import Counter
from pathlib import Path
from math import isqrt, gcd
import sys

ROOT=Path(__file__).resolve().parent
SINGLETONS = [0,2,5,12,65,86,155,338,21030,874830]
def require(test, why):
    if not test: raise ValueError(why)

def summarize():
    start=0
    totals=[0]*11
    witnesses=[]
    nblocks=total=squares=maximum=0
    minimum=65535
    for name in ['first100m.txt','next900m.txt']:
        rare=[]
        for line in (ROOT / name).read_text().splitlines():
            kind,*fields=line.split()
            nums=list(map(int,fields))
            if kind=='w':
                rare.append(tuple(nums))
                continue
            require(kind=='s' and len(nums)==18, 'bad interval')
            low,high,mn,mx,s,ss,chk,*freq=nums
            require(low==start and high>low, 'gap or overlap')
            require(1<=mn<=mx and mn*(high-low)<=s<=mx*(high-low), 'invalid extrema')
            require(s*s<=(high-low)*ss and ss<=mx*s and chk<2**64,'bad moments')
            cut=2 if low<10**8 else 6
            require(all(low<=i<high and 0<=v<=cut for i,v in rare),'out-of-interval entry')
            require(len(rare)==len({i for i,v in rare}),'duplicate entry')
            require(Counter(v for i,v in rare)==Counter({v:freq[v] for v in range(cut+1)}), 'low counts disagree')
            require(sum(freq)<=high-low and all(mn<=i<=mx for i,v in enumerate(freq) if v), 'frequencies')
            witnesses.extend(i for i,v in rare if v==1)
            totals=[x+y for x,y in zip(totals,freq)]
            start=high
            nblocks+=1
            total+=s
            squares+=ss
            minimum=min(mn,minimum)
            maximum=max(mx,maximum)
            rare=[]
        require(not rare,'incomplete log')
    require((nblocks,start,total,squares,minimum,maximum)==(461,1000000001,126757781119,18577811103559,1,692),'totals')
    require(totals[:2]==[0,10] and witnesses==SINGLETONS,'unexpected singleton list')
    print(nblocks,'intervals covering 0 through',start-1,'inclusive')
    print(total,'solutions, sum of squares',squares,', min',minimum,', max',maximum)
    print('Frequencies of counts 0 to 10',totals)

def triples(n):
    M=12*n+5
    for y in range(isqrt(M//5)+1):
        for z in range(isqrt((M-5*y*y)//9)+1):
            t=y*z
            d=t*t+8*(M-5*y*y-9*z*z)
            a=isqrt(d)
            if a*a==d and (a-t)%4==0:
                x=(a-t)//4
                require(min(x,y,z)>=0 and 2*x*x+5*y*y+9*z*z+x*y*z==M,'bad triple')
                yield x,y,z

def audit_singletons():
    for n in SINGLETONS:
        values=list(triples(n))
        require(len(values)==1,'wrong multiplicity')
        print(n,values[0])
    require(values==[(1237,9,481)], 'wrong witness')
    M=12*874830+5
    masks=[]
    for p in (25,7,11,19,13,17,23,29,31,41,37,43,16,53,47,61,49,9,73,59):
        sq={r*r%p for r in range(p)}
        masks.append((p,[{z for z in range(p) if (8*M+(y*z)**2-40*y*y-72*z*z)%p in sq} for y in range(p)]))
    cand=[(y,z) for y in range(isqrt(M//5)+1) for z in range(isqrt(M//9)+1)
          if all(z%p in rows[y%p] for p,rows in masks)]
    require(cand==[(9,481),(369,23),(889,163),(951,23)], 'mask discrepancy')
    print('Survivors of the modular screen',cand)

def audit_formula():
    tested=0
    for A,B,C,D in ((2,5,9,1),(1,1,1,1),(1,2,3,7),(7,4,8,2),(4,9,3,11)):
        for p in range(5,74):
            if gcd(p,6*A*B*C*D)>1 or any(p%i==0 for i in range(2,isqrt(p)+1)):continue
            def char(a):
                s=pow(a,(p-1)//2,p)
                return -1 if s==p-1 else s
            actual=[0]*p
            sing=[0]*p
            for z in range(p):
                for y in range(p):
                    for x in range(p):
                        m=(A*x*x+B*y*y+C*z*z+D*x*y*z)%p
                        actual[m]+=1
                        if (2*A*x+D*y*z)%p==(2*B*y+D*x*z)%p==(2*C*z+D*x*y)%p==0:
                            sing[m]+=1
            for m in range(p):
                theory=p*p+1+p*char(D*D*m-4*A*B*C)*(char(m)+char(A)+char(B)+char(C))
                require(actual[m]==theory and 0<=sing[m]<=5 and actual[m]>sing[m], 'local formula mismatch')
                tested+=1
    print('Local point-count formula and smoothness checked for',tested,'coefficient, prime and level combinations')

if __name__=='__main__':
    summarize()
    audit_singletons()
    audit_formula()
