"""Rational Green 69 lower limits and their arithmetic distribution.

With two arguments p q return the exact proposed formula for x=p/(p+q).
With none reproduce all weights by two independent residue enumerations.
Only the Python standard library is needed. The input from geometry and the
equidistribution argument are outside this calculation.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd
import sys

BASE = 2860
MOD = 3*BASE
FACTORS = (3,4,5,11,13)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def valid(p,q,z):
    r = z-9*p
    return (z%3 == 0 or r%10 == 0 or
            r%gcd(10*q,11*p)==0 or r%gcd(11*q,10*p)==0 or
            (r-10*q)%gcd(20*q,13*p)==0 or (r+10*p)%gcd(13*q,20*p)==0)


def numerator(p,q):
    require(p>q>0 and gcd(p,q)==1,'Expected coprime p>q>0')
    t,h = p+q,p-q
    z = -((-(3*h-12*q)*t)//(2*h))
    if q==1:
        return z,15 if p==13 else z
    return z,z if valid(p,q,z) else z+1 if valid(p,q,z+1) else z+2


def show(p,q):
    t = p+q
    z,w = numerator(p,q)
    D = Fraction(3,2)-Fraction(6*q,p-q)
    print('p q',p,q,'fraction', Fraction(p,t),'density',Fraction(p*p+q*q,t*t))
    print('D',D,'initial numerator',z,'answer',w,'shift',w-z)
    print('Lower limit',Fraction(w,t),'scaled excess',w-t*D)
    if (p,q)==(13,1):
        print('The tie at 14 is excluded by the rigid grids.')
    elif not valid(p,q,w):
        require(q==1 and p%286==0 and w-t*D>Fraction(t,2*(p-1)),
                'Budget for the deletion failed')
        print('Use the construction with one missing point.')


def local(p,q,z,b):
    # For each of two successive z, test all seven oriented rows separately.
    # Mask bit j records compatibility at just this prime power.
    rows = [(9,3,0,0),(3,9,0,0),(10,10,0,0),(10,11,0,0),(11,10,0,0),
            (20,13,10,0),(13,20,0,10)]
    mask=0
    for i in range(2):
        for j,(A,B,u,v) in enumerate(rows):
            if (z+i-9*p-u*q+v*p)%gcd(A*q,B*p,b)==0:
                mask |= 1<<(j+7*i)
    return mask


def by_factors(t=None):
    counts=Counter({(1<<14)-1:1})
    for b in FACTORS:
        pts=((p,q) for q in range(b)
             for p in (range(b) if t is None else [(t-q)%b]) if gcd(p,q,b)==1)
        vals=Counter(local(p,q,z,b) for p,q in pts for z in range(b))
        merged=Counter()
        for i,u in counts.items():
            for j,v in vals.items():
                merged[i&j]+=u*v
        counts=merged
    good=sum(n for i,n in counts.items() if i%128)
    high=counts[0]
    return good,sum(counts.values())-good-high,high


@lru_cache(None)
def by_gcd(a,b):
    # Residual r=z-9p runs over a complete period. Only gcd(p,BASE),
    # gcd(q,BASE) affect the tests. The 10 times shift is zero at 5,
    # zero at 13 when this is required, and 2 modulo 4 when required.
    d,e=gcd(10,a)*gcd(11,b),gcd(10,b)*gcd(11,a)
    f,g=gcd(20,a)*gcd(13,b),gcd(20,b)*gcd(13,a)
    marks=bytearray(MOD)
    for period,first in [(3,0),(10,0),(d,0),(e,0),(f,10*b),(g,-10*a)]:
        require(MOD%period==0,'Nonperiodic progression')
        marks[first%period::period] = b'\x01'*(MOD//period)
    good=sum(marks)
    high=sum(not (x or y) for x,y in zip(marks,marks[1:]+marks[:1]))
    return good, MOD-good-high, high


def direct(t=None):
    # For the joint law count all primitive pairs of residues mod 2860 by
    # their gcds. At 3 there are eight primitive pairs and z mod 3 has
    # already been counted by iterating r. Use the same convention at fixed t.
    if t is None:
        vals=Counter(gcd(i,BASE) for i in range(BASE))
        weights={(a,b):8*u*v for a,u in vals.items() for b,v in vals.items()
                 if gcd(a,b)==1}
    else:
        vals=Counter((gcd(t-q,BASE),gcd(q,BASE)) for q in range(BASE) if gcd(t,q,BASE)==1)
        weights={k:(2 if t%3==0 else 3)*v for k,v in vals.items()}
    return tuple(sum(w*by_gcd(*k)[i] for k,w in weights.items()) for i in range(3))


def law(t=None):
    vals=by_factors(t)
    require(vals==direct(t),'Factor and progression methods disagree')
    D=sum(vals)
    return tuple(Fraction(v,D) for v in vals)


def main():
    for p,q in [(13,1),(286,1),(45,2),(55,8)]:
        show(p,q)
    print('Joint counts for shifts 0,1,2',by_factors())
    u,v,w=law()
    require((u,v,w)==(Fraction(785101,810810),Fraction(25127,810810),Fraction(97,135135)),
            'Joint distribution mismatch')
    print('Joint law',u,v,w)
    print('Mean scaled excess',Fraction(1,2)+v+2*w)
    print('gcd(t,1430), positive shift, shift two')
    for t in range(1,1431):
        if 1430%t:continue
        a,b,c=law(t)
        # Compare with the other 3 and 4-adic possibilities as well.
        for r in (3*t,7*t,2*t if t%2==0 else 17*t):
            require(law(r)==(a,b,c),'Extra dependence on denominator')
        print(t,1-a,c)
    print('Empirical counts at fixed denominator, including the q=1 exceptions')
    for t in [10_000,20_449,314_159,524_288,1_000_003]:
        counts=Counter()
        for q in range(1,(t+1)//2):
            p=t-q
            if gcd(p,q)>1:continue
            z,k=numerator(p,q)
            counts[k-z]+=1
            if q>1:
                require(valid(p,q,k),'Selected row unavailable')
        print(t,gcd(t,1430),counts[0],counts[1],counts[2])
    print('Both complete residue enumerations agree.')


if __name__=='__main__':
    if len(sys.argv)==3:
        show(int(sys.argv[1]),int(sys.argv[2]))
    elif len(sys.argv)==1:
        main()
    else:
        raise SystemExit('Usage: python3 -I check-ratios.py [p q]')
