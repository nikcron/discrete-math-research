"""Reproduce the rational obstruction and rational nine-point table.

All comparisons use integers or fractions. The search starts from the
necessary bound on the denominator in the note, with one extra range
for the initial coarse test. This does not test the geometry for growing
orders. The three exceptional curve constructions are separate inputs.
"""
from fractions import Fraction
from itertools import product
from math import gcd


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def classify():
    out = {}
    for t in range(3,37):
        for q in range(1,(t-1)//2+1):
            p = t-q
            if gcd(p,q) != 1:
                continue
            x = Fraction(p,t)
            D = Fraction(3,2) - Fraction(6*q,p-q)
            # d < D forces 2q(9-l)+ph+qj < 36.
            for h in range(36//p+1):
                for j in range((36-p*h)//q+1):
                    for l in range(9-(36-p*h-q*j)//(2*q),10):
                        total = h+j+l
                        d = x*total-h
                        if d >= D:
                            continue
                        cost = 3*(t+p*h+q*j)-2*Fraction(p*p+q*q,t)*total
                        require(cost == 2*q*(9-l)+p*h+q*j+2*(p-q)*(D-d), "Expansion")
                        if cost>36:
                            continue
                        zero = (24 if (p*q)%2 else 27) + (3 if l<1 else 0)
                        # Extra marks on E only weaken the budget for w>=1.
                        if cost <= zero or d+1 < D:
                            out.setdefault((p,q),[]).append((h,j,l,d,D,cost))
    return out


def rows():
    allowed = classify()
    P = [3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,22]
    require(set(allowed)=={(p,1) for p in P}, "Exceptional fractions")
    print("Necessary fractions", len(allowed))
    print("p  h  j  s  r  l  d  D  cost  available  slack")
    for p in P:
        if p in (17,19):
            h,j,s,r,coef = 0,0,9,8,24
        elif p == 3:
            h,j,s,r,coef = 0,0,0,3,27
        else:
            h = int(p==10)
            j = int(p in (10,20,22))
            s = 3
            r = 4 if p<=5 else 2 if 12<=p<=18 else 3
            coef = (9 if p%2 else 12) + 6*min(3,r)
        l = s-r
        matches = [z for z in allowed[p,1] if z[:3]==(h,j,l)]
        require(len(matches)==1, "Missing choice")
        _,_,_,d,D,F = matches[0]
        require(d<D and (F==coef if p==3 else F<coef), "Insufficient contribution")
        print(p,h,j,s,r,l,d,D,F,coef,coef-F,sep="  ")


def cubic(x,y,z):
    return 9*x**3+2*y**3-3*x*y*y-9*x*z*z-18*y*z*z


def hit(p,q,r):
    x,y = p
    if p==q==r:
        u,v = 27*x*x-3*y*y-9,6*y*y-6*x*y-18
        require((u,v)!=(0,0),"Singular point")
        return 27*x*v*v+6*y*u*v+(6*y-3*x)*u*u == 0
    if q==r and p!=q:
        return hit(q,r,p)
    if p==r and p!=q:
        return hit(p,r,q)
    if p==q:
        return (27*x*x-3*y*y-9)*(r[0]-x)+(6*y*y-6*x*y-18)*(r[1]-y)==0
    return (q[0]-x)*(r[1]-y)==(q[1]-y)*(r[0]-x)


def nine():
    pts = [(0,0),(1,0),(2,3),(0,3),(-2,3),(2,-3),(0,-3),(-2,-3),(-1,0)]
    require(len(set(pts))==9,"Repeated point")
    for i,(x,y) in enumerate(pts):
        require(cubic(x,y,1)==cubic(-x,y,1)==0, "Cubic equation")
        u,v = pts[(i+3)%9]
        require((2*x,-y-3)==(u*(y-1),v*(y-1)), "Rotation")
    for i,j,k in product(range(9),repeat=3):
        require(hit(pts[i],pts[j],pts[k]) == ((i+j+k)%9==0), "Chord law")
    print("Nine points on both cubics, 729 incidence tests including tangencies.")


if __name__=="__main__":
    rows()
    nine()
