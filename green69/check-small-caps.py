"""Exact lines in the shifted nodal constructions.

A finite field groups rays through each mark in quadratic time. Every
resulting collinearity is checked over the cyclotomic integers. Reduction
cannot lose a genuine incidence. No probabilities or floating point tests
enter. The extra generic marks for p=4,12 avoid all secants and thus only
add ordinary pairs. They are counted symbolically.

Run with Python 3.10+ and check-six.py in the same directory.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
six = runpy.run_path(str(here/'check-six.py'))
powers, require = six['powers'], six['require']
classify = runpy.run_path(str(here/'check-fractions.py'))['classify']


def table():
    allowed = classify()
    possible = set()
    for (p,q),cases in allowed.items():
        require(q==1,'Earlier exclusion')
        for h,j,l,d,D,F in cases:
            for w in (0,1):
                old = (24 if p%2 else 27) + 3*(l<=0)
                if d+w>=D or F>(36 if w else old):
                    continue
                if F<=(24 if w or h else 18):
                    possible.add(p)
                for o in range(4):
                    if l+o>3 or (o==3 and l>=-1 and not h and p%3==0):
                        continue
                    if F<=6*o+(12 if p%4==0 else 6)+6*w:
                        possible.add(p)
                        if p==7:
                            require((h,j,l,w,o,F)==(0,0,0,0,3,24),'Equality case')
    require(possible=={4,7,8,12,13,14,16,20},'Low-cap possibilities')
    print('Before the exact bound at 7/8',sorted(possible))
    print('p r j o l d D cost available slack')
    for p in sorted(possible-{7}):
        r = 4 if p==4 else 2 if p in (12,13,16) else 3
        j = int(p in (14,20))
        o = 1 if p==12 else min(3,r)
        l = 3-r
        _,_,_,d,D,F = next(t for t in allowed[p,1] if t[:3]==(0,j,l))
        available = 6*o+(12 if p%4==0 else 6)
        require(d<D and F<available,'Strict inequalities')
        print(p,r,j,o,l,d,D,F,available,available-F,sep='  ')


@lru_cache(None)
def primes():
    limit = 1100000
    flags = bytearray([1])*(limit+1)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if flags[p]]


@lru_cache(None)
def reduction(n):
    # Trial division for a prime of the form 1+k*n, then check every power.
    L = 1+(2**40//n)*n
    while True:
        require(isqrt(L)<1100000,'Sieve range')
        if all(L%p for p in primes() if p*p<=L):
            break
        L += n
    for a in range(2,L):
        w = pow(a,(L-1)//n,L)
        roots = [pow(w,j,L) for j in range(n)]
        if len(set(roots))==n and pow(w,n,L)==1:
            break
    else:
        raise ArithmeticError('No primitive root')
    inv = [None]+[pow(roots[j]-1,-1,L) for j in range(1,n)]
    return L,w,roots,inv


def incidence(p,g,order,centers,deleted=0,extra=0,left=0,node=0):
    # The affine chart has coordinates (x,x²+gamma/x) or (y,gamma*y²+1/y).
    n = p*g
    require(g%3==0 and n%6==0 and n%order==0,'Orders')
    d = n//order
    require((n//2+d)%p==0,'Closure')
    L,w,roots,inv = reduction(n)
    cyclic = powers(n)
    marks = []
    def add(i,t,terms):
        exps = tuple(j%n for j in terms)
        marks.append((i,t,exps,sum(roots[j] for j in exps)%L))
    require(left in (0,1) and node in (0,1),'Edits')
    for i in range(n):
        if left and i==1:
            require(3%n!=0,'Deleted a shared mark')
            continue
        add(i, 'S' if 3*i%n==0 else 'A',(2*i,d-i))
    for k in range(1+deleted,g):
        i = k*p
        if 3*i%n:
            add(i,'B',(d+2*i,-i))
    for j in range(centers):
        add((n//2+j*n//3)%n,'W',())
    N = len(marks)
    require(N==n+g-3+centers-deleted-left,'Mark count')
    require(len({(i,v) for i,_,_,v in marks})==N,'Collision in reduction')

    def lift(P,Q,T):
        # For triples internal to one cubic use the product of the roots.
        i,a,U,_ = P
        j,b,V,_ = Q
        k,c,W,_ = T
        if a in 'AS' and b in 'AS' and c in 'AS':
            return (i+j+k-n//2-d)%n==0
        if a in 'BS' and b in 'BS' and c in 'BS':
            return (i+j+k-n//2+d)%n==0
        # The determinant is (y−x)W+(z−y)U+(x−z)V, with x=w^i.
        coeffs = {}
        for h,l,terms in ((j,i,W),(k,j,U),(i,k,V)):
            for e in terms:
                for r,v in cyclic[(h+e)%n]:
                    coeffs[r] = coeffs.get(r,0)+v
                for r,v in cyclic[(l+e)%n]:
                    coeffs[r] = coeffs.get(r,0)-v
        return not any(coeffs.values())

    # A line of t marks appears with suffix lengths t,t-1,...,2.
    suffix = Counter()
    for r,P in enumerate(marks):
        i,_,_,u = P
        rays = {}
        for Q in marks[r+1:]:
            j,_,_,v = Q
            # Multiply each slope at P by the same nonzero w^i.
            key = (v-u)*inv[j-i]%L if i!=j else -1
            if key in rays:
                first,size = rays[key]
                require(lift(P,first,Q),'Extraneous modular incidence')
                rays[key] = (first,size+1)
            else:
                rays[key] = (Q,2)
        suffix.update(size for _,size in rays.values())
    hist = {t:suffix[t]-suffix[t+1] for t in sorted(suffix)}
    require(min(hist.values())>=0,'Suffix counts')
    if node:
        # The added node [0:0:1] is the vertical point at infinity.
        # Each nonempty abscissa fiber gains one point.
        for t in Counter(i for i,_,_,_ in marks).values():
            if t>=2:
                hist[t] -= 1
            hist[t+1] = hist.get(t+1,0)+1
        N += 1
    require(min(hist.values())>=0,'Vertical-line counts')
    hist[2] += N*extra+extra*(extra-1)//2
    N += extra
    require(sum(t*(t-1)*v for t,v in hist.items())==N*(N-1),'Pair partition')
    R = N*(N-1)-2*hist[2]
    surplus = R-Fraction(p*p+1,(p+1)**2)*N*N
    largest = n-left+node
    require(largest>g+9+centers+extra+node,'Maximum cubic size')
    gap = Fraction(p*N,p+1)+Fraction(3,2)-Fraction(6,p-1)-largest
    return N,L,w,hist,R,surplus,gap


def check(p,g,order,centers,deleted=0,extra=0):
    N,L,w,hist,R,surplus,gap = incidence(p,g,order,centers,deleted,extra)
    n = p*g
    print(f'p={p}, g={g}, order={order}, centers={centers}, delete={deleted}, extra={extra}')
    print(f'  n={N}, prime={L}, primitive root of order {n} is {w}')
    print(f'  lines {hist}, rich ordered pairs {R}, surplus {surplus}, rounding gap {gap}')
    require(n>g+9+centers+extra and gap>0,'Cubic size or strict deficit')
    if p!=7:
        require(surplus>=0 and max(hist)<=4,'Claimed example')
    elif order==30:
        require(max(hist)>=7,'Order thirty obstruction')
    else:
        require(max(hist)<=5 and surplus<=-18,'Seven-eighths bound')
    return hist,R,surplus


if __name__=='__main__':
    table()
    print('Seven strict examples')
    check(4,21,6,3,extra=1)
    check(8,39,6,3)
    check(12,57,2,1,extra=1)
    check(13,222,6,2)
    check(14,57,6,3,deleted=1)
    check(16,39,6,2)
    check(20,69,6,3,deleted=1)
    print('The borderline and the order-thirty obstruction')
    check(7,6,6,3)
    check(7,30,6,3)
    check(7,42,42,3)
    check(7,30,30,3)
