"""Exact enumeration for the two nodal cubics of the 5/8 construction.

The primitive (3g)th root z is represented by x in Z[x]/Phi_(3g).
No complex approximations or extension packages are used.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


@lru_cache(None)
def cyclotomic(n):
    p = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d:
            continue
        f = cyclotomic(d)
        w = [0]*(len(p)-len(f)+1)
        for k in range(len(w)-1,-1,-1):
            w[k] = p[k+len(f)-1]
            for i,c in enumerate(f):
                p[k+i] -= w[k]*c
        require(not any(p),'Inexact division')
        p = w
    require(p[-1]==1,'Polynomial not monic')
    return tuple(p)


def powers(n):
    f = cyclotomic(n)
    v = [1]+[0]*(len(f)-2)
    result = []
    for _ in range(n):
        result.append(tuple((i,c) for i,c in enumerate(v) if c))
        v = [0]+v
        for i,c in enumerate(f[:-1]):
            v[i] -= v[-1]*c
        v.pop()
    require(v==[1]+[0]*(len(f)-2) and len(set(result))==n,'Wrong period')
    return result


def example(g,verbose=False):
    require(g%12==0 and g>0,'Expected a positive multiple of twelve')
    n=3*g
    units=powers(n)
    # Represent a coefficient by a short tuple of signed monomials (exponent, sign).
    def mon(i,s=1):
        return ((i%n,s),)
    def sub(prod1,prod2):
        return tuple((i+j,k*x*y) for k,(A,B) in [(1,prod1),(-1,prod2)]
                     for i,x in A for j,y in B)
    def cross(P,Q):
        return tuple(sub((P[(i+1)%3],Q[(i+2)%3]),(P[(i+2)%3],Q[(i+1)%3]))
                     for i in range(3))
    def dot_zero(P,Q):
        a={}
        for A,B in zip(P,Q):
            for i,x in A:
                for j,y in B:
                    for m,c in units[(i+j)%n]:
                        a[m]=a.get(m,0)+x*y*c
        return not any(a.values())
    def point(t,s):
        return mon(t),mon(2*t),(mon(3*t,s)+mon(0,-s)) if 3*t%n else ()
    E=[point(i,1) for i in range(n)]
    F=[point(i,-1) for i in range(1,n,3)]
    W=[(mon(0),mon(j*g,-1),()) for j in range(3)]
    S=E+F+W
    N=len(S)
    names=[f'E{i}' for i in range(n)]+[f'F{i}' for i in range(1,n,3)]+[f'W{j}' for j in range(3)]
    # A line is recorded once at its lexicographically first pair.
    pairs=set()
    lines=[]
    hist=Counter()
    for i,j in combinations(range(N),2):
        if (i,j) in pairs:
            continue
        line=cross(S[i],S[j])
        require(any(not dot_zero(line,((),)*h+(mon(0),)+((),)*(2-h)) for h in range(3)),
                'Repeated point')
        ids=[i,j]+[k for k in range(j+1,N) if dot_zero(line,S[k])]
        for pair in combinations(ids,2):
            require(pair not in pairs,'Two encounters of the same line')
            pairs.add(pair)
        hist[len(ids)]+=1
        if len(ids)>2:
            lines.append(ids)
            if verbose and not (all(r<n for r in ids) or all(n<=r<4*g for r in ids)):
                print(' '.join(names[r] for r in ids))
    require(len(pairs)==comb(N,2),'Wrong pair count')
    R=sum(len(line)*(len(line)-1) for line in lines)
    T=sum(len(line)*(len(line)-1)*(len(line)-2) for line in lines)
    print(f'g={g}, n={N}, lines by size {dict(sorted(hist.items()))}.')
    print(f'  Rich pairs {R}, lower bound {10*g*g+15*g+30}, threshold {5*N*N}/8.')
    print(f'  Ordered triples {T}, largest cubic {3*g}, rounded expression {3*g+1}.')
    require(N==4*g+3 and max(hist)==6 and R>=10*g*g+15*g+30 and 8*R>5*N*N,
            'Incorrect incidence count')
    return hist


if __name__=='__main__':
    example(12,True)
    example(24)
    example(36)
