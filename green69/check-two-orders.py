"""Optimal two real additions at g=15 and g=21, by exact intersections.

Run python3 -I check-two-orders.py. Require the companion check-four-fifths.py
and its dependencies. Use finite fields to exclude higher multiplicities
and to find candidates, then verify the required incidences over Q(zeta).
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
tools = runpy.run_path(str(here/'check-four-fifths.py'))
require = tools['require']
powers = tools['tools']['powers']


def check(g):
    n = 4*g
    p,w,hist,N,R,bonus = tools['configuration'](g,'base')
    require(N==5*g and bonus==0, 'Initial count')
    cycl = powers(n)

    # Homogeneous triples over the cyclotomic integers, represented
    # sparsely as (exponent, multiplicity) lists before evaluation.
    def mon(i):
        return [(i,1)]
    def mul(a,b):
        return [(i+j,x*y) for i,x in a for j,y in b]
    def dif(a,b):
        return a+[(i,-x) for i,x in b]
    def X(a,b):
        return tuple(dif(mul(a[(i+1)%3],b[(i+2)%3]),
                         mul(a[(i+2)%3],b[(i+1)%3])) for i in range(3))
    def exact(a,b):
        C = Counter()
        for u,v in zip(a,b):
            for i,c in mul(u,v):
                for j,s in cycl[i%n]:
                    C[j] += c*s
        return not any(C.values())
    def normal(x,y,z):
        if x%p:
            h = pow(x,-1,p)
            return 1,y*h%p,z*h%p
        if y%p:
            return 0,1,z*pow(y,-1,p)%p
        require(z%p!=0,'Zero vector')
        return 0,0,1
    def reduce(a):
        return normal(*(sum(c*pow(w,i%n,p) for i,c in h) for h in a))
    def cross(a,b):
        f,h,k = a
        x,y,z = b
        return normal(h*z-k*y,k*x-f*z,f*y-h*x)
    def on(a,b):
        return sum(x*y for x,y in zip(a,b))%p==0
    def off_red(a):
        x,y,z = a
        return (x*y*z-y**3-pow(w,n//6,p)*x**3)%p!=0

    pts = [(mon(0),mon(j),mon(2*j)+mon(n//6-j)) for j in range(n)]
    pts += [(mon(0),mon(j),mon(n//6+2*j)+mon(-j)) for j in range(0,n,4) if 3*j%n]
    pts += [(mon(0),mon(n//2+j*n//3),[]) for j in range(3)]
    A = list(map(reduce,pts))
    require(len(A)==N and len(set(A))==N, 'Base labels')
    D = defaultdict(set)
    for i,j in combinations(range(N),2):
        D[cross(A[i],A[j])].update([i,j])
    require(Counter(map(len,D.values()))==hist, 'Same base lines')
    lines = sorted(k for k in D if len(D[k])<4)
    blocked = [k for k in D if len(D[k])==4]
    intersections = {}
    for i,H in enumerate(lines):
        rows = defaultdict(list)
        for j in range(i+1,len(lines)):
            J = lines[j]
            if D[H].isdisjoint(D[J]):
                rows[cross(H,J)].append(j)
        # Every intersection is complete when its first line is visited.
        for point,lst in rows.items():
            if len(lst)>=7 and point not in intersections:
                intersections[point] = [i]+lst
    degrees = Counter(map(len,intersections.values()))
    print('g',g,'n',N+2,'prime',p,'root',w,'eligible lines',len(lines))
    print('  intersections of degree >=8',dict(sorted(degrees.items())))

    top = {}
    for a,lst in intersections.items():
        def join(j):
            u,v = sorted(D[lines[j]])[:2]
            return X(pts[u],pts[v])
        T = X(join(lst[0]),join(lst[1]))
        require(reduce(T)==a and a not in A, 'Intersection')
        for j in lst:
            require(exact(T,join(j)), 'Concurrence in characteristic zero')
        if a==(0,0,1):
            # Two distinct verticals meet precisely at the node.
            for j in lst:
                require(exact(([],[],mon(0)),join(j)), 'Vertical line')
            continue
        require(off_red(a) and not any(on(a,h) for h in blocked), 'Forbidden point')
        require(len(lst)==8, 'More than eight')
        top[a] = T

    require(len(top)=={15:6,21:27}[g], 'Number of candidates')
    scores = Counter()
    best = -1
    for a,b in combinations(top,2):
        H = cross(a,b)
        G = X(top[a],top[b])
        old = [i for i,t in enumerate(A) if on(t,H)]
        require(all(exact(pts[i],G) for i in old), 'Join in characteristic zero')
        if len(old)>2:
            scores['forbidden'] += 1
            continue
        gain = 6*(16+int(len(old)==1))
        scores[str(gain)] += 1
        if gain>best:
            best = gain
            witness = a,b,old

    print('  pairs among degree-eight points',dict(sorted(scores.items())))
    require(best=={15:96,21:102}[g], 'Largest gain')
    # A point of lower degree paired with any point can gain at most
    # 6*(7+8+1)=96. The node is excluded by the first-cubic condition.
    a,b,old = witness
    for t in (a,b):
        print('  star',sorted(sorted(D[lines[j]]) for j in intersections[t]))
    print('  old points on join',old,'maximum gain',best,'maximum count',R+best)


if __name__=='__main__':
    check(15)
    check(21)
