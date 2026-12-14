"""Fixed-field secants of the two nodal groups.

Check the exceptional projection directions, the small Galois orbits
and the optimal gain on adding two fixed-field points. No numerical
complex arithmetic. Finite field nonvanishing certificates and identities
modulo the cyclotomic polynomial are used in different directions.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
tools = runpy.run_path(str(here/'check-small-caps.py'))
require = tools['require']


def projections():
    tests = {
      'same':[(1,1),(-1,0),(0,-1),(1,0),(0,1),(-1,-1)],
      'mixed':[(1,2),(1,-1),(0,2),(0,-1),(2,1),(-1,1),(2,0),(-1,0)]}
    for panel,T in tests.items():
        for with_z in [False,True]:
            E = T+([] if not with_z else [(0,0)] if panel=='same' else [(1,0),(0,1)])
            # Differences have both components of absolute value <= 3.
            require(all(abs(x-u)<=3 and abs(y-v)<=3 for (x,y),(u,v) in product(E,repeat=2)),
                    'Ranges')
            for p in (5,7,11,13,17,19):
                dirs = set()
                for d in range(p+1):
                    C = Counter((x+d*y)%p if d<p else y%p for x,y in E)
                    if min(C.values())>1:
                        dirs.add(d)
                want = {0,p-1,p}
                if panel=='mixed':
                    want.add(1)
                    if p==7 and with_z:
                        want |= {2,4}
                require(dirs==want,'Projection directions')
            print(panel,'with' if with_z else 'without','Z verified for 5,7,11,13,17 and 19')


def field(n):
    p,w,U,_ = tools['reduction'](n)
    def normal(A):
        z = next((t for t in A if t%p),None)
        require(z is not None, 'Zero vector in the reduction')
        return tuple(v*pow(z,-1,p)%p for v in A)
    def cross(P,Q):
        a,b,c = P
        x,y,z = Q
        return normal((b*z-c*y,c*x-a*z,a*y-b*x))
    def on(a,H):
        return sum(x*y for x,y in zip(a,H))%p==0
    P = [(1,U[i],(U[2*i%n]+U[n//6-i])%p) for i in range(n)]
    Q = [(1,U[i],(U[(n//6+2*i)%n]+U[-i])%p) for i in range(n)]
    W = [(1,U[(n//2+j*n//3)%n],0) for j in range(3)]
    return p,w,cross,on,P,Q,W


def conjugates(d):
    n = 12*d
    p,w,cross,on,P,Q,W = field(n)
    autos = [r for r in range(1,n,12) if gcd(n,r)==1]
    require(len(autos)=={5:4,7:6,35:24}[d], 'Number of conjugates')
    print('d',d,'p',p,'root',w)
    for panel,entries in [
            ('PP',combinations(range(n),2)),
            ('QQ',combinations(range(0,n,4),2)),
            ('PQ',product(range(n),range(0,n,4)))]:
        A = P if panel[0]=='P' else Q
        B = P if panel[1]=='P' else Q
        count = Counter()
        for i,j in entries:
            if gcd(gcd(i,j),d)!=1:
                continue
            L = cross(A[i],B[j])
            pole = None
            for r in autos[1:]:
                H = cross(A[i*r%n], B[j*r%n])
                if pole is None:
                    if H!=L:
                        pole = cross(H,L)
                elif not on(pole,H):
                    count['rank3'] += 1
                    break
            else:
                require(pole is not None,'Only one line in the orbit')
                # Identify a fixed point on the complex chord by exact
                # exponent identities. Its conjugates coincide. Two
                # distinct reduced lines guarantee uniqueness.
                if i%d==0 or j%d==0:
                    require(pole==(A[i] if i%d==0 else B[j]),'Basic endpoint')
                    count['endpoint'] += 1
                elif panel!='PQ':
                    h = (n//2+ (1 if panel=='PP' else -1)*n//6-i-j)%n
                    require(h%d==0 and A[h]==pole, 'Third parameter')
                    if panel=='QQ':
                        require(h%4==0, 'Third point of the smaller group')
                    count['fixed third'] += 1
                elif i==j:
                    require(pole==(0,0,1), 'Vertical')
                    count['node'] += 1
                else:
                    require(pole in W, 'Exceptional vertex')
                    k = W.index(pole)
                    require((i+j-2*(n//2+k*n//3))%n==0,'Involution')
                    count['center'] += 1
        print(' ',panel,sum(count.values()),dict(sorted(count.items())))


def additions():
    # Basic configuration, indexed by 0 to 11 for the first group
    # and 12 to 14 for the centers. The second group is contained
    # in the first. Compute all 61 lines and their intersections.
    n = 12
    p,w,cross,on,P,_,W = field(n)
    A = P+W
    lines = defaultdict(set)
    for i,j in combinations(range(len(A)),2):
        lines[cross(A[i],A[j])].update((i,j))
    require(Counter(map(len,lines.values()))=={2:39,3:22}, 'Basic lines')
    # Establish the triples in characteristic zero and every concurring
    # family of >=4 lines away from the original marks.
    powers = tools['powers'](n)
    def mon(k):
        return [(k,1)]
    def wedge(U,V):
        return [(i+j,x*y) for i,x in U for j,y in V]
    def sub(U,V):
        return U+[(i,-x) for i,x in V]
    def X(a,b):
        return tuple(sub(wedge(a[(i+1)%3],b[(i+2)%3]),
                         wedge(a[(i+2)%3],b[(i+1)%3])) for i in range(3))
    def incident(a,b):
        C = Counter()
        for u,v in zip(a,b):
            for i,c in wedge(u,v):
                for j,s in powers[i%n]:
                    C[j] += c*s
        return not any(C.values())
    def reduce(a):
        u,v,t = [sum(c*pow(w,i%n,p) for i,c in h)%p for h in a]
        require(u!=0,'Representative')
        return 1,v*pow(u,-1,p)%p,t*pow(u,-1,p)%p
    def off_red(a):
        u,v,t = a
        return (u*v*t-v**3-pow(w,2,p)*u**3)%p!=0
    exact = [(mon(0),mon(j),mon(2*j)+mon(2-j)) for j in range(n)]
    exact += [(mon(0),mon(6+4*j),[]) for j in range(3)]
    require(list(map(reduce,exact))==A,'Basic marks')
    lifts = {}
    for H,S in lines.items():
        i,j,*tail = sorted(S)
        lifts[H] = X(exact[i],exact[j])
        for k in tail:
            require(incident(lifts[H], exact[k]), 'Extra modular triple')
    candidates = defaultdict(set)
    for H,J in combinations(lines,2):
        if lines[H].isdisjoint(lines[J]):
            t = cross(H,J)
            require(t not in A, 'Old intersection')
            candidates[t].update((H,J))
    dist = Counter(len(t) for t in candidates.values())
    print('basic prime',p,'root',w,'intersection degrees',dict(sorted(dist.items())))
    high = {}
    for t,D in candidates.items():
        if len(D)<4:
            continue
        H,J,*tail = sorted(D)
        T = X(lifts[H],lifts[J])
        require(reduce(T)==t and all(incident(T,lifts[F]) for F in tail),
                'Extra modular concurrence')
        high[t] = T
    require(len(high)==9 and max(dist)==5,'Candidates for improvement')
    # For two high-degree candidates only the join through one old mark
    # can add an extra unit. Three old marks on it violate the cap.
    pairs = Counter()
    for a,b in combinations(high,2):
        L = cross(a,b)
        old = [i for i,t in enumerate(A) if on(t,L)]
        e = X(high[a],high[b])
        require(all(incident(e,exact[i]) for i in old),'Mutual join')
        gain = len(candidates[a])+len(candidates[b])+int(len(old)==1)
        if len(old)>2:
            pairs['forbidden'] += 1
        else:
            require(gain<=9,'Better fixed additions')
            pairs[str(gain)] += 1
    print('pairs of high-degree candidates',dict(sorted(pairs.items())))
    a,b = map(reduce,[(mon(0),mon(6),mon(4)),(mon(0),mon(-1),mon(0)+mon(1))])
    require(a in high and b in high and off_red(a) and off_red(b), 'Two additions')
    require(not any(on(t,cross(a,b)) for t in A),'Empty join')
    require(len(candidates[a])+len(candidates[b])==9,'Nine units')
    for t in a,b:
        print(' ',sorted(sorted(lines[H]) for H in candidates[t]))
    print('Maximum gain',6*9)


if __name__=='__main__':
    projections()
    for d in (5,7,35):
        conjugates(d)
    additions()
