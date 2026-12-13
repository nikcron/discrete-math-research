"""Finite field data and the two small lattice tests for the reflected pair."""
from pathlib import Path
from itertools import product
from math import gcd
import runpy

g = runpy.run_path(str(Path(__file__).with_name('check-galois.py')))
K, R, require = g['K'], g['R'], g['require']
K.T, K.S = -1, 1
d = K(0,1)


def arithmetic():
    h, a, b = -5*d-8, -2*d-3, -d-2
    curve = g['model']((h,a,b))
    D,j = g['invariants'](curve)
    require(D == -4135738368 - 2556026880*d, 'Wrong discriminant')
    require(D.x**2 - D.x*D.y - D.y**2 == 2**20*3**2, 'Wrong norm')
    require(j == -R(24389,12), 'Wrong j')
    unit=K(1)
    for _ in range(12):
        unit=unit*(1+d)
    v=unit-1
    B=abs(v.x**2 - v.x*v.y - v.y**2)
    require(B==320,'Incorrect unit norm')
    print('D =',g['show'](D),'j =',g['show'](j),'B =',B)
    frob = {}
    for p,r in [(5,2),(11,3),(19,4)]:
        require(g['prime'](p) and (r*r+r-1)%p==0,'Invalid place')
        require(g['residue'](D,p,r),'Bad reduction')
        a,b,c = (g['residue'](x,p,r) for x in curve)
        n = 1+sum((y*y-((x+a)*x+b)*x-c)%p==0 for x,y in product(range(p),repeat=2))
        t = p+1-n
        frob[p] = t
        print('Norm, d, trace, count, resultant',p,r,t,n,g['resultant'](p,t))
    require(gcd(*(g['resultant'](p,frob[p]) for p in (5,11)))==27040,'Wrong gcd')
    for ell,p in [(3,5),(7,5),(11,5),(13,19),(17,11)]:
        require(all((x*x-frob[p]*x+p)%ell for x in range(ell)),'Invariant line')
    for ell,p in [(2,5),(5,11)]:
        require(all((x*x-frob[p]*x+p)%(ell*ell) for x in range(ell*ell)),
                'Invariant cyclic subgroup at second level')
    print('All arithmetic tests passed.')


def short(n):
    best = {}
    for x,y,z in product(range(-n,n+1),repeat=3):
        q = x*x+y*y+(x+y)**2+3*z*z
        u = (x%n,y%n,z%n)
        if q and (u not in best or q < best[u]):
            best[u] = q
    def select(i,j,k):
        return min(best[r*i%n,r*j%n,r*k%n] for r in range(1,n))
    sizes = [select(i,j,k) for i,j,k in product(range(n),repeat=3) if gcd(n,i,j,k)==1]
    require(max(sizes)<n*n, 'Small lattice bound failed')
    print('Modulus, primitive triples, largest certified norm',n,len(sizes),max(sizes))


if __name__ == '__main__':
    arithmetic()
    short(4)
    short(5)
