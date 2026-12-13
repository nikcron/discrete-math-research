"""Arithmetic of the (10,13) template and its two Galois representations.

Run python3 -I check-thirteen-data.py from this directory. Field elements
are pairs of fractions x+y*d, for d a root of 2d^2+5d+1.
"""
from fractions import Fraction as Q
from math import gcd
from pathlib import Path
import runpy

tools = runpy.run_path(str(Path(__file__).with_name('check-galois.py')))
K, require, spec = tools['K'], tools['require'], tools['spec']
model, invariants = tools['model'], tools['invariants']
prime, residue = tools['prime'], tools['residue']
K.T, K.S = Q(-5,2),Q(-1,2)
d = K(0,1)
E = ((5*d+11)/2,7*d+18,(13*d+23)/2)
F = ((13*d+27)/8,(7*d+21)/4,(21*d+35)/8)


def norm(x):
    return x.x*x.x+K.T*x.x*x.y-K.S*x.y*x.y


def change(form,p):
    h,a,b = form
    c = h-a*h+b*h*h-h*h*h
    u,v,w = p
    require(c and h*u+v,'Singular change of coordinates')
    return c*u/(h*u+v),c*w/(h*u+v)


def points():
    P, R = spec['group']((10,)+E),spec['group']((13,)+F)
    common = [(i,R.index(p)) for i,p in enumerate(P) if p in R]
    require(len(common)==9 and all(j!=11 for i,j in common),'Unexpected overlap')
    print('Indices of shared points',common)
    b = d+Q(3,2)
    grid = [(-d,-1-d),(-b,1+b),(1,0),(0,1),(0,-1),(-1,0),(0,0),(b,-1-b),(d,1+d)]
    for x,y in grid:
        p = spec['normalize']((x,y,1))
        require(p in P and p in R,'Missing grid point')
    v = -2*d-2
    J = (K(1),v,K(0))
    require(not spec['dot'](spec['gradient'](J,E),J),'Axis point off E')
    require(not spec['dot'](spec['gradient'](spec['A'],F),J),'Tangent on F misses J')
    require(not spec['dot'](spec['cross'](spec['A'],J),R[11]),'Third point on F')
    require(change(E,P[1])==(11+5*d,11+5*d),'Coordinates of A')
    require(change(E,J)==(16+7*d,0),'Coordinates of J')
    require(change(E,P[5])==(-17-7*d,0),'Coordinates of T')
    require(change(E,P[8])==(39+17*d,-178-78*d),'E target')
    require(change(F,R[9])==((149+67*d)/16,(-339-149*d)/8),'F target')
    print('Verified grid, axis point, tangent and both division targets.')
    return common


def trace(curve,p,r):
    require(prime(p) and (2*r*r+5*r+1)%p==0,'Wrong residue field')
    require(residue(invariants(curve)[0],p,r)!=0,'Singular reduction')
    a,b,c = (residue(x,p,r) for x in curve)
    n = 1+sum((y*y-((x+a)*x+b)*x-c)%p==0 for x in range(p) for y in range(p))
    return p+1-n


def verify(label,coeff,expD,expj,nd,bad,small,lift):
    curve = model(coeff)
    D,j = invariants(curve)
    print(label,'D =',tools['show'](D),'norm',norm(D))
    print(label,'j =',tools['show'](j))
    require(D==expD and j==expj and norm(D)==nd,'Unexpected invariants')
    # Both embeddings have the same sign of D since the norm is positive.
    require(nd>0 and (2*D.x+K.T*D.y>0)==(label=='E'),'Real components')
    for p in (3,5):
        require(all((2*i*i+5*i+1)%p for i in range(p)),'Expected inert prime')
    a,b,c = curve
    require(norm(a*a-3*b).numerator%bad,'The c4 factor must be a unit')
    require(all(x.denominator & (x.denominator-1)==0
                for coeff in curve for x in (coeff.x,coeff.y)), 'Odd denominator')
    cert=[]
    for p,r in [(13,8),(17,3)]:
        t=trace(curve,p,r)
        cert.append((p,r,t,tools['resultant'](p,t)))
    G=gcd(*(a[-1] for a in cert))
    print('Frobenius (p,d mod p,trace,resultant)',cert)
    print('Resultant gcd',G)
    require(G=={'E':41600,'F':83200}[label],'Unexpected resultant gcd')
    for ell,p,r in small:
        t = trace(curve,p,r)
        require(ell!=p and prime(ell) and all((x*x-t*x+p)%ell for x in range(ell)),
                'Reducibility test failed')
        print('No root: ell, p, d, trace =',ell,p,r,t)
    ell,p,r = lift
    t = trace(curve,p,r)
    n = p+1-t
    require(prime(ell) and (p-1)%ell==0 and n%ell==0 and n%(ell*ell)!=0,
            'Lift condition failed')
    require(all((x*x-t*x+p)%(ell*ell) for x in range(ell*ell)),'Root modulo ell squared')
    print('No lift: ell, p, d, trace, count =',ell,p,r,t,n)
    require(sorted([e for e,_,_ in small]+[ell]+([2] if label=='E' else []))
            ==[2,3,5,7,11,13,17,67], 'Missing prime')


def main():
    points()
    element = 2*d+5   # (5+sqrt(17))/2 for the larger root
    unit = 4*d+9      # 4+sqrt(17)
    require(norm(element)==2 and norm(unit)==-1,'Class group or unit data')
    t = K(1)
    for _ in range(12):
        t=t*unit
    B = abs(norm(t-1))
    require(B==82540140800==2**8*5**2*13**2*17*67**2,'Twisted norm')
    print('Twisted unit norm',B)
    verify('E',E,(300686193+131835015*d)/32,Q(141420761,9216),2**12*3**4,3,
           [(3,13,8),(7,13,8),(11,13,8),(13,19,2),(17,43,25),(67,13,8)],
           (5,101,13))
    verify('F',F,(-35117293085-15397054075*d)/67108864,-Q(60698457,40960),Q(25,64),5,
           [(2,13,8),(3,17,3),(5,19,2),(7,13,8),(11,17,3),(17,19,2),(67,17,3)],
           (13,53,4))
    print('All arithmetic checks passed.')


if __name__ == '__main__':
    main()
