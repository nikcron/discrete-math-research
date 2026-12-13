"""Verify the exact invariants and finite Frobenius inputs for the 10/11 pair.

All field arithmetic uses Q[d] with d^2 = 2. Run python3 -I check-galois.py.
"""
from fractions import Fraction as R
from math import gcd,isqrt
from pathlib import Path
import runpy

spec=runpy.run_path(str(Path(__file__).with_name('check-templates.py')))
K=spec["Element"]
K.T, K.S=0,2
d=K(0,1)
E=(-d-R(3,2),4*d+6,-3*d-R(7,2))
F=(-3*d/4-1,d/2+1,-3*d/4-1)
require=spec['require']


def norm(x):
    return x.x**2 - 2*x.y**2


def show(s):
    return f'({s.x})+({s.y}) d'


def model(form):
    h,a,b=form
    c3=h-a*h+b*h*h-h*h*h
    c2=a-2*b*h+3*h*h
    c1=b-3*h
    return c2,c1*c3,c3*c3


def invariants(coefs):
    a,b,c=coefs
    D=a*a*b*b-4*b*b*b-4*a*a*a*c-27*c*c+18*a*b*c
    j=256*(a*a-3*b)*(a*a-3*b)*(a*a-3*b)/D
    return D,j


def rational_mod(x,p):
    return x.numerator*pow(x.denominator,-1,p) % p


def residue(v,p,r):
    return (rational_mod(v.x,p)+r*rational_mod(v.y,p))%p


def prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))


def trace(curve,p,r):
    require(prime(p) and (r*r-2)%p==0,'Wrong residue field')
    require(residue(invariants(curve)[0],p,r)!=0,'Singular reduction')
    a,b,c=(residue(x,p,r) for x in curve)
    n=1+sum((y*y-((x+a)*x+b)*x-c)%p==0 for x in range(p) for y in range(p))
    return p+1-n


def resultant(p,t):
    # For Frobenius roots a,b, compute p^12+1-(a^12+b^12).
    u,v=2,t
    for _ in range(2,13):
        u,v=v,t*v-p*u
    return p**12+1-v


def verify(label,coeff,expD,expj,bad,small,lifts):
    curve=model(coeff)
    D,j=invariants(curve)
    print(label,'D =',show(D),'norm',norm(D))
    print(label,'j =',show(j),'norm',norm(j))
    require(D==expD and j==expj,'Incorrect curve invariants')
    p,r=bad
    a,b,c=curve
    require(residue(D,p,r)==0 and residue(a*a-3*b,p,r)!=0,'Bad reduction input failed')
    cert=[]
    for p,r in [(7,3),(17,6),(17,11)]:
        t=trace(curve,p,r)
        cert.append((p,r,t,resultant(p,t)))
    G=gcd(*(a[-1] for a in cert))
    print('Frobenius (p,d mod p,trace,resultant)',cert)
    print('Resultant gcd',G)
    require(G=={'E':800,'F':4928}[label],'Unexpected resultant gcd')
    for ell,p,r in small:
        t=trace(curve,p,r)
        require(ell!=p and prime(ell) and all((x*x-t*x+p)%ell for x in range(ell)),
                'Reducibility test failed')
        print('No root: ell, p, d, trace =',ell,p,r,t)
    for ell,p,r in lifts:
        t=trace(curve,p,r)
        n=p+1-t
        require(prime(ell) and (p-1)%ell==0 and n%ell==0 and n%(ell*ell)!=0,
                'Lift condition failed')
        require(all((x*x-t*x+p)%(ell*ell) for x in range(ell*ell)),'Root modulo ell squared')
        print('No lift: ell, p, d, trace, count =',ell,p,r,t,n)
    require(sorted(e for e,_,_ in small+lifts)==[2,3,5,7,11,13,17],'Missing prime')


def main():
    unit=K(1)
    for _ in range(12):
        unit=unit*(1+d)
    B=abs(norm(unit-1))
    print('Twisted unit norm',B)
    require(B==39200,'Incorrect unit norm')
    verify('E',E,44774+31660*d,-R(4417443,992)+d*R(2387475,496),(31,23),
           [(3,17,6),(7,17,6),(11,17,6),(13,7,3),(17,7,3)],
           [(2,7,3),(5,31,8)])
    verify('F',F,-R(271,4)-d*R(1533,32),-R(998961,184)-d*R(4758131,1472),(23,18),
           [(2,7,3),(3,7,3),(5,17,6),(7,23,5),(13,7,3),(17,23,5)],
           [(11,23,5)])
    print('All arithmetic checks passed.')


if __name__=='__main__':
    main()
