"""Verify the explicit two-mark savings on the two nodal groups.

Run with Python 3.10+ and the three companion check scripts. No floating
point tests are used. A finite field gives the candidate collinearities,
then reduction modulo a cyclotomic polynomial proves every one of them.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import runpy

here = Path(__file__).resolve().parent
tools = runpy.run_path(str(here/'check-small-caps.py'))
require = tools['require']


def configuration(g, mode):
    n = 4*g
    require(g%2==1 and g%3==0 and g%9!=0, 'Order of small group')
    p, w, roots, inv = tools['reduction'](n)
    tab = tools['powers'](n)
    grad, third = n//6, n//3
    marks = []

    def zero(terms):
        coeffs = {}
        for j,c in terms:
            for i,t in tab[j%n]:
                coeffs[i] = coeffs.get(i,0)+c*t
        return not any(coeffs.values())

    def add(i,terms):
        i %= n
        # The real structure is x -> 1/conj(x), z -> gamma x conj(z)
        # on the chart |x|=1. Powers represent z in Q(w).
        require(zero(terms+[(grad+i-e,-c) for e,c in terms]), 'Real mark')
        z = sum(c*roots[e%n] for e,c in terms)%p
        on_red = (z-roots[2*i%n]-roots[(grad-i)%n])%p==0
        require(on_red==(len(marks)<n), 'First group membership')
        marks.append((i,z,terms))

    for i in range(n):
        add(i,[(2*i,1),(grad-i,1)])
    for i in range(0,n,4):
        if 3*i%n:
            add(i,[(grad+2*i,1),(-i,1)])
    for j in range(3):
        add(n//2+third*j,[])
    require(len(marks)==5*g, 'Base group sizes')
    if mode=='join':
        # The added marks are on the verticals y=w^4 and w^8.
        # Their join z=101-100 gamma+(101 gamma-100)x goes through P(1).
        for i in (4,8):
            add(i,[(0,101),(grad,-100),(i,-100),(grad+i,101)])
    elif mode=='fixed':
        add(n//2,[(third,1)])
        add(-n//12,[(0,1),(n//12,1)])
    elif mode!='base':
        raise ValueError(mode)
    require(len({(i,z) for i,z,_ in marks})==len(marks), 'Collision')

    def check_line(P,Q,T):
        i,_,a = P
        j,_,b = Q
        k,_,c = T
        # Determinant of the rows [1, x, z] over the cyclotomic field.
        return zero([(u+e,s*v) for u,s,t in
          ((j,1,c),(i,-1,c),(k,1,a),(j,-1,a),(i,1,b),(k,-1,b))
          for e,v in t])

    counts = Counter()
    for pos,P in enumerate(marks):
        i,u,_ = P
        rays = {}
        for Q in marks[pos+1:]:
            j,v,_ = Q
            slope = (v-u)*inv[j-i]%p if i!=j else -1
            if slope in rays:
                first,b = rays[slope]
                require(check_line(P,first,Q), 'Extraneous collinearity in reduction')
                rays[slope] = first,b+1
            else:
                rays[slope] = Q,2
        counts.update(b for _,b in rays.values())
    hist = {j:counts[j]-counts[j+1] for j in sorted(counts)}
    N = len(marks)
    require(max(hist)<=4 and min(hist.values())>=0,'Cap')
    require(sum(s*j*(j-1) for j,s in hist.items())==N*(N-1),'Pair partition')
    R = N*(N-1)-2*hist[2]
    bonus = R-(17*g*g+15*g-66)
    return p,w,hist,N,R,bonus


def main():
    for g in (3,15,21,33,39,51,75):
        for mode in ('base','fixed','join'):
            if g==3 and mode=='join':
                continue
            p,w,hist,N,R,B = configuration(g,mode)
            expected = {'base':0,'fixed':54,'join':18}[mode]
            require(B==expected, 'Gain in the example')
            print(f'g {g}  {mode}  n {N}  prime {p}  root {w}')
            print(f'  lines {hist}  rich {R}  gain {B}  surplus {R-Fraction(17,25)*N*N}')
            if mode!='base' and g>=15:
                require(4*g>9+N-4*g,'Largest cubic via restriction')
                if mode=='fixed' or g>=39:
                    require(25*R>17*N*N,'Density')
                    require((8*N-5+9)//10==4*g+2,'Saving')


if __name__=='__main__':
    main()
