"""An exact interval check on 249 points of the (10,13) template.

All noninteger computations use rational numbers and integer square roots.
Run python3 -I check-thirteen.py.
"""
from pathlib import Path
import runpy

root = Path(__file__).parent
iv = runpy.run_path(str(root/'check-divisions.py'))
spec = runpy.run_path(str(root/'check-thirteen-data.py'))
Box, box, require = iv['Box'],iv['box'],iv['require']
seeds = (
    "765.53863763829769487202149212201060823555722847924260070310875925090490386081940117",
    "2917.17109176105569593763554094494230890919758017647624762021099506004846069350830254",
)


def make_group(n,r,seed,coeff,target,translate=None):
    h,a,b = coeff
    c3 = h-a*h+b*h*h-h*h*h
    a2,a4,a6 = a-2*b*h+3*h*h,c3*(b-3*h),c3*c3
    require(c3.sign(), 'Cubic conversion failed')

    def add(P,Q,twice=False):
        if P is None:
            return Q
        x,y = P
        u,v = Q
        if twice:
            require(Q is P, 'Different inputs in doubling')
            slope = (3*x*x+2*a2*x+a4)/(2*y)
        else:
            slope = (y-v)/(x-u)
        X = slope*slope-a2-x-u
        return X,slope*(x-X)-y

    def ladder(x,k):
        f = ((x+a2)*x+a4)*x+a6
        require(f.lo>0, 'Nonpositive radicand')
        P = [None,(x,-f.sqrt())]
        for j in range(2,k+1):
            if j%2==0:
                P.append(add(P[j//2],P[j//2],True))
            else:
                P.append(add(P[j-1],P[1]))
        return P

    z = iv['root_enclosure'](seed)
    P = ladder(z,n//2)
    tx,ty = target
    def sign(t):
        return (ladder(Box(t),r)[r][0]-tx).sign()
    require(sign(z.lo)*sign(z.hi)==-1, 'No root certified')
    require(P[r][1].sign()*ty.sign()==1, 'Incorrect target sign')
    require(n in (25,208) and r==(5 if n==25 else 16),'Incorrect order')
    for j in range(1,n//2):
        require(P[j][1].sign(), 'Unexpected point of order two')
        require(P[j][0].lo > P[j+1][0].hi, 'Overlapping abscissae')
    if n%2==0:
        require(P[-1][1].sign()==0,'Half-period inconsistent')
        P.extend((x,-y) for x,y in reversed(P[1:-1]))
    else:
        require(P[-1][1].sign(),'Unexpected point of order two')
        P.extend((x,-y) for x,y in reversed(P[1:]))
    require(len(P)==n, 'Incorrect cyclic group size')
    if translate is not None:
        P += [add(p,translate) for p in P]
    print('Verified division by',r,'and exact cyclic order',n)
    return [(box(0),box(0),box(1))]+[(x,c3-h*x,y) for x,y in P[1:]]


def main():
    common = spec['points']()
    d = (box(17).sqrt()-5)/4
    E = ((5*d+11)/2,7*d+18,(13*d+23)/2)
    F = ((13*d+27)/8,(7*d+21)/4,(21*d+35)/8)
    # [5]Q = [8]A on E; append the translate by T=[5]A.
    P = make_group(25,5,seeds[0],E,(39+17*d,-178-78*d),(-17-7*d,box(0)))
    # [16]Q = [9]A on F.
    R = make_group(208,16,seeds[1],F,((149+67*d)/16,(-339-149*d)/8))
    # A = [10]Q+T on E and A = [48]Q on F.
    I = {(10*i)%25+25*(i%2) for i,_ in common}
    J = {(48*j)%208 for _,j in common}
    require(len(I)==len(J)==9,'Lost a shared point')
    U = list(map(iv['project'],P+[p for j,p in enumerate(R) if j not in J]))
    print('Union size',len(U))
    require(len(U)==249 and len(P)==50,'Incorrect union size')
    iv['check_lines'](U,set(range(50))-I,set(range(50,len(U))))
    print('No mixed triples in the indicated groups of orders 50 and 208.')


if __name__ == '__main__':
    main()
