"""Verify the finite residual point sets for the two reflected cubics.

Use python3 -I check-reflections.py. All coordinates are real enclosures
obtained by rational operations and integer square roots.
"""
from pathlib import Path
import runpy

root = Path(__file__).parent
iv = runpy.run_path(str(root/'check-divisions.py'))
Box, box = iv["Box"], iv["box"]
require = iv["require"]
S = iv["SCALE"]
GROUND = '1441882.52567219560243025327163179943638272890019287858838747303050207905268000311728619814454500124609'


def real_group():
    d = (box(5).sqrt()-1)/2
    h,a,b = -5*d-8, -2*d-3, -d-2
    c3 = h-a*h+b*h*h-h*h*h
    a2 = a-2*b*h+3*h*h
    a4 = c3*(b-3*h)
    a6 = c3*c3
    require(c3.sign(), 'Cubic conversion failed')

    def ladder(x,n):
        f = ((x+a2)*x+a4)*x+a6
        require(f.lo>0, 'Nonpositive radicand')
        Q = (x,-f.sqrt())
        P = [None,Q]
        for j in range(2,n+1):
            if j%2==0:
                u,v = P[j//2]
                z = u
                s = (3*u*u+2*a2*u+a4)/(2*v)
            else:
                u,v = P[j-1]
                z,w = Q
                s = (v-w)/(u-z)
            X = s*s-a2-u-z
            P.append((X,s*(u-X)-v))
        return P

    seed = iv["root_enclosure"](GROUND[:84])
    P = ladder(seed,600)
    def sign(x):
        return ladder(Box(x),120)[120][0].sign()
    require(sign(seed.lo)*sign(seed.hi)==-1, 'No root certified')
    require(P[120][1].sign()*c3.sign()==-1, 'Incorrect sign')
    for j in range(1,600):
        require(P[j][1].sign(), 'Unexpected order two')
        require(P[j][0].lo > P[j+1][0].hi, 'Overlapping abscissae')
    require(P[600][1].sign()==0, 'Half period failure')
    P.extend((x,-y) for x,y in reversed(P[1:-1]))
    require(len(P)==1200,'Incorrect group size')
    print('Verified [120]Q = -C and order 1200 by separate abscissae.',flush=True)
    return [(box(0),box(0),box(1))]+[(x,c3-h*x,y) for x,y in P[1:]]


def finite():
    spec = runpy.run_path(str(root/'check-templates.py'))
    K=spec['Element']
    K.T=-1
    K.S=1
    d=K(0,1)
    P=spec['group']((10,-5*d-8,-2*d-3,-d-2))
    F=spec['group']((10,5*d+8,-2*d-3,d+2))
    require(P[3]==(K(0),K(1),K(1)),'Unexpected C')
    require([i for i,p in enumerate(P) if p not in F]==[5],'Common points')
    require([i for i,p in enumerate(F) if p not in P]==[5],'Common points')
    A = real_group()
    I = {i*120 for i in range(10) if i!=5}
    B = [(-x,y,z) for i,(x,y,z) in enumerate(A) if i not in I]
    U = list(map(iv['project'],A+B))
    print('Union size',len(U),flush=True)
    require(len(U)==2391,'Incorrect union size')
    iv['check_lines'](U,set(range(1200))-I,set(range(1200,len(U))))
    print('No mixed triples in the two order-1200 groups.')


if __name__ == '__main__':
    finite()
