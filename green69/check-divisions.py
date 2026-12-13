"""Interval certificate for two pairs of cyclic groups with nine common marks.

Use python3 -I check-divisions.py in this directory. The small common points
are verified separately in check-templates.py. The only greater precision
operation is math.isqrt on nonnegative integers. No floating point is used.
"""
from math import isqrt
from pathlib import Path
import runpy

SCALE = 10**110
ROOTS = (
    "319.20010739378285317118955184003419350621894111483975217273982884011117985283112856067179336322638",
    "86.75900616398592170764738938227690458839226115598506945994791401318240622258023719752930002884645",
)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


class Box:
    """Closed interval [lo/SCALE,hi/SCALE]. All operations round outwards."""
    __slots__ = ("lo","hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi
        require(isinstance(self.lo,int) and isinstance(self.hi,int)
                and self.lo <= self.hi, 'Invalid interval')

    def __add__(self, other):
        y = box(other)
        return Box(self.lo+y.lo, self.hi+y.hi)

    def __neg__(self):
        return Box(-self.hi,-self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = box(other)
        a,b = self.lo, self.hi
        c,d = y.lo, y.hi
        s = (a*c,a*d,b*c,b*d)
        return Box(min(s)//SCALE, -((-max(s))//SCALE))

    def __truediv__(self, other):
        y = box(other)
        require(y.sign(), 'Division by a possible zero')
        return self * Box(SCALE**2//y.hi, -((-SCALE**2)//y.lo))

    def sqrt(self):
        require(self.lo >= 0, 'Square root domain')
        return Box(isqrt(self.lo*SCALE), isqrt(self.hi*SCALE)+1)

    def sign(self):
        return 1 if self.lo > 0 else -1 if self.hi < 0 else 0

    __radd__ = __add__
    __rmul__ = __mul__


def box(x):
    return x if isinstance(x,Box) else Box(SCALE*x)


def root_enclosure(decimal):
    a,b = decimal.split('.')
    q = 10**len(b)
    require(SCALE % q == 0, 'Precision is too low')
    v = int(a+b)
    return Box((v-2)*(SCALE//q),(v+2)*(SCALE//q))


def group(N,M,h,a,b,seed):
    # L=hU+V, X=c3 U/L, Y=c3 W/L.
    c3 = h-a*h+b*h*h-h*h*h
    a2 = a-2*b*h+3*h*h
    a4 = c3*(b-3*h)
    a6 = c3*c3
    require(c3.sign(), 'Degenerate model')
    target = c3/h  # A=(X,Y)=(target,target)
    require(target.sign(), 'Target is a point of order two')

    def start(X):
        square = ((X+a2)*X+a4)*X+a6
        require(square.lo > 0, 'No regular negative branch')
        return X, -square.sqrt()

    def ladder(Q,n):
        pts = [None,Q]
        for j in range(2,n+1):
            if j%2 == 0:
                x,y = pts[j//2]
                u = x
                slope = (3*x*x+2*a2*x+a4)/(2*y)
            else:
                x,y = pts[j-1]
                u,v = Q
                slope = (y-v)/(x-u)
            X = slope*slope-a2-x-u
            pts.append((X,slope*(x-X)-y))
        return pts

    r = N//M
    require(r*M == N and N%2 == 0, 'Unexpected group orders')
    z = root_enclosure(seed)
    P = ladder(start(z),N//2)
    def sign(X):
        return (ladder(start(Box(X)),r)[r][0]-target).sign()
    require(sign(z.lo)*sign(z.hi) == -1, 'Intermediate value test failed')
    require(P[r][1].sign()*target.sign() == -1, 'Incorrect sign of multiple')
    # The interval therefore contains an input giving [r]Q = -A.
    # This implies [N]Q=O. Check distinct classes through N/2.
    for j in range(1,N//2):
        require(P[j][1].sign(), 'Unexpected point of order two')
        require(P[j][0].lo > P[j+1][0].hi, 'Overlapping abscissae')
    require(P[-1][1].sign()==0, 'Half-period inconsistent')
    P.extend((x,-y) for x,y in reversed(P[1:-1]))
    require(len(P)==N,'Incorrect list size')
    print(f'Order {N}. Verified [{r}]Q = -A with exact order by separation.')
    return [(box(0),box(0),box(1))]+[(x,c3-h*x,y) for x,y in P[1:]]


def project(p):
    u,v,w = p
    den = 11*u+7*v+w
    return (u+13*v)/den, v/den


def check_lines(lines,first,second):
    by_x = sorted(lines, key=lambda p:p[0].lo)
    require(all(p[0].hi < q[0].lo for p,q in zip(by_x,by_x[1:])),
            'Vertical or repeated point')
    tests = 0
    for i in first:
        x,y = lines[i]
        slopes = [((v-y)/(u-x),j) for j,(u,v) in enumerate(lines) if i!=j]
        slopes.sort(key=lambda t:t[0].lo)
        # Compare each second-exclusive interval to all earlier intervals,
        # and every interval to all earlier second-exclusive intervals.
        previous = special = None
        for z,j in slopes:
            if j in second:
                require(previous is None or previous < z.lo, 'Possible mixed line')
                special = z.hi
                tests += 1
            else:
                require(special is None or special < z.lo, 'Possible mixed line')
            previous = z.hi if previous is None else max(previous,z.hi)
    print(f'Checked all {tests} joining lines between exclusive points.')
    require(tests==len(first)*len(second),'Wrong number of checks')


def main():
    spec = runpy.run_path(str(Path(__file__).with_name('check-templates.py')))
    spec['main']()
    verify(spec,22,200,(
        "3.09623460441427467515206128068562045818399101542211181041897577465621551011387757959420115239941",
        "287.18436804663058511989493925562449742584196270566151945132194227970596562557368139015156140933125",
    ))
    verify(spec,220,110,ROOTS)


def verify(spec,N,M,seeds):
    d = -box(2).sqrt()
    E = group(N,11,-3*d/4-1,d/2+1,-3*d/4-1,seeds[0])
    F = group(M,10,-d-box(3)/2,4*d+6,-3*d-box(7)/2,seeds[1])
    # Compute the common indices from the exact base groups.
    K, R = spec['Element'], spec['Q']
    K.T, K.S = 0,2
    z = K(0,1)
    U = spec['group']((11,-3*z/4-1,z/2+1,-3*z/4-1))
    V = spec['group']((10,-z-R(3,2),4*z+6,-3*z-R(7,2)))
    common = [((-(N//11)*i)%N,(-(M//10)*V.index(p))%M) for i,p in enumerate(U) if p in V]
    require(len(common)==9,'Expected exactly nine base points')
    I = {i for i,j in common}
    J = {j for i,j in common}
    L = list(map(project, E+[p for j,p in enumerate(F) if j not in J]))
    require(len(L)==N+M-9, 'Incorrect union size')
    check_lines(L, set(range(N))-I,set(range(N,len(L))))
    print(len(L),'points. No mixed triples, hence no four collinear.')
    print('Rich ordered pairs',N**2+M**2-3*len(L)-71)


if __name__ == '__main__':
    main()
