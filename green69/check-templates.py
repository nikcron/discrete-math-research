"""Check the three quadratic-field configurations in Tangent orders.

Run with python3 -I check-templates.py. No extension packages are used.
The cubic has equation
    h U^3 + a U^2 V + b U V^2 + V^3 - (h U + V) W^2 = 0.
The chosen quadratic element d satisfies d^2 = T*d + S.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


class Element:
    """An element x + y*d. The rational pair (T,S) is fixed within a case."""
    T = Q(0)
    S = Q(0)

    def __init__(self, x, y=0):
        self.x, self.y = Q(x), Q(y)

    def __bool__(self):
        return bool(self.x or self.y)

    def __eq__(self, rhs):
        return not bool(self-rhs)

    def __neg__(self):
        return Element(-self.x,-self.y)

    def __add__(self, rhs):
        if not isinstance(rhs, Element):
            rhs = Element(rhs)
        return Element(self.x+rhs.x,self.y+rhs.y)

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return lhs + (-self)

    def __mul__(self, rhs):
        if not isinstance(rhs, Element):
            rhs = Element(rhs)
        c = self.y*rhs.y
        return Element(self.x*rhs.x+self.S*c,
                       self.x*rhs.y+self.y*rhs.x+self.T*c)

    def __truediv__(self, rhs):
        if not isinstance(rhs, Element):
            return Element(self.x/rhs,self.y/rhs)
        conj = Element(rhs.x+self.T*rhs.y,-rhs.y)
        return self*conj / (rhs*conj).x

    __radd__ = __add__
    __rmul__ = __mul__


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def dot(p,q):
    return sum(x*y for x,y in zip(p,q))


def cross(p,q):
    a,b,c = p
    u,v,w = q
    return b*w-c*v, c*u-a*w, a*v-b*u


def combine(p,q,a,b):
    return tuple(a*x+b*y for x,y in zip(p,q))


def normalize(p):
    require(any(p), 'Zero homogeneous point')
    u = next(x for x in p if x)
    return tuple(Element(1)*x/u for x in p)


O = (Element(0),Element(0),Element(1))
A = (Element(1),Element(0),Element(1))


def gradient(p,form):
    h,a,b = form
    u,v,w = p
    return (3*h*u*u+2*a*u*v+b*v*v-h*w*w,
            a*u*u+2*b*u*v+3*v*v-w*w,
            -2*(h*u+v)*w)


def add(p,q,form):
    def grad(t):
        return gradient(t,form)
    if p == q:
        # Use a second vector on the tangent at p.
        q = next(cross(grad(p),r) for r in (A,O,(0,1,1))
                 if any(cross(p,cross(grad(p),r))))
        x,y,z = combine(p,q,dot(grad(q),q)/3,-dot(grad(q),p))
    else:
        x,y,z = combine(p,q,dot(grad(q),p),-dot(grad(p),q))
    return normalize((x,y,-z))


def group(case):
    n,h,a,b = case
    form = (h,a,b)
    # Binary cubic h U^3 + a U^2 V + b U V^2 + V^3.
    disc = a*a*b*b-4*h*b*b*b-4*a*a*a-27*h*h+18*h*a*b
    at_flex = h-a*h+b*h*h-h*h*h
    require(h and disc and at_flex, 'Failed smoothness or flex test')
    points = [O]
    for _ in range(n):
        points.append(add(A,points[-1],form))
    require(points.pop()==O, 'Incorrect group length')
    require(all(p!=q for p,q in combinations(points,2)), 'Repeated point')
    require(all(not dot(gradient(p,form),p) for p in points), 'Point off cubic')
    require(all((not dot(cross(points[i],points[j]),points[k])) ==
                ((i+j+k)%n==0) for i,j,k in combinations(range(n),3)),
            'Unexpected group incidence')
    return points


def verify(T,S,e,f,expected):
    Element.T, Element.S = Q(T), Q(S)
    ds = Element.T**2+4*Element.S
    v = ds.numerator*ds.denominator
    require(v>0 and isqrt(v)**2!=v, 'Field is not real quadratic')
    require(e[1:]!=f[1:], 'Same normalized form')
    P, Qset = group(e), group(f)
    union = P + [p for p in Qset if p not in P]
    require(len(union)==len(P)+len(Qset)-9,'Wrong intersection size')
    lines = set()
    for p,q in combinations(union,2):
        line = cross(p,q)
        ix = tuple(i for i,r in enumerate(union) if not dot(line,r))
        require(len(ix)<=3,'Four collinear points')
        if len(ix)==3:
            lines.add(ix)
            require(any(all(union[i] in group0 for i in ix) for group0 in (P,Qset)),
                    'Mixed line')
    common = [t for t in lines if all(union[i] in P and union[i] in Qset for i in t)]
    require(len(common)==8 and len(lines)==expected,'Wrong counts')
    print(f'Orders {len(P)}, {len(Qset)}. Union {len(union)}, common 9.')
    print(f'  Common triples 8, total {len(lines)}, rich ordered pairs {6*len(lines)}.')
    print('  Shared indices',[(i,Qset.index(p)) for i,p in enumerate(P) if p in Qset])


def main():
    d = Element(0,1)
    # Only rational-linear expressions appear in each input.
    verify(0,2,(11,-3*d/4-1,d/2+1,-3*d/4-1),
           (10,-d-Q(3,2),4*d+6,-3*d-Q(7,2)),19)
    verify(-1,1,(10,-5*d-8,-2*d-3,-d-2),
           (10,5*d+8,-2*d-3,d+2),16)
    verify(Q(-5,2),Q(-1,2),(10,5*d/2+Q(11,2),7*d+18,13*d/2+Q(23,2)),
           (13,13*d/8+Q(27,8),7*d/4+Q(21,4),21*d/8+Q(35,8)),26)
    print('All checks passed for both real embeddings of each quadratic field.')


if __name__ == '__main__':
    main()
