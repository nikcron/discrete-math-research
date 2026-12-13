"""Exclude the final mixed tangencies in the two odd-order cases.

The curves and groups are checked over a quadratic field by the scripts
for the 10/11 and 10/13 templates. Here we test necessary conditions at
one good prime of each field. All polynomial gcds are in the residue field.
Only Python's standard library is needed.
"""
from functools import lru_cache
from pathlib import Path
import runpy


class Poly:
    """Ascending coefficients in one prime field."""
    p = 0

    def __init__(self,*v):
        self.v = [c % self.p for c in v]
        while self.v and self.v[-1] == 0:
            self.v.pop()

    def __bool__(self):
        return bool(self.v)

    def __len__(self):
        return len(self.v)

    def __repr__(self):
        return str(self.v)

    def __add__(self,rhs):
        b = poly(rhs)
        a = self.v + [0]*max(0,len(b)-len(self))
        for i,x in enumerate(b.v):
            a[i] += x
        return Poly(*a)

    def __neg__(self):
        return Poly(*(-x for x in self.v))

    def __sub__(self,rhs):
        return self+(-rhs)

    def __rsub__(self,lhs):
        return -self+lhs

    def __mul__(self,rhs):
        b = poly(rhs)
        v = [0]*(len(self)+len(b))
        for i,x in enumerate(self.v):
            for j,y in enumerate(b.v):
                v[i+j] += x*y
        return Poly(*v)

    def __pow__(self,n):
        if n<0:
            raise ValueError('Negative exponent')
        a = Poly(1)
        for _ in range(n):
            a *= self
        return a

    def monic(self):
        return self*pow(self.v[-1],-1,self.p) if self else self

    def divmod(self,d):
        v = self.v.copy()
        q = [0]*max(0,len(v)-len(d)+1)
        t = pow(d.v[-1],-1,self.p)
        for i in range(len(q)-1,-1,-1):
            q[i] = v[i+len(d)-1]*t % self.p
            for j,z in enumerate(d.v):
                v[i+j] = (v[i+j]-q[i]*z) % self.p
        return Poly(*q),Poly(*v)

    def __mod__(self,d):
        return self.divmod(d)[1]

    def gcd(self,d):
        a,b = self,d
        while b:
            a,b = b,a%b
        return a.monic()

    def strip(self,x):
        """Remove all occurrences of the root x."""
        f,d = self,Poly(-x,1)
        if not f:
            raise ArithmeticError('Zero polynomial')
        while True:
            q,r = f.divmod(d)
            if r:
                return f
            f = q

    __radd__=__add__
    __rmul__=__mul__


def poly(c):
    return c if isinstance(c,Poly) else Poly(c)


def test_torsion(f,coeff,odd,xT):
    """For roots x of f, compute [n]x as a homogeneous pair mod f.

    For odd=11 test E[200].  For odd=13 test both [25]P=O and [25]P=T.
    """
    a,b,c = coeff
    x = Poly(0,1)

    @lru_cache(None)
    def mul(n):
        if n==1:
            return x,Poly(1)
        u,v = mul(n//2)
        if n%2==0:
            r = (u**2-b*v**2)**2-4*c*v**3*(2*u+a*v)
            s = 4*v*(u**3+a*u**2*v+b*u*v**2+c*v**3)
        else:
            w,z = mul(n//2+1)
            s = (u*z-w*v)**2
            r = 2*((u*w+b*v*z)*(u*z+w*v)+2*v*z*(a*u*w+c*v*z))-x*s
        return r%f,s%f

    if odd==11:
        _,test = mul(200)
    else:
        num,den = mul(25)
        test = den*(num-xT*den)%f
    return f.gcd(test)


def one(odd,p,d,verbose=True):
    path = 'check-galois.py' if odd==11 else 'check-thirteen-data.py'
    lib = runpy.run_path(str(Path(__file__).with_name(path)))
    K, E, F, spec = (lib[t] for t in ('K','E','F','spec'))
    model,inv,req = (lib[t] for t in ('model','invariants','require'))
    def red(z):
        return lib['residue'](z,p,d)
    req(lib['prime'](p) and p>13,'Invalid prime')
    req((d*d-2 if odd==11 else 2*d*d+5*d+1)%p==0,'Bad field parameter')
    req(red(inv(model(E))[0]) and red(inv(model(F))[0]),'Singular reduction')
    Poly.p = p
    h,r,s = E
    k = h-r*h+s*h*h-h*h*h
    req(red(k),'Singular coordinate change')
    coeff = a,b,c = tuple(red(v) for v in model(E))
    x = Poly(0,1)
    cubic = x**3+a*x**2+b*x+c
    deriv = 3*x**2+2*a*x+b
    A = spec['group']((10,)+E)
    B = spec['group']((odd,)+F)
    common = [z for z in A if z in B]
    req(len(common)==9 and A[5] not in common,'Wrong intersection')
    # A tangency at one of the ten points has its companion there too.
    # Check all such lines before stripping these roots from the polar.
    for i,P in enumerate(A):
        if P in B and A[-2*i%10] in B:
            continue
        if P==A[-2*i%10]:
            continue
        tangent = spec['gradient'](P,E)
        req(all(spec['dot'](tangent,Q) for Q in B if Q not in A),
            'Mixed triple at a point of the ten-cycle')
    shape_b = K(0,1)/2-1 if odd==11 else K(0,1)+K(3)/2
    shape_d = K(0,1)
    for u,v in [(0,1),(shape_b,-1-shape_b),(shape_d,1+shape_d)]:
        req(spec['normalize']((u,v,1)) in common,'Missing normalized mark')
    def coords(point):
        u,v,w = point
        return tuple(red(t) for t in (k*u,k*w,h*u+v))
    def abscissa(point):
        u,_,w = coords(point)
        return u*pow(w,-1,p)%p
    xT = abscissa(A[5])
    known = {abscissa(z) for z in common if z!=A[0]}
    req(len(known)==4 and xT not in known,'Bad specialization')
    # A mixed line tangent to E must go through a point of B off E.
    # Test the polar conic after elimination of y.
    records = []
    for i,W in enumerate(B):
        if W in A:
            continue
        u,v,w = coords(W)
        g = (deriv*(u-w*x)+2*w*cubic)**2-4*v*v*cubic
        req(len(g)>0,'Identically zero polar')
        for t in known|{xT}:
            g = g.strip(t)
        residual = test_torsion(g,coeff,odd,xT)
        records.append(('E',i,len(g)-1,g.monic(),residual))
    # A mixed line tangent to F at P must have at least one of
    # P,-2P outside E and must meet E off the common set.
    for i,P in enumerate(B):
        if P in A and B[-2*i%odd] in A:
            continue
        U,V,W = spec['gradient'](P,F)
        line = red(U-h*V)*x+red(k*V)
        g = line**2-red(W)**2*cubic
        req(len(g)>0,'Identically zero line test')
        for t in known:
            g = g.strip(t)
        residual = test_torsion(g,coeff,odd,xT)
        records.append(('F',i,len(g)-1,g.monic(),residual))
    if verbose:
        print(f'Orders 10 and {odd}, prime {p}, image of d = {d}, x(T) = {xT}')
        print('Tangent side, opposite or tangent index, degree, monic test, gcd')
        for row in records:
            print(*row)
    for row in records:
        req(len(row[-1])==1,'Possible residual torsion '+str(row[-1]))
    if verbose:
        print('All',len(records),'residual torsion tests passed.')


if __name__=='__main__':
    one(11,23,5)
    one(13,17,3)
