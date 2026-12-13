"""Exact Taylor calculation for the two smooth cubics in Green 69.

Run python3 -I check-grid.py. The only analytic input is the expansion
of the inverse normalized angle in the accompanying proof. All arithmetic
after this input uses a truncated polynomial ring over the rationals.
"""
from fractions import Fraction as F


class Jet:
    """Q[l,e]/(l^3, e^2). e differentiates one input at a time."""
    def __init__(self, value=0, **terms):
        self.data = {(0, 0): F(value)}
        for key, c in terms.items():
            self.data[key.count('l'), key.count('e')] = F(c)

    def __getitem__(self, exps):
        return self.data.get(exps, F(0))

    def __neg__(self):
        return self * -1

    def __add__(self, rhs):
        if not isinstance(rhs, Jet):
            rhs = Jet(rhs)
        a = Jet()
        a.data = {k: self[k] + rhs[k] for k in self.data.keys() | rhs.data.keys()}
        return a

    __radd__ = __add__

    def __sub__(self, rhs):
        return self + (-rhs)

    def __rsub__(self, lhs):
        return lhs + (-self)

    def __mul__(self, rhs):
        if not isinstance(rhs, Jet):
            rhs = Jet(rhs)
        z = Jet()
        for (i, j), c in self.data.items():
            for (p, q), d in rhs.data.items():
                if i+p < 3 and j+q < 2:
                    k = i+p, j+q
                    z.data[k] = z[k] + c*d
        return z

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            raise ValueError(n)
        z = Jet(1)
        for _ in range(n):
            z = z*self
        return z

    def __truediv__(self, rhs):
        if not isinstance(rhs, Jet):
            return self * (1/F(rhs))
        c = rhs[0, 0]
        u = 1 - rhs*(1/c)
        # Every fourth power in (l,e) vanishes.
        return (self*(1/c)) * (1 + u + u**2 + u**3)

    def __rtruediv__(self, lhs):
        return Jet(lhs) / self


def det(v, w):
    return v[0]*w[1] - v[1]*w[0]


def vec(x):
    # x=tan(a), u=a+shift. First recover tan(u) by the addition law.
    l = Jet(l=1)
    s3 = 3*x - x**3
    c3 = 1 - 3*x**2
    sn = 2*s3*c3 / (1 + x**2)**3
    cs = (c3**2 - s3**2) / (1 + x**2)**3
    shift = l*sn/4 + l**2 * (7*sn/8 + (2*sn*cs)/32)
    t = (x + shift) / (1 - x*shift)  # tan(shift)=shift modulo l^3
    # Compute Z/cos(u) by two iterations of the cubic equation.
    q = 1 + t**2
    r = (3*t - t**3)/q
    h = r
    for _ in range(2):
        h = r + l*h**3/q
    residual = h - r - l*h**3/q
    if any(residual.data.values()):
        raise ArithmeticError("Cubic equation failed")
    return -t, h


def coordinates(dx, dy):
    x = Jet(F(1,2), e=dx)
    y = Jet(F(1,3), e=dy)
    a, c = vec(x), vec(y)
    d = det(a,c)
    if d[0,0] != -F(1,15):
        raise ArithmeticError("Wrong orientation")
    return tuple(det(vec((x + s*y)/(1 - s*x*y)), c)/d for s in (1, -1))


def show(label, pair):
    print(label, *(str(x) for x in pair))


def main():
    X = coordinates(1,0)
    Y = coordinates(0,1)

    def coef(z, i, j):
        return tuple(v[i,j] for v in z)

    for i, label in enumerate(('F0','V','W')):
        v0 = coef(X,i,0)
        if v0 != coef(Y,i,0):
            raise ArithmeticError("Inputs disagree")
        show(label,v0)
    V, W = coef(X,1,0), coef(X,2,0)
    Qx, Qy = coef(X,0,1), coef(Y,0,1)
    Rx, Ry = coef(X,1,1), coef(Y,1,1)
    for name,pair in zip(('Qx','Qy','Rx','Ry'),(Qx,Qy,Rx,Ry)):
        show(name,pair)
    d = det(Qx,Qy)
    print("det Q",d)
    h, k = det(V,Qy)/d, det(Qx,V)/d
    show("inverse(Q) V",(h,k))
    z = tuple(2*v - a*h - b*k for v,a,b in zip(W,Rx,Ry))
    show("2W - R inverse(Q) V", z)
    cross = det(V,z)
    print("determinant",cross)
    if d != F(-20736,6125) or cross != F(-106748928,341796875):
        raise ArithmeticError("Unexpected determinant")
    print("Checked the rank calculation exactly.")


if __name__ == '__main__':
    main()
