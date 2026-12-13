"""Exact shape derivatives for the nine retained points of a ten-cycle.

The input x = tan(pi/10) satisfies 5x^4 - 10x^2 + 1 = 0.
The implementation takes the Taylor routines from check-grid.py and
evaluates them in the quartic field with this relation.
"""
from pathlib import Path
from fractions import Fraction as Q
import runpy


class Field:
    """Rational coefficients of 1,x,x^2,x^3."""
    def __init__(self,a=0,*higher):
        if isinstance(a,Field):
            self.c = a.c
            return
        c = list(map(Q,(a,)+higher))
        for i in range(len(c)-1,3,-1):
            c[i-2] += 2*c[i]
            c[i-4] -= c[i]/5
            c.pop()
        self.c = tuple(c+[Q(0)]*(4-len(c)))

    def __repr__(self):
        return '['+','.join(map(str,self.c))+']'

    def __bool__(self):
        return any(self.c)

    def __eq__(self,b):
        return self.c==Field(b).c

    def __add__(self,b):
        return Field(*(x+y for x,y in zip(self.c,Field(b).c)))

    def __neg__(self):
        return Field(*(-x for x in self.c))

    def __sub__(self,b):
        return self+(-b)

    def __rsub__(self,b):
        return -self+b

    def __mul__(self,b):
        c = [Q(0)]*7
        for i,x in enumerate(self.c):
            for j,y in enumerate(Field(b).c):
                c[i+j] += x*y
        return Field(*c)

    def inv(self):
        a,b,c,d = self.c
        z = Field(a,-b,c,-d)
        u,v,w,t = (self*z).c
        if v or t:
            raise ArithmeticError('Nonquadratic product')
        r = z*Field(u+2*w,0,-w)
        h = (self*r).c
        if not h[0] or any(h[1:]):
            raise ArithmeticError('Invalid denominator')
        return Field(*(x/h[0] for x in r.c))

    def __truediv__(self,b):
        return self*Field(b).inv()

    def __rtruediv__(self,b):
        return self.inv()*b

    __radd__=__add__
    __rmul__=__mul__


functions=runpy.run_path(str(Path(__file__).with_name('check-grid.py')))
Jet,det,vec=(functions[t] for t in ('Jet','det','vec'))
Jet.__init__.__globals__['F']=Field


def shapes(x,y,dx,dy):
    x=Jet(x,e=dx)
    y=Jet(y,e=dy)
    a,c=vec(x),vec(y)
    d=det(a,c)
    return tuple(det(vec((x+s*y)/(1-s*x*y)),c)/d for s in (1,-1))


def main():
    x=Field(0,1)
    y=(3*x-x*x*x)/(1-3*x*x)
    X,Y=shapes(x,y,1,0),shapes(x,y,0,1)
    def coef(z,i,j):
        return tuple(v[i,j] for v in z)
    for i,name in enumerate(('F0','V','W')):
        if coef(X,i,0)!=coef(Y,i,0):
            raise ArithmeticError("Inputs disagree")
        print(name,*coef(X,i,0))
    V,W=coef(X,1,0),coef(X,2,0)
    Qx,Qy,Rx,Ry=coef(X,0,1),coef(Y,0,1),coef(X,1,1),coef(Y,1,1)
    for name,pair in zip(('Qx','Qy','Rx','Ry'),(Qx,Qy,Rx,Ry)):
        print(name,*pair)
    d=det(Qx,Qy)
    h,k=det(V,Qy)/d,det(Qx,V)/d
    z=tuple(2*v - a*h - b*k for v,a,b in zip(W,Rx,Ry))
    print("det Q",d)
    print("inverse(Q) V",h,k)
    print("2W - R inverse(Q) V",*z)
    print("second determinant",det(V,z))
    if d!=Field(Q(25,8),0,-Q(25,8)) or det(V,z)!=Field(Q(25,32),0,-Q(25,32)):
        raise ArithmeticError("Vanishing determinant")


if __name__=='__main__':
    main()
