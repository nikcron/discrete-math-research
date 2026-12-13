"""Verify the smooth collisions at the ten-cycle by exact polynomial arithmetic.

Run python3 -I check-ten-branches.py. Each monomial is indexed by powers
of a,k,r. Coefficients in k are reduced modulo k^5-1. The final identities
are then checked at k=1 and modulo Phi_5.
"""


class P:
    def __init__(self,x=0):
        self.data = {(0,0,0):x} if x else {}

    def add(self,k,x):
        self.data[k]=self.data.get(k,0)+x
        if not self.data[k]:
            del self.data[k]

    def __add__(self,other):
        t=P()
        t.data=self.data.copy()
        for k,x in poly(other).data.items():
            t.add(k,x)
        return t

    def __neg__(self):
        return self*(-1)

    def __sub__(self,other):
        return self+(-other)

    def __rsub__(self,other):
        return -self+other

    def __mul__(self,other):
        t=P()
        for (i,j,s),x in self.data.items():
            for (p,q,v),y in poly(other).data.items():
                t.add((i+p,(j+q)%5,s+v),x*y)
        return t

    def __pow__(self,n):
        t=P(1)
        for _ in range(n):
            t=t*self
        return t

    def coeff(self,n):
        t=P()
        for (i,j,v),x in self.data.items():
            if v==n:
                t.add((i,j,0),x)
        return t

    def at_one(self):
        t=P()
        for (i,j,v),x in self.data.items():
            t.add((i,0,v),x)
        return t

    def at_primitive(self):
        t=P()
        for (i,j,v),x in self.data.items():
            if j<4:
                t.add((i,j,v),x)
            else:
                for k in range(4):
                    t.add((i,k,v),-x)
        return t

    def at_parameter(self,x,y):
        # a = x/y; multiply by y^deg.
        d=max(i for i,j,v in self.data)
        if any(j or v for i,j,v in self.data):
            raise ArithmeticError('Expected rational polynomial in a')
        return sum(c*x**i*y**(d-i) for (i,j,v),c in self.data.items())

    def at_i(self):
        # Complex substitution at a = i, returned as an integer pair.
        if any(j or v for i,j,v in self.data):
            raise ArithmeticError('Expected rational polynomial in a')
        return tuple(sum(c*(-1)**(i//2) for (i,j,v),c in self.data.items() if i%2==r)
                     for r in range(2))

    __radd__=__add__
    __rmul__=__mul__


def poly(x):
    return x if isinstance(x,P) else P(x)


def gen(i):
    t=P()
    t.add(tuple(int(j==i) for j in range(3)),1)
    return t


def check(f,label):
    if f.data:
        raise ArithmeticError(label+' '+str(f.data))
    print('Verified',label)


def main():
    a,k,r=map(gen,range(3))
    def pencil(x,y,z):
        return a*(x**3-y**3+x*y*z)+(x-y)*(x*y+z**2)+2*x*y*z+z**3

    nodal=pencil(r,r**2,r**3-1)
    check(nodal*(r+1)-(r**10-1),'the ten-cycle with -1 removed')
    # Four times the equation at x=(s+d)/2, y=(s-d)/2, z=1.
    # Check via 2 times the left side to keep coefficients integral,
    # and at s=0,1,2,3 to identify all coefficients of degree <=3.
    A,B,C,D=a-1,-(a+2),P(4),P(4)
    L,M=3*a+1,a+2
    for s in range(4):
        check(pencil(s+r,s-r,2)-2*(s*s*(L*r+M)+A*r**3+B*r**2+C*r+D),
              'the binary model at s='+str(s))
    disc=B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D
    result=-A*M**3+B*M**2*L-C*M*L**2+D*L**3
    check(disc-16*(a-37)*(a**2-a-1),'the cubic discriminant')
    check(result+4*(a**2-11*a-1)*(a**2-a-1),'the linear-cubic resultant')
    # On the line X=1, Y=r, Z=-1/k+kr, remove the fixed root r=k.
    f=k**3*pencil(P(1),r,-k**4+k*r)
    u=f.coeff(3)
    v=f.coeff(2)+k*u
    w=f.coeff(1)+k*v
    check(f-(r-k)*(u*r**2+v*r+w),'the residual quadratic')
    d=v**2-4*u*w
    check(d.at_one()+(2*a-1)*(2*a+1),'the residual discriminant for k=1')
    check(d.at_primitive()+4*(a**2+1),'the residual discriminant for primitive k')
    for f in (disc,result):
        if not (f.at_parameter(1,2) and f.at_parameter(-1,2) and f.at_i()!=(0,0)):
            raise ArithmeticError('Singular member at a collision')
    print('Both collisions have smooth cubic in each case.')


if __name__=='__main__':
    main()
