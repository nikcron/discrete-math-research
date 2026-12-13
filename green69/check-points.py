"""Check the 69 points by direct determinant tests and symbolic reduction.

Run with Python 3.10+ and no third-party packages. Give a JSON path to export
the full list of collinear triples and display coordinates. Indices start at 0.
The separate Lean proof also verifies the maximum number on any cubic.
"""
from functools import cache
from itertools import combinations
from pathlib import Path
import ast
import json
import re
import sys

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
root = Path(__file__).resolve().parent
src = (root / "SixtyNine.lean").read_text(encoding="utf-8")
def seed(name):
    value = re.search(r"^def seed"+name+r" : ℤ := (.*)$", src, re.M)[1]
    return int(value.strip("()"))
A,B,W = [seed(x) for x in "ABW"]
Q = 2**8192

# Check the bracketing signs independently. Numerators are in units of 1/Q.
def first(x):
    return x**3-3*x*Q**2-Q**3
def second(x,a):
    return x**3-3*x*Q**2-a*Q**2
def third(x,a,b):
    # Allow separate inputs for the squared term and the linear term in a.
    return (x**4*Q+(2*a*a-4*b*Q-4*Q**2)*x**3
            +(6*a*a-9*b*Q-12*Q**2)*x*x*Q+(48*Q**2-12*a*a)*x*Q**2
            +(102*Q**2+12*b*Q-33*a*a)*Q**3)

assert A>1 and first(A-1)<0<first(A+1)
assert second(B-2,A-1)<0<second(B+2,A+1)
for u in [A-1,A+1]:
    for v in [A-1,A+1]:
        assert third(W-512,u,v)<0<third(W+512,u,v)
print("The three root intervals have opposite endpoint signs.")

# Intervals with integer endpoints at a common dyadic scale.
D = 2**160
def shrink(x,r):
    return ((x-r)*D//Q, -(-(x+r)*D//Q))
def scale(c,x):
    return tuple(sorted((c*x[0],c*x[1])))
def add(*xs):
    return tuple(map(sum,zip(*xs)))
def sub(x,y):
    return add(x,scale(-1,y))
def mul(x,y):
    products = [a*b for a in x for b in y]
    return min(products)//D, -(-max(products)//D)
def separated(x):
    return x[0]>0 or x[1]<0

a,b,w = shrink(A,1),shrink(B,2),shrink(W,512)
one = (D,D)
powers = [mul(x,y) for x in [one,b,mul(b,b),w,mul(w,w),mul(mul(w,w),w)]
          for y in [one,a,mul(a,a)]]

# Each basis vector is a^i b^j w^k. For unresolved intervals reduce
# the whole polynomial over Z using just the three monic equations.
exps = [(i,j,k) for j,k in [(0,0),(1,0),(2,0),(0,1),(0,2),(0,3)] for i in range(3)]
def plus(*args):
    out = {}
    for c,P in args:
        for i,k in P.items():
            out[i]=out.get(i,0)+c*k
    return {i:k for i,k in out.items() if k}

@cache
def reduce_power(i,j,k):
    if k>=4:
        return plus(*[(coeff,reduce_power(i+u,j,k-4+t))
                      for t,terms in enumerate([(-102,-12,33),(-48,0,12),(12,9,-6),(4,4,-2)])
                      for u,coeff in enumerate(terms) if coeff])
    if j>=3:
        return plus((3,reduce_power(i,j-2,k)),(1,reduce_power(i+1,j-3,k)))
    if i>=3:
        return plus((3,reduce_power(i-2,j,k)),(1,reduce_power(i-3,j,k)))
    return {(i,j,k):1}

def times(P,R):
    return plus(*[(x*y,reduce_power(i+u,j+v,k+t))
                  for (i,j,k),x in P.items() for (u,v,t),y in R.items()])

def cubic(P):
    x,y,z = P
    X = plus((1,z),(-2,x))
    term1 = times(X,plus((1,times(X,X)),(-9,times(x,x))))
    term2 = times(plus((1,times(X,X)),(3,times(x,x))),y)
    term3 = times(times(y,y),y)
    constant = {(0,0,0):1}
    sq = {(2,0,0):1}
    first = plus((1,term1),(-1,term2))
    other = plus((9,term1),(-3,times(plus((7,constant),(-1,sq)),term2)),
                 (4,times(plus((4,constant),(-1,sq)),term3)))
    return first,other

def det(P,R,T):
    x,y,z = P
    u,v,w = R
    l,m,n = T
    return add(mul(x,sub(mul(v,n),mul(w,m))),mul(y,sub(mul(w,l),mul(u,n))),
               mul(z,sub(mul(u,m),mul(v,l))))

def exact_det(P,R,T):
    x,y,z = P
    u,v,w = R
    l,m,n = T
    return plus((1,times(x,plus((1,times(v,n)),(-1,times(w,m))))),
                (1,times(y,plus((1,times(w,l)),(-1,times(u,n))))),
                (1,times(z,plus((1,times(u,m)),(-1,times(v,l))))))

raw = re.findall(r"^def site(\d+) : Vec Code := ⟨(.*)⟩$",src,re.M)
assert [int(i) for i,_ in raw]==list(range(69))
points,exact = [],[]
for _,entries in raw:
    rows = ast.literal_eval("["+entries+"]")
    assert len(rows)==3
    for row in rows:
        assert all(type(z)==int and type(i)==int and 0<=i<18 for z,i in row)
    p = tuple(add(*(scale(z,powers[i]) for z,i in row), (0,0)) for row in rows)
    assert p[2][0]>0
    points.append(p)
    exact.append(tuple(plus(*[(z,{exps[i]:1}) for z,i in row]) for row in rows))
for i,j in combinations(range(69),2):
    x,y,z=points[i]
    u,v,w=points[j]
    assert sub(mul(add(u,v),z),mul(add(x,y),w))[0]>0
print("69 distinct affine points in increasing order of x+y.")
E,F = set(),set()
for i,p in enumerate(exact):
    e,f=cubic(p)
    if not e:
        E.add(i)
    if not f:
        F.add(i)
    x,y,z=points[i]
    X=sub(z,scale(2,x))
    r=mul(X,sub(mul(X,X),scale(9,mul(x,x))))
    t=mul(y,add(mul(X,X),scale(3,mul(x,x))))
    assert separated(sub(r,t)) == (i not in E)
    assert separated(sub(add(scale(9,r),scale(4,mul(sub(scale(4,one),mul(a,a)),mul(y,mul(y,y))))),
                         scale(3,mul(sub(scale(7,one),mul(a,a)),t)))) == (i not in F)
assert (len(E),len(F),len(E&F),len(E|F)) == (54,24,9,69)
print("Cubic counts",len(E),len(F),"shared",len(E&F))
triples,used = [],set()
total=0
for T in combinations(range(69),3):
    total+=1
    if separated(det(*(points[i] for i in T))):
        continue
    assert not exact_det(*(exact[i] for i in T)), ("unresolved sign",T)
    assert set(T)<=E or set(T)<=F
    pairs=set(combinations(T,2))
    assert not pairs & used, ("four on a line",T)
    used.update(pairs)
    triples.append(T)
assert (total,len(triples),len(used))==(52394,535,1605)
print("Determinants tested",total,"zero",len(triples),"nonzero",total-len(triples))
print("No four collinear. Ordered rich pairs",2*len(used))
print("Triple lines on first, second, both",
      *(sum(set(t)<=s for t in triples) for s in [E,F,E&F]))
if len(sys.argv)>1:
    data={"points":[[sum(x)/sum(z),sum(y)/sum(z)] for x,y,z in points],
          "first":sorted(E),"second":sorted(F),"triples":triples}
    Path(sys.argv[1]).write_text(json.dumps(data,separators=(',',':'))+"\n",encoding="utf-8")

# Compare with the short description by two cyclic orders.
cycle54=[32,36,40,48,50,52,55,56,58,59,62,63,64,67,68,0,2,3,
         6,16,28,34,38,42,44,46,47,45,43,41,39,37,35,33,31,29,
         27,25,23,21,19,17,15,13,11,10,12,14,18,20,22,24,26,30]
cycle24=[32,5,18,7,9,8,15,4,27,66,39,53,49,51,44,54,6,57,64,61,60,65,55,1]

def cyclic(order):
    return {tuple(sorted(order[i] for i in t)) for t in combinations(range(len(order)),3)
            if sum(t)%len(order)==0}
assert set(cycle54)==E and set(cycle24)==F
assert cyclic(cycle54) | cyclic(cycle24) == set(triples)
print("All triples agree with the two cyclic orders.")
