"""Exact finite checks for Twelve points on a cubic.

This uses integer exterior products before projection. All tests are
independent of the choice of generic real coordinates in the proof.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, gcd


def primitive(v):
    d=gcd(*v)
    assert d
    if next(u for u in v if u)<0:
        d=-d
    return tuple(u//d for u in v)


def wedge(x,y):
    return primitive(tuple(x[i]*y[j]-x[j]*y[i] for i,j in combinations(range(len(x)),2)))


def ternary(d):
    return [v for v in product((-1,0,1),repeat=d) if v>(0,)*d]


def multiplicities(A):
    # The number of pairs spanning a given two-space is binomial in its size.
    counts=Counter(wedge(x,y) for x,y in combinations(A,2))
    h=Counter(counts.values())
    assert set(h)<={1,3,6}
    return h


def small_plane():
    A=ternary(3)
    checks=Counter()
    for B in combinations(A,7):
        h=multiplicities(B)
        assert h[6] or h[3]>=2
        if h[6]:checks['four']+=1
        else:checks['multiple']+=1
    assert sum(checks.values())==comb(13,7)
    print('Seven-point sets with a four-point line',checks['four'])
    print('Remaining sets, all with at least two triples',checks['multiple'])


def check_cube(d):
    A=ternary(d)
    h=multiplicities(A)
    rich=6*h[3]+12*h[6]
    assert len(A)==(3**d-1)//2
    assert 8*h[6]==5**d-2*3**d+1
    assert 2*rich==7**d-3*3**d+2
    print('d',d,'n',len(A),'t3',h[3],'t4',h[6],'R',rich)
    for w in range(2,2*d//3+1,2):
        B=[x for x in A if sum(map(abs,x))==w]
        m=multiplicities(B)
        degree=comb(w,w//2)*comb(d-w,w//2)*2**(w//2)
        assert len(B)==comb(d,w)*2**(w-1)
        assert not m[6] and 6*m[3]==len(B)*degree
        print('  weight',w,'n',len(B),'degree',degree,'R',6*m[3])


def exponent():
    a,b=7**14,2**10*3**6
    c,d=2**33,3**3*5**5
    assert a>b and c>d
    assert c**50000*b**42023>a**42023*d**50000
    print('Exponent exceeds 1 + 42023/50000 = 1.84046.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Use Python with assertions enabled.')
    small_plane()
    for d in range(3,7):check_cube(d)
    exponent()
