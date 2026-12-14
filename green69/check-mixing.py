"""Exact rich-pair and collinear-triple counts on two real nodal cubics.

Use the cyclotomic implementation of check-six.py. A sparse reduction
modulo the cyclotomic polynomial works for every line tested. There are
no floating-point comparisons. The numbers refer to *ordered* inputs.
"""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path

helpers = run_path(str(Path(__file__).with_name("check-six.py")))
require = helpers["require"]
powers = helpers["powers"]


def example(g, verbose=False):
    require(g > 0 and g % 12 == 0, "Expected a positive multiple of twelve")
    n = 2*g
    basis = powers(n)
    # Pack the reduced coefficients as an integer, using a base big enough
    # to detect zero. Determinants have at most 12 signed monomials.
    base = 1 + 12*max(abs(c) for row in basis for i,c in row)
    z = [sum(c*base**i for i,c in row) for row in basis]*2

    def point(i,s):
        return ((i,1),), ((2*i,1),), ((3*i,s),(0,-s))

    def cross(p,q):
        return tuple(tuple(((a+b)%n,h*j*sgn)
                           for i,jj,sgn in ((k-2,k-1,1),(k-1,k-2,-1))
                           for a,h in p[i] for b,j in q[jj])
                     for k in range(3))

    def on(coeff,p):
        return not sum(h*j*z[i+k%n] for a,b in zip(coeff,p)
                       for i,h in a for k,j in b)

    points = [point(i,1) for i in range(n)]
    names = [f"A{i}" for i in range(n)]
    A = set(range(n))
    B = set()
    for i in range(0,n,2):
        if 3*i%n == 0:
            B.add(i)
        else:
            B.add(len(points))
            points.append(point(i,-1))
            names.append(f"B{i}")
    for j in range(3):
        points.append((((0,1),),((n*j//3,-1),),()))
        names.append(f"W{j}")
    points.append(((),(),((0,1),)))
    names.append("node")
    N = len(points)
    require(N == 3*g+1 and len(A & B) == 3, "Incorrect cardinalities")
    pairs = set()
    hist = Counter()
    rich = triples = u = v = 0

    def in_counts(t):
        return t*(t-1)*(t >= 3), t*(t-1)*(t-2)

    for i,j in combinations(range(N),2):
        if (i,j) in pairs:
            continue
        coeff = cross(points[i],points[j])
        require(any(sum(h*z[e] for e,h in a) for a in coeff), "Coincident points")
        ids = [i,j]+[k for k in range(j+1,N) if on(coeff,points[k])]
        for pair in combinations(ids,2):
            require(pair not in pairs, "Repeated incidence")
            pairs.add(pair)
        t = len(ids)
        hist[t] += 1
        if t < 3:
            continue
        pa,ta = in_counts(len(A.intersection(ids)))
        pb,tb = in_counts(len(B.intersection(ids)))
        pt,tt = in_counts(t)
        common = len((A & B).intersection(ids))
        rich += pt
        triples += tt
        v += pt - pa - pb + common*(common-1)*int(pa > 0 and pb > 0)
        u += tt - ta - tb + common*(common-1)*(common-2)
        if verbose and not (A.issuperset(ids) or B.issuperset(ids)):
            print(" ".join(names[k] for k in ids))

    require(len(pairs) == comb(N,2), "Missing pairs")
    even = int(g % 24 == 0)
    require(max(hist) == 6+even, "Wrong line cap")
    require(u == 87*g-282+252*even, "Incorrect mixed triple count")
    require(v == 36*g-108-48*even, "Incorrect additional pair count")
    require(rich-v == triples-u == 5*g*g-9*g+6, "Internal count mismatch")
    print(f"g={g}, n={N}, lines by size {dict(sorted(hist.items()))}.")
    print(f"  Ordered mixed triples {u} = 87g {u-87*g:+d}.")
    print(f"  Additional rich ordered pairs {v} = 36g {v-36*g:+d}.")
    print(f"  Total ordered triples {triples}, rich ordered pairs {rich}.")
    return hist,u,v


if __name__ == "__main__":
    for size in (12,24,36,48,60,72):
        example(size)
