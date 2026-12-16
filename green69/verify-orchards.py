"""Independently verify finite integer orchards, including all largest cubics.

Use --size 69 for the main example or --all for the complete collection.
The C++ component is compiled into a temporary directory on each run.
"""
import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import subprocess as sp
import tempfile

ROOT=Path(__file__).resolve().parent
MOD=1000003


def primitive(v):
    d=gcd(*v)
    assert d>0
    if next(x for x in v if x)<0:d=-d
    return tuple(x//d for x in v)


def cross(a,b):
    return primitive(tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3)))


def mon(p):
    x,y,z=p
    return x**3,y**3,z**3,x*x*y,x*x*z,x*y*y,y*y*z,x*z*z,y*z*z,x*y*z


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def statistics(rec):
    n,M,k=rec['n'],rec['maximum'],rec['cap']
    A=rec['points']
    assert 10<=M<n<=128 and k in (3,4)
    assert len(A)==n and len(set(map(primitive,A)))==n
    assert all(len(v)==3 and all(type(t)==int and abs(t)<1000 for t in v) for v in A)
    lines=Counter(cross(u,v) for u,v in combinations(A,2))
    t=Counter(lines.values())
    assert max(t)==k*(k-1)//2 and set(t)<={1,3,6}
    assert [t[1],t[3],t[6]]==rec['counts']
    assert n*(n-1)-2*t[1]==6*t[3]+12*t[6]==rec['pairs']
    c=rec['cubic']
    assert len(c)==10 and all(type(t)==int for t in c) and any(c)
    assert sum(dot(c,mon(q))==0 for q in A)==M


def equation(rows):
    # Fraction-free elimination. Rank nine gives the unique primitive
    # coefficient vector up to sign. Rank ten discards a modular accident.
    B={}
    for v in rows:
        for i in sorted(B):
            if v[i]:
                z=B[i]
                w=tuple(z[i]*a-v[i]*b for a,b in zip(v,z,strict=True))
                v=primitive(w) if any(w) else w
        if any(v):
            pivot=next(i for i,x in enumerate(v) if x)
            B[pivot]=v
    if len(B)==10:return None
    assert len(B)==9
    x=[int(i not in B) for i in range(10)]
    for i in sorted(B,reverse=True):
        v=B[i]
        s=-dot(v,x)
        x=[v[i]*a for a in x]
        x[i]=s
        x=primitive(x)
    return x


def reducible(c,B):
    # At maximum support a real line factor must hold at least two
    # of the marks. Four distinct zeros on that line suffice.
    for a,b in combinations(B,2):
        if all(dot(c,mon([x+t*y for x,y in zip(a,b,strict=True)]))==0 for t in (-1,1)):
            return True
    return False


def parts(M):
    return 1 if M<=12 else 14 if M==13 else 6 if M==14 else 2


def raw_input(A,M,j):
    return (f'{len(A)} {M} {j}\n'+''.join('%d %d %d\n'%tuple(q) for q in A)).encode()


def solutions(rec,run):
    n,M,A=rec['n'],rec['maximum'],rec['points']
    sets=set()
    leaves=0
    for j in range(parts(M)):
        lines=run(raw_input(A,M,j)).decode().splitlines()
        head=lines[0].split()
        assert head==['p',str(MOD),'n',str(n),'L',str(M),'leaves',head[7],
                      'supports',str(len(lines)-1)]
        leaves+=int(head[7])
        for line in lines[1:]:
            m,*t=map(int,line.split())
            assert m==M==len(t) and t==sorted(set(t)) and 0<=t[0]<=t[-1]<n
            sets.add(tuple(t))
    eqs=set()
    irr=0
    V=list(map(mon,A))
    for t in sorted(sets):
        c=equation([V[i] for i in t])
        if c is None:continue
        assert t==tuple(i for i,v in enumerate(V) if dot(v,c)==0)
        assert c not in eqs
        eqs.add(c)
        irr+=int(not reducible(c,[A[i] for i in t]))
    assert primitive(rec['cubic']) in eqs
    digest=hashlib.sha256(json.dumps(sorted(eqs),separators=(',',':')).encode()).hexdigest()
    a,b,d=rec['counts']
    line=(f"n={n} k={rec['cap']} R={rec['pairs']} M={M} lines={a},{b},{d} "
          f"leaves={leaves} modular={len(sets)} cubics={len(eqs)} "
          f"irreducible={irr} sha256={digest}")
    return line,sorted(eqs)


def read_data():
    data=json.loads((ROOT/'orchards.json').read_text())
    assert data['monomials']==['X^3','Y^3','Z^3','X^2 Y','X^2 Z','X Y^2','Y^2 Z','X Z^2','Y Z^2','X Y Z']
    for rec in data['records']:statistics(rec)
    return data


def main():
    if not __debug__:raise SystemExit('Use Python with assertions enabled.')
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument('--size',nargs='+',type=int,help='point counts, default 15')
    mode.add_argument('--all',action='store_true',help='complete run, computationally expensive')
    ap.add_argument('--equations',action='store_true',help='print primitive maximizing cubics too')
    ap.add_argument('--compiler',default='g++')
    args=ap.parse_args()
    data=read_data()
    requested=set(args.size or [15])
    records=data['records']
    if not args.all:
        if requested-{r['n'] for r in records}:ap.error('unavailable size')
        records=[r for r in records if r['n'] in requested]
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'orchards'
        sp.run([args.compiler,'-std=c++17','-O3','-Wall','-Wextra','-pedantic',
                str(ROOT/'orchards.cpp'),'-o',str(exe)],check=True)
        for rec in records:
            line,eqs=solutions(rec,lambda raw:sp.check_output([exe],input=raw))
            if rec['n']==60 and rec['pairs']==2478:
                assert eqs==sorted(map(primitive,data['sixty']))
            print(line,flush=True)
            if args.equations:
                for c in eqs:print(*c)


if __name__=='__main__':main()
