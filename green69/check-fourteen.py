"""Mixed lines on the order-thirteen template with both involutions.

Run with python3 -I check-fourteen.py. The main test is on all 999 marks
left by the written Galois argument. A separate exact test is over
Q(sqrt(17)) on the two small groups of orders 20 and 13.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import runpy

root = Path(__file__).parent
aux = runpy.run_path(str(root/'check-thirteen.py'))
spec, iv = aux["spec"],aux["iv"]
box,require = iv["box"],iv["require"]
op = spec["spec"]


def exact():
    E,F,d,K = (spec[key] for key in ("E","F","d","K"))
    S = op["group"]((10,)+E)
    R = (K(1),-2*d-2,K(0))
    S.extend([op['add'](R,p,E) for p in S])
    Q = op["group"]((13,)+F)
    require(op["add"](R,R,E)==op["O"] and R not in S[:10],"Second involution")
    require(all(p!=q for p,q in combinations(S,2)),"Missing points of order twenty group")
    require(all(not op['dot'](op['gradient'](p,E),p) for p in S),"First cubic")
    V = S+[p for p in Q if p not in S]
    require(len(V)==24,"Nine common points")
    require(all(op['add'](p,q,E)==S[(i+j)%10+10*((i//10+j//10)%2)]
                for i,p in enumerate(S) for j,q in enumerate(S)), "Group law on E")
    roots = [-17-7*d,16+7*d]
    a2,a4,a6 = spec["model"](E)
    roots.append(-a2-sum(roots))
    require(all(((x+a2)*x+a4)*x+a6 == 0 for x in roots),"Involution coordinates")
    require(spec["change"](E,S[15]) == (roots[2],0),"Third involution")

    # Identify the array checked separately in Lean. In the chosen
    # chart all coordinates are in the ring Z[sqrt(17)].
    def code(z):
        a,b = z.x-5*z.y/4,z.y/4
        require(a.denominator==b.denominator==1,"Coordinates are integral")
        return f"⟨{a},{b}⟩"
    entries = []
    for u,v,w in V:
        require(w-3*u,"Point at infinity")
        x,y = (code(2228928*t/(w-3*u)) for t in (u,v))
        entries.append(f"({x},{y})")
    data = (root/"TwentyFour.lean").read_text(encoding="utf-8")
    require("!["+",\n    ".join(entries)+"]" in data,"Different Lean array")
    print("The 24 affine points match the Lean array.")
    lines=set()
    for p,q in combinations(V,2):
        l=op['cross'](p,q)
        lines.add(tuple(i for i,x in enumerate(V) if not op['dot'](l,x)))
    shapes=Counter(map(len,lines))
    print("Line histogram on 24 points",sorted(shapes.items()))
    print("Ordered rich pairs",sum(k*(k-1)*c for k,c in shapes.items() if k>=3))
    require(shapes=={2:51,3:67,4:4},"Base incidence counts")
    mixed=set()
    for line in sorted(lines):
        a,b=[tuple(j for j in line if V[j] in W) for W in (S,Q)]
        if len(line)>=3 and len(a)<len(line) and len(b)<len(line):
            require(len(a)==3 and len(b)==2 and len(line)==4,"Mixed line type")
            j, = [j for j in b if j not in a]
            shared, = [v for v in b if v in a]
            require(not op['dot'](op['gradient'](V[shared],F),V[j]), "Tangent on F")
            mixed.add((a,Q.index(V[j])))
    print("Mixed lines, three E indices and one F index",sorted(mixed))
    require(mixed=={((1,10,19),11),((3,12,15),3),((7,15,18),10),((9,10,11),2)},
            "Unexpected mixed lines")
    return mixed


def group16(d,a2):
    # e1 and e2 are the x coordinates of T and R. All roots are real.
    e1,e2=-17-7*d,16+7*d
    e3=-a2-e1-e2
    require(e1.hi<e3.lo and e3.hi<e2.lo,"Ordering of roots")
    x=e2
    for i in range(3):
        a,b,c=(x-e1).sqrt(),(x-e3).sqrt(),(x-e2).sqrt() if i else box(0)
        old=x
        x,y=x+a*b+a*c+b*c,-(a+b)*(a+c)*(b+c)
        t=-(a+b+c)
        require((y*y-(x-e1)*(x-e2)*(x-e3)).sign()==0,"Half off curve")
        require((t*t-a2-2*x-old).sign()==0 and (t*(x-old)-y+a*b*c).sign()==0,
                "Half does not double to input")
        require(y.hi<0 and x.lo>e2.hi,"Wrong branch of a half")
    return (x,y),(e2,box(0)),(e1,box(0))


def points():
    d=(box(17).sqrt()-5)/4
    E=((5*d+11)/2,7*d+18,(13*d+23)/2)
    F=((13*d+27)/8,(7*d+21)/4,(21*d+35)/8)
    base=aux["make_group"](25,5,aux["seeds"][0],E,(39+17*d,-178-78*d))
    second=aux["make_group"](208,16,aux["seeds"][1],F,((149+67*d)/16,(-339-149*d)/8))
    # Work in the monic model of E.
    h,a,b=E
    c3=h-a*h+b*h*h-h*h*h
    a2,a4=a-2*b*h+3*h*h,c3*(b-3*h)
    def add(P,Q,twice=False):
        if P is None or Q is None:
            return P if Q is None else Q
        x,y=P
        u,v=Q
        if twice:
            require(P is Q,"Doubling")
            rate=(3*x*x+2*a2*x+a4)/(2*y)
        else:
            rate=(v-y)/(u-x)
        z=rate*rate-a2-x-u
        return z,rate*(x-z)-y
    generator,R,T=group16(d,a2)
    H=[None,generator]
    for j in range(2,8):
        if j%2: H.append(add(H[j-1],generator))
        else: H.append(add(H[j//2],H[j//2],True))
    H.append(R)
    H.extend([(x,-y) for x,y in reversed(H[1:8])])
    require(len(H)==16,"Wrong number of halves")
    def lift(P):
        if P is None:return (box(0),box(0),box(1))
        x,y=P
        return x,c3-h*x,y
    first={}
    for i,(X,_,Y) in enumerate(base):
        for j,q in enumerate(H):
            P=add((X,Y) if i else None,q)
            first[i,j,0]=lift(P)
            first[i,j,1]=lift(add(P,T))
    return first,second


def cycle(k):
    return 10*k%25,8*(k//10),k%2


def check():
    common=spec["points"]()
    trace=spec["trace"](spec["model"](spec["E"]),19,2)
    require(trace==0,"Frobenius at 19")
    print("Frobenius at 19 with d=2, trace",trace)
    mixed=exact()
    first,second=points()
    shared={cycle(i) for i,_ in common}
    joint={48*j%208 for _,j in common}
    marks=dict(first)
    marks.update((i,x) for i,x in enumerate(second) if i not in joint)
    X=set(first)-shared
    Y=set(marks)-set(first)
    require((len(marks),len(X),len(Y))==(999,791,199),"Group cardinalities")
    plane={i:iv["project"](p) for i,p in marks.items()}
    ranked=sorted(plane.values(),key=lambda p:p[0].lo)
    require(all(x[0].hi<y[0].lo for x,y in zip(ranked,ranked[1:])),"Repeated abscissa")
    found=set()
    for i in X:
        x,y=plane[i]
        slopes=[((v-y)/(u-x),j) for j,(u,v) in plane.items() if j!=i]
        slopes.sort(key=lambda t:t[0].lo)
        # Intersecting slope intervals form one group. Every exact
        # collinearity must occur within such a group.
        p=0
        while p<len(slopes):
            high=slopes[p][0].hi
            q=p+1
            while q<len(slopes) and slopes[q][0].lo<=high:
                high=max(high,slopes[q][0].hi)
                q+=1
            if q>p+1:
                group=frozenset([i]+[j for _,j in slopes[p:q]])
                if not group.isdisjoint(Y):
                    found.add(group)
            p=q
    print("Checked",len(X)*len(Y),"joins of exclusive marks among",len(marks),"marks.")
    print("Possible mixed lines",len(found))
    expected={frozenset([cycle(k) for k in a]+[48*b%208]) for a,b in mixed}
    axis=frozenset([(0,8,0),(0,0,1),(0,8,1),104])
    require(found==expected.union({axis}),"Unexpected list of possible mixed lines")
    print("Only the four small lines and the line of involutions survive.")


if __name__=="__main__":
    check()
