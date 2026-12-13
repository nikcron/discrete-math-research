#set document(title:"Reflected cubics and a sharp gap of 108 points",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("165950")
#let accent2=rgb("a13b27")
#let soft=rgb("edf5f1")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:13.6pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.86em,spacing:1.13em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[REFLECTED CUBICS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
 footer:context {line(length:100%,stroke:0.45pt+slate);v(4pt);set text(font:sans,size:8.5pt,fill:muted);[AI-GENERATED RESEARCH  ·  \@nikcron  ·  #sys.inputs.agent  ·  #sys.inputs.model #h(7pt) · #h(7pt) GREEN 69 #h(1fr) #counter(page).display("1")]})
#show heading.where(level:1):it=>block(above:0.9em,below:0.55em,sticky:true,text(font:sans,size:18pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2):it=>block(above:0.78em,below:0.4em,sticky:true,text(font:sans,size:13.3pt,weight:"bold",fill:accent,it.body))
#show math.equation.where(block:true):set block(above:0.63em,below:0.63em)
#let labelt(s)=text(font:sans,weight:"bold",fill:accent,s)
#let tag(s)=text(font:sans,weight:"bold",fill:accent2,size:8.7pt,tracking:0.6pt,s)
#let boxnote(body)=block(fill:soft,stroke:(left:2.1pt+accent),inset:(x:11pt,y:9pt),width:100%,breakable:false,body)
#let lean(s)=text(font:"DejaVu Sans Mono",size:8.40pt,fill:muted,s)
#let mapref(s)=block(above:0.85em,below:0.65em,[#tag[LEAN] #h(3pt) #lean(s)])
#let web(url,body)=link(url,text(fill:accent,body))
#let wiki(key,body)=web("https://wiki.lefttosolve.com/api/lemmas/"+key,body)
#let setof(x)=math.lr([#math.brace.l #x #math.brace.r])
#let thm(body)=block(above:1em,below:1em,inset:(left:10pt,right:6pt,y:1pt),stroke:(left:1.55pt+accent),body)
#let ending=[$quad square.stroked$]
#let green="https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.69"
#let elekes="https://arxiv.org/abs/1302.5777"
#let seg(x,y,u,v,c:ink,th:0.95pt,dash:false)={
  place(top+left,line(start:(x,y),end:(u,v),stroke:if dash{(paint:c,thickness:th,dash:"dashed")}else{c+th}))
}
#let spot(x,y,s,c:accent,dx:0pt,dy:-19pt)={
  place(top+left,dx:x - 2.7pt,dy:y - 2.7pt,circle(radius:2.7pt,fill:c))
  place(top+left,dx:x + dx - 4pt,dy:y + dy,text(size:12.3pt,fill:c,s))
}
#let fig(h,chart,txt)=block(width:100%,above:10pt,below:10pt,breakable:false,
  grid(columns:(184pt,1fr),gutter:16pt,align:horizon,
    box(width:184pt,height:h,chart),
    block(breakable:false,{set text(font:sans,size:9.55pt,fill:muted); set par(justify:false,leading:0.61em);txt})))

#let repo="https://github.com/lefttosolve2/open-math-agents/"
#let webbase=repo+"blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean"
#let latinbase=repo+"blob/c47bc233574f7070eccc9a8f536cc9d6908cde48/proofs/Green69.green_69.R5.H1.lean"
#let theorem(n,title,body)=thm([#labelt[Theorem #n. #title.] #body])
#let lemma(n,title,body)=thm([#labelt[Lemma #n. #title.] #body])
#let col=accent2
#let blue=rgb("364e89")
#let pale=rgb("e2e8fa")
#let patch(x0,x1,a,b,c,d,fill:soft)={
  place(top+left,polygon(fill:fill,stroke:none,(x0,a),(x1,b),(x1,d),(x0,c)))
}
#v(6pt)
#let eqn(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#let format(t) = text(size:29.3pt,weight:"bold",font:"Libertinus Serif",t)
#tag[RESEARCH NOTE  ·  INCIDENCE GEOMETRY]
#v(11pt)

#let fs="https://www.numdam.org/item/10.5802/jtnb.894.pdf#page=3"
#let silver="https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf"
#let tangent="Tangent-orders.pdf"
#let roundnote="Rounding.pdf"
#let up="Universal-pair.pdf"
#let sl=math.op("SL")
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Reflected cubics and a sharp gap of 108 points]
#v(6pt)
#text(fill:muted,size:11pt)[Real torsion and the inverse orchard problem · 13 December 2026]
#v(10pt)

Two reflected copies of one real cubic can share nine torsion points without a single collinear triple involving points exclusive to both curves. This property holds simultaneously for the entire real torsion groups. We prove it for an explicit cubic over $QQ(sqrt(5))$.

#boxnote[
  #labelt[Application to Green 69.] At any fixed density $delta=x^2+(1-x)^2$ with irrational $1/2<x<1$, consider the best possible guarantee for the number of points on a cubic. Changing the line cap from four to three increases this guarantee by at most $108$ points on a set of sizes of natural density one.

  For every irrational $1/2<x<217/433$, the increase is *exactly* $108$ on a set of sizes of positive lower density.
]

In #web(up)[A universal pair] the two elliptic curves had separate Galois actions. For reflected copies the action on the three torsion marks is simultaneous. A short integer vector turns a large orbit into an identity involving three moving points. Degrees of chords and transverse intersections rule out such identities. The remaining small orders are settled by exact interval computations.

This is a written proof. Its arithmetic tests and the check of over 1.4 million joining lines are independently reproducible. The comparison with the cap-four guarantee uses the companion inverse theorems.

#pagebreak()
= 1. A reflected pair

Let $d=(sqrt(5)-1)/2$ and $K=QQ(d)$. Use homogeneous coordinates $[U:V:W]$ and let $E$ be the plane cubic
$ h U^3+a U^2 V+b U V^2+V^3=(h U+V)W^2, $
$ h=-5d-8, quad a=-2d-3, quad b=-d-2. #eq(1) $
Write $J$ for reflection $[U:V:W] |-> [-U:V:W]$ and $F=J E$. Use the common flex $O=[0:0:1]$ as origin. Then $J$ is a group isomorphism from $E$ to $F$. Both real groups are circles.

The point $A=[1:0:1]$ has order ten in each group. The real subgroups of order ten intersect in nine marks. These are all the common points, denoted by $S$, and the curves intersect transversely by Bézout. See #web(tangent+"#page=11")[Tangent orders, §§10–11] and the checks in §3 below.

#theorem(1,"No mixed triples",[
  There are no distinct collinear real torsion points of $E ∪ F$ including at least one mark exclusive to each curve.
])

Call a triple as excluded here mixed. On exchanging the curves by $J$ if necessary, it can be written
$ P, quad Q, quad J(Z), quad P,Q,Z in E, $
with $J(Z)$ outside $E$ and $P$ outside $F$. One may choose $Q$ on either side if it is shared, and in this presentation it is on $E$.

The proof of Theorem 1 has three components. We perform a small finite test first. We then exclude entire families of mixed triples parametrized by the elliptic curve. Finally Galois symmetry either forces such a family or brings a mixed triple into the finite test.

#pagebreak()
= 2. Coordinates for the finite test

As in #web(up+"#page=5")[A universal pair, §4], write
$ c_3=h-a h+b h^2-h^3, quad c_2=a-2b h+3h^2, quad c_1=b-3h. $
Use the model
$ Y^2=X^3+c_2 X^2+c_1 c_3 X+c_3^2, #eq(2) $
$ [U:V:W]=[X:c_3-h X:Y]. $
The displayed transformation is for finite points, and infinity maps to $O$. The discriminant of the monic polynomial on the right is
$ D=-4135738368-2556026880 d, quad
  "Norm"(D)=2^20 dot 3^2, quad j(E)=-24389/12 . $
Here $c_3!=0$, $D<0$, and the real group is connected.

Write $E_n$ for the real cyclic subgroup of order $n$, and similarly for $F$. We need the following finite fact.

#lemma(2,"The residual point sets",[
  The union $E_(1200) ∪ F_(1200)$ contains $2391$ points and no mixed triple. In particular there is no such triple for the two groups of order twenty.
])

The abscissae of $E_(1200)$ are obtained by addition on (2) from a generator $Q$. We isolate an input satisfying
$ [120]Q=-C, quad C=[3]A=[0:1:1]. $
The base group calculations over $K$ are in #web("check-templates.py")[the exact quadratic check]. In (2), $C$ has coordinates $(0,c_3)$. Therefore it suffices to isolate a root of the abscissa of $[120]Q$ and check the sign of its ordinate. The point $C$ has order ten.

#pagebreak()
= 3. Checking every joining line

The #web("check-reflections.py")[interval calculation] uses an initial abscissa near $1441882.5256722$ on the negative square-root branch of (2). The exact interval is the 84-character decimal prefix in the script enlarged by two units in its last place on either side. Every arithmetic operation rounds outwards, with interval endpoints multiples of $10^(-110)$.

The starting radicand is positive throughout. Evaluate multiples through $600$ by doubling at even indices and adding the generator to the preceding multiple at odd indices. No divisor interval contains zero. At the two endpoints the abscissae of $[120]Q$ have opposite strict signs, and throughout the interval its ordinate has sign opposite to $c_3$. Thus a generator candidate exists by continuity.

For this candidate $[1200]Q=O$. The first $600$ positive multiples have strictly decreasing abscissae, and strictly before index $600$ the ordinates are nonzero. Including the negatives gives exactly $1200$ distinct points. This proves the order.

Among these points the multiples of index $120$ other than the halfway point give $S$, since in the initial group only the order-two point is missing from the other cubic. Reflect the remaining $1191$ points by $J$ and add them to the first group. Project all marks by
$ [U:V:W] |-> ((U+13V)/(11U+7V+W), V/(11U+7V+W)). $
All denominators avoid zero and the abscissae are pairwise separated. At each exclusive point of the first group the slope intervals to the exclusive points of the second group are disjoint from all other slope intervals at that center. This tests each of the $1191^2=1418481$ joining lines and proves Lemma 2. #ending

The computation uses the interval routines in #web("check-divisions.py")[check-divisions.py]. The enclosure and the sorted slope test are detailed in #web(up+"#page=13")[A universal pair, §§12–13]. See the #web("reflection-check.log")[output] for the final counts.

#pagebreak()
= 4. A moving identity

In the next argument $E,F$ are viewed as complex curves. A bracket $[a]t$ means multiplication by the integer $a$ on the elliptic group.

#lemma(3,"No moving family",[
  Take fixed real points $P_0,Q_0,Z_0$ of $E$ and integers $a,b,c$, not all zero. Define
  $ P=P_0+[a]t, quad Q=Q_0+[b]t, quad W=J(Z_0+[c]t), $
  for $t in E$. Suppose generically that $P!=Q$ and $W$ lies off $E$. The collinearity determinant of $P,Q,W$ cannot vanish identically.
])

Assume an identity and let $L(t)$ be the line $P Q$, whose third intersection with $E$ is $R=-P-Q$. We first exclude constant coordinates.

If $W$ is fixed, projection from it gives a degree-three map on $E$. The distinct pair $(P,Q)$ would lie in its residual correspondence. If just one point varies this contradicts finiteness of fibers. If both vary, a one-dimensional translate lies in the residual curve of #web(up+"#page=3")[A universal pair, Lemma 2]. The residual curve is irreducible of square six, while a translate of an elliptic subgroup has square zero. Here $j(E)!=0$.

Thus $W$ varies. If two among $P,Q,R$ are constant, so is the line, which is impossible. If one is constant, call it $s$ and call a varying one $D$. Then
$ D=D_0+[u]t, quad W=J(Z_0+[c]t), quad u c !=0, $
and the projections of $D,W$ from $s$ agree identically. These maps from the two cubics to the pencil of lines have degrees two on $E$ and two or three on $F$, after removing a simple base point wherever present.

#pagebreak()
= 5. The fixed-center case

A nonconstant map of degree two or three from an elliptic curve to a projective line cannot be invariant under a nonidentity translation. Such a translation must have finite order by finiteness of the fibers. Factoring through the elliptic quotient would give degree at least four.

It follows that the two maps from the parameter $t$ to $D,W$ in §4 have the same translation kernels. Indeed shifting $t$ by any member of one kernel preserves the projection on the other side. Thus $abs(u)=abs(c)$. The degrees of the projections must agree, so $s in S$. We have
$ W=J(epsilon D+z), quad epsilon in {1,-1} $
for a real point $z$ of $E$.

A fiber on the first cubic has group entries $D,-s-D$. Their images under the isomorphism to $F$ constitute a fiber there. Writing $s_F=J(s)$ as a group element of $E$, summation gives
$ 2z=epsilon s-s_F . $
Since $s$ and $s_F$ belong to $E_(10)$, $z$ belongs to $E_(20)$. The isomorphism therefore takes $E_(20)$ bijectively to $F_(20)$.

Of the twenty points of $E_(20)$, eleven are off $F$. At least two of these must map to points off $E$ since only nine images can be shared. Such a point, its image and $s$ are three distinct collinear points, contrary to Lemma 2. The projection identity applies there by extension of the two projections as morphisms, and neither point is the center.

#boxnote[
  #labelt[Conclusion.] From now on none of the three intersections of $L(t)$ with $E$ is constant. We may permute them since the line remains the same. In case two of them agree identically, the line is tangent at that point.
]

#pagebreak()
= 6. Chord degree and transversality

The three nonzero integer multipliers of the moving intersections with $E$ sum to zero. Choose two of the same sign for $P,Q$, replace $t$ by $-t$ if needed and divide all three multipliers $a,b,c$ by their common divisor, using surjectivity of multiplication. Thus
$ a,b>0, quad R=R_0-[a+b]t, quad gcd(a,b,c)=1. $

We have $gcd(a+b,c)=1$. Otherwise take a common prime $p$. Shifts of $t$ by $E[p]$ fix both $R,W$, which generically are distinct. They would put $p^2$ distinct values of $P$ on their line, since $p$ does not divide $a$. This is impossible.

The degree of the line map $L$ into the dual plane, measured by pullback of a line, is
$ D_0=3a^2+3b^2-(a-b)^2=a^2+b^2+(a+b)^2. #eq(3) $
Indeed the three coordinates of $P times Q$ as a cross product have common zeros exactly at coincidences. When $a!=b$ there are $(a-b)^2$ of these, all simple because the difference map is étale. When $a=b$ there are none unless $P=Q$ identically. In the latter case the tangent map is given by the three quadratic partial derivatives on the smooth cubic and has degree $6a^2$, again (3).

Now compute the same degree from the cross product of $R$ and $W$. Their coincidences occur only at the nine common points. Over each such point there is at most one common parameter by $gcd(a+b,c)=1$. Every coincidence is simple since the maps are unramified and the two cubics meet transversely. Consequently
$ 3(a+b)^2+3c^2-D_0=a^2+4a b+b^2+3c^2<=9. $
Thus $a=b=1$ and $c=plus.minus 1$. Equality is forced throughout the last estimate.

#pagebreak()
= 7. A projective obstruction

All three maps $P,Q,W$ are now plane cubic embeddings of the parameter elliptic curve. Write $cal(L)_P,cal(L)_Q,cal(L)_W$ for their degree-three line bundles. The two cross products of $W$ with $P,Q$ have degree six before any cancellation. By (3) the line map has degree six, so there is no cancellation. Hence its bundle is both
$ cal(L)_P ⊗ cal(L)_W quad "and" quad cal(L)_Q ⊗ cal(L)_W. $
It follows that $cal(L)_P$ and $cal(L)_Q$ agree. The cross product of $P,Q$, or the tangent map when they agree, now gives the square of this bundle. Thus $cal(L)_W$ agrees with it too.

These are complete linear systems since the spaces of sections have dimension three. It follows that $W=M P$ for a projectivity $M$ taking $E$ to $F$. Also $Q=P+B$ where $3B=O$. Indeed the degree-three line bundle on $E$ is represented by $3[O]$ and is preserved by translation by $B$. Here we use the elliptic divisor criterion of #web(silver+"#page=81")[Silverman, III.3.5].

Suppose $B=O$. For every $P$ the point $M P$ then lies on the tangent at $P$. Write $G$ for the homogeneous cubic defining $E$ and $M$ also for an invertible matrix representative. The cubic $(nabla G)(x) dot M x$ vanishes on $E$ and so equals $lambda G(x)$ for a scalar $lambda$. Along $x(t)=exp(t M)x$ this gives
$ G(x(t))=exp(lambda t)G(x). $
Thus the one-parameter projective group preserves $E$. The projective stabilizer is finite, since its elements permute the nine flexes, which contain a projective frame. Hence all these projective transformations are the identity and $M$ is scalar, a contradiction.

#pagebreak()
= 8. The nonzero translation

If $B!=O$, translation by $B$ is given by a projectivity $T$ of order three preserving $E$. Its matrix has three distinct eigenvalues over $CC$. Indeed it is diagonalizable, and a repeated eigenvalue would give an entire fixed line. Such a line meets the cubic, but a nonidentity translation has no fixed point.

The polynomial
$ det(x,T x,M x) $
is a homogeneous cubic vanishing on $E$. It also vanishes at every eigenpoint of $T$, all off $E$. Thus it is identically zero, since otherwise it is a scalar multiple of the cubic of $E$.

For a general point of any coordinate plane in the eigenbasis of $T$, the vectors $x,T x$ span that plane. Therefore $M$ preserves each of these planes. It is diagonal in the same basis as $T$. In particular $T$ preserves $F=M E$ as well as $E$ and must permute the nine points of $S$.

This is impossible. The entire set $S$ is contained in $E_(10)$, and translation by a nonzero point of order three cannot even take one point of that subgroup to another. This completes the proof of Lemma 3. #ending

#boxnote[
  #labelt[Where nine points were used.] The exact number of intersections makes all of them transverse. It bounds the coincidence degree in §6 and gives a fixed set of points in §8 on which translation by order three is forbidden. The small finite test in §5 deals with a different case, a constant center of projection.
]

We turn to the arithmetic step which produces a moving identity from any mixed triple of sufficiently large order.

#pagebreak()
= 9. A short relation on the three indices

Write
$ Q(a,b,c)=a^2+b^2+(a+b)^2+3c^2. $
For an integer $n>=2$ and integers $i,j,k$ with $gcd(i,j,k,n)=1$, consider the lattice
$ Lambda={ (a,b,c) in ZZ^3 : (a,b,c) equiv h(i,j,k) mod n
  " for some " h in ZZ }. $
Its index is $n^2$. The quadratic form $Q$ is positive definite with determinant nine.

#lemma(4,"A short vector",[
  The lattice contains a nonzero vector with the following bounds.
  + For $n=ell^s$ with $ell>=7$ prime and $s>=1$, or $ell=3$ and $s>=2$, we have $Q<(1-ell^(-2))n^2$.
  + For $n=4,5$ we have $Q<n^2$.
])

In the first case use Minkowski’s convex body theorem on $Q<R^2$ with $R^2=(1-ell^(-2))n^2$. Its volume is
$ (4pi)/9 R^3>8n^2, $
since $n(1-ell^(-2))^(3/2)>18/pi$. This proves the claim. For the two small cases enumerate $(i,j,k)$ modulo $n$ and the vectors in $[-n,n]^3$ in the indicated classes. The largest of the resulting minimum positive values is eleven at $n=4$ and seventeen at $n=5$, as verified by #web("check-reflection-data.py")[the finite computation]. #ending

The exact form in this lemma comes from a cancellation. The determinant of the three moving points has degree $3(a^2+b^2+c^2)$, but coincidences of the two points on $E$ already account for $(a-b)^2$ of its zeros.

#pagebreak()
= 10. Large orbits imply an identity

Suppose a mixed triple exists, written $(P,Q,J(Z))$ as in §1. We now use $Q$ for the point and specify the quadratic form by its three arguments. Let $ell^s$ be the largest order of the $ell$-primary parts of $P,Q,Z$. These parts are
$ i T, j T, k T $
for one real point $T$ of order $ell^s$, since the original real group is a circle. At least one of $i,j,k$ is a unit modulo $ell$.

#lemma(5,"Two forbidden orbits",[
  With the other primary parts fixed, either of these possibilities for simultaneous Galois conjugation is impossible.
  + The point $T$ runs through all primitive points of $E[ell^s]$, with $n=ell^s$ in the first case of Lemma 4.
  + The point $T$ runs through a set containing $T+E[n]$ with $n=4$ or $5$ dividing $ell^s$.
])

Choose the short vector of Lemma 4 and its multiplier $h$. In the first case, if $h$ is a unit modulo $ell$, vary a primitive point $t$ of $E[n]$ and use $h t$ for the replacement of $T$. If $ell divides h$, vary $t$ over all of $E[n]$ and use $T+h t$, always primitive. In the second case also vary $t$ over all of $E[n]$ and use $T+h t$.

In every case this yields expressions as in Lemma 3 with multipliers $a,b,c$ and fixed real constants. All tested parameter values give actual conjugate triples, so the first two points are distinct and the third is off $E$. There are at least $(1-ell^(-2))n^2$ values in the first case and $n^2$ in the second. It is the number of distinct parameter values that matters. Even if two triples coincide, the two distinct zeros in the parameter are both counted.

#pagebreak()
= 11. Counting the zeros

If the determinant were not identically zero, its zero divisor would have degree $3(a^2+b^2+c^2)$ on the parameter elliptic curve. Indeed the three maps have plane pullback degrees $3a^2,3b^2,3c^2$, including degree zero for a constant map, and the determinant is linear in each column.

When $a!=b$, the two maps to $E$ agree at precisely $(a-b)^2$ parameters. This follows by solving a multiplication equation in characteristic zero. All these points are determinant zeros in addition to the test values because the tested first two entries are distinct. For $a=b$ use just the test values.

By Lemma 4 the number of tested zeros strictly exceeds
$ 3(a^2+b^2+c^2)-(a-b)^2=Q(a,b,c). $
Thus the determinant vanishes identically. The generic exclusions in Lemma 3 hold since they are true at the tested values. Lemma 3 now gives a contradiction, proving Lemma 5. #ending

#boxnote[
  #labelt[Arithmetic objective.] To finish it suffices to obtain the primitive-point orbits for primes at least seven and powers of three at least nine. At two and five we need just a neighborhood of the original torsion parameter, containing the translates by $E[4]$ and $E[5]$ respectively once the powers get large enough.
]

The next steps prove these actions on a *single* torsion module. The reflection $J$ is defined over $K$, so moving the third point by the same module action as the first two gives the correct conjugates on the reflected cubic. The real constants in Lemma 3 come from retaining either all of the original positions or their parts at the other primes.

#pagebreak()
= 12. The arithmetic of the reflected pair

Let $G_K$ be the absolute Galois group. Its action on $E[ell]$ is irreducible at every prime except $2,5$. We give the data for the argument of #web(up+"#page=6")[A universal pair, §§5–6].

The field $K=QQ(sqrt(5))$ has ring of integers $ZZ[d]$ and is norm-Euclidean. In fact rounding the two coefficients in $1,d$ bounds the absolute norm of the error by $3/4$. The fundamental unit is $1+d$. For #web(fs)[Freitas and Siksek, Theorem 1] the integer $B$ is therefore $abs("Norm"((1+d)^12-1))=320$. All primes $ell>=17$ are unramified in $K$, coprime to this integer, and have good reduction for $E$ by §2. At the two primes of norms five and eleven with $d$ reducing to two and three respectively, the Frobenius traces are $-4$ and $2$. The gcd of the two resultants of the Frobenius polynomials with $X^12-1$ is $27040=2^5 dot 5 dot 13^2$. Thus the cited theorem excludes reducibility at every $ell>=17$.

At $ell=3,7,11$ the polynomial $X^2+4X+5$ has no root modulo $ell$. At $ell=13$ use the good prime of norm nineteen with $d$ reducing to four and trace zero. This proves irreducibility in those cases as well.

Rational torsion supplies the invariant lines modulo two and five. There is no stable cyclic subgroup of order four or twenty-five. The above Frobenius polynomial at the prime of norm five has no root modulo four, and $X^2-2X+11$ has none modulo twenty-five. A generator of a stable cyclic subgroup would give such a root. See the #web("reflection-data.log")[arithmetic log].

#pagebreak()
= 13. The full linear actions

The prime over three is inert. The discriminant of the integral model (2) has valuation one there, by its norm in §2. Since $j$ has valuation $-1$, reduction is multiplicative. Thus inertia gives a full group of shears on every finite torsion level prime to three, by #web(silver+"#page=456")[Tate uniformization]. The parameter has valuation one and adjoining its $n$th root over the maximal unramified extension has degree $n$ for $3$ prime to $n$. This acts by all elementary upper unipotents in a suitable basis. See #web(up+"#page=8")[A universal pair, §7].

At the inert prime over two the valuation of $j$ is $-2$. After at most a quadratic extension this also gives a Tate curve with parameter valuation two or four, enough for full shears at powers of three.

#labelt[Primes at least seven.] As in #web(up+"#page=9")[A universal pair, §§8–9], irreducibility gives an independent conjugate direction and hence the full special linear group at every prime-power level for these primes. Each such group acts independently of all the other primary factors at any given finite level. Indeed these groups are perfect, with pairwise different nonabelian simple factors, and the remaining factors have solvable image. The primary projection argument therefore applies directly. Lemma 5 excludes all these primes from the orders in a mixed triple.

#labelt[Three.] We now have only two, three and five to consider. The image at powers of two is a two-group because of rational two-torsion. At powers of five the image has order prime to three since it is triangular modulo five and the reduction kernel is a five-group. Thus the shear from the prime above two at any power of three can be raised to a power invertible modulo three to fix the other factors. Its conjugates still fix them. Irreducibility gives the independent full special linear action at three as well. Lemma 5 shows that the three-parts have order at most three.

#pagebreak()
= 14. Shears at two and five

Let $ell=2$ or five, with maximum primary order $ell^s$ as in §10. Use inertia above three to give a transvection on this factor fixing the other one of two and five, by the Chinese remainder theorem. The same holds for all conjugates of that transvection.

Any resulting action on the three-primary parts of the three marks can be undone using the independent action at three in §13. Indeed those parts are all multiples of a single generator since the initial group is real cyclic at each finite level. The special linear group is transitive on nonzero vectors modulo three and can carry the image of this generator back to it. This suffices to realize every desired word in the chosen shears on the $ell$-primary parts while fixing all other parts of the three marks.

Write $R=ZZ\/(ell^s)$. A shear has the form
$ z |-> z+c det(z,v)v $
with $v$ primitive in $R^2$, and we have every $c in R$ by taking powers. For $s>=2$, choose a basis with the first vector one of the directions $v$. Its reduction modulo $ell$ is fixed by the shear and is the unique fixed line. It is the line of rational torsion, by §12. In particular the real primitive mark parameter $T$ of §10 reduces to that line.

#lemma(6,"Lifting directions",[
  The available conjugate directions, normalized to have first coordinate one, include vectors $(1,ell u)$ for every residue of $u$ modulo $ell$.
])

The lifts of the residual line to free lines modulo $ell^2$ are parametrized by $u$ modulo $ell$. The Galois group acts by affine transformations on this set, by applying a two by two matrix triangular modulo $ell$. There is no common fixed lift by §12. If the order of the finite affine image were prime to $ell$, averaging any orbit with multiplicity over the group would give a fixed point. Thus $ell$ divides its order, and its subgroup of translations is nontrivial, hence transitive. This proves the claim. #ending

#pagebreak()
= 15. A neighborhood of a real torsion mark

The vector $T$ in the basis of §14 is of the form $(x,ell y)$ with $x$ a unit. Work temporarily in scaled coordinates using the map
$ D(x,y)=(x,ell y). $
Choose any lift $t=(x,y)$ of $T$ under $D$. A shear of direction $D v$, with $v=(1,u)$ as in Lemma 6, is intertwined by $D$ with a shear of direction $v$ and coefficient $ell c$, since $det(D t,D v)=ell det(t,v)$. We only need the resulting images modulo $ell^s$, so the lack of injectivity of $D$ causes no problem.

Two directions with different residues of $u$ form a basis. In that basis the available scaled shears include
$ (X,Y) |-> (X+ell c Y,Y), quad
  (X,Y) |-> (X,Y+ell c X) $
for any $c in R$. The change of basis only introduces unit factors.

At five choose two directions neither of which is parallel to $t$ modulo five. Then $X,Y$ for $t$ are both units. Each coordinate can be moved by an arbitrary multiple of five in succession. Thus the scaled orbit contains $t+5R^2$, and the original orbit contains $T+25R^2$. If $s>=3$ this includes $T+E[5]$, contradicting Lemma 5.

At two at least one of $X,Y$ is odd, say $X$. First move $Y$ within its parity class to a number not divisible by four. Then move $X$ by any prescribed multiple of four. It stays odd, so finally $Y$ can be set to any desired value of its original parity. Thus the scaled orbit contains $t+4R^2$, and the original contains $T+8R^2$. If $s>=5$ this includes $T+E[4]$, again impossible.

Consequently all orders in the triple divide $2^4 dot 3 dot 5^2=1200$. This contradicts Lemma 2 and proves Theorem 1. #ending

#pagebreak()
= 16. The sharp gap of 108

Let $m,l$ be multiples of ten. The union of $E_m$ and $F_l$ has $n=m+l-9$ marks and no four collinear by Theorem 1. Counting as in #web(up+"#page=15")[A universal pair, §14], the eight triples of $S$ occur twice. The number of rich ordered pairs is
$ m^2+l^2-3n-75+2 gcd(m,3)+2 gcd(l,3). #eq(4) $

Fix $1/2<x<1$ and put $y=1-x$, $delta=x^2+y^2$ and $D=(3-18y)/(2(x-y))$. Use the minimum largest cubic size $m_(k) (n)$ at density at least $delta$ and line cap $k$, as in #web(tangent+"#page=3")[Tangent orders, §2].

#theorem(7,"A sharp bound on a density-one set",[
  For each irrational $x$ in this interval, on a set of sizes of natural density one,
  $ 0<=m_(3) (n)-m_(4) (n)<=108. $
  When $1/2<x<217/433$, equality on the right holds on a set of lower natural density at least $3/511225$.
])

If $n+9$ is divisible by ten, every ten consecutive integers $m$ include one giving $m,l=n+9-m$ both divisible by ten. Otherwise every $109$ consecutive integers include one choice with orders divisible by ten and eleven in some orientation, by #web(up+"#page=15")[A universal pair, Theorem 6]. In both cases the counts are (4) and the maximum cubic size is $m$ when $m>l,18$.

Take the first $109$ integers starting with $ceil(x n+D+36/((x-y)n))$. For large $n$ they satisfy these size conditions and (4) exceeds $delta n^2$ by expansion. Hence for all sufficiently large $n$ and any $x$ as above,
$ m_(3) (n)<=ceil(x n+D+36/((x-y)n))+108 . #eq(5) $

#pagebreak()
= 17. Density and verification

For irrational $x$ the ceiling in (5) equals $ceil(x n+D)$ on a set of natural density one by equidistribution. By #web(roundnote+"#page=3")[Integer rounding, Theorem 2] the same integer gives $m_(4) (n)$ on a set of density one. This proves the upper bound in Theorem 7. The lower bound is monotonicity in the line cap.

In the stated range near one half we have $y/(2(x-y))>108$. The no-four obstruction in #web(tangent+"#page=17")[Tangent orders, §§16–17] then gives lower natural density at least $3/511225$ to a gap of at least $108$. Intersecting with the density-one upper bound proves equality on a set of at least that lower density. #ending

The same proof works with a fixed line cap at least four in place of four, with only irreducible cubics, and with arbitrary selections of ordered triples of distinct collinear marks as the density condition. The comparison with the cap-four guarantee uses the inverse theorem and the external assumptions detailed in #web(roundnote+"#page=4")[Integer rounding, §3]. The reflected construction and (5) are independent of those assumptions.

#boxnote[
  #labelt[Reproducing the checks.] The files below run with Python’s standard library. Run them from the directory of this note with the earlier helpers #web("check-templates.py")[check-templates.py], #web("check-divisions.py")[check-divisions.py] and #web("check-galois.py")[check-galois.py] alongside them.

  #lean("python3 -I check-reflection-data.py")\
  Verifies the two short-vector tables and the arithmetic data at small primes.

  #lean("python3 -I check-reflections.py")\
  Verifies the two order-1200 groups and all their joining lines.

  See the #web("reflection-data.log")[arithmetic output] and #web("reflection-check.log")[incidence output]. These computations are parts of the written proof. They do not check the geometric or Galois arguments in Lean.
]
