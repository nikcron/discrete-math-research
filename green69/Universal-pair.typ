#set document(title:"A universal pair of cubics with no mixed torsion triples",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[REAL TORSION]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let simple="https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf"
#let tangent="Tangent-orders.pdf"
#let roundnote="Rounding.pdf"
#let grid="Grid-pencils.pdf"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let sl=math.op("SL")
#let gl=math.op("GL")
#let psl=math.op("PSL")
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[A universal pair of cubics with no mixed torsion triples]
#v(6pt)
#text(fill:muted,size:11pt)[A Galois argument for Green 69 · 13 December 2026]
#v(10pt)

Consider the real torsion points of two distinct elliptic plane cubics, with a flex as origin on each. Can the two sets overlap in nine points, yet avoid every collinear triple involving points exclusive to both curves?

#boxnote[
  #labelt[An explicit pair.] Two smooth cubics over $QQ(sqrt(2))$ have this property. On the first take the real subgroup of order $m$ and on the second the real subgroup of order $l$. Whenever $10 divides m$ and $11 divides l$, their union has $m+l-9$ points and no four collinear.
]

The common points have eight collinear triples. The two groups together supply nearly the maximum possible number of rich pairs at the specified sizes. The coprime divisibilities are useful because they allow *every sufficiently large total size* and a choice of the larger order within $109$ of any proposed integer in the interior range.

The argument proves a finite reduction for all real torsion points on the two curves. Large prime factors are excluded by independent Galois actions. The remaining factors are bounded using inertia and two small Frobenius tests on the first cubic and one on the second. This leaves 213 real points, checked by rational interval arithmetic.

This is a written proof with exact computational checks. Its construction is independent of the qualitative inverse theorem for the orchard problem.

#pagebreak()
= 1. The two curves

Use $d=-sqrt(2)$ and the number field $K=QQ(d)$. With homogeneous coordinates $[U:V:W]$ take the curves
$ h U^3+a U^2 V+b U V^2=(h U+V)W^2-V^3 #eq(1) $
with coefficients in the following table.

#align(center)[#table(columns:4,align:center,inset:(x:9pt,y:5pt),stroke:0.4pt+slate,
  [],[$h$],[$a$],[$b$],
  [$E$],[$-d-3/2$],[$4d+6$],[$-3d-7/2$],
  [$F$],[$-(3d+4)/4$],[$(d+2)/2$],[$-(3d+4)/4$])]

Use $O=[0:0:1]$ as origin. Write $E_m,F_l$ for the finite subgroups of their real circles of these orders. The point $A=[1:0:1]$ has order ten on $E$ and eleven on $F$. See #web(tangent+"#page=11")[Tangent orders, §§10–11] and the checks in §13 below. The nine points of $E_(10) ∩ F_(11)$ are all the intersections of the cubics by Bézout. Denote this set by $S$.

#theorem(1,"No mixed triples",[
  Among real torsion points of $E$ and $F$ there are no three distinct collinear points including both a point of $E without S$ and a point of $F without S$.
])

In particular the union of the two infinite real torsion sets has no four collinear. Any four on a line would have to contain both kinds of exclusive points, since a line contains at most three points of either curve.

The proof uses the bounded number of intersections of two different translates of a certain curve in a product of elliptic curves. We first give that geometric argument, then supply the arithmetic of the two curves needed to apply it.

#pagebreak()
= 2. Pairs seen from one center

Let $C$ denote a smooth complex plane cubic of $j$-invariant different from zero, and $w$ a point off it. Projection from $w$ to its pencil gives a morphism $f:C -> bb(P)^1$ of degree three. In $C times C$ consider the residual curve $Y$ after removing the diagonal from
$ f(P)=f(Q). $
The diagonal has multiplicity one, since $f$ is generically unramified. Every distinct pair collinear with $w$ lies on $Y$.

#lemma(2,"A small intersection number",[
  The curve $Y$ is irreducible. Two distinct translates of $Y$ have at most six common points. Each translate of the diagonal meets $Y$ in at most six points.
])

Each component projects finitely onto $C$ by either coordinate. If reducible, the degree-two residual correspondence would give a component of degree one over the first coordinate, hence the graph of a nonidentity map $sigma$ preserving $f$. Degrees force $sigma$ to be an automorphism. Its order divides three by the fixed-field theorem.

The automorphism group fixing the origin of a complex elliptic curve with $j!=0$ has order two or four. Thus an automorphism of order three must be a translation. This would give a factorization of $f$ through an elliptic quotient of degree three, followed by a map of degree at least two to the projective line. This proves irreducibility. The argument is a version of the fixed-center argument of #web(nt+"#page=50")[Thrubwell, Appendix A].

Let $D_1,D_2$ be fibers of the two projections and $Delta$ the diagonal. Numerically
$ Y equiv 3D_1+3D_2-Delta. $
Indeed this follows by pulling back the diagonal of $bb(P)^1 times bb(P)^1$. Each of the three classes has square zero, and any two distinct ones have intersection one. For example, the diagonal has a disjoint translate and translation preserves numerical equivalence. Thus $Y^2=6$ and $Y dot Delta=6$. Positivity of local intersection multiplicities proves the lemma. #ending

#pagebreak()
= 3. Two ways to move a pair

Any translation $(u,v)$ stabilizing $Y$ satisfies
$ 2v=-u, quad 2u=-v, quad "hence" quad u=v, quad 3u=0. #eq(2) $
Indeed over a generic first entry $P$, the other two points of its fiber under $f$ sum to $-P$ in the elliptic group. Translation moves both by $v$ and changes the first entry to $P+u$. The second identity follows by reversing the two roles.

Here are two consequences of Lemma 2. First, $Y$ cannot contain an orbit
$ (P+i u,Q+i v), quad i in ZZ, $
where $u$ has finite order at least seven. Otherwise the translate of $Y$ by $(u,v)$ has at least seven points in common with $Y$ and (2) gives a contradiction.

Second, put $s=ell^a$ for a prime $ell$ and an integer $a>=1$. We refer to the points of exact order $s$ in $C[s]$ as primitive points.

#lemma(3,"Primitive points",[
  Suppose $s>2$. For any fixed $P_0,Q_0$ and integer $b$, the curve $Y$ cannot contain all pairs
  $ (P_0+T,Q_0+b T), quad T " primitive in " C[s]. #eq(3) $
])

For any primitive $u$, at least
$ (ell^2-2)ell^(2a-2)>=7 $
choices of $T$ have both $T$ and $T+u$ primitive, by reducing the two coordinates modulo $ell$. Thus $(u,b u)$ stabilizes the curve. By (2) the only possibility is $s=3$ and $b equiv 1 mod 3$. But then the eight pairs in (3) lie on a translate of the diagonal, again contradicting Lemma 2. #ending

These arguments do not require the other points on a line to move continuously. They need only the finite sets of coincidences stated above.

#pagebreak()
= 4. Invariants and reduction

For either cubic of §1 set
$ c_3=h-a h+b h^2-h^3, quad c_2=a-2b h+3h^2, quad c_1=b-3h . $
Write $L=h U+V$ and use
$ X=c_3 U/L, quad Y=c_3 W/L . $
This gives the monic model
$ Y^2=X^3+c_2 X^2+c_1 c_3 X+c_3^2. #eq(4) $
The transformation back is $[U:V:W]=[X:c_3-h X:Y]$. We also write $C$ for either elliptic curve in this model.

Let $D$ be the discriminant of the cubic polynomial in (4), so the elliptic discriminant is $16D$. Computing $j=256(c_2^2-3c_1 c_3)^3/D$ gives
$ D_E=44774+31660d, quad D_F=-271/4-(1533d)/32, $
$ j_E=-4417443/992+(2387475d)/496, quad
  j_F=-998961/184-(4758131d)/1472 . $
The norms of $D_E,D_F$ are $-124$ and $23/512$, respectively. Both discriminants are negative in our chosen real embedding. In particular both cubics are smooth, each real group is a single circle, and both $j$ invariants are nonzero. The group structure can also be read from the one real root of each polynomial in (4).

The coefficients in (4) are integral away from two. The only odd primes of bad reduction are the following, one per curve.
$ E: quad p=31, d equiv 23 mod p, quad
  F: quad p=23, d equiv 18 mod p. #eq(5) $
At each indicated place $D$ has valuation one and $c_2^2-3c_1 c_3$ is a unit. Thus there is multiplicative reduction with $j$ of valuation $-1$. The opposite curve has good reduction there. At the place above two, with valuation one on $d$, the two $j$ invariants have valuations $-10,-11$, respectively.

#pagebreak()
= 5. Residual representations

Write $G_K$ for the absolute Galois group of $K$. Its action on $C[ell]$ is a two-dimensional representation over the field of $ell$ elements.

#lemma(4,"Irreducibility and small lifts",[
  The representation is irreducible except at $ell=2,5$ for $E$ and $ell=11$ for $F$. For each of these exceptions there is no $G_K$-stable cyclic subgroup of order $ell^2$.
])

We use #web(fs)[Freitas and Siksek, _Criteria for irreducibility of mod $p$ representations of Frey curves_, Theorem 1] for $ell>=19$. The field $K$ is totally real and Galois. It has class number one, since rounding both coefficients in the basis $1,d$ gives a remainder of absolute norm less than one in the Euclidean algorithm. A fundamental unit is $1+sqrt(2)$, as follows also by inspecting $a+b sqrt(2)$ of norm $plus.minus 1$ between one and that unit.

The integer $B$ of that theorem is
$ abs("Norm"((1+sqrt(2))^12-1))=39200=2^5 dot 5^2 dot 7^2 $
because the two nonconstant signatures are conjugate. Thus $ell>=19$ is unramified in $K$, coprime to this integer, and the curve is semistable at every prime above $ell$ by §4.

For a good prime of norm $p$ away from $ell$ let $t$ be the Frobenius trace. Reducibility would force $ell$ to divide the resultant
$ "Res"(X^2-t X+p,X^12-1) . $
Here we used principality to take $r=1$ in the cited theorem. At the three good primes $(p,d mod p)$ given by $(7,3),(17,6),(17,11)$, the traces are
$ E: (-2,-2,-2), quad F: (-3,-4,7). $
The gcd of the three resultants is $800$ on $E$ and $4928$ on $F$. Neither has any prime divisor at least 19.

#pagebreak()
= 6. The small primes

For the smaller primes it suffices to find a Frobenius element with no eigenvalue modulo $ell$. The table gives a good prime and its trace, with $p!=ell$ and $X^2-t X+p$ having no root modulo each listed $ell$.

#align(center)[#table(columns:4,align:center,inset:(x:9pt,y:4pt),stroke:0.4pt+slate,
  table.header([Curve],[$ell$],[$(p,d mod p)$],[$t$]),
  [$E$],[3, 7, 11],[(17, 6)],[$-2$],
  [$E$],[13, 17],[(7, 3)],[$-2$],
  [$F$],[2, 3, 13],[(7, 3)],[$-3$],
  [$F$],[5],[(17, 6)],[$-4$],
  [$F$],[7, 17],[(23, 5)],[2])]

The other three representations have nonzero rational torsion by §1. To exclude a stable cyclic subgroup of order $ell^2$, use the following data.

#align(center)[#table(columns:5,align:center,inset:(x:8pt,y:4pt),stroke:0.4pt+slate,
  table.header([Curve],[$ell$],[$(p,d mod p)$],[$t$],[$p+1-t$]),
  [$E$],[2],[(7, 3)],[$-2$],[10],
  [$E$],[5],[(31, 8)],[$-8$],[40],
  [$F$],[11],[(23, 5)],[2],[22])]

Here $p equiv 1 mod ell$ and $p+1-t$ is divisible by $ell$ exactly once. Thus the only possible eigenvalue modulo $ell$ is one, and it does not lift to a root of the characteristic polynomial modulo $ell^2$. A generator of a stable cyclic subgroup would be a primitive eigenvector over $ZZ\/(ell^2)$ and so give just such a root. This proves Lemma 4. #ending

#boxnote[
  #labelt[Arithmetic check.] The #web("check-galois.py")[verification] computes the invariants in $QQ(d)$, the reductions and point counts over the finite fields, and all the tests in §§5–6. For roots $r,s$ of the Frobenius polynomial, the resultant is $p^12+1-r^12-s^12$. The #web("galois-check.log")[log] includes the exact values.
]

#pagebreak()
= 7. Transvections from a bad prime

Fix finite torsion levels on the two curves. For $R=ZZ\/(ell^a)$ the group $C[ell^a]$ is a free $R$-module of rank two. A transvection of primitive direction $v$ acts by
$ z |-> z+c det(z,v)v #eq(6) $
for a unit $c$ of $R$ and a vector $v$ nonzero modulo $ell$. Conjugation by an invertible linear map transforms the direction by that map and changes the unit factor by a unit.

At the distinguished bad prime in (5), of residue characteristic $p$, the curve has a Tate parametrization after at most an unramified quadratic extension. The Tate parameter $q$ has valuation one. The opposite curve has good reduction. We use #web(silver+"#page=456")[Silverman, Appendix C, §14] and the #web(silver+"#page=217")[good reduction criterion in Chapter VII].

For every positive integer $n$ prime to $p$, inertia supplies a full elementary unipotent group on $C[n]$. Indeed over the maximal unramified extension the $n$th roots of unity are fixed. In the Tate description take as basis a primitive root of unity and $q^(1/n)$. The latter generates an extension of degree $n$ by the valuation, and can be multiplied by every $n$th root of unity. This gives all the shears. On the prime-to-$p$ torsion of the other curve inertia acts trivially.

Taking $n$ with several prime factors and using the Chinese remainder theorem produces a transvection on any one prime-power factor while fixing all other specified prime-to-$p$ factors. We will not assume trivial action on the $p$-primary parts at this stage.

For the individual representation with $ell=p$, use instead the place over two. After an extension of degree at most two, the curve has Tate parameter of valuation $10$ or $11$, respectively, multiplied by a ramification index at most two. This valuation is prime to $ell=31$ or $23$, respectively. The same valuation argument gives a transvection on $C[ell^a]$.

#pagebreak()
= 8. Independence at distinct primes

If the residual representation is irreducible, some Galois conjugate of (6) has direction independent of $v$ modulo $ell$. These two directions form a basis over $R$. Taking powers gives all upper and lower elementary unipotents in that basis. They generate $sl_(2) (R)$ by row reduction over the local ring. In particular the individual image contains this group.

#lemma(5,"Independent linear action",[
  For $ell>=5$ and an irreducible residual representation on one of the curves, the joint Galois action on any prescribed finite torsion levels contains $sl_(2) (ZZ\/(ell^a))$ on that primary factor acting trivially on every other factor, including that of the other curve at the same prime.
])

Enlarge the levels to a common multiple as needed, and let $G$ be the image on the full primary factors of both curves at those levels. Use its commutator subgroup $G'$. On each irreducible factor for $ell>=5$, $G'$ projects onto $sl_(2) (R)$. Indeed determinants of commutators are one, and this special linear group is perfect. Commuting $"diag"(2,1/2)$ with the upper unipotents multiplies the shear parameter by three, a unit, and likewise one can generate all lower unipotents.

Suppose both factors at $ell$ are irreducible. At least one of the two bad primes (5) has residue characteristic different from $ell$. Its inertia produces a transvection on that side and the identity on the other at $ell$. Commuting with a lift of the diagonal matrix just used, in a basis adapted to the transvection, gives a transvection in the projection of $G'$ that still fixes the other side. Normality and conjugation give all of $sl_(2) (R)$ on that side alone in the two-factor projection. Since the projection onto the other side is full as well, the two-factor projection is their direct product.

#pagebreak()
= 9. Separating the factors

Group the irreducible factors of $G'$ at one prime $ell>=5$ as a block, with full image $D$ by §8. The remaining factors include all those at other primes and any reducible factor at $ell$. Let $H$ be the image on this entire remaining product.

The images on the factors at two and three are solvable. Reduction modulo the prime has a prime-power kernel and the two linear groups over the prime fields are solvable. Images on the reducible factors are solvable by the same kernel argument, since the residual action is triangular.

Each special linear group at a prime $p>=5$ has just one nonabelian simple composition factor, $psl_(2) (bb(F)_p)$. Indeed the congruence kernel is a $p$-group and the center modulo $p$ is abelian. See #web(simple)[Conrad on simplicity of the projective special linear groups]. These simple groups have different orders $p(p^2-1)/2$ for different primes.

Every composition factor of $H$ occurs among those of the individual projections. To see this, project away one coordinate. The kernel embeds as a normal subgroup in that coordinate’s image, and induction applies to the remaining image. Hence $H$ has no composition factor $psl_(2) (bb(F)_ell)$.

But $D$ is perfect, so any nontrivial quotient of $D$ has a nonabelian simple composition factor, necessarily $psl_(2) (bb(F)_ell)$. Thus $D,H$ have no common nontrivial quotient. A subgroup of $D times H$ surjecting to both must be the full product. Indeed the subgroups obtained from pairs with one coordinate trivial are normal in the corresponding factors, and the subgroup identifies the quotients by these two normal subgroups.

Applied to $G'$, this gives the separate action on $D$. Within the block we have the full product when there are two factors. This proves Lemma 5. #ending

#pagebreak()
= 10. Removing all irreducible primes

Suppose a mixed triple exists. Choose the side containing two points $P,Q$, writing $C$ for that curve. The other point $w$ is on the other curve and off $C$. At least one of $P,Q$ is off the other curve. If there is a shared point it can be put on either side together with a point exclusive to that side.

Every torsion point has algebraic coordinates over $K$, since multiplication by its order has finite fibers. Use Galois action on a common torsion level containing the points. Every conjugate triple is still collinear. We use reality for the initial group membership only. The conjugates may be complex.

Fix an irreducible primary factor of prime $ell>=5$ from Lemma 5. Let $s=ell^a$ be the largest order of a primary part on its side among the assigned marks, and suppose $a>=1$. The independent special linear action moves a point of exact order $s$ through all the primitive points, even when the common torsion level is larger, by elementary basis extension.

+ If this factor is on the side of $w$, there are $(ell^2-1)ell^(2a-2)$ images of $w$ on the fixed line through $P,Q$, impossible by Bézout.
+ If the factor is on the side of $P,Q$, take $P$ to have the larger primary order. The primary parts are $T,b T$ for some integer $b$, since the original torsion points are on the same real circle and $T$ has order $s$. All remaining parts and the center $w$ stay fixed. Thus $Y$ contains every pair in (3), contradicting Lemma 3.

Consequently only the exceptional primes from Lemma 4 and the primes two and three can occur. In particular every order in the triple is now prime to both 23 and 31.

This last consequence lets us use the inertia actions of §7 directly at all remaining primes, without any further use of simplicity or of a joint image theorem.

#pagebreak()
= 11. The remaining prime powers

At a remaining prime on one side, inertia at that side’s bad prime (5) now supplies a transvection fixing *all* the other parts of the triple. Its Galois conjugates also fix those parts, since the identity action on each other primary module is preserved by conjugation. Where the residual representation is irreducible, the two-direction argument in §8 works for two and three as well. The orbit proof of §10 excludes every nontrivial primary order except possibly two itself.

Now take one of the three reducible cases in Lemma 4. Suppose the maximum primary order on this side is $ell^a$ with $a>=2$. There are two available transvection directions $v,v'$ with
$ det(v,v')!=0 mod ell^2 . $
Indeed if every conjugate direction were proportional to $v$ modulo $ell^2$, its span at that level would be a stable cyclic subgroup of order $ell^2$, contrary to Lemma 4. Here proportionality follows from zero determinant since the vectors are primitive.

Let $T$ have the maximum primary order in the triple on this side. At least one of $det(T,v)$ and $det(T,v')$ is nonzero modulo $ell^2$. Otherwise both directions would be proportional to the primitive $T$ modulo $ell^2$. Powers of the corresponding transvection therefore move $T$ by successive multiples of a fixed vector $u$ of order at least $ell^(a-1)$.

If $ell^(a-1)>=7$, this is impossible. On the singleton side the images are on a fixed line. On the paired side the second primary part is a multiple of $T$, so the orbit is excluded by the first argument of §3. Hence the only remaining possibilities are as follows.

#align(center)[#table(columns:3,align:center,inset:(x:10pt,y:4pt),stroke:0.4pt+slate,
  table.header([Curve],[Primary orders divide],[Total order divides]),
  [$E$],[$2^3,5^2$],[$200$],
  [$F$],[$2,11$],[$22$])]

Thus every purported mixed triple is already in $E_(200) ∪ F_(22)$.

#pagebreak()
= 12. The finite computation

We detail the remaining check since near-coincidences of torsion points could affect the result. It uses two initial rational intervals for real abscissae and ordinary real addition formulas on (4). See #web("check-divisions.py")[the complete computation] and #web("division-check.log")[its output].

For $C=E,F$ use $(N,M)=(200,10),(22,11)$ respectively and $r=N/M$. The point $A$ of order $M$ has $(X,Y)=(c_3/h,c_3/h)$. We exhibit a generator $Q$ with
$ [r] Q=-A . #eq(7) $
The abscissae are given by short decimal intervals about $287.184368$ and $3.096235$ respectively. The full endpoints are specified in the computation by the listed centers plus and minus two units in the final decimal place. Take the negative branch of the square root in (4).

Write $a_2=c_2$, $a_4=c_1 c_3$. For abscissae $x,u$ and ordinates $y,v$, the formulas used are
$ t=(y-v)/(x-u), quad "or" quad t=(3x^2+2a_2 x+a_4)/(2y) $
for doubling, and
$ X'=t^2-a_2-x-u, quad Y'=t(x-X')-y, $
with $u=x$ for doubling. Compute every even multiple by doubling its half, every odd multiple after the first by adding $Q$ to the preceding one.

We check that the starting radicand stays positive and no divisor interval contains zero in this computation through $N/2$. In particular the multiples are continuous throughout the chosen interval. The abscissa of $[r]Q$ minus that of $A$ has opposite strict signs at the two endpoints. Its ordinate has sign opposite to that of $A$ throughout. This proves (7) for at least one choice by the intermediate value theorem.

#pagebreak()
= 13. Separating all joining lines

Equation (7) implies $[N]Q=O$. The interval calculation verifies strictly decreasing abscissae through the first $N/2$ positive multiples, and nonzero ordinates strictly before the halfway point. Negating these earlier points gives the rest of the group, with no repetitions. Thus $Q$ has order exactly $N$.

The small groups generated by $A$ were checked over $K$ by #web("check-templates.py")[the quadratic-field computation]. An index $i$ there is the index $-r i$ modulo $N$ in the new list. Identify the nine common points by these indices. There are $200+22-9=213$ points in the union. After returning to (1), use the affine coordinates
$ x=(U+13V)/(11U+7V+W), quad y=V/(11U+7V+W). $
All denominators are separated from zero and all these $x$ coordinates are pairwise separated by the interval tests.

For each of the $13$ points exclusive to $F_(22)$ compute the intervals of slopes to the other points. Each of the $191$ intervals for a point exclusive to $E_(200)$ is disjoint from all others at that center. To check disjointness, sort by lower endpoint and maintain two maxima of earlier upper endpoints, one for all intervals and one for the designated intervals. Each designated lower endpoint must exceed the first maximum. Each other lower endpoint must exceed the second. This proves that none of the $2483$ joining lines has a third mark. Theorem 1 follows from the reduction in §11. #ending

#boxnote[
  #labelt[Reproduction.] Run #lean("python3 -I check-galois.py") and #lean("python3 -I check-divisions.py") alongside #lean("check-templates.py"). Interval endpoints are integer multiples of $10^(-110)$ with outward rounding. Square roots use integer floor square roots and a one-unit enlargement on the upper side. A further check on orders $110,220$ gives 321 points and $59466$ rich ordered pairs. Only the test on 213 points is needed in the proof.
]

#pagebreak()
= 14. Choosing arbitrary multiples

Take $m$ divisible by ten, $l$ divisible by eleven. All nine points of $S$ occur in both groups. Each group has
$ u^2-3u+2 gcd(u,3) $
ordered distinct collinear triples for its order $u$, by inclusion-exclusion among the pair equalities of zero sums. We have counted eight unordered triples twice. By Theorem 1 there are no other triples and no four collinear. Each rich ordered pair has exactly one third mark on its line. For $n=m+l-9$ the rich-pair count is therefore
$ R(P)=m^2+l^2-3n-75+c, quad
  c=2 gcd(m,3)+2 gcd(l,3). #eq(8) $
For $max(m,l)>18$ the largest cubic size is $max(m,l)$ by Bézout. A common affine chart is available.

#theorem(6,"Consecutive choices",[
  For any integer $n$ and any interval of $110$ consecutive integers $m$ with $0<m<n+9$, there is such an example of size $n$ with orders $m,n+9-m$ for some $m$ in the interval.
])

Indeed we need
$ m equiv 0 mod 10, quad m equiv n+9 mod 11. $
These two conditions specify one residue class modulo $110$. #ending

One may also interchange the factors ten and eleven. This gives a second residue class, different unless $n+9$ is divisible by $110$. In particular for all other total sizes, even $109$ consecutive candidates suffice.

This construction uses fixed curves for all sizes. The absence of mixed triples was established without an asymptotic threshold or a restriction on the common divisor of the group orders.

#pagebreak()
= 15. Effect of the line cap in Green 69

Fix $1/2<x<1$ and put
$ y=1-x, quad delta=x^2+y^2, quad D=(3-18y)/(2(x-y)). $
For $k>=3$ let $m_(k) (n)$ be the minimum possible largest cubic size for $n$ real planar points with line cap $k$ and at least $delta n^2$ rich ordered pairs. Use arbitrary polynomial curves of degree at most three, or just irreducible cubics of degree three.

#theorem(7,"An absolute upper bound",[
  For each such $x$ and all sufficiently large $n$,
  $ m_(3) (n)<=ceil(x n+D+36/((x-y)n))+109. #eq(9) $
  For irrational $x$ the gap $m_(3) (n)-m_(4) (n)$ is at most $109$ on a set of sizes of natural density one. Except for sizes with $110 divides n+9$, this last constant may be replaced by $108$ on the same set. The assertions hold also with the condition of at least $delta n^2$ selected ordered triples.
])

To prove (9), write $m=x n+z$, $l=n+9-m$. By (8) the excess over the required count is
$ 2(x-y)(z-D)n+z^2+(9-z)^2-75+c. $
This is positive whenever $z>=D+36/((x-y)n)$, since $c>=4$. Use the first $110$ integers at or above the required threshold in Theorem 6. For large $n$ the chosen $m$ exceeds both $l$ and $18$. The observation following Theorem 6 gives the improvement at the indicated sizes.

For irrational $x$, #web(roundnote+"#page=3")[Integer rounding, Theorem 2] gives $m_(4) (n)=ceil(x n+D)$ on a set of sizes of density one. Equidistribution also shows that the additional term inside the ceiling in (9) changes the ceiling only on a density-zero set. This proves Theorem 7. #ending

#pagebreak()
= 16. The possible range

The opposite inequality in #web(tangent+"#page=17")[Tangent orders, §16] gives, for any fixed irrational $x$ between $1/2$ and $217/433$, a positive lower density of sizes with gap at least $108$. Thus the two consecutive constants in Theorem 7 are close to the maximum possible value that recurs on a positive proportion of sizes. They constitute upper bounds for the gap in the specified sense.

We can bound the proportion of sizes on which the guarantees are equal as well. Write $M_n=ceil(x n+D)$ and $L_n=n+9-M_n$. For irrational $x$ the residues of this pair are independently uniform in the limit for any fixed modulus, by #web(tangent+"#page=16")[the equidistribution argument]. Use Theorem 1 when the divisibilities by ten and eleven occur in either orientation, and #web("Flexible-nine.pdf")[Flexible orders] when the divisibilities by nine and three occur.

Outside a set of density zero the excess $M_n-x n-D$ is sufficient to absorb any bounded negative constant in the count formula. For instance, the test $M_n-x n-D>=50/((x-y)n)$ suffices. Hence either construction gives equality with the cap-four guarantee on the indicated residue pairs, up to a density-zero set. The combined proportion by the Chinese remainder theorem is
$ 1-76/81 (1-2/110+1/110^2). $
The lower bound on equality uses only two of the four divisibility patterns. Other patterns can contribute as well.

#boxnote[
  #labelt[Status.] This is a mathematical argument with the finite arithmetic tests of §§6 and 13. The inverse theorem enters only the comparisons with other line caps via the companion papers. In particular the explicit upper bound (9) uses no inverse theorem.
]
