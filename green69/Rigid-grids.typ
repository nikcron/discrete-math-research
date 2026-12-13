#set document(title:"Nine intersections and the last tie",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[RIGID GRIDS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let src="TangentOrders.lean"
#let orders="Tangent-orders.pdf"
#let uni="Universal-pair.pdf"
#let refl="Reflected.pdf"
#let thirt="Thirteen.pdf"
#let code="check-tangents.py"
#let script="tangents-check.log"
#let cap="Cap-three.pdf"
#let eq=eqn
#let webpr="https://github.com/lefttosolve2/open-math-agents/pull/286368"
#let sl=math.op("SL")
#let card=math.op("card")
#format[Nine intersections and the last tie]
#v(6pt)
#text(fill:muted,size:11pt)[Two real cubics when four collinear points are forbidden]
#v(7pt)
#text(font:sans,fill:muted,size:9pt)[\@nikcron  ·  13 December 2026  ·  AI-generated research note]
#v(13pt)

Two real plane cubic groups can have nine common marks. Suppose no four of the marks are collinear. Then either one group contains all the common marks as a subgroup of order nine after a translation, or the two marked cubics belong to one of three explicit pairs, up to projectivities and the choice of a real embedding.

#boxnote[
  #labelt[An application.] Suppose the group orders are $13u+1$ and $u+8$. At the density $85/98$ required in Green’s problem, the internal triples fall short by as few as two ordered pairs. A single additional collinear triple would suffice. We prove that it cannot occur, for any such groups with nine common marks.
]

The rigidity assertion combines the #web(src)[Lean classification] with the written geometric normalization from #web(orders)[Tangent orders]. The last exclusion uses arithmetic from two companion papers and a new #web(code)[calculation in finite fields]. None of these arguments requires an inverse theorem for the orchard problem.

#v(5pt)
#text(size:10pt,fill:muted)[Prepared with #sys.inputs.agent (#sys.inputs.model). The application to a limit over arbitrary sets is separate. This note gives the exact obstruction for unions of two complete groups.]

#pagebreak()
= 1. The setting and result

A cubic here is a smooth real plane cubic or an irreducible plane cubic with an isolated real node. Take the smooth real group, with a flex as origin. Mark a coset $z+H$ of a finite subgroup with $3z in H$. The marking is closed under the third-intersection rule $P,Q |-> -P-Q$, including tangents.

Suppose two distinct cubics $E,F$ carry such markings and have nine common marks. Suppose no four marks of the union are collinear. We may exchange $E,F$. The orders below are cardinalities of the markings. An _exclusive_ point lies on just one of the curves. Indeed by Bézout their only intersections are the nine common points.

#theorem(1,"Geometry of the nine points",[
  There is a common flex. Take it as origin on both curves, making both markings subgroups. The following table gives all possibilities up to a common projectivity. The coordinates and equations are specified in §§3–5.
])

#align(center)[#table(columns:3,align:(left,left,left),inset:(x:7pt,y:5pt),stroke:0.4pt+slate,
  table.header([*Type*],[*Orders divisible by*],[*Description*]),
  [I],[$9,3$],[A common grid with ten triples],
  [II],[$10,10$],[A reflected pair over $QQ(sqrt(5))$],
  [III],[$10,11$],[A pair over $QQ(sqrt(2))$],
  [IV],[$10,13$],[A pair over $QQ(sqrt(17))$])]

For type I the common points are precisely an order-nine subgroup on $E$. In type IV the first order is $10 mod 20$. For each of II–IV either real embedding may be needed. The assertion is necessary. For existence in the order classes see #web(thirt)[The order-thirteen grid, §1].

#pagebreak()
= 2. Finite information from the intersection

The conditions of #web(orders+"#page=4")[Tangent orders, §§3–4] apply. Label the marks from $0$ to $8$. The labels on either curve are distinct, sum to zero, and have differences annihilated by the group order. At most three have equal triples under the multiplication-by-three map. Three distinct labels have sum zero on one side if and only if they have sum zero on the other.

Write $i j k$ for the equation that the three entries sum to zero. A relation $i i j$ with $i != j$ prescribes a tangent at $i$ passing through $j$. For any pair not in a triple of distinct shared marks, at least one of the four possible oriented tangencies on the two curves holds. Otherwise its two completions must coincide by the line cap, giving a shared triple.

The finite certificate in #web(src)[the source] now retains more information than the orders alone. Up to permutation and exchange there are eight triples on both sides
#align(center)[#text(font:"DejaVu Sans Mono",size:11.2pt)[024  068  123  167  256  346  358  457]]
and the following additional equations.
#align(center)[#table(columns:3,align:(left,center,center),inset:(x:16pt,y:3pt),stroke:0.4pt+slate,
  table.header([*Type*],[$E$],[$F$]),
  [I],[037, 228],[037, 148],
  [II],[001, 118],[007, 110],
  [III],[007, 110],[001, 114],
  [IV],[001, 118],[003, 115])]

In the 557 leaves of the calculation in #web(orders+"#page=8")[Tangent orders, §7], these are witnesses for the 24 leaves that give the divisibility alternatives. The four remaining exceptional leaves are excluded over the reals as in §9 there. All permutations and all row combinations are checked.

#mapref("GreenNine.additions   ·   GreenNine.recorded   ·   GreenNine.full_pattern")

#pagebreak()
= 3. Normalizing the grid

Through mark 6 there are four triples pairing the other eight marks. The sum of the nine entries thus equals minus three times entry 6. Hence 6 is a flex on both curves. Take it as origin $O$. Since the translation is by a flex, all our equations remain valid.

Put $A=P_2$ and $C=P_3$. In the respective groups the other points are
$ P_5=-A, quad P_4=-C, quad P_7=A+C, quad P_8=A-C, $
$ P_1=-P_7, quad P_0=-P_8. $
Indeed these equations follow from 256, 346, 123, 167, 024 and 068. For type I, 037 gives $3C=0$ on both curves and 228 gives $3A=C$ on $E$. Thus $A$ has order nine on $E$ and all nine marks belong to its subgroup. There are ten common collinear triples, since the nine-cycle has exactly ten. This proves case I.

For the other cases use #web(orders+"#page=9")[Tangent orders, §8]. Negation on the two cubics acts by a single projectivity. With its fixed axis at infinity and $O$ at the origin choose $A=(1,0)$ and $C=(0,1)$ as the affine basis. Then
$ P_7=(b,-1-b), quad P_8=(d,1+d), $
$ b d(b+1)(d+1)(2b d+b+d) != 0. #eq(1) $
The signs in the coordinates are different from group addition. The line through $A$ and $C$ contains $-P_7$, and the line through $A$ and $-C$ contains $-P_8$.

Each cubic has equation
$ h(U^3-U)+k(V^3-V)+a U^2 V+c U V^2=0. #eq(2) $

#mapref("GreenNine.nine_labels   ·   GreenNine.General   ·   GreenNine.Charts")

#pagebreak()
= 4. The three isolated parameter values

For each cubic in II–IV, use the four linear equations in the coefficients $(h,k,a,c)$ of (2) obtained by evaluation at $P_7,P_8$ and differentiation at the two tangent points in the indicated directions. Since there is a nonzero solution, the determinant vanishes.

After removing factors nonzero by (1), the determinant for 001, 118 is $b d+b-1$ and the one for 007, 110 is $b d+d-1$. Thus in II,
$ b=d, quad d^2+d-1=0. $

For 001, 114 the remaining determinant factor is
$ B=b^2 d^2+b^2 d-2b d-b-d . $
So in III both $B$ and $b d+d-1$ vanish. The identity
$ B-(b(d+1)-d-2)(b d+d-1)=d^2-2 $
gives
$ b=d/2-1, quad d^2-2=0 . $

For IV the substitution of $b=1/(d+1)$ in the last factor for 003, 115 gives $-(2d^2+5d+1)/(d+1)$ as in #web(thirt+"#page=4")[The order-thirteen grid, §3]. It follows that
$ b=d+3/2, quad 2d^2+5d+1=0 . $

To see that the coefficient vectors are unique up to scale, replace the last row of each matrix by the equation $k=1$. The new determinants reduce to the following pairs.
$ "II" &: (8d-8,8-16d), \
  "III" &: (8-6d,4d-4), \
  "IV" &: (-d-1/2,6d+1). $
None vanishes, by the three quadratic equations. Thus $k$ cannot vanish in a nonzero solution.

#mapref("GreenNine.unique10   ·   GreenNine.unique11   ·   GreenNine.unique13")

#pagebreak()
= 5. The equations

Normalizing to $k=1$, the coefficients are as follows. In each row the first curve is $E$ and the second is $F$.

#align(center)[#table(columns:4,align:(left,center,center,center),inset:(x:8pt,y:6pt),stroke:0.4pt+slate,
  table.header([*Type*],[$h$],[$a$],[$c$]),
  [II],[$-5d-8$],[$-2d-3$],[$-d-2$],
  [],[$5d+8$],[$-2d-3$],[$d+2$],
  [III],[$-d-3/2$],[$4d+6$],[$-3d-7/2$],
  [],[$-(3d+4)/4$],[$(d+2)/2$],[$-(3d+4)/4$],
  [IV],[$(5d+11)/2$],[$7d+18$],[$(13d+23)/2$],
  [],[$(13d+27)/8$],[$(7d+21)/4$],[$(21d+35)/8$])]

Substitute in the first three equations of each system and reduce by the corresponding quadratic. Uniqueness gives the result. The nonzero discriminants are computed in #web(refl+"#page=4")[Reflected cubics, §3], #web(uni+"#page=5")[A universal pair, §4] and #web(thirt+"#page=6")[The order-thirteen grid, §5]. Their nonvanishing is independent of the embedding.

The last congruence in Theorem 1 is #web(thirt+"#page=7")[The order-thirteen grid, §6]. In brief, $T=5A$ is an involution outside the identity component on $E$. If the order on $E$ were a multiple of four then all real involutions would be marked, including the particular one on the tangent to $F$ at $A$. Its chord with $A$ on $E$ and the additional point on $F$ give four on a line. That argument covers both embeddings. #ending

#mapref("GreenNine.full_geometry   ·   GreenNine.Shape10   ·   GreenNine.Shape11   ·   GreenNine.Shape13")

#pagebreak()
= 6. The odd-order restriction

Call a triple mixed if the points are distinct, collinear, and include one exclusive to $E$ and one exclusive to $F$. We need a result uniform over the embeddings and the available real subgroups.

#theorem(2,"No extra triple",[
  For a pair of type III or IV in Theorem 1, suppose the subgroup on $F$ has odd order. Then the union has no mixed triple.
])

We prove the theorem by reducing to a small, partly complex torsion calculation. When discussing torsion in what follows, $E[n]$ and $F[n]$ denote the full geometric kernels of multiplication by $n$.

Any mixed triple has two points on one curve and one point off that curve. The pair must have the form $P,-2P$ in some order. Otherwise its completion in the corresponding finite subgroup would give a fourth point on the line. In particular the pair generates a cyclic group, even when the real locus has two components.

Let $r=11$ in III and $r=13$ in IV. As checked over the quadratic fields in #web("check-templates.py")[the group calculation] and #web("check-thirteen-data.py")[the order-thirteen computation], $A$ has order ten on $E$ and $r$ on $F$. The common points are the ten-cycle on $E$ with $T=5A$ deleted. They belong to the $r$-cycle on $F$.

#lemma(3,"Reduction to small orders",[
  All points of a mixed triple assigned to $F$ lie in $⟨A⟩$ there. Those assigned to $E$ lie in $E[200]$ for III, and satisfy $[25]P in {O,T}$ for IV.
])

The two arithmetic arguments in the companion papers are recalled next, with attention to the role of the real embedding.

#pagebreak()
= 7. The orbit argument for tangents

All torsion points of the curves in §5 are algebraic over the quadratic field $K$. A Galois conjugate of a mixed triple preserves the tangency, the inequality of the marks and the property of being off the other curve. The points can become nonreal.

Suppose a subgroup of the Galois image on a finite torsion level acts on a single prime-power part $ell^a$ of one curve, leaving the other specified parts fixed. On the singleton side of a triple the moving point has at most three images, by intersection with a fixed line.

On the paired side the line must be tangent at the moving point $P$ and pass through the fixed singleton $w$. The contact points lie on the polar conic of $w$ with respect to the cubic. This conic is cut out by the directional derivative of the homogeneous cubic in the direction $w$. It is a nonzero quadratic, since a zero derivative would make the cubic a cone in characteristic zero. Thus there are at most six possible images of $P$ by Bézout. This replaces the argument for general secants in #web(uni+"#page=3")[A universal pair, §§2–3].

#boxnote[
  #labelt[Orbit bound.] On the paired side the order of the primary part of $P$ is the maximum of the two, since the other point is $-2P$. On either side, an orbit of that part of cardinality at least seven, with the other parts fixed, is impossible.
]

In particular an independent special linear action is impossible on a part of exact order $ell^a>2$, since the primitive vectors number $(ell^2-1)ell^(2a-2)>=8$. A transvection whose powers move the point by successive multiples of a vector of order at least seven is equally impossible. All these assertions hold for arbitrary complex torsion.

#pagebreak()
= 8. Applying the two arithmetic calculations

Here we cite the arithmetic results with their proofs. No assumption on reality is needed for the Galois groups. Either choice of $d$ identifies the same abstract field with a real subfield. Under conjugation we conjugate the entire torsion representation, using an extension of the field embedding to an algebraic closure.

#labelt[Type III.] Apply #web(uni+"#page=6")[A universal pair, §§5–11]. At each $ell>=5$ the independent special linear action holds on each side except at five on $E$ and eleven on $F$. Thus only these exceptions and the primes two and three remain. The bad-prime actions at 31 and 23 now separate the remaining levels. The irreducible factors rule out three on both sides and any power above two on $F$. In each reducible case conjugate transvections give an orbit of cardinality at least $ell^(a-1)$, where $ell^a$ is the order of the part in question. Therefore the respective orders divide $200$ and $22$.

#labelt[Type IV.] Use #web(thirt+"#page=10")[The order-thirteen grid, §§9–14]. The independent actions at primes at least five leave only five on $E$ and thirteen on $F$. The separate actions at three, first on $F$ and then on $E$, exclude three. Conjugate transvections bound the exceptional parts by $25$ and $13$ respectively. The two-part on $E$ is contained in $⟨T⟩$ since the full marking has order divisible by two only once and contains $T$.

In both arguments §7 supplies every needed orbit exclusion. The odd order of the marking on $F$ now puts its points in the triple in the real $r$-torsion. This is $⟨A⟩$ for either embedding, since the real identity circle contains all odd torsion. This proves Lemma 3. #ending

#pagebreak()
= 9. Two tests in the residue field

Fix a good prime of the quadratic field. For III take $p=23$ with $d equiv 5$, for IV take $p=17$ with $d equiv 3$. The checks in #web(code)[the program] include both quadratic equations and the smoothness of both reductions. The choice in III is the *good* place over 23.

All torsion levels from Lemma 3 are prime to $p$. At a fixed place of the algebraic closure over this prime the reduction map on each such group is injective. This is the prime-to-residue-characteristic torsion property of good reduction, as in #web(uni+"#page=8")[A universal pair, §7]. Points need not reduce to the prime field. We will calculate polynomial gcds there to exclude roots in its algebraic closure.

In the coordinates of §5, homogenize (2) with variable $W$. Write
$ K_3=h-a h+c h^2-h^3, quad L=h U+V $
on $E$. Use the coordinates
$ [X:Y:Z]=[K_3 U:K_3 W:L] . $
Here $K_3$ is a unit at the chosen prime. The affine equation is
$ y^2=f(x)=x^3+alpha x^2+beta x+gamma , $
$ alpha=a-2c h+3h^2, quad beta=(c-3h)K_3, quad gamma=K_3^2. $

The flex is the point at infinity. The other eight common points have four abscissae, since they are closed under negation. The point $T$ has a fifth, distinct abscissa $x_T$. Reduction of these five abscissae preserves their distinctness. Moreover if a torsion point on $E$ of the indicated levels reduces to a given finite abscissa among the five, that point is one of the known points or its negative. This follows from injectivity on a common torsion level including the ten-cycle.

#pagebreak()
= 10. Finding the candidate abscissae

#labelt[Tangency on the first cubic.] Let the singleton be a point of $⟨A⟩$ on $F$ outside $E$. Express it as $[u:v:w]$ in the new coordinates of §9. The tangent at $(x,y)$ passes through this point only if
$ f'(x)(u-w x)+2w f(x)=2v y . $
Consequently form the polynomial
$ g=(f'(x)(u-w x)+2w f(x))^2-4 v^2 f(x). #eq(3) $

A point of tangency in the ten-cycle has its companion there too. We check all these cases directly over $K$ by taking the dot product of the original gradient and the singleton. We skip the case of two shared points on the paired side and the case in which the pair coincides. In particular the flex is accounted for. Now remove all five known abscissae, to full multiplicity, from (3).

#labelt[Tangency on the second cubic.] Take a point $P in ⟨A⟩$ of $F$ such that at least one of $P,-2P$ is outside $E$. The tangent has an equation
$ u U+v V+w W=0, $
given by the homogeneous gradient at $P$ on $F$. An exclusive point of $E$ on it has finite abscissa and satisfies
$ g=((u-h v)x+K_3 v)^2-w^2 f(x)=0. #eq(4) $
Here we substituted $[U:V:W]=[x:K_3-h x:y]$. From (4) remove only the four abscissae of the common points. In this direction $T$ is a possible singleton and must stay in the test.

The polynomial tests are necessary conditions. It causes no difficulty if squaring introduces additional candidates. The removal steps are justified by the last paragraph of §9.

#pagebreak()
= 11. Multiplication without divisions

For a point with finite abscissa $x$ on $E$, write the abscissa of its $n$th multiple as a homogeneous pair $[N_n:D_n]$, with $[1:0]$ for the flex. Compute all pairs modulo the residual polynomial $g$.

Start with $[x:1]$. From the pair $[u:v]$ for $n$, form the pair
$ (u^2-beta v^2)^2-4 gamma v^(3) (2u+alpha v), $
$ 4v(u^3+alpha u^2 v+beta u v^2+gamma v^3) $
for $2n$. This is the doubling formula. For $2n+1$ take also the pair $[w:z]$ for $n+1$. Then use
$ D &=(u z-w v)^2 , \
  N &= 2((u w+beta v z)(u z+w v) \
    &quad +2v z(alpha u w+gamma v z))-x D. $
Indeed the sum of the abscissae of the sum and difference of two points is obtained from the two secant slopes by cancelling the cross terms, and the difference here has abscissa $x$. These identities hold as rational function identities over the residue field.

One only needs the implication that an actual torsion point gives a zero of a test polynomial. At a specialization where the computed homogeneous pair vanishes in both coordinates, this implication remains true. Otherwise the coordinate gives the actual value by the rational function identity and regularity of multiplication followed by the map to the projective line.

Thus a mixed triple requires a common root of $g$ with the polynomial
$ "III": D_200, quad quad "IV": D_25 (N_25-x_T D_25). #eq(5) $
The second test includes the possibility that the multiple is $T$.

#pagebreak()
= 12. The eighteen remainders

The following lists give the monic residual $g$ by ascending coefficients for one sign of the point $i A$ on $F$. The opposite sign gives the same polynomial by simultaneous negation. The index denotes a singleton if the tangent side is $E$ and a point of contact otherwise.

#align(center)[#table(columns:4,align:(left,left,left,left),inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  table.header([*Type*],[*Tangent on*],[$i$],[*Coefficients of* $g$]),
  [III],[$E$],[5],[17, 21, 17, 1],
  [III],[$F$],[3],[17, 8, 1],
  [III],[$F$],[5],[5, 9, 1],
  [IV],[$E$],[2],[10, 7, 3, 7, 1],
  [IV],[$E$],[3],[12, 14, 15, 8, 1],
  [IV],[$F$],[1],[7, 6, 1],
  [IV],[$F$],[2],[1, 2, 1],
  [IV],[$F$],[3],[1, 2, 1],
  [IV],[$F$],[5],[6, 10, 1])]

For III use $x_T=16 mod 23$, for IV use $x_T=13 mod 17$. The gcd with the corresponding polynomial in (5) is one in every row. Thus no point from Lemma 3 passes the test. This proves Theorem 2. #ending

#boxnote[
  #labelt[Reproduction.] Run #lean("python3 -I check-tangents.py") from the folder containing the #web(code)[program]. It checks both signs, the short group lists, the specialization, the gradient cases and the polynomial tests. The #web(script)[output] records the full list and all the gcds. These are exact finite calculations outside Lean.
]

#pagebreak()
= 13. The count at thirteen fourteenths

#theorem(4,"Failure at equality",[
  Suppose the orders are $m=13u+1$, $l=u+8$ with positive integral $u$ in the setting of §1. The union has $n=14u$ points. Its number of rich ordered pairs is either
  $ 170u^2-6 quad "or" quad 170u^2-2. $
  Both values are below $(85/98)n^2=170u^2$.
])

The two orders have opposite parity. They are not both divisible by three, since $m-13l=-103$. By Theorem 1 only III and IV are possible. The even order must be on the side marked by the ten-cycle. Theorem 2 therefore applies.

The common nine points have eight collinear triples. For instance count them in $ZZ\/10$ with the involution removed. The whole ten-cycle has $(100-30+2)/6=12$ triples, four through the involution. They can also be read off from §2.

An order-$M$ subgroup of a real cubic group has $M^2-3M+2 gcd(M,3)$ ordered triples of distinct points with sum zero. Indeed begin with all pairs and exclude the three equalities among the entries by inclusion-exclusion. The simultaneous equality count is the size of the three-torsion in the subgroup, since the real identity component is a circle. With no four collinear, counting ordered triples gives the rich ordered pairs.

Subtracting the $48$ duplicate ordered triples and using Theorem 2 gives the exact number
$ m^2+l^2-3(m+l)-48+2 gcd(m,3)+2 gcd(l,3) $
$ =170u^2-10+2 gcd(m,3)+2 gcd(l,3). $
At most one of the gcds is three, proving the claim. #ending

#pagebreak()
= 14. How the obstruction is used

At the fraction $x=13/14$ the additive constant in the rational lower bound of #web(cap)[Cap three] is $D=1$. Equality $m=x n+D$ requires $n=14u$, and two complete groups with nine common marks would have precisely the two sizes of Theorem 4. In terms of the integer $z=14m-13n$, the next possibility is $z=15$.

A construction on this next line is immediate from the flexible case. Choose arbitrarily large $l$ with $l equiv 3 mod 9$, and set $m=13l-102$. Then $m$ is a multiple of nine, $l$ is a multiple of three, and
$ 14m-13(m+l-9)=15. $
The construction of #web("Flexible-nine.pdf")[Flexible orders] applies. The linear term in the surplus at this new discrepancy is strictly positive, so sufficiently large examples clear the required count.

#labelt[Logical scope.] Theorem 4 concerns a precise class of point sets. Excluding other configurations at this discrepancy needs the structural arguments of the companion papers, including the treatment of proportional orders in #web(cap)[Cap three]. It does not follow from the finite-field tests alone.

#labelt[Lean verification.] Run #lean("python3 -I verify-tangent.py PATH") with the built Formal Conjectures checkout at #lean("PATH"). The #web("tangent-audit.log")[audit] records the 114 checks, including #lean("GreenNine.full_geometry") and #lean("GreenNine.nine_labels"). The hypotheses #lean("Rules") and #lean("Charts") are derived geometrically in #web(orders)[Tangent orders]. The formal conclusion includes the real coefficient vectors in §5. The discriminant checks, general Galois argument, reduction at good primes, and interpretation as incidence counts are written arguments assisted by the indicated computations.
