#set document(title:"Tangent orders and the line cap in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[TANGENT ORDERS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let gt="https://arxiv.org/pdf/1208.4714#page=15"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let ggk="https://web.math.princeton.edu/~tg1476/articles/UML.pdf#page=1"
#let silver="https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=81"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let grid="Grid-pencils.pdf"
#let nine="Nine-points.pdf"
#let roundnote="Rounding.pdf"
#let src="TangentOrders.lean"
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Tangent orders and the line cap in Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[A finite classification and its effect on the sharp guarantee · 13 December 2026]
#v(10pt)

Increasing the allowed number of points on a line from three to four leaves the leading asymptotic answer to #web(green)[Green’s problem 69] unchanged. It can change the best guarantee at the *same* density and the *same* number of points infinitely often.

#boxnote[
  #labelt[At density $2/3$.] For a set of sizes of lower natural density at least
  $ 9671/10725 dot (sqrt(3)-1)/4 > 0.165, $
  forbidding four collinear points forces at least one more point onto a cubic than forbidding five collinear points.
]

The obstruction comes from two large finite groups on different cubics. With exactly nine shared points and no four collinear, a pair of shared points must either belong to a shared triple or lie on a tangent to one of the curves. The resulting integer constraints restrict the two group orders to four divisibility patterns.

The finite argument has a kernel-checked #web(src)[Lean certificate], including the exclusion of a remaining pattern by two real determinants. We give the geometric interpretation and the asymptotic application in writing. The density statement uses the external inputs in #web(roundnote+"#page=4")[Integer rounding, §3]. The finite restriction does not require the qualitative inverse theorem.

#pagebreak()
= 1. The finite obstruction

Let $E,F$ be distinct real plane cubics, each smooth or acnodal. Here acnodal means irreducible with an isolated real node. Use the group law on the smooth real locus, with a real flex as zero. Let $A,B$ be finite cosets, one on each curve, of sizes $m,l$ respectively. Require that a coset $z+H$ satisfy $3z in H$, so it is closed under the operation
$ (p,q) |-> -p-q. $

#theorem(1,"Orders at nine common marks",[
  Suppose $card(A ∩ B)=9$ and no four marks of $A ∪ B$ are collinear. Then, up to exchanging $m,l$, at least one row of this table holds.

  #align(center)[#table(columns:2,align:center,inset:(x:18pt,y:3pt),stroke:0.4pt+slate,
    table.header([*First order*],[*Second order*]),
    [$9 divides m$],[$3 divides l$],
    [$10 divides m$],[$10 divides l$],
    [$10 divides m$],[$11 divides l$],
    [$10 divides m$],[$13 divides l$])]
  Each row occurs in arbitrarily large examples, even if none of the other rows holds in either orientation.
])

Necessity is a statement about nine points, although the two finite cosets can be very large. Sufficiency for arbitrarily large examples uses the uniform Mordell–Lang theorem in the abelian case to enlarge three small examples. It does not assert existence for every pair of orders in the table.

In contrast, with no five collinear one can use any two sufficiently large group orders by #web(grid+"#page=2")[Two cubic groups, Theorem 1].

#pagebreak()
= 2. A difference of integer guarantees

Fix $1/2<x<1$ and put
$ y=1-x, quad delta=x^2+y^2, quad
  D=(3-18y)/(2(x-y)), quad H=y/(2(x-y)). $
For $k>=3$ let $m_(k) (n)$ denote the smallest possible maximum cubic size among $n$-point sets in the real plane with at most $k$ on a line and at least $delta n^2$ rich ordered pairs. A pair is rich if its line contains a third mark. As in Green’s problem, a cubic may be the zero locus of any nonzero polynomial of total degree at most three.

#theorem(2,"Dependence on the cap",[
  For irrational $x$, the set of positive integers $n$ for which
  $ m_(3) (n)>m_(4) (n) $
  has lower natural density at least
  $ 9671/10725 min(1,H). #eq(1) $
  The same lower bound holds with any fixed $k>=4$ in place of four, with only irreducible cubics, or with at least $delta n^2$ selected ordered triples of distinct collinear points as the density condition.
])

All these minima exist for sufficiently large sizes by a cyclic group on one acnodal cubic. The leading term is $x n$ for every fixed line cap. See #web(nt+"#page=48")[Thrubwell, §14] and the #web("Several-cubics.pdf")[sharp guarantees for selected triples].

At $delta=2/3$ we have $x=(1+1/sqrt(3))/2$ and $H=(sqrt(3)-1)/4$, giving the first-page example. For $1/2<x<=3/5$ irrational the lower bound is more than $90%$.

The proof below also gives a positive density on which equality holds for all the caps, and a way of obtaining lower bounds on the frequency of gaps of more than one point.

#pagebreak()
= 3. Two labelings

Write $S=A ∩ B$. By Bézout these are all the intersections of the cubics, and all are simple. Index them by $0,dots,8$ and denote their group coordinates by $a_i$ on $E$ and $b_i$ on $F$. Both lists are injective. For the first list we have
$ sum_i a_i=0, quad m(a_i-a_j)=0 . #eq(2) $
The second assertion follows since each difference is in the subgroup of order $m$. For a smooth cubic the first assertion follows by taking the divisor of the second cubic divided by the cube of the flex tangent. This divisor is $sum_i [a_i]-9[O]$ with $O$ the chosen origin. A principal degree-zero divisor on an elliptic curve has group sum zero. See #web(silver)[Silverman, III.3.5].

For an acnodal cubic one may use the normalized complex parametrization
$ [t:t^2:1+t^3], quad t in CC^* $
with the flex at $t=-1$ and multiplication in the coordinate $-t$. Indeed the three binary cubics on the normalization obey the single relation identifying the values at zero and infinity, up to scale, since these give the same node. After scaling the parameter to equalize the two evaluations, the displayed forms span that three-dimensional space. The chord law follows by substituting them into a line. Changing the flex translates the group coordinate by a point of order dividing three, which preserves the sum of nine.

Substitution into the other cubic gives a degree-nine polynomial with equal nonzero leading and constant coefficients. Nonvanishing follows since the node is not a base point. The product of its roots is $-1$, giving (2) also in this case.

Finally, no four indices have their group coordinates equal after multiplication by three. Indeed each of the two real groups has a circle as identity component of index at most two, by #web(gt)[Green and Tao, §2]. The kernel of tripling therefore has size three. The second list has the same properties with $l$ in place of $m$.

#mapref("GreenNine.Side")

#pagebreak()
= 4. A tangent at a missing pair

The unordered triple system $T$ on the nine indices consists of all triples of distinct indices with $a_i+a_j+a_k=0$. This is equivalent to geometric collinearity and hence to $b_i+b_j+b_k=0$. Define an arrow on the first list by
$ i arrow.r j quad "if" quad i!=j quad "and" quad 2a_i+a_j=0, $
and correspondingly on the second list. An arrow means that the line from mark $i$ to mark $j$ is tangent at $i$.

#lemma(3,"Four alternatives",[
  For any pair $i,j$ not in a triple of $T$, at least one of the arrows $i arrow.r j$ or $j arrow.r i$ occurs on at least one of the two lists. In particular $card T>=6$.
])

The two marks on $E$ have their formal completion $-a_i-a_j$ in $A$, and the analogous fact holds for $F$. If one completion coincides with an endpoint this gives an arrow. Otherwise the two completions must coincide, since if distinct they would put four marked points on the same line. Their common value as a point of the plane would belong to $S$, contrary to the pair hypothesis.

Each index starts at most one arrow on each side by injectivity. There are $36$ pairs, and the triples and arrows together cover them. Thus $36<=3 card T+18$. #ending

#mapref("GreenNine.Rules   ·   GreenNine.alternatives   ·   GreenNine.six")

Two additional useful observations are that two triples cannot share a pair and that two disjoint triples force the complementary triple by (2). Both are consequences of integer sums of the equations already given.

The finite argument below works just with the two sets of group conditions in §3, the equality of the triple sets and the four alternatives. It even allows a pair to have the same directed arrow on both lists.

#pagebreak()
= 5. The algebraic classification

For compactness, write $i j k$ as a three-digit word for a triple, and $i j$ as a two-digit word for an arrow. The grid consists of the following eight triples.
#align(center)[#text(font:"DejaVu Sans Mono",size:11.2pt)[024  068  123  167  256  346  358  457]]

#lemma(4,"Finite alternative",[
  In arbitrary abelian groups satisfying the conditions of §§3–4, either the order divisibilities of Theorem 1 hold or there is a simultaneous relabeling, possibly exchanging the groups, for which the triple set contains the grid and
  #align(center)[#text(font:"DejaVu Sans Mono",size:11pt)[first list  01  14       second list  07  15]]
  are arrows.
])

This lemma has a proof by exhaustive finite certificates in #web(src)[TangentOrders.lean]. The real exclusion will use two determinants. We explain the certificate logic to make the extent of the computation and of the geometric assumptions clear.

#mapref("GreenNine.nine_orders   ·   GreenNine.exceptGrid")

Use an integer vector of length nine for a formal sum. A known triple $i j k$ supplies the vector $e_i+e_j+e_k$. An arrow supplies $2e_i+e_j$. The all-ones vector is available by (2). Every certificate of an implied equation is a list of integer coefficients with row indices. It is checked by computing the nine resulting entries. Since each row evaluates to zero, so does the asserted conclusion.

This works for groups of any exponent. In particular the checker never divides a group equation by an integer. Such a division could lose precisely the torsion information responsible for the four order patterns.

#mapref("GreenNine.addRows   ·   GreenNine.proved   ·   GreenNine.collision")

#pagebreak()
= 6. Which triple sets must be checked?

Suppose a counterexample to Lemma 4 exists. A list $L$ of triples specifies partial information, namely $L subset.eq T$. The certificate proves the impossibility of this inclusion for 23 lists, one of them empty. These are grouped by their size as follows.

#align(center)[#table(columns:14,align:center,inset:(x:4pt,y:4pt),stroke:0.4pt+slate,
  [Size],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],
  [Lists],[1],[1],[1],[3],[4],[2],[4],[3],[1],[1],[1],[0],[1])]

Proceed from larger lists to smaller ones. For each of the 84 possible increasing triples $t$ missing from $L$, one of two conclusions is certified assuming $t in T$.

+ An integer combination gives $e_i-e_j$ for $i!=j$, contradicting injectivity.
+ After a specified permutation, all triples in an earlier, already excluded list follow by integer combinations. A permutation preserves all the hypotheses and the failure of both alternatives in the lemma.

There are $1390$ checks of the first kind and $420$ of the second. It follows that if $L subset.eq T$ then $L=T$. For lists with fewer than six triples this already contradicts Lemma 3. We are left with eleven exact lists.

#mapref("GreenNine.traverse   ·   GreenNine.nothing_more   ·   GreenNine.stage")

The order of the 23 lists was found by adding one triple, closing under complementary triples of disjoint pairs, and identifying permutations by vertex refinement. The discovery method has no bearing on the proof. The checker verifies each extension from the 84 possible triples and does not assume that a search found all isomorphism classes. In particular starting with the empty list proves exhaustion.

#pagebreak()
= 7. The eleven exact cases

At a node choose a pair absent from every triple on the exact list. Create four children, adjoining each of the arrows of Lemma 3 in turn. Every assignment of the group elements must follow at least one branch.

There are 182 such splits across the eleven trees. The $11+3 dot 182=557$ leaves give the conclusions below.

#align(center)[#table(columns:(auto,1fr),align:(right,left),inset:(x:8pt,y:4pt),stroke:0.4pt+slate,
  [384],[Two distinct indices have equal coordinates.],
  [124],[An additional triple is forced outside the exact list.],
  [21],[Four indices agree after tripling.],
  [24],[Two orders give a row of Theorem 1.],
  [4],[The grid and the four prescribed arrows are forced.])]

All forced relations use the row test of §5. For an order $u$ on one side, a difference $v=a_i-a_j$ is certified to satisfy $u v=0$. Each of $v,2v,dots,(u-1)v$ is certified equal to a difference of two distinct entries. Thus none is zero. Since $m v=0$, division of $m$ by $u$ with remainder gives $u divides m$. The same test applies to $l$.

#mapref("GreenNine.period_sound   ·   GreenNine.tree_sound   ·   GreenNine.verified")

The two stages prove Lemma 4. See #web("Thirteen.pdf")[The order-thirteen grid] for the refinement at the last order pattern. #ending

#boxnote[
  #labelt[Reproduction.] The #web(src)[source] contains all the lists and integer witnesses. The #web("verify-tangent.py")[replay] checks the file hash, compiles on the project pin, prints the axioms of 114 declarations, displays the hypotheses and replays the module using Lean’s kernel. The #web("tangent-audit.log")[audit] records this run. The computations use #lean("decide +kernel"). No search script is required for verification.
]

#pagebreak()
= 8. The grid in the plane

We now prove that in the real geometric setting the additional alternative in Lemma 4 is impossible. The following reduction to coordinates establishes the input #lean("GreenNine.Charts") of the Lean proof.

In any labeling containing the grid, point 6 belongs to four triples which pair up the other eight points. The sum of all nine coordinates therefore equals $-3a_6$ and also vanishes by (2). Thus 6 is a flex on each cubic. Make it the origin $O$ on both. This change preserves every zero triple and every arrow, since it is a translation by a point killed by three.

Negation on either curve is a projectivity, with a fixed line and an isolated fixed point $O$. In Weierstrass coordinates this follows by reflection. In the nodal model of §3 with flex at $t=-1$ it follows by $t |-> 1/t$, and any other flex may be chosen by multiplying the parameter by a cube root of unity.

The two projectivities interchange the same pairs
$ (0,8), quad (1,7), quad (2,5), quad (3,4). $
They coincide since the four points numbered $2,3,4,5$ form a projective frame. Indeed any three of them contain one of the opposite pairs. A line through that pair already contains point 6 and cannot contain a fourth mark. Thus both curves have a common affine chart off the fixed line in which $O$ is zero and negation is central inversion. All nine points are in the chart since only 6 is fixed.

Let $A_0$ denote point 2 and $C_0$ point 3. Their vectors are independent, or a line through $O$ would contain both opposite pairs. Normalize them to $(1,0),(0,1)$ by an invertible linear change. The grid now gives the following group labels for points 7 and 8.
$ 7 : A_0+C_0, quad 8 : A_0-C_0 . $
The same holds on both cubics. This is the normalization used in #web(grid+"#page=3")[Two cubic groups, §2].

#pagebreak()
= 9. Two determinants

Write $P_i$ for the affine coordinates. Point 7 lies on the line through points 5 and 4, while point 8 lies on the line through 5 and 3. Thus
$ P_7=(b,-1-b), quad P_8=(d,1+d). $
The product
$ B_0=b d(b+1)(d+1)(2b d+b+d) $
is nonzero, since the four opposite pairs all have distinct directions from $O$.

In coordinates $U,V$ the defining equation of either cubic is a nonzero linear combination of
$ U^3-U, quad V^3-V, quad U^2 V, quad U V^2. #eq(3) $
Indeed its polynomial is odd by invariance under central inversion and smoothness at the origin. It vanishes on the four unit axis points. Vanishing at $P_7,P_8$ gives two rows of a homogeneous linear system on its four coefficients. For each arrow $i j$ we can add the directional derivative of (3) at $P_i$ in direction $P_j-P_i$. It must vanish by tangency.

Use arrows $01,14$ on the first cubic and $07,15$ on the second. In that order the two four by four determinants are
$ -16(b+1) B_0 (b^2 d^2+b^2 d-2b d-b-d), $
$ 16b B_0 (b^2 d^2+b^2 d+2b d^2-b+d^2). $
Both must vanish. Subtracting the last two parenthesized factors yields $d(d+1)(2b+1)=0$, so $b=-1/2$. Substitution in the first determinant now gives $d^2+d+2=0$, impossible over the reals.

#mapref("GreenNine.detL   ·   GreenNine.detR   ·   GreenNine.not_both")
#mapref("GreenNine.real_grid   ·   GreenNine.tangent_orders")

This proves necessity in Theorem 1. The computation of the two determinants and their incompatibility is also verified in Lean, given these normalized coordinates.

#pagebreak()
= 10. Three finite examples

The patterns involving ten are realized on smooth cubics over three real quadratic fields. For an order $r$ in the table take the cubic
$ h U^3+a U^2 V+b U V^2+V^3=(h U+V)W^2 #eq(4) $
and the subgroup generated by $[1:0:1]$, with origin $O=[0:0:1]$. Each pair uses a common choice of either real root $d$ of the indicated quadratic.

#align(center)[#text(size:11.2pt)[#table(columns:5,align:center,inset:(x:5pt,y:5pt),stroke:0.4pt+slate,
  table.header([$d$ satisfies],[$r$],[$h$],[$a$],[$b$]),
  [$d^2=2$],[11],[$-(3d+4)/4$],[$(d+2)/2$],[$-(3d+4)/4$],
  [],[10],[$-d-3/2$],[$4d+6$],[$-3d-7/2$],
  [$d^2+d=1$],[10],[$-5d-8$],[$-2d-3$],[$-d-2$],
  [],[10],[$5d+8$],[$-2d-3$],[$d+2$],
  [$2d^2+5d+1=0$],[10],[$(5d+11)/2$],[$7d+18$],[$(13d+23)/2$],
  [],[13],[$(13d+27)/8$],[$(7d+21)/4$],[$(21d+35)/8$])]]

The respective unions have the following counts. No four are collinear, and every triple is internal to one group or to both.

#align(center)[#table(columns:4,align:center,inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  table.header([Orders],[Marks],[Triple lines],[Rich ordered pairs]),
  [11, 10],[12],[19],[114],
  [10, 10],[11],[16],[96],
  [10, 13],[14],[26],[156])]

All three pairs have nine common points and eight common triples. We give a short arithmetic verification on the next page. It uses no numerical tests of equality.

The first row of Theorem 1 is realized by the #web(nine+"#page=17")[explicit construction with orders divisible by nine and twelve]. In that construction the common set itself is the order-nine subgroup on the first curve and has ten triples.

#pagebreak()
= 11. Verifying the examples

For (4) write $G$ for the homogeneous left side minus the right side. The two quantities
$ a^2 b^2-4h b^3-4a^3-27h^2+18h a b, quad
  h-a h+b h^2-h^3 $
are nonzero for every row in §10. The first is the discriminant of the binary cubic and excludes a singularity on $W=0$. The second is the binary cubic at $(1,-h)$, so $O$ is a flex. It also excludes any other singularity with $W!=0$, since the $W$ derivative would force $h U+V=0$.

For distinct points $P,Q$ on the cubic the third intersection is represented by
$ (nabla G(Q) dot P)P-(nabla G(P) dot Q)Q. $
This follows by polarizing the binary cubic on their line. When doubling $P$ take any independent vector $Q$ on its tangent. The corresponding formula is
$ G(Q)P-(nabla G(Q) dot P)Q . $
In either case negate $W$ on the third point to obtain the group sum. Indeed reflection in this coordinate joins opposite points on a line through $O$.

The #web("check-templates.py")[exact check] starts with $O$ and repeatedly adds the indicated generator. It verifies the first return, distinctness, the defining equations and all zero-sum triples. Each calculation uses pairs of rational numbers for the coefficients of $1,d$. The quadratic equations are irreducible over $QQ$, so equality is coordinatewise. Intersect the two lists of points and test every line through two of the union for additional points by determinants.

#boxnote[
  #labelt[Reproduction.] Run #lean("python3 -I check-templates.py") in the directory containing the note. The #web("template-check.log")[output] gives the matching indices on the two groups. The nine common points and all collinearities are checked for both real embeddings at once. These small examples are separate from the Lean proof of the necessary divisibilities.
]

#pagebreak()
= 12. Increasing both orders

For one fixed pair of examples in §10, denote the initial cyclic groups by $A_0,B_0$ with orders $M,L$. Multiply the orders by relatively prime positive integers $u,v$ respectively, with no small prime factors. The precise finite set of primes to exclude will depend on the fixed pair. Exclude all divisors of $2M L$ from the outset. Adjoin the subgroup of the identity circle of order $u$ on the first cubic and that of order $v$ on the second. The resulting groups $A,B$ are cyclic, of orders $m=M u$ and $l=L v$. We still have $card(A ∩ B)=9$ by Bézout and
$ gcd(m,l)=gcd(M,L). $

We show there can be no new mixed triple, meaning one involving points exclusive to both sides. Up to permutation and exchange of the groups, write such a triple $(p,q,w) in A times A times B$ with $p$ off $F$ and $w$ off $E$. Each geometric intersection point belongs to both initial groups, so these exclusions follow from exclusivity.

Apply #web(ggk)[Gao, Ge and Kühne, Theorem 1.1] to the collinearity determinant locus in the product of the three smooth cubics, with the full torsion subgroup. The curves are fixed here. This gives a fixed finite collection of translates of connected algebraic subgroups, contained in the determinant locus and covering its torsion points. For each translate meeting torsion, write it as $gamma+J$ with $gamma$ a fixed torsion point. Let $D_0$ kill all these representatives for both orientations.

The intersection of this translate with $A times A times B$, if nonempty, is a translate of
$ H_0=J ∩ (A times A times B). $
The crucial fact is a bound on the order of the *whole group* $H_0$ whenever the translate contains even one admissible mixed triple.

#pagebreak()
= 13. Bounding the orders in a mixed triple

We use the two-kernel argument of #web(nine+"#page=12")[Nine shared points, §§11–12]. Write $a,b$ for the kernel sizes on $H_0$ for the first and third projections. For a translate contributing an admissible triple both sizes are bounded independently of $u,v$.

Indeed with $w$ fixed off $E$ there are only boundedly many distinct real torsion pairs on $E$ collinear with $w$. With $p$ fixed on $E$ off $F$, the same holds for distinct triples with the other entries on $E,F$ respectively. See #web(nine+"#page=10")[the projection proof, §§9–10]. Here both curves are elliptic, so its uniform torsion cover follows already from #web(ggk)[the abelian theorem].

In the orbit fixing $w$, at most half the triples have their first two entries equal. This equality is an affine group equation on the kernel which fails at the initial triple. In the orbit fixing $p$ the same applies, and the second and third entries can agree in at most nine cases by Bézout. The fixed entry on each side avoids the opposite curve. This proves the claimed kernel bounds.

Lagrange’s theorem now gives
$ card H_0 divides a m, quad card H_0 divides b l, quad
  card H_0 <= a b gcd(M,L). $
For any triple in the translate, multiplication by $D_0$ puts it in $H_0$. Thus the orders of its coordinates are bounded independently of $u,v$. Excluding all primes up to this bound from $u,v$ forces every coordinate to belong to the initial groups. This contradicts the checks of §11.

Any four collinear marks would include a mixed triple, since one cubic alone holds at most three marks of a line. Thus the enlarged examples have no four collinear. Choosing $u,v$ to be distinct sufficiently large primes also avoids the other rows in Theorem 1. For the first row the same last assertion follows by taking sufficiently large distinct primes in #web(nine+"#page=17")[the family of orders $9u,12v$]. This completes Theorem 1. #ending

#pagebreak()
= 14. The first possible integer

We turn to Theorem 2. Use the #web(roundnote+"#page=7")[counting inequality (6) of Integer rounding]. Its inputs include the locally checked qualitative Green 69 theorem and the rank-zero uniform result of #web(hly)[Han, Luo and Yu, Theorem 1.1], used as an external preprint. The rest of the present proof concerns its arithmetic consequences.

Write
$ theta_n=x n+D, quad M_n=ceil(theta_n), quad L_n=n+9-M_n, quad
  e_n=M_n-theta_n. $
For irrational $x$, #web(roundnote+"#page=3")[Integer rounding, Theorem 2] gives $m_(4) (n)=M_n$ outside a set of natural density zero. On these sizes $m_(3) (n)>=M_n$ by inclusion.

#lemma(5,"The cost of one change",[
  For any fixed $epsilon>0$ and all sufficiently large $n$, if $e_n<H-epsilon$ and $m_(3) (n)=M_n$, then $(M_n,L_n)$ must meet the divisibilities of Theorem 1.
])

Take an extremal example and any witnessing selection. As in #web(roundnote+"#page=5")[Integer rounding, §§4–6], we have two finite cosets on distinct cubics, with $m=x n+d$ and $l$ their respective numbers of marks present, $s<=9$ common marks present, $r$ marks outside both, and $h,j$ missing from the respective cosets. Since $x/y$ is irrational the common divisor of the group orders is $o(n)$. Thus
$ 2(x-y)(d-D)>=2y(9-s+r)+x h+y j-o(1). #eq(5) $
But $d-D<=e_n$. If any change is needed on the right, the integer terms contribute at least $y$. This is impossible as $2(x-y)H=y$.

Hence the entire configuration is a union of two full cosets with nine common marks. Their orders are $M_n,L_n$, since the larger cubic has $m$ marks and any third cubic contains at most eighteen. Theorem 1 applies. #ending

#pagebreak()
= 15. Counting residue classes

For fixed modulus $J$, the residues $M_n,L_n$ are jointly uniform modulo $J$, independently of the limiting uniform variable $e_n$ on $[0,1]$. To verify this, fix the class of $n$ modulo $J$. Then $theta_n/J$ is equidistributed modulo one by irrationality of $x$. This gives the pair of variables $M_n mod J,e_n$ with the asserted independence. Since $L_n=n+9-M_n$, averaging over the classes of $n$ gives the claim.

Use $J=9 dot 10 dot 11 dot 13$. The divisibilities in the first row of Theorem 1 involve the modulus nine. Their probability in either orientation is
$ 2/(9 dot 3)-1/9^2=5/81 . $
The remaining three rows use the coprime modulus $10 dot 11 dot 13$. The probability that an integer is divisible by at least one of $10,11,13$ is
$ 1-9/10 dot 10/11 dot 12/13=35/143 . $
Thus the probability of satisfying one of these three rows, allowing both orientations, is
$ 2/10 dot 35/143 - 1/100=7/143-1/100. $
The overlap subtracted here means both numbers are divisible by ten.

The Chinese remainder theorem makes the two tests independent. Consequently the proportion of residue pairs excluded by Theorem 1 is
$ 76/81 (1-7/143+1/100)=9671/10725 . $
Apply Lemma 5 on $0<e_n<min(1,H-epsilon)$ and let $epsilon$ tend to zero. This proves (1).

The argument is identical under the alternative definitions of §2. The same lower bound for any fixed $k>=4$ also follows from $m_(k) (n)<=m_(4) (n)$. This proves Theorem 2. #ending

#pagebreak()
= 16. Consecutive excluded integers

Write $P_j$ for the fraction of residue pairs $(M,L)$ modulo $J$ for which *all* the following $j$ pairs fail Theorem 1.
$ (M+i,L-i), quad 0<=i<j. $
Inequality (5) holds equally if the minimum is $M_n+i$ with $i$ bounded, replacing the upper bound $e_n$ on $d-D$ by $e_n+i$. Hence the set of sizes with $m_(3) (n)-m_(4) (n)>=j$ has lower natural density at least
$ P_j max(0,min(1,H-j+1)). #eq(6) $

Here $P_1=9671/10725$ and $P_(108)>0$. For an explicit run let $a,b$ satisfy
$ a equiv 0 mod 10, quad a equiv -1 mod (11 dot 13), $
$ b equiv 1 mod 10, quad b equiv 0 mod (11 dot 13), quad a+b equiv 1 mod 3 . $
Such choices exist by the Chinese remainder theorem. Then $(a+i,b-i)$ fails every row for $2<=i<=109$. Indeed the first row fails by the sum. The second fails modulo ten. The remaining two require $i equiv 0,1$ modulo $110$ or $130$.

No run can reach length $109$. When the sum is divisible by ten the second row succeeds at least once in every ten positions. Otherwise the two orientations involving ten and eleven give two distinct positions in every period of $110$.

#boxnote[
  #labelt[Large gaps.] For example, take any irrational $x$ with $1/2<x<217/433$. Then $H>108$. The difference of the two integer guarantees is at least $108$ on a set of sizes of positive lower density. This is a lower bound. The longest excluded run is a property of the divisibility test alone.
]

#pagebreak()
= 17. Frequency and average size

The #web("check-gaps.py")[residue calculation] gives all the fractions $P_j$ exactly. We record three consequences from its #web("gap-check.log")[output].
$ P_2=33488144/41409225, quad P_(108)=3/511225, $
$ sum_(j=1)^108 P_j=208522889/13803075>15.1 . $

For a direct computation work separately modulo $9$ and modulo $1430$. In each modulus and for each fixed sum of the two residues, list the successful first residues in cyclic order. A distance $s$ between consecutive successes contributes $max(0,s-j)$ starting positions of $j$ consecutive failures. If there are no successes every position contributes. Divide by the square of the modulus, and multiply the two resulting fractions for each $j$. For $j>=9$ the first fraction is constant since any run of length nine tests an entire period.

Summing (6) over $j<=108$ is valid since the pointwise gap is nonnegative. Thus for $H>=108$ the lower limit of the mean gap over sizes up to $N$ is at least $208522889/13803075$. Finitely many small sizes without an admissible configuration may be ignored.

The opposite behavior occurs with positive frequency as well. If $9 divides M_n$, $3 divides L_n$, and $e_n$ stays in any fixed subinterval of $(0,1)$, the construction in #web("Flexible-nine.pdf")[Flexible orders with no four collinear] gives these exact group sizes for all large $n$. The count of rich pairs is
$ M_n^2+L_n^2-3n-75
  =delta n^2+2(x-y)e_n n + O_(x) (1). $
The density threshold is met, and the same holds with the two divisibilities exchanged. Since the cap-four lower bound is $M_n$ off a density-zero set, equality of the guarantees holds on a set of lower density at least $5/81$, by taking intervals approaching $(0,1)$.

For any $H>=1$, the bounds thus give both a large proportion of strict inequalities and a positive proportion of equalities.

#pagebreak()
= 18. Positive frequency of each pattern

We finish by showing that each of the other three rows in Theorem 1 also occurs on a positive proportion of sizes at every fixed irrational $x$. The constructions can even approach the lower limit $D$ while keeping the prescribed row.

Fix one pair $M,L$ of small orders in §10. Use the progression conditions
$ M_n=M u, quad L_n=L v, quad u equiv v equiv 1 mod J_0, $
where $J_0$ is divisible by all primes to exclude in §§12–13 and by $2,3,5,11,13$. These congruences ensure the other rows fail. Also require $e_n$ to lie in a fixed nonempty open subinterval of $(0,1)$ bounded away from zero. By §15 these conditions have positive density. We want $gcd(u,v)=1$ as well.

For any finite additional set of primes $p$ not dividing $J_0$, excluding simultaneous divisibility of $u,v$ by each of them multiplies the density by the product of $1-1/p^2$. The infinite product is positive. We justify passing to all primes.

In a block $N<=n<2N$ with $gcd(M_n,L_n)>K$, the reduced fraction $a/b=M_n/(n+9)$ has $b<=3N/K$ for large $N$ and lies within $O_(x) (1/N)$ of $x$. For $B<=b<2B$ such fractions are separated by at least $1/(4B^2)$. There are $O_(x) (1+B^2/N)$ possibilities, each accounting for $O(N/B)$ sizes by divisibility of $n+9$. The smallest possible denominator tends to infinity by irrationality. Summing over dyadic $B$ gives $O_(x) (N/K)+o(N)$ sizes. The same proportion bound up to $N$ follows by summing blocks.

Thus the coprimality test leaves positive density. The enlarged examples of §§12–13 have $M_n^2+L_n^2-3n-71$ rich pairs by counting the two groups and subtracting the eight shared triples. This meets the threshold for large $n$. Decreasing the interval toward zero proves the lower-limit assertion for each row.
