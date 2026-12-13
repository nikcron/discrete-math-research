#set document(title:"Nine shared points and the sharp constant in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[NINE SHARED POINTS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let card=math.op("card")
#let gt="https://arxiv.org/pdf/1208.4714"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let pr=repo+"pull/286368"
#let src=repo+"blob/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let mm="https://www.math.univ-toulouse.fr/~rossler/mypage/pdf-files/pr2.pdf#page=6"
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Nine shared points and the sharp constant in Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[A second-order result for the inverse orchard problem · 13 December 2026]
#v(10pt)

How many points must one cubic contain if a prescribed fraction of the pairs in a planar set lie on lines with a third point? Keep a fixed bound $k>=3$ on the number of points on any line. Write the prescribed density as
$ delta=x^2+(1-x)^2, quad 1/2<x<1 . $

For irrational $x$, this note gives the exact lower limit of the error after subtracting $x n$ from the best possible guarantee.

#boxnote[
  #labelt[The additive term]
  $ D(x) = (18x-15)/(4x-2). $
  Below $x=5/6$ the guarantee $x n$ can fail, even with no four collinear. Above $5/6$ there is a strictly positive improvement for large $n$. The corresponding density is $13/18$.
]

The number nine enters twice. Two distinct irreducible cubics have at most nine common points. Two near-extremal finite subgroups actually share nine points with no four collinear. At density $2/3$ a concrete example has 126 points with at most 99 on any cubic.

The proof develops #web(nt+"#page=48")[Thrubwell’s sharp proportion and stability argument]. Its inputs include a Lean proof of the qualitative theorem by #web(pr)[CongressionalInsights] and a recent #web(hly)[uniform Mordell–Lang theorem]. This second-order argument is a written proof. See §3 for the precise dependencies.

#pagebreak()
= 1. The extremal question

Fix an integer $k>=3$. Consider a set $P$ of $n$ real planar points, with at most $k$ on any line. Work in the projective plane whenever convenient. Every finite configuration admits a common affine chart. A rich pair is an ordered pair of distinct points whose line contains another point of $P$. Write $R(P)$ for their number.

Let $M(P)$ be the largest number of points of $P$ on any nonzero polynomial curve of degree at most three. Write $M_*(P)$ for the maximum using only irreducible cubics of degree three. Irreducibility here is geometric. A real irreducible cubic is also geometrically irreducible, since conjugation permutes its complex factors and the total degree is odd.

#theorem(1,"Sharp additive term",[
  Let $x$ be irrational, $1/2<x<1$, put $y=1-x$ and $delta=x^2+y^2$. Among sets with $R(P)>=delta n^2$, put
  $ m_(k) (n,delta)=min_P M(P). $
  Then
  $ liminf_(n -> infinity) (m_(k) (n,delta)-x n) = D(x) = (3-18y)/(2(x-y)). $
  The same formula holds with $M_*$ in place of $M$.
])

The minimum is defined for all sufficiently large $n$ by the cyclic examples of §4. In terms of the given density, $x=(1+sqrt(2delta-1))/2$. A lower limit allows the unavoidable effects of rounding the sizes of the two groups.

In fact every sequence attaining the lower limit is eventually a union of two finite subgroup cosets on distinct cubics. Their intersection consists of exactly nine points. There is no need to change even one point of the set. This rigidity is proved in §14.

#pagebreak()
= 2. Selecting whole triples

Let $cal(T)$ be an arbitrary selection of ordered triples of distinct collinear points of $P$. No pair or line uniqueness condition is imposed. Write
$ T_E=card {t in cal(T) : t in E^3}, quad W=max_E sqrt(T_E), $
where $E$ runs through irreducible cubics. Here and below $card$ denotes finite cardinality. A pair of points on $E$ has at most one possible distinct third point on $E$, by Bézout. In particular $W<=M_*(P)$.

#theorem(2,"Sharp triple count",[
  Under the hypotheses on $k,x,delta$ of Theorem 1, impose only $card cal(T)>=delta n^2$. Then
  $ liminf_(n -> infinity) (min_(P,cal(T)) W - x n)
     = D(x) - 3/2 = (-6y)/(x-y). $
  The minimizing cubic size in Theorem 1 has the same lower limit $D(x)$ when the density assumption is changed in this way.
])

For rich pairs one may choose any one witness per pair. Thus the cubic in the lower bound for $W$ contains many of the very triples specified by those choices. Equivalently, for the selection problem the lower bound on $max_E T_E$ has linear term $-(12 x y n)/(x-y)$ after the leading term $x^2 n^2$. It is sharp along a sequence.

For a cubic realizing $W$ in this near-minimal regime the point count exceeds $W$ by at least $3/2-o(1)$. The proof will treat both minima at once, starting with the weaker upper hypothesis $W<=x n+O(1)$ along a putative extremizing sequence.

#pagebreak()
= 3. Inputs and attribution

#labelt[Positive density.] We use that a positive density of selected triples forces a positive density on one irreducible cubic. The exact finite input is given in §5. It follows directly from the intermediate theorem in #web(src+"#L62937-L62951")[CongressionalInsights, Green 69] and #web(src+"#L64960-L64976")[its final application]. The supplied proof includes credits for the earlier formal developments. I replayed the source at the cited revision locally. This is separate from project acceptance.

#labelt[First-order stability.] #web(nt+"#page=48")[Nempnett Thrubwell, _Collinear triples, cubic curves and visibility Ramsey_, §14 and Appendix A] gives the limiting proportion, an additive bounded-error theorem and examples requiring a loss for rich-pair densities at most $1/2$. We use the greedy argument, coset stability and the analysis of projections there. The arguments needed here are included below. The proof does not depend on checking all the proposed stationary arguments of that preprint.

#labelt[Uniformity.] We invoke the rank-zero case of #web(hly)[Han, Luo and Yu, _Uniform Mordell–Lang conjecture for semiabelian varieties_, Theorem 1.1, version 4]. We use this preprint as an external theorem. In particular, the lower bounds rely on its stated uniformity as the two cubics vary. The explicit examples use only elementary cyclotomic facts and good reduction of elliptic curves. They are independent of the positive-density and uniformity theorems.

#labelt[New steps here.] We apply the coset bound to a three-factor collinearity equation. Two projection kernels give a greatest common divisor in the count of mixed triples. An explicit pencil of cubics realizes nine shared points in groups of orders nine and twelve. Cyclotomic independence then excludes every unwanted incidence for suitable multiples of those orders.

#pagebreak()
= 4. Cubics and their finite groups

For an irreducible real plane cubic $E$, use the group law on its smooth real points, with a real flex as identity. We use the classification and conventions of #web(gt+"#page=15")[Green and Tao, _On sets defining few ordinary lines_, §2, especially Theorem 2.5]. Three distinct smooth points are collinear exactly when their sum is zero. No triple of distinct points of $E$ can use a singular point, since a line through one already has intersection multiplicity at least two there.

The real group has a subgroup of arbitrarily large finite order only for a smooth cubic or a cubic with an isolated real node, called an acnodal cubic. In these cases the identity component is a circle of index at most two. The complex smooth locus is respectively an elliptic curve or a one-dimensional torus. In the torus case the normalization is $bb(P)^1$, with zero and infinity lying over the node.

Consider a coset $Z=z+H$ of a finite subgroup with $3z in H$. Its points are torsion. For $p,q in Z$ the completion $-p-q$ lies in $Z$. If $a=card Z$, the number of ordered distinct collinear triples is
$ a^2-3a+2 card {p in Z: 3p=0}. #eq(1) $
Indeed each of the three pair equalities among zero sums accounts for $a$ triples, and their pairwise and triple intersections all mean that all three entries coincide. There are at most three real points killed by three.

A cyclic subgroup of size $n$ on a single such cubic already gives $R(P)>=n^2-3n$. Every rich ordered pair in that subgroup has a unique completion by a different point. This proves existence in Theorem 1 for large $n$.

#pagebreak()
= 5. From a checked statement to stability

The following fact is the only qualitative input about large collections of triples.

#thm[
  #labelt[Capture.] Given $k$ and $eta>0$, any selection of at least $eta n^2$ ordered triples as in §2, for $n$ sufficiently large, has at least $c(k,eta)n^2$ of its own triples on one irreducible cubic. The constant $c(k,eta)$ is positive.
]

Keep one triple per supporting line. There remain at least $eta n^2/k^3$ lines. In the #web(src+"#L29488-L29491")[definition of Strong], take an integer $C>=k^3/eta$, and specify the three marks of each retained triple in order. The #web(src+"#L29275-L29278")[conclusion Loaded] puts all marks on at least $n^2/M$ of these lines on one irreducible real cubic of degree three. Here $M$ and the threshold for $n$ depend only on $k,C$. This gives the stated fact.

Now take a sequence with $n -> infinity$, $card cal(T)>=delta n^2$ and $W<=x n+O(1)$. Choose a cubic covering as many selected triples as possible, remove those triples and repeat. Stop if none remain. Let $t_i$ be the number newly covered and $m_i$ the number of points of $P$ on the $i$th cubic, padding both by zeros. We have
$ t_1=W^2, quad t_1>=t_2>=dots, quad t_i<=m_i^2, $
$ sum_(i<=J) m_i <= n+9 binom(J,2). #eq(2) $

The last estimate uses Bézout and distinctness of the chosen cubics. For every $eta>0$ the tail after a bounded number $J(k,eta)$ of choices is at most $eta n^2$ for all large $n$. Indeed there are at most $k n^2$ triples and, while the threshold holds, the decrease is at least $c(k,eta)n^2$.

#pagebreak()
= 6. The two large parts

Pass to a subsequence on which $sqrt(t_i)/n -> a_i$ for each $i$. Then (2) and the uniform tail estimate give
$ a_1<=x, quad sum_i a_i<=1, quad sum_i a_i^2>=x^2+y^2. $

If $a_1<=1/2$, the last sum is at most $1/2$, a contradiction. Otherwise
$ sum_i a_i^2<=a_1^2+(1-a_1)^2<=x^2+y^2. $
The second inequality is strict unless $a_1=x$. Equality in the first now gives $a_2=y$ and all subsequent terms zero. Thus $m_1/n -> x$ and $m_2/n -> y$ by (2). Passing to subsequences was harmless since the limits have been determined uniquely.

Denote the first and second cubics by $E,F$, respectively. Both vary with the configuration. Their union covers all but $o(n)$ points of $P$ and their intersection contains at most nine. On $E$, the number of selected triples differs from $m_1^2$ by $o(n^2)$. The analogous statement holds on $F$.

#boxnote[
  #labelt[Which cubic matters?] For all sufficiently large $n$, $E$ is the unique cubic maximizing the number of points as well as the number of selected triples. Indeed every further degree-at-most-three curve has at most $18+o(n)$ points, unless it contains $E$ or $F$ as a component. In the latter case the defining polynomial is proportional to that of the component. The two leading proportions are distinct.
]

In particular $M=M_*=m_1$. This argument uses no irrationality, and allows the harmless weakening $W<=x n+o(n)$ for these first-order conclusions.

#pagebreak()
= 7. Recovering two cosets

On either cubic let $S$ be its smooth points in $P$, and $N=card S$. By §6 all but $o(N^2)$ ordered pairs $p,q$ in $S$ satisfy $-p-q in S$. We recall the short argument of #web(nt+"#page=49")[Thrubwell, §14].

Choose $U subset.eq S$ of size $(1-o(1))N$ such that
$ card(S ∩ (-p-S))=(1-o(1))N $
uniformly for $p in U$, by averaging the deficits. Composing two such reflections gives $card(S ∩ (S+d))=(1-o(1))N$ for every $d in H=U-U$. Thus $card(U ∩ (U+d))>card(U)/2$. For $d,e in H$ the two translates meet inside $U$, whence $d-e in H$. This proves that $H$ is a subgroup. Summing the intersection sizes gives $card H<=(1+o(1))N$. A coset $Z=z+H$ containing $U$ differs from $S$ by $o(N)$ points. At least one zero-sum triple survives in $U$, so $3z in H$.

We have obtained cosets $Z_E,Z_F$ on smooth or acnodal cubics. Use the notation
$ a=card Z_E, quad b=card Z_F, quad A=P ∩ Z_E, quad B=P ∩ Z_F, $
$ m=card A, quad l=card B, quad h=a-m, quad j=b-l, $
$ s=card(A ∩ B)<=9, quad r=card(P without (A ∪ B)). $
Thus $m+l=n+s-r$, $h+j+r=o(n)$, $m/n -> x$, $l/n -> y$. The next step is to count the triples that are internal to neither $A$ nor $B$. We need an error smaller than linear in $n$.

#pagebreak()
= 8. Uniform torsion covers

Call a translate of a connected algebraic subgroup a coset in this section. We shall use the following specific consequence of #web(hly)[Han–Luo–Yu, Theorem 1.1].

#lemma(3,"Uniform cover",[
  Take at most three factors, each the complex smooth group of a smooth or acnodal plane cubic. The torsion points of the following loci lie in a bounded number of cosets contained in the locus.

  + Three variable points are collinear, or two are collinear with one fixed point, in the determinant sense. The equations permit repetitions.
  + Two projections to the same pencil of lines agree, after extending each projection to a morphism on the smooth projective model.

  The bound is absolute, including when the curves or the center vary.
])

Indeed the ambient group is a product of elliptic curves and copies of $bb(G)_m$. Use the full torsion subgroup over $CC$, of rank zero. Compactify the torus factors by $bb(P)^1$. On the abelian part take the product polarization from line bundles of degree one. The boundary contributes degree two on each compactified torus factor. These are precisely the kinds of data allowed in the cited theorem.

Plane coordinates on each model come from sections of a line bundle of degree three. The collinearity determinant gives a divisor of tridegree at most $(3,3,3)$, or the corresponding bidegree. The equality of projections uses two base-point-free pairs of degree at most three. Thus the relevant degrees are bounded by expanding the intersection against the product polarization with boundary. Every irreducible component has bounded degree and the number of components is bounded too. Apply the theorem to those meeting the open group. If an equation vanishes identically the whole group is already one coset. #ending

#pagebreak()
= 9. Two kinds of fixed center

We give details of a projection argument from #web(nt+"#page=50")[Thrubwell, Lemma A.2] and #web(nt+"#page=55")[the proof of Corollary A.3]. Only the following two cases will be needed. Throughout, torsion points are on the smooth group and are required to be real.

#lemma(4,"Projection bounds",[
  The number of ordered pairs of torsion points $q,t$ with $p,q,t$ distinct and collinear is bounded by an absolute constant in either case.

  + Both points lie on one cubic $E$ and $p$ lies off $E$.
  + The points lie respectively on $E,F$, where $p$ is a smooth point of $E$ off $F$.

  Each curve is smooth or acnodal. In the first case $p$ is any real point off the curve.
])

On the smooth projective models let $f,g$ be projection from $p$ to its pencil of lines. They have degrees three and three in the first case, two and three in the second. In the second case the simple base point at $p$ has been removed. On a torus model the values at zero and infinity agree since both correspond to the node.

Neither map can be invariant under a nonidentity translation. Such a translation would have finite order $d>=2$ by finiteness of the fibers on the group. In the elliptic case the map would factor through an elliptic quotient of degree $d$ followed by a map of degree at least two to the projective line. In the torus case the map would factor through $z |-> z^d$ and then a fractional linear map, contradicting equality of the values at zero and infinity.

#pagebreak()
= 10. The residual deck transformations

Apply Lemma 3 to the equation $f(q)=g(t)$. A positive-dimensional coset contained in this equation is a curve. Its projections onto the two groups are translations of surjective homomorphisms with finite kernel, since a fixed coordinate leaves only finitely many possibilities for the other. The two kernels have trivial intersection.

A nonidentity element of the first kernel would give a nonidentity translation preserving $g$, and similarly for the second kernel. Hence both projections are isomorphisms. Here we are in characteristic zero. It follows that the degrees agree. This excludes every positive-dimensional coset in the second case of Lemma 4.

In the first case we have the graph of an automorphism $sigma$ of the group variety, possibly followed by translation, preserving the degree-three projection. It extends to the smooth projective model. The deck group has order dividing three by the fixed-field theorem. The identity gives only $q=t$. Any other element has order three.

If $sigma$ is real, translate its value at the identity back to the identity to obtain its group automorphism part. This part has cube the identity. Its derivative at the identity is real, hence one. A group automorphism of a complex one-dimensional torus or elliptic curve with derivative one is the identity by the local exponential map. So $sigma$ would be a translation, already excluded.

If $sigma$ is nonreal, its conjugate is the other nonidentity deck element $sigma^(-1)$. For $q$ and $sigma(q)$ both real, $sigma(q)=sigma^(-1)(q)$ forces $sigma(q)=q$. Thus none of the positive-dimensional cosets contributes a distinct real pair. The bounded number of point cosets proves Lemma 4. #ending

For a fixed curve, finiteness alone follows by exactly the same argument with #web(mm)[classical Manin–Mumford] in place of Lemma 3.

#pagebreak()
= 11. Two kernels and a common divisor

Here is the arithmetic step. Let $A_0,B_0$ be finite groups of orders $a,b$. Suppose $H$ is a subgroup of $A_0 times A_0 times B_0$. Let $u,v$ be the sizes of the kernels of projection on the first and third coordinates. By Lagrange’s theorem
$ abs(H) divides u a, quad abs(H) divides v b, quad
  abs(H) <= u v gcd(a,b). #eq(3) $
Indeed the first two divisibilities imply that $abs(H)$ divides $u v gcd(a,b)$ by Bézout’s integer identity. The same holds for two factors.

#lemma(5,"Mixed triples",[
  Let $E,F$ be distinct smooth or acnodal cubics. Take torsion cosets $Z_E,Z_F$ of finite subgroups of sizes $a,b$. Among distinct collinear triples
  $ (p,q,t) in Z_E times Z_E times Z_F $
  with $p in.not F$ and $t in.not E$ there are at most $C gcd(a,b)$, for an absolute $C$.
])

Apply Lemma 3 to the determinant equation in three variables. Intersect each of the boundedly many covering cosets with $Z_E times Z_E times Z_F$. If nonempty, this is a translate of a finite subgroup $H$ as above. The algebraic subgroup need not be real. We are intersecting two cosets in a common group, and the finite coset contains only real points.

Fix one admissible triple in this translate, skipping the translate if there is none. Vary it by the kernel that fixes $t$. At most half the resulting triples have $p=q$, since the equality is an affine group equation on the kernel which fails at the initial triple. Also $t$ is off $E$. Hence Lemma 4, first case, bounds $v$ by twice the projection bound.

#pagebreak()
= 12. The error from mixed triples

Next vary the initial triple by the kernel that fixes $p$. At most half have $q=p$. No triple has $t=p$, as $p$ is off $F$. There are at most nine possibilities with $q=t$, by Bézout. All remaining triples satisfy the second case of Lemma 4. Thus $u$ too is absolutely bounded. Equation (3) and summation over the covering cosets finish Lemma 5. #ending

Return to the notation of §7. Let $U$ count ordered collinear triples of $P$ that are internal to neither $A$ nor $B$, including unselected ones. Put $g=gcd(a,b)$. We claim
$ U=O_(k) ((1+r)g+r^2). #eq(4) $

First consider triples in $A ∪ B$. Up to permutation and exchange of the groups we have $p,q in A$ and $t in B without A$. If $t in E$, either it is singular, which is impossible, or closure under completion gives $t in A$. So $t$ is off $E$. If $p,q$ both lie on $F$, they belong to the at most nine common points and their line meets $F$ at most three times. Otherwise apply Lemma 5 with the first two entries suitably ordered. This costs $O(g)$.

For one fixed outsider $w$, two points of $A$ give $O(1)$ possibilities by Lemma 4 or none by closure when $w in E$. Similarly for $B$. For one point from each group apply Lemma 3 to the condition of collinearity with $w$. In any translate meeting the distinct-pair condition the two projection kernels have sizes at most three. Indeed $w$ is outside both finite cosets, so fixing one entry determines a line meeting the other cubic at most three times. By (3) this costs $O(g)$ per outsider. Finally pairs of outsiders cost $O_(k) (r^2)$.

#pagebreak()
= 13. Bounded modifications

If $x$ is irrational then $g=o(n)$. Otherwise a subsequence would have both $a/g$ and $b/g$ bounded, which is inconsistent with $a/b -> x/y$ irrational. Thus (4) gives $U=o(n)(1+r)$, since $r=o(n)$.

All selected triples in $A$ number at most $min(W^2,m^2)$, and those in $B$ at most $l^2$. Therefore
$ (x^2+y^2)n^2<=min(W^2,m^2)+(n+s-r-m)^2+U. #eq(5) $
Write $d=m-x n=o(n)$, so $l=y n+s-r-d$. If $d>=0$, bound the minimum by $W^2<=x^2 n^2+O(n)$. Expanding (5) gives
$ 2y n (r+d)<=O(n)+o(n)(1+r+d). $
If $d<0$, use $m^2$ instead, to get
$ 2 n (y r+(x-y)abs(d))<=O(n)+o(n)(1+r+abs(d)). $
Hence $r+abs(d)=O(1)$. In particular $U=o(n)$.

The unselected and missing completions in $A$ and $B$ together now cost only $O(n)$ relative to the bound $m^2+l^2$. Each point in $Z_E without A$ is the negative sum of at least $a-2h$ ordered pairs of $A$. None of these pairs can begin a triple in $A$, and the pairs for different missing points are disjoint. Thus $h(a-2h)=O(n)$, giving $h=O(1)$ as $h=o(n)$. Similarly $j=O(1)$.

We have proved the bounded modification statement we need directly from the greatest common divisor estimate. The same proof works whenever $g=o(n)$, regardless of rationality of the limiting ratio.

#pagebreak()
= 14. The point count and equality

A bounded number $h$ of deletions from the coset $Z_E$ leaves exactly
$ a^2-3a -3h a + O(1)=m^2-(3+h)m+O(1) #eq(6) $
ordered distinct triples. Indeed every deleted point appears in each position in $a+O(1)$ triples by completion, since $2q=w$ has at most four solutions. Intersections of deletions in different positions cost $O(h^2)$ by repetition of this pair count. The same argument applies to $B$.

Insert these two estimates and $U=O_(k) (1+g)$ into the lower bound on $card cal(T)$. Subtract $delta n^2$ and divide by $n$. We get
$ 2(x-y)d >= 3 - 2y s + 2y r + x h + y j - O((1+g)/n). #eq(7) $
The error is $o(1)$. Since $s<=9$, this gives $M_*>=m>=x n+D(x)-o(1)$, proving the lower bound of Theorem 1 even for arbitrary selections. Sequences violating it have $W<=M_*<=x n+O(1)$, as assumed.

#boxnote[
  #labelt[Equality is rigid.] If $M_*-x n -> D(x)$ then eventually $s=9$ and $r=h=j=0$. Each failure would lose a fixed positive constant in (7). Thus $P=Z_E ∪ Z_F$, with all nine intersections present in both cosets. Also $card cal(T)=delta n^2+o(n)$ and only $o(n)$ of the available triples can be missing from the selection.
]

For a slightly stronger quantitative reading of (7), if $abs(x-p/q)>=c/q^2$ for all rationals $p/q$, then $g=O(sqrt(n))$. Indeed $a/(a+b)=x+O(1/n)$ with reduced denominator $(a+b)/g$.

#pagebreak()
= 15. The number of complete triples

Write $W=x n+w$. The first cubic $E$ has exactly $W^2$ selected triples. A triple in $B$ lying on $E$ uses only common points, so at most a bounded number need be added to (6) besides $U$. In the other direction,
$ W^2 >= delta n^2-l^2-U . $
Together with the hypothesis $W<=x n+O(1)$ this proves $w=O(1)$. From (6) and the upper bound for $W^2$ we obtain
$ w<=d-(3+h)/2 + O((1+g)/n). #eq(8) $

Next bound the total by $W^2$ plus the estimate (6) for $B$, plus $U$. On subtracting $delta n^2$ and dividing by $n$ we find
$ 2x w>=2y(d+r-s)+(3+j)y-O((1+g)/n). $
Substitution of the lower bound on $d$ from (8) gives
$ 2(x-y)w >= y(6-2s+2r+h+j) - O((1+g)/n). #eq(9) $

This yields $w>=-6y/(x-y)-o(1)$, proving the remaining lower bound. Again equality in the limit forces $s=9$ and $r=h=j=0$ eventually. Both inequalities for $d$ then give $d -> D(x)$, since their coefficients are nonzero.

The case of rich pairs is covered by choosing one witness for each. Even when ordinary lines are allowed to be a fixed fraction of all pairs, the extremal question to constant accuracy is sensitive to the exact number of shared points and to the loss of triples from tangencies.

It remains to attain both equalities. The next sections give an explicit construction and include a set of 126 points at density $2/3$.

#pagebreak()
= 16. The construction in finite form

We give the precise finite family before proving the geometric assertions. For integers $u,v>=1$ with
$ gcd(u,2 dot 3 dot 5 dot 7 dot 53 dot v)=1, $
put
$ m=9u, quad l=12v, quad n=m+l-9 . $

#theorem(6,"Nine common points",[
  There are two fixed real plane cubics $E,F$, one acnodal and one smooth, with finite subgroups of their smooth real loci of sizes $m,l$ whose union $P$ has $n$ points, no four collinear and
  $ R(P)=m^2+l^2-3n-75 . #eq(10) $
  For $m>l$ and $m>18$ one has $M(P)=M_*(P)=m$. For all sufficiently large $m>l$, the selection of all triples has $W^2=m^2-3m+6$.
])

#boxnote[
  #labelt[126 points.] Set $u=11$ and $v=3$, giving groups of orders 99 and 36. We obtain
  $ R(P)=10644>10584=(2/3) 126^2, $
  $ M(P)=99<63+21sqrt(3)=126 dot (1+1/sqrt(3))/2. $
  In particular even with no four collinear, a guarantee of $x n$ without an additive loss is false at density $2/3$.
]

The next steps prove this theorem directly. Neither the qualitative solution of Green 69 nor uniform Mordell–Lang is needed for the construction. All group operations on the cubics use the same real flex as identity.

#pagebreak()
= 17. The acnodal member

In homogeneous coordinates consider the pencil
$ F_c : quad X^3-3X Y^2-c(X^2+Y^2)Z+4/3(c-1)Z^3=0 . #eq(11) $

Take $E=F_1$. It is irreducible since its polynomial is linear in $Z$ with coprime coefficients in $X,Y$. It has an isolated real node at $[0:0:1]$. Its remaining real points have parametrization
$ [cos theta : sin theta : cos 3theta], quad theta in RR\/(pi ZZ). $
The point $O=[0:1:0]$ is a flex. The group parameter is $theta-pi/2$ modulo $pi$. For a direct check put $t=exp(2i theta)$ and use complex coordinates
$ X=V+U, quad Y=(V-U)/i, quad Z=W. $
The parametrization becomes
$ [U:V:W]=[t:t^2:t^3+1]. #eq(12) $
The node has preimages zero and infinity, and $O$ is at $t=-1$. Three distinct parameters are collinear exactly when their product is $-1$, by the monic cubic obtained from a line in (12). This gives the multiplicative coordinate $-t$.

Thus $H_m$, the subgroup of order $m$, is given by $t in -mu_m$, with $mu_m$ the complex $m$th roots of unity. The subgroup $H_9$ consists of the three points at infinity and six affine points. At the six angles
$ pi/2 plus.minus pi/9+j pi/3, quad j=0,1,2, $
we have $abs(cos 3theta)=sqrt(3)/2$. Hence after setting $Z=1$ the six satisfy
$ X^2+Y^2=4/3, quad X^3-3X Y^2=4/3. $
All nine points lie on every member of (11).

#pagebreak()
= 18. Choosing the smooth member

Write $g(r)=3r^3-3r-1$. The three first coordinates of the six affine points are precisely its roots, by substitution. Let $r$ be the root in $(-3/4,-7/10)$, uniquely specified by the signs and monotonicity on that interval. Put
$ P_0=[r:s:1], quad s=sqrt(4/3-r^2), quad c=(11-9r^2)/(3-3r), $
and use $F=F_c$ from now on.

For later use the constant $c$ satisfies
$ f(c)=9c^3-45c^2+72c-37=0. $
In fact $(3-3r)^3 f(c)=-9 g(r)(243r^3-405r^2-27r+197)$. Put $B(c)=c^3-9c+9$. The identity
$ (-126c^2-171c+883)f(c) $
$ quad +(1134c^2-4131c+3636)B(c)=53 #eq(13) $
and $f(1)=-1$ show that $c!=1$ and $B(c)!=0$.

#labelt[Smoothness.] In characteristic different from two and three, a singularity requires either $c=1$ or $B(c)=0$. Indeed the first two partials exclude $Z=0$. In the chart $Z=1$, the $Y$ derivative gives $Y=0$ or $3X=-c$. The $X$ derivative then gives $X=0$ or $X=2c/3$ in the first case, and $Y^2=3X^2$ in the second. Substitution in the $Z$ derivative gives the two asserted possibilities.

Thus $F$ is smooth. Its tangent at $O$ is $3X+c Z=0$, on which the left side of (11) reduces to $-(4/27)B(c)Z^3$. Hence $O$ is a flex. By Bézout $F ∩ E=H_9$.

#pagebreak()
= 19. A group of order twelve

#lemma(7,"A point of order four",[
  The point $P_0$ has order four on $F$ with origin $O$.
])

Indeed its tangent meets the line $Y=0$ at $T=[N:0:D_0]$ with
$ N=4-8c/3, quad D_0=6r^2-4-2c r. $
These are the negative $Z$ derivative and the $X$ derivative at $P_0$, respectively. We have $N!=0$ since $f(3/2)=1/8$. Using $g(r)=0$, direct expansion gives
$ N^3-c N^2 D_0+4/3(c-1)D_0^3 $
$ =-(32/27)B(c)((3-3r)c+9r^2-11)=0. #eq(14) $
Thus $T in F$ and $2P_0=-T$ in the group. Reflection in $Y=0$ acts as negation since a point and its image lie on the same line through $O$. Hence $T$ is a nonidentity point of order two, proving the lemma. #ending

Rotation by $2pi/3$ of the $X,Y$ coordinates preserves (11). It is translation by a point of order three. Indeed it moves $O$ and its automorphism part fixing $O$ has cube the identity and real derivative, so is trivial as in §10. The orbit of $O$ is the three points at infinity. Applying rotations and reflection to $P_0$ gives all six affine points of $H_9$. This follows also from their angles in §17.

Consequently $H_9$ lies in the cyclic group $K_(12)$ on $F$ generated by $P_0$ and the rotation translation. To extend this group to $K_l$ of size $l=12v$, let $h$ be the size of its intersection with the identity circle. Adjoin the subgroup of that circle of size $h v$. The intersection has size $h$, so the generated group has the required order.

#pagebreak()
= 20. Separating the fields

Write $zeta_d$ for a primitive $d$th root of unity. By (12) the coordinates used to define $r$ and then $c$ belong to $K=QQ(zeta_(36))$. Let $L=K(F[l])$, obtained by adjoining the coordinates of the entire complex $l$-torsion of $F$. Thus every point of $K_l$ is defined over $L$.

Fix a prime $p$ dividing $u$. By hypothesis $p>=11$, $p!=53$ and $p$ does not divide $l$. The field $K$ is unramified at $p$ since the roots of unity of order prime to $p$ lie in unramified extensions of $QQ_p$. The same is true of $L$, for the following reasons.

+ The element $c$ is integral at every prime over $p$, by $f(c)=0$. Equation (13) and $f(1)=-1$ show that the reduction satisfies the same smoothness test as in §18. Thus (11) gives good reduction there.
+ At good reduction the torsion of order prime to the residue characteristic is unramified. Indeed reduction is injective on this torsion and inertia fixes the reduction of each point. See #web("https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=217")[Silverman, _The Arithmetic of Elliptic Curves_, VII.4.1 and VII.7].

#lemma(8,"Short relations",[
  Any at most seven distinct $u$th roots of unity are linearly independent over $L$.
])

For $u=1$ the result holds trivially. Otherwise write $u=p^e b$ with $p$ not dividing $b$. Over $L(zeta_b)$ the minimal polynomial of $zeta_(p^e)$ is still $Phi_(p^e)$, since $Phi_(p^e)(X+1)$ is Eisenstein at a prime over $p$ by unramifiedness.

#pagebreak()
= 21. Reading the chord equation

To finish Lemma 8, write the relation as a polynomial of degree less than $p^e$ in $zeta_(p^e)$, with coefficients sums of scalar multiples of $b$th roots. The coefficients in each residue class modulo $p^(e-1)$ must be equal, since
$ Phi_(p^e) (X)=sum_(j=0)^(p-1) X^(j p^(e-1)). $
Every class has a missing term since $7<p$. Thus all coefficients vanish. Within a coefficient the $b$th roots are distinct, so induction on the number of prime divisors proves the assertion. #ending

In fact a primitive $d$th root, $1<d divides u$, has degree at least ten over $L$, by the same prime-power argument. A point of $H_m without H_9$ in (12) has parameter $t=-xi zeta_u^w$ with $xi in mu_9$ and $w!=0$ modulo $u$, since $m=9u$ and $gcd(9,u)=1$. Its parameter therefore has degree at least ten over $L$. It cannot lie on a line over $L$, since a line gives a nonzero polynomial of degree at most three in $t$. In particular two distinct points of $K_l$ cannot be collinear with such a point.

Now let two different points of $H_m without H_9$ have parameters $t_1,t_2$. Put $t_3=-1/(t_1 t_2)$, which again parametrizes a point of $H_m$. Comparing coefficients of $product_(j=1)^3 (t-t_j)$ gives the chord equation in coordinates (12),
$ W-(t_1+t_2+t_3)V-(t_1^(-1)+t_2^(-1)+t_3^(-1))U=0 . #eq(15) $
This remains true if $t_3$ repeats an endpoint.

#pagebreak()
= 22. No additional lines with three marks

Suppose a point of $K_l without H_9$ lies on (15). If the third parameter corresponds to a common point, the chord is a line over $L$, a contradiction. Otherwise write
$ t_j=-xi_j zeta_u^(w_j), quad xi_j in mu_9, quad w_j!=0 mod u. $
Then $w_1+w_2+w_3=0$ modulo $u$. No two of the three exponents are opposite, and none is its own negative, since $u$ is odd. At least one occurs just once, since $u$ is prime to three.

Substitute the coordinates in $L$ of the alleged point into (15). The resulting relation is supported on at most seven roots of unity, with exponents
$ 0, quad plus.minus w_1, quad plus.minus w_2, quad plus.minus w_3. $
By Lemma 8 the constant coefficient $W$ vanishes. A singleton exponent and its negative then force $V=U=0$ as well, which is impossible.

Thus no collinear triple uses both a point exclusive to the first group and a point exclusive to the second. Four collinear points would have to contain both kinds, by Bézout. We can now pass to any common affine chart. Every rich pair has a unique completion.

Both groups contain exactly three points killed by three. We have counted the triples of $H_9$ twice, and (1) counts $9^2-3 dot 9+6=60$ of these. Hence
$ R(P)=m^2-3m+6+l^2-3l+6-60, $
which gives (10) since $n=m+l-9$. Other cubics meet the two components at most eighteen times in total. This proves all assertions of Theorem 6. #ending

#pagebreak()
= 23. Tuning the sizes

Put $d=m-x n=9y u-12x v+9x$. For $m=x n+d$ and $l=y n+9-d$, (10) gives the identity
$ R(P)-delta n^2=2(x-y)(d-D(x))n+d^2+(9-d)^2-75. #eq(16) $
We need to approach $D(x)$ from above with the coprimality in §16. We give the short approximation argument to account for this constraint.

#lemma(9,"Primitive approximation",[
  For any irrational $alpha>0$ and positive integer $J$, every open subinterval of $(-infinity,0)$ contains $alpha u-v$ for arbitrarily large positive $u,v$ with $gcd(u,v)=1$ and $u equiv 1 mod J$.
])

Use two consecutive continued fraction convergents, and denote their denominator-numerator vectors by $e,f$. These form an integral basis. For arbitrarily late choices the linear form $lambda(u,v)=alpha u-v$ is negative on $e$ and positive and smaller in magnitude on $f$. Both values tend to zero.

Take $e'=t e+f$, $2<=t<=J+1$, choosing $t$ so that the first coordinate of $e'$ is prime to $J$. For each prime dividing $J$ at most one residue is forbidden since $e,f$ form a basis, so the Chinese remainder theorem applies. We still have $lambda(e')<0$ tending to zero.

Take $(u,v)=N e'+e$ with $N$ in a positive arithmetic progression of step $J$ ensuring $u equiv 1 mod J$. These vectors are primitive because $e',e$ are a basis. For each late choice, the values of the form start arbitrarily close to zero if the initial representative is taken in $[1,J]$, and decrease to minus infinity with step magnitude tending to zero as the choices get later. Hence every desired interval is reached. #ending

#pagebreak()
= 24. Attaining the two lower limits

Use Lemma 9 with
$ alpha=(9y)/(12x), quad J=2 dot 3 dot 5 dot 7 dot 53. $
Here $alpha$ is irrational and positive. The target for $alpha u-v$ is $(D(x)-9x)/(12x)$, strictly negative since $D(x)<3/2$. For integers $i -> infinity$ choose successively
$ D(x)+1/i < d < D(x)+2/i, quad n>i^2. $
The conditions on $u,v$ imply those of Theorem 6.

Eventually $m>l$. The positive linear term in (16) dominates the bounded terms, so $R(P)>=delta n^2$ while $M-x n -> D(x)$. Also for the selection of all triples,
$ W-x n = m-3/2-x n+O(1/m) -> D(x)-3/2 . $
This proves the upper bounds in both theorems. #ending

#boxnote[
  #labelt[Range.] At $delta=2/3$, the additive lower limit is negative. At $delta=3/4$, $x=(1+1/sqrt(2))/2$ and it is strictly positive. Both statements concern fixed densities. The construction in §16 is valid independently of the irrationality condition.
]

For a rational $x$ the sizes of the two approximating groups may have a common divisor proportional to $n$. Also the values of $M-x n$ lie in a fixed lattice. The estimate (4) and the progression argument of §23 therefore require further work to determine the exact lower limit at such parameters.
