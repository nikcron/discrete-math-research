#set document(title:"The distribution of the line-cap gap in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[THE LINE-CAP GAP]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let roundnote="Rounding.pdf"
#let nine="Nine-points.pdf"
#let refl="Reflected.pdf"
#let flec="Flecnodes.pdf"
#let thirt="Thirteen.pdf"
#let mu3=math.op("M")
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let card=math.op("card")
#let Pr=math.op("Pr")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[The distribution of the line-cap gap]
#v(6pt)
#text(fill:muted,size:11pt)[Sharp integer bounds for Green 69 · 13 December 2026]
#v(10pt)

Fix $1/2<x<1$ and require $delta n^2$ rich ordered pairs among $n$ points of the real plane, with $delta=x^2+(1-x)^2$. Let $m_(k) (n)$ be the largest number of points one can guarantee on a cubic when lines have at most $k$ points. How much does forbidding four collinear points improve the guarantee?

#boxnote[
  #labelt[The answer near one half.] For irrational $1/2<x<217/433$, the gap $m_(3) (n)-m_(4) (n)$ has a limiting distribution independent of $x$. Its support is every integer from 0 to 108. The median is 8, the mean is about 18.57 and the probability of a positive gap is about 90.76%. There is a closed formula for every probability.
]

In this range we give an integer rule for $m_(3) (n)$. Failures have density zero but occur infinitely often. For badly approximable $x$ their number up to $N$ has order $log N$. For rational $x$ in the same interval, including the upper endpoint, the rule holds for *all* sufficiently large $n$ and the gap is eventually periodic.

The proof uses an arithmetic classification of two closed cosets with nine shared marks and a uniform bound on the number of torsion points of one cubic on tangents of the other at torsion points. The resulting formula also determines the smallest possible largest count of selected triples on one irreducible cubic up to an additive constant.

#pagebreak()
= 1. Definitions

A rich ordered pair of distinct marks is a pair whose line contains another mark. For fixed $k>=3$ consider configurations of $n$ distinct points with line cap $k$ and at least $delta n^2$ rich ordered pairs. Define $m_(k) (n)$ to be the minimum over these configurations of the maximum number on any zero set of a nonzero polynomial of total degree at most three. This is the extremal quantity in #web(green)[Green’s problem 69]. All statements below also hold if the maximum uses only irreducible plane cubics of degree three.

One may instead require at least $delta n^2$ selected ordered triples of distinct collinear points and define the minimum over that class. All our claims for $m_(k) (n)$ hold under this convention too. At $k=3$ each rich ordered pair has exactly one completion, so the two classes coincide.

Write
$ y=1-x, quad delta=x^2+y^2, quad H=y/(2(x-y)), $
$ D=(3-18y)/(2(x-y))=3/2-12H, quad theta_n=x n+D. $
For each size use the integers
$ M=ceil(theta_n), quad L=n+9-M, quad e=M-theta_n in [0,1). $

Call $(m,l)$ allowed if at least one of the following holds, up to exchange.
#align(center)[#table(columns:2,align:center,inset:(x:17pt,y:3pt),stroke:0.4pt+slate,
  table.header([*First entry*],[*Second entry*]),
  [$9 divides m$],[$3 divides l$],
  [$10 divides m$],[$10 divides l$],
  [$10 divides m$],[$11 divides l$],
  [$m equiv 10 mod 20$],[$13 divides l$])]

Define $G_n$ as the first integer $i>=0$ such that $(M+i,L-i)$ is allowed. Set $C_n=M+G_n$. This is an elementary finite rule, with $0<=G_n<=108$ by §4.

#pagebreak()
= 2. Integer formulas

The range $H>=108$ is precisely $1/2<x<=217/433$. It concerns a fixed density, with no change of $x$ as the number of marks increases.

#theorem(1,"The integer rule",[
  Suppose $H>=108$. For each fixed $k>=4$ the two formulas are
  $ m_(k) (n)=M, quad m_(3) (n)=C_n. #eq(1) $

  + For rational $x$ both hold for every sufficiently large $n$. If $x=p/t$ is reduced, the gap has eventual period dividing $25740t$.
  + For irrational $x$ both hold on a set of natural density one. The second formula can fail at a sufficiently large size only with $m_(3) (n)=M-1$, the pair $(M-1,L+1)$ allowed and $0<theta_n-(M-1)<=c_x/n$.
  + For irrational $x$ the two formulas fail simultaneously at infinitely many sizes. If $x$ is badly approximable then the number of failures of the second formula up to $N$ is $Theta_(x) (log N)$. The number of failures of the first formula is $O_(x,k) (N^(1/3))$.
])

Here badly approximable means that $abs(x-p/t)>=c/t^2$ for all rational approximants with positive denominator, with some constant $c>0$. It includes the quadratic irrationals. Statements on distributions and numbers of exceptions ignore the finitely many small sizes for which a class might be empty.

For an example of a parameter in the stated range, take $x=1/2+sqrt(2)/2000$. Then $delta=1/2+1/1000000$ and $H>108$. The example is badly approximable.

We give the general distribution comparison for *all* irrational $x$ between one half and one in §14, and a count for selected triples in §§16–18.

#pagebreak()
= 3. The distribution

For an integer $j>=0$ write $rho_j$ for the proportion of pairs $(M,L)$ modulo $25740$ for which the first $j$ choices $(M+i,L-i)$, $0<=i<j$, all fail. Put $pi_j=rho_j-rho_(j+1)$. The short formula in §§11–12 computes these numbers without a large table.

#theorem(2,"The gap law",[
  Suppose $x$ is irrational and $H>=108$. For any fixed $k>=4$, the limiting proportion of sizes with $m_(3) (n)-m_(k) (n)=j$ is $pi_j$. Every $0<=j<=108$ occurs with positive limiting proportion. We have
  $ rho_1=29203/32175, quad rho_108=64/1533675, $
  $ sum_(j=1)^108 rho_j=85457278/4601025. #eq(2) $

  The limiting distribution of $m_(3) (n)-x n$ is the mixture of uniform measures on $[D+j,D+j+1]$ with weights $pi_j$. The lower and upper limits of this sequence are $D$ and $D+109$.
])

The mean gap in (2) is computed from its tail probabilities. The distributions here are empirical over positive integers in increasing initial intervals. These claims concern the limiting law. In particular a zero limiting mass alone would not exclude individual exceptions.

#boxnote[
  #labelt[Proof dependencies.] We use the stability result as in #web(roundnote+"#page=4")[Integer rounding, §§3–4], the explicit mixed-triple bound of #web(flec)[An explicit bound], and the criterion with its constructions in #web(thirt)[The order-thirteen grid]. Among the external inputs are the concurrent qualitative proof, #web(nt+"#page=48")[Thrubwell’s stability argument] and the #web(hly)[Han–Luo–Yu preprint] on uniform Mordell–Lang. This is a written proof. The indicated companion files distinguish the finite formal verifications from the geometric arguments.
]

#pagebreak()
= 4. Finding a construction

If $10 divides n+9$, any ten consecutive choices include a pair whose entries are both divisible by ten. Otherwise the conditions
$ 10 divides M+i, quad 11 divides L-i $
give one residue of $i$ modulo 110. Interchanging ten and eleven gives a different residue, since agreement would imply that $110 divides n+9$. Any 109 consecutive choices contain at least one. Thus $G_n<=108$.

By #web(thirt+"#page=2")[The order-thirteen grid, Theorem 1], each sufficiently large allowed pair $m,l$ is realized by cyclic groups on two smooth cubics sharing nine points, with no four marks on a line. Each group is closed under completion. The union has $n=m+l-9$ points and if $m>l,18$, its largest cubic size is $m$ by Bézout.

A group of size $m$ contributes at least $m^2-3m$ ordered triples of distinct collinear marks. Indeed among the $m^2$ zero sums, each equality of two positions accounts for at most $m$. The common triples of the two groups are counted twice. They use at most $9 dot 8=72$ ordered pairs, each with at most one completion. Thus the rich-pair count is at least
$ m^2+l^2-3n-99. $
Writing $z=m-x n$, the excess over the required count is at least
$ 2(x-y)(z-D)n+z^2+(9-z)^2-99. #eq(3) $

At $m=C_n$ we have $z=D+e+G_n in [D,D+109)$. For $H>=108$ this gives $z<=-1185$, so (3) is positive. We obtain $m_(3) (n)<=C_n$ for every sufficiently large $n$ in that range.

For any other fixed $H>0$ the same conclusion holds when $2(x-y)n e>=99$. In particular for irrational $x$ it holds on a set of density one by equidistribution.

#pagebreak()
= 5. The two large groups

Let $n->infinity$ and suppose the largest cubic size is at most $x n+O(1)$. Choose one completion per rich ordered pair in the original problem. By #web(roundnote+"#page=5")[Integer rounding, §§4–6], we may take subsequences and work with two distinct smooth or acnodal cubics $E,F$ carrying closed cosets $Z_E,Z_F$. These are finite translates $z+J$ with $3z in J$ using a real flex as zero.

For the marked set $P$ use
$ A=P ∩ Z_E, quad B=P ∩ Z_F, quad m=card A, quad l=card B, $
$ a=card Z_E, quad b=card Z_F, quad h=a-m, quad j=b-l, $
$ s=card(A ∩ B), quad r=card(P without (A ∪ B)), quad g=gcd(a,b). $
Here $h,j,r$ are bounded, $s<=9$, and
$ m=x n+d, quad l=y n+s-r-d, quad d=O(1). $
The same conclusions hold if only the largest square root of the number of selected triples captured by an irreducible cubic is bounded above by $x n+O(1)$.

By #web(flec+"#page=17")[An explicit bound, §16],
$ d-D>=H(2(9-s+r)+(x/y)h+j)-(1200g+O(1))/(2(x-y)n). #eq(4) $

For irrational $x$, $g=o(n)$, since otherwise the integers $a/g,b/g$ would stay bounded on a subsequence and their ratio would tend to $x/y$ irrational. For rational $x=p/t$ in lowest terms, set $q=t-p$. Then either $g<=abs(q a-p b)=O(1)$ or we have exact proportionality $a=p g$, $b=q g$.

In the latter case #web(flec+"#page=18")[Lemma 7 of that note] rules out $d<=D+H$ if $H>=5$. All bounded integer data can be fixed on a subsequence, including $t d$ for rational $x$.

#pagebreak()
= 6. The cost of an earlier integer

In this section take $H>=108$ and line cap three. Suppose a configuration as in §5 has $m<C_n$. Since $m$ is an integer,
$ d<=D+e+G_n-1<D+108. $
For irrational $x$ we have $H>108$, since the endpoint corresponds to a rational number. Equation (4) gives
$ s=9, quad r=h=j=0 #eq(5) $
eventually. For rational $x$ the last paragraph of §5 excludes exact proportionality, and the values of $e$ are bounded away from one. Again (4) forces (5).

Consequently $P$ consists of both full cosets, $l=n+9-m$ and the largest cubic size is exactly $m$, since all further irreducible curves of degree at most three meet the union in at most eighteen points. The same bound holds for every polynomial of degree at most three not containing $E$ or $F$. By #web(thirt+"#page=2")[the order criterion], $(m,l)$ is allowed. No $m$ in $[M,C_n)$ works by the definition of $G_n$.

For rational $x$ we have $m>=M$ eventually by (4) and discreteness. This contradiction proves the second formula of (1). The first follows from #web(flec+"#page=16")[An explicit bound, Theorem 6]. On replacing $n$ by $n+25740t$ both $M,L$ change by multiples of $25740$, proving periodicity.

For irrational $x$ we have $d>=D-o(1)$, so only $m=M-1$ could remain. By equidistribution this already gives (1) on a set of density one for cap three. The first formula is #web(roundnote+"#page=3")[Integer rounding, Theorem 2].

To sharpen the test to order $1/n$ even when $g$ is large, we prove that only boundedly many mixed triples can occur in (5).

#pagebreak()
= 7. A bound on tangents

#lemma(3,"Torsion points on tangents",[
  Suppose two distinct smooth or acnodal cubics $E,F$ have nine distinct smooth common points. The number of pairs of torsion points $P in E$, $W in F$ for which the tangent at $P$ contains $W$ is bounded by an absolute constant.
])

Work over $CC$. The equation is $(nabla E)(P) dot W=0$, where $E$ also denotes a defining form. Its bidegree on the smooth models is bounded by $(6,3)$. Therefore the uniform cover in #web(nine+"#page=9")[Nine shared points, §8] applies as there, using #web(hly)[Han, Luo and Yu, Theorem 1.1]. It suffices to rule out a coset curve in the equation.

Neither coordinate can be constant. A fixed line meets $F$ finitely, and a fixed point belongs to only finitely many tangents of $E$. The latter also follows by intersecting the cubic with the polar conic of the point, which cannot vanish identically since the cubic is irreducible in characteristic zero.

Both coordinate maps on a coset curve are then translates of isogenies. This requires both curves to be smooth or both acnodal. Indeed an algebraic homomorphism between a torus and an elliptic curve in either direction is trivial, by extension to the smooth projective models and completeness or Riemann–Hurwitz.

In the acnodal case the two maps from the parameter torus are powers times constants. As the parameter tends to zero and infinity, $W$ approaches the node of $F$ both times, whereas $P$ approaches the node of $E$ on the two different branches. Their distinct tangent lines must both contain the node of $F$. Thus the nodes agree, impossible since the nine shared smooth points exhaust the intersections.

#pagebreak()
= 8. The elliptic tangent calculation

In the smooth case let $u,v$ be the positive degrees of the maps $P,W$ from the parameter elliptic curve. The tangent line map has degree $6u$ with respect to a dual line, by the base-point-free quadratic partial derivatives on the cubic. Its third intersection with $E$ is $R=-2P$, of degree $4u$.

The cross product of $R,W$ gives this same line map, so its common zero divisor has degree
$ 12u+3v-6u=6u+3v. $
All coincidences occur at the nine common points and are simple by transversality and the fact that isogenies are unramified.

There is at most one parameter for each coincidence. Indeed a difference of two parameters with equal $R,W$ values fixes both maps by translation. For generic values the two points determine the line. There is only one possible point of tangency to $E$ on this line by Bézout. Hence the translation also fixes $P$, so is trivial since the parameter curve embeds as the coset in the product. We obtain $6u+3v<=9$, forcing $u=v=1$.

Now the cross product of $P,W$ has degree six before cancellation, already the degree of the line map. Thus the product of their hyperplane line bundles equals the square of the first bundle by the tangent description. These two degree-three bundles agree. Since the maps are embeddings by complete linear systems, $W=M P$ for a projectivity $M$.

As in #web(refl+"#page=8")[Reflected cubics, §7], $(nabla E)(z) dot M z$ vanishes on $E$ and therefore equals a scalar times its cubic equation. Exponentiating the matrix $M$ gives a one-parameter family of projectivities preserving $E$, by differentiation along the orbits. But the projective stabilizer is finite, since it permutes the nine flexes, which contain a projective frame. Thus $M$ is scalar, contrary to $E!=F$. This proves Lemma 3. #ending

#pagebreak()
= 9. Bounding the exceptional set

For cap three and $s=9,r=0$ in §5, even with bounded deletions, the number $U$ of ordered triples internal to neither $A$ nor $B$ is $O(1)$. To see this take two entries in $A$ and one in $B$ off $E$, after possible exchanges. The latter is off $E$ by closure and the intersection bound at a singularity.

The formal third point on $E$ cannot be a third distinct mark, by the line cap. If it is one of the first two, apply Lemma 3. Each tangent determines the other point on $E$. Otherwise it is a missing point of $Z_E$. Each such point lies off $F$ since all nine intersections are shared marks. Projection from it gives only a bounded number of torsion pairs on $E,F$ by #web(nine+"#page=10")[Nine shared points, Lemma 4], since the two degrees are two and three.

Applying this with (5), the term $1200g$ in (4) may be replaced by $O(1)$ by the same counting proof. Thus if $m=M-1$ in §6, then
$ 0<theta_n-(M-1)<=c_x/n . #eq(6) $
This specifies the possible failure of (1) at cap three. The constant may be taken uniform over the indicated sequences by contradiction.

If $x$ is badly approximable the fractional parts of $theta_n$ for $Y<=n<2Y$ have pairwise circular distances at least $c/Y$, by applying the approximation bound to their index differences. At most $O_(x) (1)$ of them meet (6). Summing over dyadic blocks gives the asserted $O_(x) (log N)$ upper bound in Theorem 1.

The next construction shows that the logarithm in this estimate cannot be removed, even though the gap rule is exact at density one.

#pagebreak()
= 10. Simultaneous failures

Take any irrational $x$ with $H>=1$, and a continued-fraction convergent $a/q$, with $q$ large. In particular $abs(x-a/q)<1/q^2$. Put
$ beta=(x+D)/10+q x. $
For some integer $0<=i<q$ the fractional part of $beta+i a/q$ lies in $[1/q,2/q)$, since these values form a translated grid with spacing $1/q$. Replacing $i a/q$ by $i x$ moves it by strictly less than $1/q$.

With $n=10(q+i)+1$, there is thus a multiple $m$ of ten with
$ 0<theta_n-m<30/q, quad n<20q. $
For large $q$ we have $m=M-1$, and $l=n+9-m$ is also divisible by ten. This pair is allowed.

Write $z=m-x n$. Then $z<D<=-10.5$, $x-y<=1/5$, and
$ 2(x-y)n(theta_n-m)<240, quad z^2+(9-z)^2-99>=391.5. $
Thus (3) is positive. For any fixed cap $k>=4$, #web(roundnote+"#page=3")[Integer rounding, Theorem 2] gives $m_(k) (n)>=theta_n-o(1)$, and hence at these sizes
$ m_(3) (n)=m_(k) (n)=M-1. #eq(7) $

This construction yields infinitely many sizes, even for the wider range $H>=1$. Taking every other convergent ensures disjoint size intervals, since consecutive applications of the denominator recurrence more than double the denominator. For badly approximable $x$, the ratio of successive denominators is bounded by comparing $c/q^2$ with the upper bound $1/(q q')$ for consecutive denominators $q,q'$. There are therefore at least a constant times $log N$ distinct examples up to $N$ for all large $N$.

Together with §9 this proves the sharp order of the number of failures at cap three for $H>=108$.

#pagebreak()
= 11. The two residue counts

For irrational $x$, the pair $(M,L)$ modulo $J=25740$ is uniform in the limit and independent in the limit of $e$, which is uniform on $[0,1]$. Indeed fix $n$ modulo $J$. Then $theta_n/J$ is equidistributed modulo one, by the finite geometric sum test along that arithmetic progression. Its interval of length $1/J$ specifies $M$ modulo $J$, and the reversed position in that interval gives $e$. Averaging over the progression classes proves the assertion since $M+L=n+9$.

We count the avoidance of all four rows for $j$ consecutive test positions. The first row depends only on residues modulo nine. The others depend only on residues modulo $2860=20 dot 11 dot 13$, coprime to nine. Thus
$ rho_j=a_j b_j $
where the two factors count avoidance of the respective tests.

Write $r_+=max(r,0)$. For the first row the answer is
$ a_j=2/3+((9-j)_+ + 2((3-j)_+ +(6-j)_+))/81. #eq(8) $
Indeed if $M+L$ is not divisible by three, this row never holds. Otherwise the allowed positions are $i equiv -M$ or $L$ modulo nine. For total zero modulo nine the positions coincide. For totals three or six the two cyclic distances are three and six. In a cyclic gap of distance $r$ between successive successes there are $(r-j)_+$ placements avoiding success at each of the $j$ tested positions. This gives (8) by averaging over the nine totals.

For the other rows write $u=-M mod 10$, $v=L mod 10$, taking residues from zero to nine. Only the shifts $i equiv u$ or $v$ modulo ten need to be tested. Let $n_u$ denote the number of shifts in the first $j$ with residue $u$.

#pagebreak()
= 12. The factor involving parity

If $u=v$ and $n_u>0$, there is an immediate success by the row $(10,10)$. There are $(10-j)_+$ diagonal choices with no such shift.

Take $u!=v$. Among the $n_u$ shifts having $10 divides M+i$, the row $(10,11)$ forbids $min(n_u,11)$ different values of $L$ modulo eleven if we want to avoid success. The progression has step ten, a unit modulo eleven.

For the last row, the shifts with $M+i equiv 10 mod 20$ alternate within this progression. Either parity of $(M+u)/10$ is equally likely. The mean number of such shifts is $n_u/2$. We need consider only $n_u<=10$ since otherwise the preceding test has already succeeded. These shifts have step twenty, a unit modulo thirteen, and hence exclude that many distinct residues of $L$ modulo thirteen.

Thus the probability of avoiding both tests in this orientation is
$ w(n_u), quad w(t)=(11-t)_+ /11 dot (26-t)_+ /26. $
For the other orientation the probability is $w(n_v)$. The two events use disjoint independent residues once $u,v$ are fixed. The first uses the remaining parity of $M$ modulo twenty and the residues of $L$ modulo eleven and thirteen. The second interchanges the roles.

Put $w_u=w(n_u)$. Adding the off-diagonal and diagonal cases gives
$ b_j=((sum_(u=0)^9 w_u)^2-sum_(u=0)^9 w_u^2+(10-j)_+)/100. #eq(9) $

Here $n_u=max(0,floor((j+9-u)/10))$. Equations (8)–(9) give the whole distribution by elementary rational arithmetic.

#boxnote[
  #labelt[Reproduction.] Run #lean("python3 -I check-law.py"). The #web("check-law.py")[calculation] verifies both formulas by separately enumerating distances to the next success on the two residue spaces. See the #web("law-check.log")[exact output] for all tail probabilities and masses.
]

#pagebreak()
= 13. Consequences of the distribution

For irrational $x$ with $H>=108$, (1) holds off a set of density zero and the gap equals $G_n$ there. Thus the limiting masses are $pi_j$ by §11. Equations (8)–(9) give the following values.

#align(center)[#table(columns:3,align:(right,right,right),inset:(x:14pt,y:3pt),stroke:0.4pt+slate,
  table.header([Threshold $j$],[Tail $rho_j$],[Approximation]),
  [1],[$29203/32175$],[0.907630],
  [5],[$343495/552123$],[0.622135],
  [8],[$382199/752895$],[0.507639],
  [9],[$1467199/3067350$],[0.478328],
  [20],[$34992/102245$],[0.342237],
  [50],[$11907/102245$],[0.116456],
  [100],[$192/102245$],[0.001878],
  [108],[$64/1533675$],[0.000042])]

The last positive tail can also be seen at once. For $j=108$ exactly two residue classes have only ten trials, the others having eleven. Thus $b_108=2w(10)^2/100$ and $a_108=2/3$. Every smaller gap occurs too, by starting later on a run of length 108. Summing the tails gives the mean in (2), and the tails at eight and nine give the median.

Since $m_(3) (n)-x n=D+e+G_n$ on a set of density one, the independence in §11 gives the asserted mixture. Its endpoints are limits along subsequences by positive mass in every one-sided neighborhood. Formula (3) and the general lower bound $m_(3) (n)>=theta_n-o(1)$ exclude any limits outside this interval. This proves Theorem 2. #ending

The sequence of gaps stays bounded for each fixed $x$, by the same upper and lower bounds. Thus even the empirical means and second moments converge to those of the displayed law.

#pagebreak()
= 14. Partial laws away from one half

Take *any* irrational $1/2<x<1$ and fix $k>=4$. Write $A_j$ for the sizes with $m_(3) (n)-m_(k) (n)>=j$, and use lower and upper natural densities. Put
$ b(t)=min(1,max(0,t)). $

#theorem(4,"A tail comparison",[
  For each integer $j>=1$ we have
  $ rho_j b(H-j+1) <= underline(d)(A_j) <= overline(d)(A_j) <= rho_j. $
  In particular the density equals $rho_j$ for every $j<=H$.
])

By §4 and #web(roundnote+"#page=3")[Integer rounding, Theorem 2], on a set of density one we have $m_(3) (n)<=C_n$ and $m_(k) (n)=M$. This gives the upper estimate.

Fix $epsilon>0$. Consider sizes with $G_n>=j$ and $e+j-1<=H-epsilon$. A configuration giving $m_(3) (n)<=M+j-1$ would have $d-D<=H-epsilon$, so the argument of §6 gives (5) for any such sequence. Then its maximum size on a cubic is $m$, necessarily at least $M$ off a density-zero set. This would give an allowed shift smaller than $j$. Thus the indicated sizes belong to $A_j$ up to density zero. Apply §11 and let $epsilon$ decrease to zero. #ending

For example at $delta=2/3$ we have $x=(1+1/sqrt(3))/2$ and $H=(sqrt(3)-1)/4$. The lower density of a positive gap is at least
$ 29203/32175 dot (sqrt(3)-1)/4 >0.166. $
For $H>=1$ the exact density of a positive gap already equals $29203/32175$, even if the full gap distribution is undetermined.

#pagebreak()
= 15. The other caps and bad approximation

We finish Theorem 1 by proving the $O(N^(1/3))$ upper bound on the number of exceptions at cap $k>=4$. This bound works throughout $1/2<x<1$ for badly approximable $x$.

By #web(roundnote+"#page=10")[Integer rounding, §9], $m_(k) (n)>M$ requires $theta_n$ to be within $O(1/n)$ of an integer. This costs $O(log N)$ sizes by §9. Suppose $m_(k) (n)<M$. Then §5 gives $d<D$, so by (4) and $g=o(n)$ the groups are full with nine shared marks and $m=m_(k) (n)$. Write
$ n+9=g t, quad m=g p, quad B=9x-D>0. $
The counting inequality gives
$ 0<g(t x-p)-B=theta_n-m<=c/t #eq(10) $
for a uniform constant, since all the integers in the error terms of (4) are now fixed.

Consider dyadic blocks $Y<=n<2Y$, $G<=g<2G$. We have $t$ comparable to $Y/G$ and $t x-p$ comparable to $1/G$ since $t->infinity$. Bad approximation implies $G=O(sqrt(Y))$.

+ For fixed $g$, (10) restricts $t x$ modulo one to an interval of length $O(1/Y)$. The values have circular spacing at least a constant times $G/Y$. Thus there are $O(1)$ possibilities for $t$ and $p$, or $O(G)$ cases in all.
+ For arbitrary $g$ in the block, $t x$ modulo one lies within $O(1/G)$ of zero. The same spacing gives $O(1+Y/G^2)$ pairs $t,p$. For each pair the interval for $g$ has length $O(G^2/Y)=O(1)$.

Summing the better of these bounds for dyadic $G$, splitting at $Y^(1/3)$, costs $O(Y^(1/3))$. The sum over $Y$ proves the assertion. #ending

#pagebreak()
= 16. The number of selected triples

Suppose again that $H>=108$ and the line cap is three. For every configuration with a selected family $cal(T)$ of at least $delta n^2$ ordered triples define
$ V=max_E card(cal(T) ∩ E^3), $
using irreducible plane cubics $E$ of degree three. Denote the minimum possible $V$ by $V_(3) (n)$ and write $W_(3) (n)=sqrt(V_(3) (n))$.

#theorem(5,"Determination up to a bounded error",[
  Write $mu=m_(3) (n)$ and $l_0=n+9-mu$. For *all* large sizes,
  $ V_(3) (n)=ceil(delta n^2)-l_0^2+3l_0+O_(x) (1). #eq(11) $
  Equivalently,
  $ W_(3) (n)=x n+D-3/2+y/x (mu-x n-D)+O_(x) (1/n). #eq(12) $
  The actual integer $mu$ is used here, including at the exceptional sizes in Theorem 1.
])

To prove the upper bound in (11), take the construction of §4 if $mu=C_n$. Otherwise use a minimizing configuration for $mu$. By §6 such a configuration consists of two full cosets with nine shared marks. Thus in either case their orders are $mu,l_0$.

At least $l_0^2-3l_0-O(1)$ available triples have an entry off the first cubic. Indeed use the second coset and discard the triples on the shared marks. The total off the first is $l_0^2+O(n)$ by §9, below the required count for large $n$. Select all of them and add just enough triples from the first cubic to reach $ceil(delta n^2)$.

The first cubic then has $x^2 n^2+O(n)$ selected triples. The second has at most $y^2 n^2+O(n)$, and each other irreducible cubic uses at most eighteen points. Thus the first gives the maximum, proving the upper bound.

#pagebreak()
= 17. The smaller cubic is complete

Take a minimizer of $V$ and apply §5, using the upper bound of Theorem 5 for the square root. The number of triples internal to $B$ is $l^2-(3+j)l+O(1)$ by #web(flec+"#page=17")[An explicit bound, §16]. Thus
$ V_(3) (n)>=delta n^2-l^2+(3+j)l-1200g-O(1). $
Combining with the upper bound gives
$ d+r+9-s+j/2 <= mu-x n+(600g)/(y n)+O(1/n). #eq(13) $

We first exclude exact proportionality in the rational case. In the notation of §5, if $a=p g$, $b=q g$, then $q>=216$, $g/n->1/t$ and
$ d<=D+109+600/q+o(1)<=D+112 $
eventually. But the argument of #web(flec+"#page=18")[An explicit bound, §17] then gives, for $Delta=p-q$,
$ 1200+2q >= 1200+224Delta >= 2q r+p h >= (2q+3)(-d). $
Here $2Delta H=q$, and $-d>=12H-113.5>1100$. This is impossible.

In all other cases $g=o(n)$, so (13) gives $m<=mu$ eventually by integrality. If $m<mu$, then $m<C_n$ and §6 gives two full cosets and maximum cubic size $m$. That contradicts the definition of $mu$ because at cap three the selected triples have distinct initial pairs.

Hence $m=mu$ and (13) gives
$ r=0, quad s=9, quad j=0. $
In particular the smaller group has no deletions. The bounded number of missing marks on the first cubic can be handled by the tangent and projection argument of §9.

#pagebreak()
= 18. Rigidity and the limiting count

By §9 only $O(1)$ triples are internal to neither $A$ nor $B$. Therefore
$ V_(3) (n)>=ceil(delta n^2)-l_0^2+3l_0-O(1). $
This proves (11). Taking the square root, using $mu=x n+O(1)$, gives
$ W_(3) (n)=x n+y/x (mu-x n-15/2)+O(1/n), $
which agrees with (12) by the definition of $D$. #ending

For irrational $x$ the limiting distribution of $W_(3) (n)-x n$ is therefore a mixture with the same weights $pi_i$ from Theorem 2. Component $i$ is uniform on the interval with left endpoint
$ D-3/2+(y/x)i $
and length $y/x$. At rational $x$ the same expression (12) has a periodic main term after subtracting $x n$.

The proof also gives a rigidity statement. Every minimizing configuration for $V$ has the form in §17. Since $d-D<=e+G_n<109$, equation (4) gives $h<=1$. For $H>=109$ one has $h=0$ eventually. These conclusions use $g=o(n)$ as shown in §17 and $H x/y=H+1/2$.

For an optimizer of the point count $m_(3) (n)$ the first marked size $m$ in §5 must again equal $mu$, by the same use of §6. The exclusion of exact proportionality in §17 still applies. By (4) we get $s=9$, $r=0$ and $h+j<=1$. When $H>=109$ there are no deletions, since for irrational $x$ we have strict inequality $H>109$ and for rational $x$ the values of $e$ stay away from one.

#boxnote[
  #labelt[The distinction between the two objectives.] In the point problem the minimizing set has at most one deletion, with either side left open by the estimate in the borderline range. For a minimum of the selected count, §17 confines every possible deletion to the larger group.
]

#pagebreak()
= 19. What is verified in Lean?

The #web("GapLaw.lean")[Lean development] treats the integer argument separately from the geometry.

+ #lean("GreenGap.exists_shift") proves that at most 108 increments suffice. The pair $(12,119)$ requires all 108, as verified in #lean("GreenGap.shift_sharp"). The theorem #lean("GreenGap.target_count") checks the numerical bound from (3).
+ #lean("GreenGap.Profile") gives the full finite input to the lower argument. It includes the number of captured marks, both complete orders with a common factor, the shared marks, the bounded edits and the two count estimates. For complete cosets with nine shared marks it assumes the order criterion and the bounded error used in §9.
+ #lean("GreenGap.gap_law") and #lean("GreenGap.rational_law") prove the comparison of any such value with $C_n$ for all sufficiently large $n$. The formal proof first excludes exact proportionality by bounding $g$ by the difference of the orders. The remaining small-factor conclusion uses a finite list of possible ratios when $g/n$ stays bounded below.
+ #lean("GreenGap.Proportional.height") and #lean("GreenGap.Proportional.near_half") give both numerical exclusions in #web(flec+"#page=18")[An explicit bound, §17].
+ #lean("GreenGap.frequent_earlier") proves the one-sided approximation and both divisibilities from §10 together with the numerical count. It uses Dirichlet approximation from Mathlib. The geometric realization is the separate reflected construction.
+ The final section checks the values of the closed formula, including the mean, the first and last tails, the median and all the strict inequalities between successive tails.

The interpretation of the profiles, the asymptotic and distribution arguments and the derivation of the residue probabilities remain written proofs. Run #lean("python3 -I verify-law.py PATH") from the directory of the note, giving the pinned Formal Conjectures checkout as #lean("PATH"). The #web("law-audit.log")[audit] records the assumptions, checks on 57 declarations and a separate kernel replay.
