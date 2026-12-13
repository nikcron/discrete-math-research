#set document(title:"Polynomial partitions for finite correspondences",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[FINITE CORRESPONDENCES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let wal="https://arxiv.org/pdf/1811.07865"
#let ty="https://arxiv.org/abs/2407.20221"
#let ts="https://arxiv.org/pdf/2611.31550#page=27"
#format[Polynomial partitions for \ finite correspondences]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Partition any $n$ points of real $D$-space into $O(n/m)$ blocks of size at most $m$. We can do so in such a way that *every* semialgebraic relation of bounded complexity with finite fibers in both directions meets just $O(n/m)$ ordered pairs of blocks. There is no exceptional set.
]
#fig(142pt,{
  for i in range(9){
    for j in range(9){
      let on=(j==calc.rem(2*i+1,9)) or (j==calc.rem(2*i+2,9))
      place(top+left,dx:25pt+14pt*i,dy:6pt+14pt*j,rect(width:12pt,height:12pt,fill:if on {accent} else {soft}))
    }
  }
},[#labelt[Linear cost.] A matching on the points can meet quadratically many block pairs for a poorly chosen partition. We construct a single partition before the family of maps is given. The picture shows a possible pattern of occupied pairs.])
== The application to collinear triples
In the inverse orchard problem, give the marks in two roles arbitrary distinct labels in a real space of fixed dimension. At each first mark the other two labels may obey a different finite correspondence. If a positive proportion of ordered collinear triples obey these rules, a common irreducible cubic contains all three marks of a positive proportion of them.

The proof uses polynomial evaluation ranks, an estimate of Walsh for connected components, and a partition by successively maximizing a cardinality minus a rank. The incidence argument at the end uses the previously verified four-cycle criterion.
#pagebreak()
= 1. The partition theorem
Fix $D>=1$, a finite $A subset.eq RR^D$ of size $n$ and $1<=m<=n$. For a partition $cal(B)$ of $A$ and a relation $W subset.eq A times A$, put
$ N_(cal(B))(W)=abs(setof((B,C) in cal(B)^2 : (B times C) inter W != emptyset)). $
Say a semialgebraic set has complexity at most $K$ when its membership is determined by the signs of at most $K$ polynomials of degree at most $K$. Their coefficients are arbitrary real numbers.

#theorem(1,[Simultaneous partition])[
There is a partition $cal(B)$ into $O_(D) (n/m)$ blocks of size at most $m$ such that
$ N_(cal(B))(Gamma inter (A times A)) = O_(D,K)(n/m) $
for every $K$ and every semialgebraic $Gamma subset.eq RR^D times RR^D$ of complexity at most $K$ whose two coordinate projections have finite fibers.
]
The partition depends only on the point set and the capacity. The fiber assumption concerns the ambient relation, since every relation on a finite sample automatically has finite fibers there. Neither the number of relations to be tested nor their coefficients enter the constants.

== Instances
The estimate applies to graphs of invertible affine maps, rational maps with finite fibers on semialgebraic domains, finite unions of such graphs, and correspondences with several outputs over a single input. All descriptions must stay within the complexity bound for the implied constant to be uniform. The identity relation gives a lower bound $ceil(n/m)$, so the order of magnitude is sharp.

To treat two point sets in different dimensions, pad unused coordinates with zeros, tag the two copies and apply the result to their disjoint union. Restrict the correspondence to the two tagged spaces. This costs just a bounded number of extra variables and equations.
#pagebreak()
= 2. A finite rank hypothesis
For a finite set $S subset.eq RR^D$ put
$ H_(S) (d) = dim setof(p|_S : p in RR[X_1,dots,X_D] quad "and" quad deg p<=d). $
Equivalently this is the rank of the matrix with one row per point and one column for each monomial of total degree at most $d$. For a set of pairs use all $2D$ coordinates. Let $pi_1, pi_2$ denote the two projections to $D$ coordinates.

#theorem(2,[Rank version])[
The partition of Theorem 1 can be taken to satisfy
$ N_(cal(B))(W)<= C_D K n/m #eqn(1) $
for every relation $W subset.eq A times A$ with
$ H_(U) (d)<= K H_(pi_i U)(d) quad (U subset.eq W, d>=1, i=1,2). #eqn(2) $
Here $C_D$ is absolute for fixed $D$. One may take any real $K>=1$.
]
This statement needs no ambient equation or extension of the finite relation. Theorem 1 follows once we check (2) with a constant depending only on the description complexity and dimension. We will do this in §11.

== How the rank is used
Equip each block with an integer scale $d$. Among marks of scale at most $d$ the block is determined by polynomial signs of combined degree $O_(D) (d)$. For pairs of scales $a<=d$ we can therefore read both blocks at cost $O_(D) (d)$. The sign estimate in §3 bounds the number of possibilities by the evaluation rank at this scale. Condition (2) lets us charge that rank to just the endpoint of scale $d$.

#boxnote[
The essential requirement on the partition is that the sum of those ranks over all scales be $O_(D) (n/m)$. A bound of this order at each scale separately would lose a logarithmic factor.
]
#pagebreak()
= 3. Sign patterns on a finite sample
We first record a degree comparison. For $b>=a>=1$ and any finite sample or complex algebraic set $S$ in $D$ coordinates,
$ H_(S) (b)<= c_D (b/a)^D H_(S) (a). #eqn(3) $
For a complex set take restrictions of complex polynomials. To see the estimate, divide every monomial exponent by $q=floor(a/D)+1$, with remainder. The remainder monomial has degree at most $a$. There are at most $(1+floor(b/q))^D$ quotient vectors. Each fixed quotient contributes a monomial multiple of a space of dimension at most $H_(S) (a)$.

#lemma(3,[Sign patterns])[
Let $p_1,dots,p_s$ be real polynomials of total degree sum at most $d$, where $d>=1$. On a finite $S subset.eq RR^D$ they realize $O_(D) (H_(S) (d))$ different sign vectors, allowing zero signs.
]
Drop constant tests and replace each remaining $p_i$ by $p_i plus.minus epsilon$ with $epsilon>0$ smaller than every nonzero absolute value in the sample. Choose any positive $epsilon$ if all are zero. The new strict signs determine the old signs. Their product polynomial $P$ has degree at most $2d$ and has no zero on $S$. Use $P=1$ if no tests remain. Distinct sign vectors require different connected components of $RR^D without Z(P)$.

Let $V$ be the common complex zero set of all polynomials of degree at most $d$ vanishing on $S$. Only finitely many equations are needed, by taking a vector space basis. The rank on $S$ does not change upon extending scalars. At degree $d$ the vanishing spaces of $S$ and $V$ are identical. In particular
$ H_(V) (d)=H_(S) (d). #eqn(4) $

#boxnote[
The reason to replace $S$ by $V$ is that the cost of counting the connected components hit by $V$ can be read from its degree and dimension. The relation (4) converts the answer back to finite linear algebra.
]
#pagebreak()
= 4. Two estimates over varieties
For each $r$ group together the irreducible components of $V$ of complex dimension $r$ and call their union $V_r$. Omit empty unions. Use the degree of the projective closure on each irreducible component and add over components.

== Controlling the degree
The set $V_r$ is pure of dimension $r$. Every component of it is also a component of a common zero set of polynomials of degree at most $d$, namely $V$. Hence its degree of partial definition, in #web(wal+"#page=9")[Walsh’s Definition 2.4], is at most $d$. The Chardin–Philippon bound as given in #web(wal+"#page=9")[Walsh’s Theorem 2.6] gives
$ d^r deg V_r <= C_D H_(V_r)(2D d) <= C'_D H_(S) (d). #eqn(5) $
The second inequality uses (3), $V_r subset.eq V$ and (4). In full dimension the bound also follows directly by counting monomials in the ambient space.

== Controlling the components
By #web(wal+"#page=5")[Walsh’s Theorem 1.5], an irreducible complex variety $X$ of dimension $r$ meets at most
$ O_(D) (deg X dot (2d)^r) $
connected components of $RR^D without Z(P)$ at its real points, for nonconstant $P$ of degree at most $2d$. If $P$ is constant the sign bound is immediate. Apply the estimate to each component of $V_r$, sum over the components and use (5). Then sum over $0<=r<=D$. Since $S subset.eq V$, this proves Lemma 3. #ending

#boxnote[
In particular, the number of sign patterns on a special sample can be much smaller than the ambient bound of order $d^D$. We will apply Lemma 3 to ordered pairs in dimension $2D$. Only the sum of the test degrees enters the estimate.
]
#pagebreak()
= 5. Growth in the absence of a coloop
Call $x in S$ a *coloop at degree* $d$ if deleting $x$ lowers $H_(S) (d)$. Equivalently a polynomial of degree at most $d$ is nonzero at $x$ and vanishes on the rest of $S$.

#lemma(4,[Rank growth])[
If $d>=1$ and $S$ has no coloop at degree $2d$, then
$ H_(S) (d) <= 3/4 H_(S) (2d). #eqn(6) $
]
Write $v_x$ for the column of monomial values through degree $d$ at $x$. Distinct columns are pairwise independent, by the constant and linear coordinates. The rank of the tensors $v_x ⊗ v_x$ is $H_(S) (2d)$, since their coordinates are exactly the monomials through degree $2d$ with some repetitions.

Start with no points used. At each step take a minimal dependent family of remaining tensors modulo the span of the used tensors. Such a family exists whenever any points remain. Every unused tensor was in the span of the others initially, and this remains true after taking the quotient. A single tensor that becomes zero counts as a dependent family. Add the entire chosen family to the used points.

== The rank increments
Suppose we add $h$ points. The rank of the tensors increases by $h-1$. Write $U$ for the span of the old columns $v_x$ and $w_x$ for the image of a new column modulo $U$. The increment of the column rank is $r=dim "span" setof(w_x)$ over the new points. A minimal dependence has all coefficients $c_x$ nonzero. Its projection to the two quotient factors gives
$ sum_x c_x w_x ⊗ w_x=0. #eqn(7) $
In coordinates, the row space of the matrix with these $h$ columns is totally isotropic for the nonsingular diagonal bilinear form with diagonal entries $c_x$. It has dimension $r$ and lies in its orthogonal complement of dimension $h-r$. Thus $2r<=h$.
#pagebreak()
= 6. The dense subsets at each degree
For $h>=3$ we have $h-1>=2h/3>=4r/3$. For $h=1,2$ project just the *first* tensor factor in the original dependence to the quotient. This gives
$ sum_x c_x w_x ⊗ v_x=0. $
The one or two original columns $v_x$ are independent, so each $w_x=0$. Thus $h-1>=4r/3$ in every case. Summing the increments proves Lemma 4. #ending

== A nested family
Fix a real parameter $b>1$. For each dyadic integer $d=1,2,4,dots$ let $C_d$ be the inclusion-largest maximizer over subsets $U subset.eq A$ of
$ abs(U)-b H_(U) (d). #eqn(8) $
Such a set exists. The rank function is submodular by the dimension formula for the sum of two spans. Hence a union of maximizers of (8) is again a maximizer.

The sets $C_d$ decrease with $d$. For a direct proof put $B=C_d$, $T=C_(2d)$ and write
$ Delta_(j) (X,Y)=H_(X union Y)(j)-H_(X) (j). $
This is the dimension of the restrictions to $Y$ of degree at most $j$ polynomials vanishing on $X$. Thus it increases weakly with $j$ and decreases weakly as $X$ grows. Compare $T$ with $B inter T$ at degree $2d$ and $B$ with $B union T$ at degree $d$ to obtain
$ b Delta_(2d)(B inter T,T) <= abs(T without B) <= b Delta_(d) (B,T). $
Monotonicity forces equality. The union is another maximizer at degree $d$, so $T subset.eq B$. Finally $C_d$ is empty for large $d$, since on a finite set a sufficiently high degree interpolates arbitrary values. One can take products of affine forms separating one point from each of the others.
#pagebreak()
= 7. A summable rank estimate
Set $S_1=A without C_1$, $S_(2d)=C_d without C_(2d)$ and $h_d=H_(C_d)(d)$. These disjoint sets $S_d$ partition $A$. We need three properties.

#labelt[First.] For every $U subset.eq S_d$,
$ abs(U)<= b H_(U) (d). #eqn(9) $
Indeed adjoining $U$ to $C_d$ cannot increase (8) and the rank increment is at most $H_(U) (d)$.

#labelt[Second.] Membership in $C_d$ among the marks is given by the vanishing of one polynomial of degree at most $d$. Each point outside $C_d$ increases its rank when adjoined, since otherwise it would strictly increase (8). Thus for every such point there is a polynomial vanishing on $C_d$ and nonzero there. A generic linear combination of these polynomials works at all outside points simultaneously. If $C_d=A$ use the zero polynomial.

#labelt[Third.] The total rank is bounded by
$ sum_d H_(S_d)(d)=O_(D) (1+n/b). #eqn(10) $
To prove this, no $C_d$ has a coloop at degree $d$. Removing a coloop would improve (8) by $b-1>0$. Comparing $C_d$ to $C_(2d)$ in (8) and applying Lemma 4 gives
$ h_d <= abs(S_(2d))/b + H_(C_(2d))(d) <= abs(S_(2d))/b+ 3/4 h_(2d). $
Sum over all dyadic degrees to get $sum_d h_d<=4n/b$. Now $H_(S_(2d))(2d)<= H_(C_d)(2d)<=O_(D) (h_d)$ by (3), and $H_(S_1)(1)<=D+1$. This proves (10).

#boxnote[
The estimate assigns a degree to each part of the sample. In particular we need no single degree at which the whole set behaves as if it were of one fixed dimension.
]
#pagebreak()
= 8. Bisecting with controlled losses
Choose a small $epsilon>0$ depending only on $D$. Assume for now that $m$ exceeds a sufficiently large constant. Take $b=eta m$ with fixed $eta>0$ small enough in terms of $D,epsilon$ that the estimates below hold, and $m$ large enough to have $b>1$.

Work on one $S_d$ of size $N>m$. Take $l=ceil(log_(2) (N/m))$. At step $j=0,dots,l-1$ bisect the $s=2^j$ strict sign classes produced so far, discarding points on the new zero set. Use one polynomial of degree at most
$ t_j=ceil(d (2^j / 2^l)^(1/(2D))). #eqn(11) $
Require the points $U$ on this zero set in $S_d$ to satisfy $H_(U) (t_j)<=s$.

== Why the extra requirement is available
If the polynomial space has dimension at least $s+1$, take a generic $(s+1)$-dimensional subspace. The restrictions of any $s+1$ originally independent point evaluations to this subspace remain independent. For each such choice of points the failure is a proper determinantal condition on an ordered basis, and there are only finitely many choices. Thus a nonzero polynomial in this subspace has the required zero set property. Apply the finite polynomial ham sandwich theorem in the subspace. Its standard Borsuk–Ulam argument is given in §6 of _One equation per center_.

If the dimension is smaller, the zero polynomial has the required property and removes the remaining marks at this step. The same loss bound below applies. Constant zero tests can always be recorded without degree cost.

#boxnote[
A discarded point has zero sign at some step. Surviving points have only strict signs. Every final strict class contains at most $N/2^l<=m$ points. For $0<N<=m$ take the whole level as one block with no cuts or losses.
]
#pagebreak()
= 9. Handling all the discarded points
By (9), (3) and (11), the number lost at step $j$ is at most
$ abs(U) <= b H_(U) (d) <= c_D b (d/t_j)^D 2^j <= c_D b 2^((l+j)/2). $
The sum over $j$ is at most $c'_D b 2^l <= 2 c'_D eta N$. Choose $eta$ so this is at most $epsilon N$. The total degree of the cuts is $O_(D) (d)$, since the unrounded terms form a geometric sequence of that sum and
$ 2^l <= 2N/m <= 2 eta H_(S_d)(d) = O_(D) (d^D). $
Thus the $l$ ceiling errors also cost $O_(D) (d)$. Including the membership tests of §7, the total degree used through any dyadic level $d$ is still $O_(D) (d)$.

== Repeating on the remainder
Set $epsilon=2^(-(D+2))$. Start at round $j=0$ with $A_0=A$. At each round run §§6–8 with $A_j$ as the set, keep all strict classes as final blocks, and let $A_(j+1)$ consist of the discarded points. Then $n_j=abs(A_j)<=epsilon^j n$. If $0<n_j<=m$, put all the remaining points into one block at level 1 and stop. An empty set ends the process immediately.

Let $B_(j,d)$ be the set of points assigned a final block in round $j$ at level $d$. Give those blocks *scale*
$ e=2^j d. #eqn(12) $
Let $P_e$ be the set of all points of scale $e$. For $n_j>m$, (10) and (3) give
$ sum_d H_(B_(j,d))(2^j d) <= C_D 2^(j D) n_j / m. $
This sums to $O_(D) (n/m)$ over $j$. For a final round of size at most $m$, the degree-one rank is at most $D+1$, and $2^(j D)=O_(D) (n/m)$ since $n_(j-1)>m$ when $j>=1$. By subadditivity over unions,
$ sum_e H_(P_e)(e)= O_(D) (n/m). #eqn(13) $
#pagebreak()
= 10. Reading the labels
Fix a scale $E$. Use in round $j$ only the membership and bisection polynomials of levels $d<=E/2^j$. The sum of their degrees over *all* rounds is at most $C_D sum_j E/2^j=O_(D) (E)$.

#lemma(5,[Separation])[
Among marks of scale at most $E$, the signs of these polynomials determine the final block.
]
Suppose two marks of scale at most $E$ lie in different blocks. Look at the first round in which at least one of them was assigned its block. Both were present in that round. Let $d$ be the level of a mark assigned there. It has $2^j d<=E$. If the other mark had a different level in that round, membership in $C_d$ or, when $d>1$, in $C_(d/2)$ distinguishes them by nesting. If it had the same level, it either failed a strict sign test or received a different strict sign vector there. This also distinguishes them. A final single block needs no test. #ending

== Counting block pairs
Orient the accounting for a relation $W$ satisfying (2) according to which endpoint has larger scale. Break ties in favor of the first endpoint. For fixed $e$ and side $i$ let $U$ be the pairs charged to side $i$ at scale $e$. Both labels are determined by signs of total degree $O_(D) (e)$ on $U$, using Lemma 5 in each coordinate block. By Lemma 3, (3) and (2) these pairs occupy at most
$ C_D H_(U) (e) <= C_D K H_(pi_i U)(e) <= C_D K H_(P_e)(e) $
block pairs. Sum over both sides and use (13).

To bound the number of blocks itself use the diagonal relation, which satisfies (2) with $K=1$. Finally, for all bounded $m$ omitted in §8 use singleton blocks. Condition (2) applied to a fiber, at a sufficiently high interpolation degree, bounds that fiber by $K$, so the singleton cost is at most $K n$. This proves Theorem 2. #ending
#pagebreak()
= 11. Finite semialgebraic fibers
We verify (2) for the relations of Theorem 1. Fix the projection onto the first coordinate block, writing the variables as $(x,y)$ with $x,y in RR^D$. Treat the other projection in exactly the same way.

For each coordinate $y_i$ project the relation to $(x,y_i)$. This projected relation has bounded description complexity in terms of $D,K$. Indeed use #web(ts)[Tarski–Seidenberg] with all original coefficients kept as extra real parameters, for each of the finitely many Boolean sign rules. Specializing the parameters after projection gives the asserted uniformity.

At each $(x,y)$ in the relation, some projected test polynomial in $(x,t)$, specialized at $x$, is a nonzero polynomial in $t$ vanishing at $y_i$. Otherwise all tests would have constant sign on a small interval around $y_i$, including the tests which vanish identically in $t$. This contradicts finiteness of the fiber.

== A rank calculation
Divide the given finite $U$ into a bounded number of pieces by choosing one such test for each coordinate and recording its actual degree after specialization. On each piece there are relations
$ a_(i) (x) y_i^(r_i) = sum_(j<r_i) a_(i j)(x) y_i^j, quad a_(i) (x)!=0, $
with $1<=r_i<=L$ and degrees of the coefficients at most $L$, for a fixed $L=L(D,K)$. Terms above the actual degree vanish throughout that piece.

On this piece multiply each evaluation through total degree $d$ by $(product_i a_(i) (x))^d$, which preserves rank. Reduce powers using the displayed relations. Each coordinate needs at most $d$ reductions on any branch of this expansion. The result is a sum of terms
$ q(x) product_i y_i^(e_i), quad 0<=e_i<r_i, quad deg q<=(1+D L)d. $
For each exponent vector these terms have rank at most $H_(pi_1 U)((1+D L)d)$. Sum over the boundedly many vectors and pieces and use (3). This proves (2) with a constant depending only on $D,K$, completing the proof of Theorem 1. #ending
#pagebreak()
= 12. Arbitrary labels in the orchard
Return to $n$ planar marks $A$ with at most $k$ on a line. Let $T$ consist of at least $delta n^2$ selected ordered triples $(x,y,z)$ of distinct collinear marks. Give $y$ and $z$ arbitrary labels
$ u(y) in RR^D, quad v(z) in RR^D. $
The assignments are fixed across all records. First assume they are injective in each role.

#theorem(6,[A different correspondence at each center])[
For each $x$ suppose that the pairs $(u(y),v(z))$ in its records belong to a semialgebraic correspondence $Gamma_x$ of complexity at most $K$ with finite fibers both ways.

For fixed $k, delta, D, K$ and all sufficiently large $n$, there exists a single irreducible cubic curve over the reals containing all three marks of at least $c n^2$ of the selected triples. The constant $c>0$ depends only on the four fixed parameters.
]
#fig(142pt,{
  for i in range(5){
    let u=15pt+27pt*i
    let j=calc.rem(2*i+1,5)
    let w=15pt+27pt*j
    seg(26pt,u,155pt,w,c:slate,th:1.9pt)
    spot(26pt,u,[],c:accent)
    spot(155pt,w,[],c:col)
  }
  place(top+left,dx:1pt,dy:54pt,text(size:12pt,fill:accent)[$u$])
  place(top+left,dx:169pt,dy:54pt,text(size:12pt,fill:col)[$v$])
},[#labelt[The labels live in another space.] Colors here denote the two roles. The correspondence can change with $x$. Neither assignment has to be described by a formula in the original coordinates.])

The same conclusion holds when the relation consisting of the observed label pairs at each center satisfies the finite rank condition (2) with common constant $K$. This is a more general statement since §11 applies to any subset of an ambient finite correspondence.
#pagebreak()
= 13. From blocks to a common cubic
Choose $m$ large but fixed. Take the tagged union of the two label sets, with at most $2n$ elements. Apply Theorem 2 or Theorem 1 with capacity $m$. Adding the constant tags to the two coordinate blocks of the pairs does not change any of the ranks in (2). Write $f(y),g(z)$ for the resulting block numbers. Each has at most $m$ preimages in its own role.

There are $O_(D) (n/m)$ block numbers and, for each fixed $x$, at most $O_(D,K)(n/m)$ pairs of blocks occur. Thus the records have at most
$ J n^2/m quad "distinct keys" quad (x,f(y),g(z)), $
for a fixed $J$ independent of $m,n$. The criterion in §§3–4 of _One equation per center_ now applies. Choose $m$ sufficiently large in terms of $k,delta,J$ and then take $n$ sufficiently large. This gives the claimed irreducible cubic on complete records. #ending

#mapref("GreenPrivate.block_capture  ·  SharedPairs.lean")
== Bounded multiplicities
If each of $u,v$ has fibers of size at most $L$, color the marks within each fiber by distinct indices from $1$ to $L$. Keep a most common pair of indices among the records. The remaining labels are injective within each role and the density is at least $delta/L^2$. The same result follows with constants allowed to depend on $L$.

== An example
Choose real coordinates $u(y),v(z)$ of any fixed finite lengths. For each $x$ suppose $v(z)$ is obtained from $u(y)$ by a rational formula chosen for $x$, and conversely $u(y)$ from $v(z)$ by another such formula. Bound all degrees and require all denominators to be nonzero on the participating labels. The conjunction of the two formulas with these inequalities is a semialgebraic correspondence with at most one element in each fiber. A bounded list of alternatives also works.
#pagebreak()
= 14. Comparison with a radial equation
The rank result gives a short alternative proof of the theorem in _One equation per center_. We give the deduction because the equation can have exceptional fibers in both directions.

Assume $y=x+t(z-x)$ and $p_(x) (z,t)=0$ on $T$, with the bound $d$ of that note. Take the same leading coefficient tests $l_(x) (z)$ and $l_x^*(y)$ for the original polynomial and the reversed equation. The latter is obtained by substituting $z=x+s(y-x)$, $t=1/s$ and clearing the powers of $s$. Both leading coefficients are nonzero plane polynomials of degree at most $3d$.

== Exceptional records
If either failure accounts for a positive proportion of the records, some single nonzero polynomial of degree at most $3d$ vanishes at one endpoint of a positive proportion of a row. To use the first geometric input one needs these marks to appear frequently in the family as a whole. First pass to a dense core as in §2 of the earlier note. In this core, a row of positive linear size gives linearly many distinct endpoints. The core incidence condition and the factor theorem yield the desired cubic.

== All other records
Otherwise keep a positive proportion with both tests nonzero. For each $x$ consider the relation on the actual plane points $(y,z)$ given by
$ exists t!=0 : y=x+t(z-x), quad p_(x) (z,t)=0, quad l_(x) (z)l_x^*(y)!=0. $
This has bounded semialgebraic complexity by projection, uniformly in $x$ and the coefficients. For a given $z$ there are at most $d$ roots in $t$, each giving one $y$. For a given $y$ the reversed equation in $1/t$ bounds the number of $z$ by $3d$. Apply Theorem 6 with the identity labels.

This deduction uses the ambient results from §4. The Lean proof of the radial theorem instead controls exceptional real points on the partition curve directly by bivariate Bézout and an extremum argument.
#pagebreak()
= 15. What the obstruction excludes
Suppose a sequence of selected families at fixed line cap has $n$ tending to infinity and every irreducible cubic carries $o(n^2)$ complete records, uniformly over cubics. For fixed $D,K,L$, choose labels in dimension $D$ with multiplicities at most $L$, and at each $x$ choose a finite correspondence of complexity at most $K$. By Theorem 6 only $o(n^2)$ records can obey these choices. The estimate is uniform over all labels and all choices of the correspondences.

== Scalar labels
For example, take any two injections $u,v$ into $RR$. Allow at each $x$ any nonzero bivariate polynomial $P_x$ of bounded degree. The number of records satisfying
$ P_(x) (u(y),v(z))=0 $
is $o(n^2)$. Indeed for fixed $x$, only boundedly many first or second coordinates can give an identically zero specialization in the other variable. To see this take a nonzero coefficient in that variable. Its degree bounds the number of such coordinates. Remove the corresponding records, at a cost of $O_(k) (1)$ per exceptional label by the line cap and injectivity. On the remaining set remove the same vertical and horizontal lines from the ambient zero locus. Both fibers are now finite.

== Coordinatewise algebraicity
More generally, for each $x$ suppose that every coordinate of $v(z)$ satisfies a polynomial in that coordinate with coefficients polynomial in $u(y)$, and that each coordinate of $u(y)$ satisfies such a polynomial in the opposite direction. Require bounded degrees and require every specialized polynomial in one variable to be nonzero on the participating pairs. A bounded list of alternatives is allowed. Then only $o(n^2)$ records can satisfy all the conditions. Indeed include nonvanishing of at least one coefficient in each test, as in §11. This describes finite correspondences in both directions.

The result permits a different rule at each center, even one chosen after the entire finite configuration has been seen.
#pagebreak()
= 16. A field formulation
Here is a precise way to use the last consequence in algebraic arguments. Index samples by $i$ and use a sequence as in §15 with $abs(T_i)>=delta n_i^2$ for some fixed $delta>0$. Let $cal(U)$ be an ultrafilter on the disjoint union of the $T_i$ containing the complement of every set meeting $T_i$ in $o(n_i^2)$ records. These complements generate a proper filter by finite additivity and the lower density bound.

Take the ultrapower field of $RR$ on this index set. Write $K_x$ for the subfield of classes represented by real scalars depending only on the sample $i$ and first mark $x$. Inversion of a nonzero class can be taken arbitrarily on its zero coordinates. Let $U,V$ be the vectors in this field represented by the respective bounded-multiplicity labels of $y,z$.

#theorem(7,[Failure of mutual algebraicity])[
At least one coordinate of $V$ is transcendental over $K_(x) (U)$, or at least one coordinate of $U$ is transcendental over $K_(x) (V)$.
]
Otherwise clear denominators in a nontrivial equation for every coordinate. These are finitely many equations with coefficients in $K_x$, each having a coefficient nonzero after evaluation in the opposite vector. Choose representatives of the coefficients depending only on $i,x$. All equations and their nonvanishing conditions hold simultaneously on a set belonging to $cal(U)$. The coordinatewise conclusion in §15 says this set meets $T_i$ in $o(n_i^2)$ records, which is impossible. #ending

#boxnote[
Individual algebraic dependencies remain possible. For the original point labels, the two positions over a center determine the same line direction. It is the simultaneous determination up to finite ambiguity of the *whole* label in each direction that is excluded.
]
#pagebreak()
= 17. Choosing a direction at every center
We now apply Theorem 6 to a question about two centers sharing a neighbor. Keep the hypotheses of §15. We may include all permutations of the selected triples since this costs at most a factor of six in any count on a cubic. Denote the resulting set by $T^+$. In a record $(a,y,z)$ write $y=a+t(z-a)$. Think of $a$ as the center and $z$ as the terminal. The scalar $t$ is nonzero and the opposite choice of terminal gives $1/t$.

Fix a degree $d$. A *rule* consists of a scalar $v(z)$ for each terminal and a polynomial $p_(a) (z,u,t)$ of degree at most $d$ for each center. A record meets the rule when
$ p_(a) (z,v(z),t)=0, #eqn(14) $
and both specializations in a single variable, $u$ or $t$, are nonzero polynomials at the given values of the other variables. The rule imposes an equation in both directions between the extra label and the division parameter.

#lemma(8,[Two rules])[
Uniformly for any two rules of fixed degree, only $o(n^2)$ records can meet the first as $(a,y,z)$ and the second as $(a,z,y)$.
]
Use the labels $(z,v(z))$ and $(y,w(y))$, where $w$ is the scalar in the second rule. The relations (14) and its companion are semialgebraic of bounded complexity when combined with the ray equation, $t!=0$ and the nonvanishing conditions. Projection removes $t$. From $(z,v(z))$ there are only finitely many $t$ by (14). Each determines $y$ and $1/t$, and the second rule then allows only finitely many $w$. The reverse argument starts with $(y,w(y))$. The argument holds in the ambient label spaces with arbitrary last coordinates in place of the observed scalars.

We have obtained a finite correspondence at $a$ with injective labels in dimension three. Theorem 6 excludes positive density on any subsequence. #ending
#pagebreak()
= 18. Sparse choices without loss of records
For each first mark $a$ and each unordered pair of other marks occurring with it in $T^+$, we will choose one of the two marks as terminal. Denote the set of ordered records so chosen by $D_*$ and mark the arrow $a arrow.r z$ in the triple when $(a,y,z) in D_*$.

#lemma(9,[Simultaneous choice])[
One can make all the choices so that for *each* fixed $d$ every rule of degree at most $d$ meets only $o(n^2)$ records of $D_*$, uniformly over rules.
]
Start with an arbitrary choice on each pair at its center. For fixed $d$ and $eta>0$, whenever a rule of degree at most $d$ meets at least $eta n^2$ of the remaining initial choices, remove all those choices and reverse their terminal selections for the final output. Freeze each reversal. Continue until no such rule exists, and use the initial choices on what remains.

At most $k/eta$ reversals of batches are needed since $abs(T^+)<=k n^2$. No rule of degree at most $d$ hits $eta n^2$ of the unreversed choices. On each reversed batch a rule hits at most $o(n^2)$ records by Lemma 8, since all the original choices there met one fixed rule. Thus the bound on the final choices is at most $2 eta n^2$ for all sufficiently large $n$. Apply this with $d=j$, $eta=1/j$ and let $j$ grow in steps, increasing it only beyond the sufficient thresholds. This proves Lemma 9. #ending

#fig(117pt,{
  seg(19pt,60pt,162pt,60pt,c:slate)
  for (x,y) in ((19pt,[$a$]),(91pt,[$y$]),(162pt,[$z$])){
    spot(x,60pt,y,dy:-19pt)
  }
  seg(19pt,72pt,162pt,72pt,c:accent)
  seg(162pt,72pt,155pt,69pt,c:accent)
  seg(162pt,72pt,155pt,75pt,c:accent)
  seg(91pt,83pt,19pt,83pt,c:col)
  seg(19pt,83pt,26pt,80pt,c:col)
  seg(19pt,83pt,26pt,86pt,c:col)
  seg(162pt,94pt,19pt,94pt,c:blue)
  seg(19pt,94pt,26pt,91pt,c:blue)
  seg(19pt,94pt,26pt,97pt,c:blue)
},[#labelt[Three choices on one triple.] Every vertex sends one arrow. At most one of the three unordered pairs can receive no arrow in either direction. Here only the pair $y,z$ receives none.])
#pagebreak()
= 19. Common neighbors of two centers
Choose $(a,y,z) in D_*$ and $(b,w,z) in T^+$ with the same terminal $z$. Write
$ y=a+t(z-a), quad w=b+s(z-b). $
There are at most $k^2 n^3$ such pairs of records. A single bound on the degrees is the only uniformity needed in the following test.

#theorem(10,[Two centers])[
For each pair $(a,b)$ prescribe any nonzero polynomial $P_(a b)(z,t,s)$ of bounded degree in the four scalar variables. Then only $o(n^3)$ pairs as above satisfy
$ P_(a b)(z,t,s)=0. #eqn(15) $
The bound is uniform over these choices. Only the first of the two records needs the chosen arrow toward $z$.
]
For a center $a$, let $b_(d) (a)$ be the largest number of its records in $T^+$ on a nonzero polynomial of degree at most $d$ in $(z,t)$. Section 17 of _One equation per center_ gives
$ sum_(a in A) b_(d) (a) = o(n^2). $
Take $d$ at least the degree bound in (15). For fixed $a,b$, the polynomial in $s$ can specialize to zero only on the zeros of a particular nonzero coefficient polynomial in $(z,t)$. This costs at most $k b_(d) (a)$ pairs. The opposite specialization costs at most $k b_(d) (b)$. Summing gives $o(n^3)$.

For the other pairs fix $b$. At each $z$ enumerate the at most $k$ choices of $s$ from the records at $b$, filling missing entries arbitrarily. Each index of this enumeration defines one scalar label $v(z)$ on the whole sample. With $p_(a) (z,u,t)=P_(a b)(z,t,u)$ these are at most $k$ rules covering every remaining solution for this $b$. The specializations in (14) are valid by the exclusions just made. Lemma 9 costs $o(n^2)$ uniformly for this $b$. Summing over $b$ proves the theorem. #ending
#pagebreak()
= 20. Configurations on a graph
Fix a simple graph $H$ on $r$ vertices. Assign a planar mark to each vertex. For each edge choose a third mark witnessing a triple of $T^+$ with its two assigned endpoints. Fix an orientation of each edge to write its witness as $(1-t)x+t z$, using one scalar parameter per edge. There are $O_(H,k)(n^r)$ assignments with witnesses.

For this section assume the available vertex marks form a subset $A'$ on which every nonzero polynomial of bounded degree has $o(n)$ zeros uniformly. This condition is automatic in a dense core under the assumption of §15 by the earlier factor theorem. It is also enough to require that each mark used at a degree-zero step below be chosen in $A'$.

#theorem(11,[Removing vertices])[
Fix an order for removing the vertices of $H$, each with at most two neighbors still present. At each step with two neighbors, require that on at least one of the two edges a chosen arrow points from that neighbor to the vertex being removed, in its witnessing triple.

For assignments obeying these requirements, every nonzero real polynomial of bounded degree in the $2r+abs(E(H))$ vertex and edge parameters vanishes on only $o(n^r)$ assignments, uniformly in its coefficients.
]
Reverse any inconvenient edge orientations by replacing $t$ with $1-t$. This preserves nonvanishing as a polynomial and the degree bound. Expand the polynomial in the coordinates of the first vertex removed and the parameters on its remaining edges. Choose a coefficient which is a nonzero polynomial in the other variables. The assignments on which this coefficient vanishes contribute $o(n^r)$ by induction, with at most $k^2 n$ extensions per assignment. A nonzero constant on the empty pattern never vanishes.

On all other assignments the specialized polynomial is nonzero. We count the remaining choices of the first vertex by its degree at removal.
#pagebreak()
= 21. The three removal steps
#labelt[Degree zero.] For each remaining assignment the vertex lies on the zero set of a nonzero plane polynomial. There are $o(n)$ choices uniformly by the assumption on $A'$, so the total is $o(n^r)$.

#labelt[Degree one.] With the neighbor fixed as $a$, the number of choices including the witness is at most $b_(d) (a)$ for a fixed degree bound $d$. For each $a$ there are $O_(H,k)(n^(r-2))$ assignments of the remaining vertices and witnesses. Sum over $a$.

#labelt[Degree two.] Fix the two neighbors as $a,b$ and let $M(a,b)$ be the maximum in Theorem 10 over all nonzero test polynomials of degree at most $d$. Then $sum_(a,b) M(a,b)=o(n^3)$ since the tests can be prescribed separately. There are $O_(H,k)(n^(r-3))$ remaining assignments for each pair. The polynomial may vary even between these assignments. The bound $M(a,b)+M(b,a)$ suffices for all of them, allowing either required arrow. Summation gives $o(n^r)$ and ends the induction. #ending

#fig(142pt,{
  for (x,y,u,v) in ((25pt,20pt,76pt,55pt),(25pt,112pt,76pt,55pt),(76pt,55pt,147pt,20pt),(76pt,55pt,147pt,112pt)){
    seg(x,y,u,v,c:slate,th:1.55pt)
  }
  seg(25pt,20pt,76pt,55pt,c:accent,th:1.65pt)
  seg(76pt,55pt,72pt,47pt,c:accent,th:1.35pt)
  seg(76pt,55pt,67pt,54pt,c:accent,th:1.35pt)
  for (x,y) in ((25pt,20pt),(25pt,112pt),(76pt,55pt),(147pt,20pt),(147pt,112pt)){
    spot(x,y,[],c:blue)
  }
},[#labelt[Reading a configuration.] A vertex with more than two remaining neighbors can wait. Remove the two vertices on the right first. The central vertex then has two neighbors and the indicated arrow supplies Theorem 10.])

In particular a cycle of any fixed length needs just one edge with an arrow in one of the two directions. Delete the receiving vertex first. The remaining graph is a path. There are only boundedly many orders to consider, so it is enough that a suitable order exists separately for each assignment.
#pagebreak()
= 22. Consequences for a dense table
Assume now that $abs(T)>=delta n^2$ in §15. Take one triple per represented line and use three disjoint roles by random coloring. Pass to a dense core as in _One equation per center_. The support of this core satisfies the condition on $A'$ in §20, since any fixed positive proportion of its marks on a bounded-degree curve would force a positive proportion of complete cubic records.

On each of its triples read the three arrows of §18. There are at most eight possible choices by role. Keep a most common choice to get a subtable $T'$ of size $Omega(n^2)$. At least two of the three pairs of roles now have an arrow in a fixed direction throughout $T'$.

== Four-cycles and larger grids
For either such pair of roles the bipartite graph formed by the pairs in $T'$ has $Omega(n^4)$ ordered four-cycles, by Cauchy–Schwarz twice. Theorem 11 shows that only $o(n^4)$ satisfy any given nonzero bounded-degree polynomial in the twelve parameters of the four vertices and four witnesses. Each edge has a unique witness by our extraction.

For each fixed $s>=1$ the same conclusion holds on the scale $n^(s+2)$ for two centers in the sending role and $s$ common neighbors in the receiving role. Remove the common neighbors first. The number of assignments is $Omega(n^(s+2))$ by convexity applied to common neighbor counts. Coincident choices cost only $O(n^(s+1))$.

== Triangles using all three projections
Join the three pair projections of $T'$ into a single graph. Its records give $Omega(n^2)$ edge-disjoint triangles. By the #web("https://arxiv.org/pdf/1006.1300#page=1")[triangle removal lemma] it has $Omega(n^3)$ triangles. Every one uses all three pairs of roles. It therefore has a permitted removal order. Only $o(n^3)$ of these triangles obey any prescribed nonzero bounded-degree polynomial in the nine parameters of the three vertices and the three edge witnesses. The statements are uniform in the polynomial, and the same subtable works for all fixed degree bounds.
#pagebreak()
= 23. Inputs and scope
#labelt[Connected components and evaluation rank.] Miguel N. Walsh, #web(wal)[_The polynomial method over varieties_]. The estimate of §4 uses #web(wal+"#page=5")[Theorem 1.5] on the number of complementary components hit by a variety and the Chardin–Philippon lower bound on the Hilbert function as stated in #web(wal+"#page=9")[Theorem 2.6]. In applying the latter we grouped components by dimension, following the pure dimension convention on page 8. This matters when the equations defining the degree-$d$ closure give components of different dimensions.

#labelt[Partitioning.] The polynomial bisection argument is the polynomial method of Guth and Katz. For a finite planar presentation see #web("https://arxiv.org/pdf/1102.5391#page=6")[Kaplan, Matoušek and Sharir]. Related work on oblivious partitions is #web(ty)[Tidor and Yu, _Multilevel polynomial partitioning and semialgebraic hypergraphs_]. The cost considered here is the number of pairs of blocks meeting a finite correspondence. Our construction uses rank maximizers (8) and the repeated partition with increasing scales in §9.

#labelt[Projection.] For the real projection theorem used with coefficient parameters in §11 see Michel Coste, #web(ts)[_An Introduction to Semialgebraic Geometry_, Theorem 2.3 and Corollary 2.4].

#labelt[Orchard application.] See #web(green)[Ben Green’s Problem 69] and the companion note _One equation per center in the inverse orchard problem_. The counting input is #wiki("8cbcb6bf0f53857baae3")[GreenPrivate.block_capture]. Its full dependency chain and the earlier proofs it builds on are recorded in the accompanying files.

#boxnote[
The general partition and the applications here are written proofs. The earlier block criterion and the special theorem on private radial equations have separate Lean verifications. No claim is made here that every dense family admits labels with the finite correspondence property. That question would suffice for the unrestricted inverse orchard problem.
]
