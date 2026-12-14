#set document(title:"Seventeen exceptional fractions in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[EXCEPTIONAL FRACTIONS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let mix="Sharp-mixing.pdf"
#let roundnote="Rounding.pdf"
#let flec="Flecnodes.pdf"
#let nine="Nine-points.pdf"
#let circ="Circle-grids.pdf"
#let cap="Cap-three.pdf"
#let grid="Grid-pencils.pdf"
#let six="Six-lines.pdf"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let gao="https://link.springer.com/article/10.1007/s00222-026-01443-3"
#let ray="https://assets.cambridge.org/97811074/62496/excerpt/9781107462496_excerpt.pdf#page=2"
#let hesse="https://arxiv.org/pdf/math/0611590#page=3"
#let card=math.op("card")
#format[Seventeen exceptional fractions \ in Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[A classification at line cap six and above · 14 December 2026]
#v(8pt)

Let $m_(k) (n)$ be the smallest possible maximum number of marks on one cubic for $n$ real planar marks with at most $k$ on a line and at least $delta n^2$ rich ordered pairs. A pair of different marks is rich if their line contains a third mark. Take
$ x=p/(p+q), quad delta=x^2+(1-x)^2, quad D=3/2-(6q)/(p-q), $
where $p>q>=1$ are coprime integers.

#boxnote[
For each fixed $k>=6$, the formula
$ m_(k) (n)=ceil(x n+D) $
holds for all sufficiently large $n$ except at the following fractions. Precisely when $q=1$ and
$ p in {3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,22} $
the lower bound fails for infinitely many $n$.
]

The proof uses a sharp count of new rich pairs on two cubic groups. Most exceptions are realized on the same pair of nodal cubics. Two further fractions use a rational pair of smooth cubics whose nine intersections are a cyclic group of order nine.

Lean verifies the arithmetic exclusion, given the geometric bounds, and the finite nine-point calculation. The classification is a written theorem using the proposed arguments in the accompanying papers.

#pagebreak()
= 1. Statement

Use the real plane and allow all zero sets of nonzero polynomials of degree at most three. Put $t=p+q$, $y=1-x$, $Delta=p-q$. The parameters $p,q,k$ are always fixed as $n$ increases. Denote by $cal(E)$ the displayed list of seventeen integers.

#theorem(1,"Exceptional fractions",[
  For $k>=6$, the lower bound $m_(k) (n)>=ceil(x n+D)$ fails at infinitely many sizes if and only if $q=1$ and $p in cal(E)$. For every other fraction we have equality at all sufficiently large sizes.
])

The statement is unchanged if the maximum is taken only over irreducible cubics of degree three. The necessary test for *failure of the lower bound* applies to every fixed $k>=3$. At cap three there is a stronger lower bound from #web(cap)[_The rational lower bound at cap three_]. The constructions in this note are intended for cap six. We do not need to determine whether every one works at a smaller cap.

The statement concerns rich pairs. If instead one only asks for $delta n^2$ ordered triples of distinct collinear marks, the necessary test is weaker. We obtain eventual equality for $k>=4$ if $q>=6$ or $t>=84$. See Section 7.

#labelt[An example.] At $p=22,q=1$ the construction has $n=23g-1$ marks and maximum $22g$. The rounding formula gives $22g+1$. The surplus of ordered rich pairs over $delta n^2$ is at least $(4/23)g-O(1)$. At $p=21$ or $p=23$ with the same $q$, no infinite sequence of deficits exists.

#pagebreak()
= 2. Inputs to the proof

Suppose along a sequence tending to infinity the displayed lower bound fails. We use the reduction of #web(roundnote+"#page=5")[_Integer rounding_, §§3–7] with the input from #web(circ+"#page=23")[_Counting grids_, §22]. Some details of dependence are important.

+ The inverse theorem behind the reduction uses the qualitative result of #web(repo+"pull/286368")[CongressionalInsights] and the profile and stability arguments in #web("Second-order.pdf")[_Second-order bounds_] and #web(nine)[_Nine shared points_]. These use the near-closure argument of #web("https://hexagonmath.org/pdf/2612.01655v1#page=49")[N. Thrubwell, §14]. See the #web("Revision.md")[guide to the qualitative proof].
+ For the mixed-triple estimates one can use #web(hly)[Han, Luo and Yu, Theorem 1.1] as in those papers. We only need an error $o(n)$. Thus one can instead use the polylogarithmic version in #web(mix+"#page=4")[_Sharp bounds for mixed triples_, §3] and the cited argument in _Counting grids_. This avoids dependence on that uniformity preprint.
+ The upper bound for nonexceptional fractions will use #web(grid+"#page=2")[_Two cubic groups of prescribed sizes_, Theorem 1]. Its line cap is four. That result uses the relative Manin–Mumford theorem of #web(gao)[Gao and Habegger].

The reduction gives two different smooth or acnodal cubics $E,F$ with closed cosets $Z_A,Z_B$ of sizes $a,b$. In the notation of #web(mix)[_Sharp bounds_, §§1–2] we have
$ card A=x n+O(1), quad card B=y n+O(1), $
$ h=a-card A=O(1), quad j=b-card B=O(1), quad r=O(1). $
Here $A,B$ are the marked parts of the cosets and $r$ counts marks outside their union. The preliminary estimate used to deduce bounded edits does not depend on the new sharp constants.

#pagebreak()
= 3. Exact proportionality

Pass to a subsequence so that $h,j,r$ and the number $s<=9$ of shared marks are constant. Put
$ l=s-r, quad d=card A - x n, quad g=gcd(a,b). $
The bounded discrepancy $d$ can also be fixed since $x$ is rational. Now $card B=y n+l-d$.

A group of order $a$ on a cubic has $a^2-3a+O(1)$ internal ordered triples, by the chord law and inclusion-exclusion. The same holds for a closed coset. Each deleted point costs $3a+O(1)$ such triples and any two deletions interact in boundedly many. The internal rich ordered pair count is the same since the completion is unique. Thus the two internal counts together are bounded by
$ (card A)^2+(card B)^2-(3+h)card A-(3+j)card B+O(1). #eqn(1) $

If $q a!=p b$, then $g<=abs(q a-p b)=O(1)$, so all additional pairs cost $o(n)$ by #web(mix)[_Sharp bounds_, Theorem 1]. Combining (1) with the required density gives, after subtracting $delta n^2$, dividing by $n$ and taking the limit,
$ 2(x-y)(d-D)>=2y(9-l)+x h+y j>=0. $
This contradicts $d<D$. Indeed the first cubic itself contains at least $x n+d$ marks, and any integer strictly below $ceil(x n+D)$ is strictly below $x n+D$.

We may therefore suppose
$ a=p g, quad b=q g. $
In particular $g$ tends to infinity. Write $w$ for the number of marks on $E$ outside $A$, which is bounded by $9+r$, and fix it too. We need the stronger inequality $d+w<D$.

#pagebreak()
= 4. The two integer tests

With $M=l+h+j$ we have
$ n=t g-M, quad d=p M/t-h. $
The deficit therefore gives the first test
$ 2 Delta (p M-t h+t w)<(3 Delta-12q)t. #eqn(2) $

The internal counts in (1) become
$ (p^2+q^2)g^2-3(t+p h+q j)g+O(1). $
The required total is $(p^2+q^2)g^2-2(p^2+q^2) M g/t +delta M^2$. Thus the needed coefficient for additional ordered pairs, in units of $g$, is
$ F &=3t+3p h+3q j-2(p^2+q^2)M/t \
    &=2q(9-l)+p h+q j+2 Delta (D-d). #eqn(3) $

Write $B_*$ for the upper coefficient from #web(mix+"#page=3")[_Sharp bounds_, Theorems 1 and 2]. It equals $36$ if $w>0$. Otherwise it is
$ B_* = cases(24 & quad p "and" q "both odd", 27 & quad "otherwise") + cases(0 & quad l>=1, 3 & quad l<=0). $
The second test is
$ F <= B_* . #eqn(4) $
Here we passed to the limit after division by $g$. Either remainder in the cited result tends to zero after that division. Thus this argument works for curves changing with $n$.

#labelt[Integer form.] Multiply (3) by $t$. The first expression gives precisely #lean("GreenMixing.Screen.cost"), and the difference of the two sides in (2), with positive sign for a deficit, gives #lean("gap"). Nothing in the two tests involves the size $g$.

#mapref("GreenMixing.Screen.geometric_budget")

#pagebreak()
= 5. Only one smaller unit

We give details of the screen to keep the arithmetic exclusion independent of code. If $p^2<=2q^2$, then $Delta<=q/2$, so $D<=-21/2$. Multiply the first three terms of the second line of (3) by $q$. They give at least
$ p^(2) (9-l)+p q h + q^2 j
  =9p^2-p t d+(p^2+q^2)j > 30 q^2 . $
Indeed $d<D$, $p>q$ and $t>2q$. Thus $F>30q$, and here $q>=2$, impossible.

For $p^2>=2q^2$, use $M<t(D+h-w)/p$ from (2) in (3). This yields
$ F>15q+(9q^2)/p+(24q^3)/(p Delta)
    + (p-(2q^2)/p) h+3q j+(2(p^2+q^2))/p w. #eqn(5) $
All the displayed extra terms are nonnegative. For $w=0$, (4) gives $F<=30$, so $q=1$. For $w>=1$ we have $F>15q+2p$, already above $36$ if $q>=2$.

#lemma(2,"The largest possible numerator",[
  Suppose $p>=21$. Then (2)–(4) imply $p=22$.
])

Now $q=1$. We have $w=0$ by (5), and $h>=1$ would give $F>p+15>=36$. Hence $h=0$. Since $d=x M<D<3x/2$ we have $M<=1$. If $M<=0$ then $F>=3t>36$. Thus $M=1$, and
$ F=t+4p/t+3j>p+4+3j. $
If $j=0$ we have $l=1$, giving $F<=24$ for odd $p$ and $F<=27$ for even $p$. For $j>=1$ the allowed coefficient increases by at most three. This leaves only $22$. #ending

#mapref("GreenMixing.Screen.near_half   ·   weighted   ·   one   ·   large")

#pagebreak()
= 6. The three remaining exclusions

To prove necessity it remains to exclude $2,9,11$. Throughout $q=1$.

+ For $p=2$, (5) gives $F>31.5+5w$, impossible whether or not $w=0$.
+ For $p=9$ we have $D=3/4$. For $w>=1$ the inequality (5) excludes $h>=1$. With $h=0$ we would have $M<=-1$ and hence $F>=30+164/10>36$. For $w=0$ we need $F<=27$, so (5) gives $h<=1$. For $h=0,1$, inequality (2) gives $M<=0,1$ respectively. In either case (3) gives $F>=30$.
+ For $p=11$ we have $D=9/10$. Now (5) gives $w=0$ and $h<=1$. With $h=0$ we have $M<=0$ and $F>=36$. With $h=1$ we have $M<=2$ and $F>=69-488/12>27$. Both are impossible.

This proves the exclusion. The necessary test has not used the assumption $k>=6$.

#boxnote[
#labelt[Independent finite check.] From (3)–(4),
$ 2q(9-l)+p h+q j<36. $
Together with the denominator restriction of Section 7 this gives a short exact loop. At a fixed $(p,q,h,j,l)$ test $w=0$ and $w=1$ only. Larger $w$ weakens neither the required drop nor the upper coefficient. The #web("check-fractions.py")[independent calculation] finds just the seventeen possibilities in Theorem 1. Its #web("fractions-check.log")[table] gives the costs and margins for the examples below.
]

#mapref("GreenMixing.Screen.necessary")

#pagebreak()
= 7. The alternative density of triples

If we require at least $delta n^2$ selected ordered triples of distinct collinear marks, (2) and (3) still hold. Now the additional coefficient in (4) can be taken to be $87$ by #web(mix)[_Sharp bounds_, Theorem 1]. In particular $F>15q$ from Section 5 yields $q<=5$.

For either density condition we also have
$ F>=t+4p q/t. #eqn(6) $
Indeed $F>30q$ in the close case $p^2<=2q^2$, which suffices there. In the complementary range, $h>=1$ gives $F>p+15q$ by (5), again enough. If $h=0$ then $M<=1$ as before, and the first line of (3) proves (6).

As $p q>=t-1$, a budget of $87$ implies $t<=83$. A budget of $36$ gives $t<=32$.

#theorem(3,"Larger denominators for selected triples",[
  If $q>=6$ or $t>=84$, the triple condition implies the same eventual lower bound $ceil(x n+D)$ at every fixed cap $k>=3$. There is eventual equality for $k>=4$.
])

The lower bound follows from the preceding argument. Section 8 proves the matching upper bound even for rich ordered pairs, so one can simply choose one completion per pair for the selected condition.

The difference in the two lists of potential exceptions reflects actual differences in the small denominators. For example, #web(six+"#page=12")[_An infinite rounding exception_, §11] gives deficits for the selected condition with $p=9,11$ and $q=1$, whereas the pair condition excludes these fractions by Section 6.

#mapref("GreenMixing.Screen.bounds   ·   selected")

#pagebreak()
= 8. Attaining the ceiling when it is a lower bound

Let $m=ceil(x n+D)$, $d_n=m-x n$, $b'=n+9-m$. The construction of #web(grid+"#page=19")[_Two cubic groups_, §18] has largest cubic size $m$ and line cap four for all sufficiently large $n$. As in #web(roundnote)[_Integer rounding_, §9], subtracting $delta n^2$ from its rich ordered pair count gives
$ 2(x-y)(d_n-D)n+d_n^2+(9-d_n)^2-75+c, $
where $c=2 gcd(m,3)+2 gcd(b',3)>=4$.

For $d_n>D$ the first term eventually dominates, since the positive gaps at a fixed rational fraction are bounded below. For equality we must have
$ t D=(3 Delta)/2-3q-(12q^2)/Delta in ZZ. $
Consequently $Delta$ divides $24q^2$, hence $24$. The odd divisors give half-integers and the divisors $8,24$ also do so because $q$ is then odd. This leaves $2,4,6,12$.

In these cases $D<=1/2$ apart from $Delta=12,q=1$. At $D<=1/2$ the constant expression is at least
$ 2D^2-18D+10>=3/2. $
The remaining fraction $13/14$ is already in the exceptional list for pairs and outside the range of Theorem 3. Thus every fraction for which we asserted equality has the required upper construction.

#labelt[Scope of the exception.] Membership in the list concerns the occurrence of a *strict improvement* infinitely often. There is no assertion here about a formula at every individual residue of an exceptional fraction. In particular failure of one construction at a tie cannot establish the impossibility of a different construction there.

#pagebreak()
= 9. Two reflected nodal groups

For every exceptional $p$ use $q=1$. We first give a construction handling fourteen numerators. Let $g$ tend to infinity through $g equiv 12 mod 24$, and put
$ A_0=P(mu_(p g)), quad B_0=Q(mu_g), $
where
$ P(t)=[t:t^2:t^3-1], quad Q(t)=[t:t^2:1-t^3]. $
Use the real form of #web(mix+"#page=25")[_Sharp bounds_, §24]. There are three shared marks, at $t^3=1$. From these two sets we may delete bounded numbers of exclusive marks and adjoin any selection of the three centers $W_c=[1:c:0]$, $c^3=-1$. The common node stays unmarked.

The cap is six. Indeed the flex line has three common marks and at most three centers. Every other line has at most one center. To have seven marks it must contain three marks on each cubic as well as a center. By the torsion restriction through $W_c$ in #web(mix+"#page=25")[Section 24 of that note], such a line is
$ L_theta : theta U-theta^(-1)V+W=0, quad theta^2=c, $
in homogeneous coordinates $[U:V:W]$. Thus $theta^6=-1$. Three marks on the second cubic require $theta in mu_(g/2)$ by the factorization in (9) of that paper. But $g/2$ is six times an odd number.

For a prescribed total of $r$ outsiders keep $min(r,3)$ centers. Place any remaining outsiders successively off the two cubics and off all lines through two existing marks. The maximum on a cubic is then $p g-h$ for large $g$, where $h$ marks were deleted on the first side. Any other cubic has at most $9+g+r$ by Bézout, also when a lower degree or a reducible curve is allowed.

#pagebreak()
= 10. Counting the surplus

All $theta in mu_(g/2)$ give three marks on either cubic on $L_theta$, except for boundedly many parameters. On the first side this uses $-theta in mu_(g/2)$ and $theta^(-1) in mu_g$. Thus these lines contribute $9g-O(1)$ new ordered pairs. There are nine cross pairs per line before ordering.

If $p$ is even, take also $theta in mu_g without mu_(g/2)$. All three first-side marks are still present since $2g$ divides $p g$. The point $Q(-1/theta)$ is on the other side. This adds $3g-O(1)$ ordered pairs. Again, omit the finitely many common or tangent parameters.

Each $W_c$ supplies $6g-O(1)$ new ordered pairs from
$ W_c, quad Q(t), quad P(c^2/t), quad t in mu_g. $
Discard the flex line and the two members of the conic through that center. All retained lines of this form have just the indicated three marks by #web(mix+"#page=25")[_Sharp bounds_, §24]. Indeed any second point of either group would force the flex line or a conic member. Consequently these contributions are disjoint.

Deleting a bounded number of marks from the groups removes only a bounded number of the displayed new contributions. Each mark occurs in a bounded number of parameters in every displayed construction. The loss of *internal* rich ordered pairs from deleting a mark is much larger and is already included in (3).

Thus we have the following available coefficient for $V$,
$ b_* = cases(9 & quad p "odd", 12 & quad p "even") +6 min(3,r). $
A strict inequality $b_*>F$ implies the required rich-pair density eventually, by the expansion of Section 4 with the internal counts taken as equalities up to bounded errors. The shared marks cause only bounded double counting.

#pagebreak()
= 11. The choices of orders and edits

In the first six rows below $s=3$. The seventh row uses a different smooth pair with $s=9$. The last row uses disjoint nodal groups with the same two equations as in Section 9.

#align(center)[#table(columns:6,align:center,inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  table.header([$p$],[$h$],[$j$],[$r$],[$M$],[$b_*$]),
  [4, 5],[0],[0],[4],[$-1$],[30, 27],
  [6, 7, 8],[0],[0],[3],[0],[30, 27, 30],
  [10],[1],[1],[3],[2],[30],
  [12, 14, 16, 18],[0],[0],[2],[1],[24],
  [13, 15],[0],[0],[2],[1],[21],
  [20, 22],[0],[1],[3],[1],[30],
  [17, 19],[0],[0],[8],[1],[24],
  [3],[0],[0],[3],[$-3$],[27])]

In every row $d=p M/(p+1)-h<D$. In all but the last $F<b_*$ by substitution in (3). The smallest positive slack is $4/23$ in the row for $22$. Full costs are in the #web("fractions-check.log")[table of rational comparisons].

For $p=3$, equality of the coefficients requires a constant-term check. Use #web(six)[_An infinite rounding exception_, Theorem 1], whose #web("SixLines.lean")[Lean proof] is independent of the present exclusion argument. It gives $n=4g+3$, maximum $3g$ and at least $10g^2+15g+30$ rich ordered pairs at cap six, more than $5n^2/8$. The ceiling in Section 1 is $3g+1$.

It remains to justify the two smooth examples. Their required slacks are $20/9$ and $1/5$.

#mapref("GreenMixing.Screen.construction_cost   ·   OrchardSix.six_lines")

#pagebreak()
= 12. Nine rational points

For the remaining two cases use a fixed pair of smooth real cubics. In projective coordinates put
$ G(x,y,z)=9x^3+2y^3-3x y^2-9x z^2-18y z^2. $
Let $E$ have equation $G(x,y,z)=0$ and let $F$ be its image under the reflection $N(x,y,z)=(-x,y,z)$. The three partial derivatives of $G$ vanish simultaneously only at the zero vector, also over $CC$. Indeed the last derivative gives $(x+2y)z=0$, and either case in the first two equations gives $x=y=z=0$.

Solving together gives
$ y(y^2-9z^2)=0, quad x(3x^2-y^2-3z^2)=0. $
The following list in $z=1$ gives all nine common points in their order as a cyclic group, beginning at the flex $O=(0,0)$.

#align(center)[#table(columns:10,align:center,inset:(x:5pt,y:4pt),stroke:0.4pt+slate,
  table.header([$j$],[0],[1],[2],[3],[4],[5],[6],[7],[8]),
  [$x$],[0],[1],[2],[0],[$-2$],[2],[0],[$-2$],[$-1$],
  [$y$],[0],[0],[3],[3],[3],[$-3$],[$-3$],[$-3$],[0])]

For example, the tangent at $(1,0)$ meets the cubic again at $(-2,-3)$. The third point on the chord of $(1,0)$ and $(2,3)$ is $(0,-3)$. The full chord table, with a tangent for a repeated index, is exactly $i+j+k=0 mod 9$. This finite test also checks contact order three in the all-equal case. Use the first and second directional coefficients along the tangent.

Denote the real identity-circle subgroup of order $m$ by $E_m$. All nine points lie in the identity component since they have odd order. Thus they form $E_9$. The reflection takes this *set* to itself.

#mapref("GreenMixing.Nine.point_table   ·   intersection   ·   smooth")

#pagebreak()
= 13. Four centers

The following four projectivities take $E$ to $F$ and preserve each line through the corresponding center.

#align(center)[#table(columns:2,align:(left,left),inset:(x:9pt,y:4pt),stroke:0.4pt+slate,
  table.header([Image of $(x,y,z)$],[Center]),
  [$(-x,y,z)$],[$(1,0,0)$],
  [$(x,-y,z)$],[$(0,1,0)$],
  [$(2x,y+3z,y-z)$],[$(0,1,-1)$],
  [$(2x,y-3z,-y-z)$],[$(0,1,1)$])]

Indeed substitution gives the second cubic equation up to a nonzero constant, and subtracting the original vector, doubled in the last two rows, gives a multiple of the center. All centers are off both curves. The maps take $E_9$ to itself by their displayed action. For $9 divides g$, they therefore take $E_g$ to $N E_g$, since each differs from $N$ by an automorphism of $E$ sending the origin to a point of $E_9$. Such a map preserves $E_g$ by the group law up to translation.

Use all marks of $E_(p g)$ and $N E_g$. Take all four centers and add four other points, avoiding both cubics and every line through two earlier marks. Thus $s=9,r=8$. We have $n=(p+1)g-1$ and the largest cubic size is $p g$ once $g$ is large, by Bézout.

For each center there are $g-9$ matched pairs from $E_g$ and $N E_g$ with both marks exclusive. Each such pair together with the center generates six ordered pairs, rich only in the union. They are distinct except for a bounded number of repetitions. Within one center use bijectivity. An exclusive pair occurring for two centers lies on the fixed line of those centers. This proves $b_*=24$.

#mapref("GreenMixing.Nine.centers   ·   rotation")

#pagebreak()
= 14. Choosing the orders

We use a consequence of the classical #web(ray)[Manin–Mumford theorem of Raynaud]. For a fixed smooth real cubic $E$ and a fixed real point $W$ off $E$, there are only finitely many distinct real torsion pairs on $E$ with the same projection from $W$. Here we mean pairs of *different points*.

Indeed a curve of solutions with infinitely many such pairs has an irreducible component with infinitely many, other than the diagonal. It must be a translate of a one-dimensional abelian subvariety by Manin–Mumford, and defined over $RR$ by intersection with its conjugate. Both projections to $E$ are nonconstant. With a real point as origin their homomorphism parts have disjoint kernels. A nontrivial kernel on one side would induce a nontrivial translation on the other preserving a map of degree three to the projective line, which is impossible by factoring through the elliptic quotient. Thus the translate is the graph of a real automorphism.

This would be a nontrivial deck transformation of a degree-three map. Its order must divide three by the degree of the fixed field extension. A real automorphism fixing the origin acts on the real tangent by a real root of unity and hence is the identity or negation, since its derivative determines it. An order-three automorphism must therefore be a translation, already excluded.

Apply this finiteness to the four centers on $E$. Set $g=9P$ with $P$ a prime larger than all the orders in the resulting finite lists. Any such pair in $E_g$ must then belong to $E_9$.

#boxnote[
This choice is why a finite base group consisting entirely of the shared points is useful. We do not have to determine any of the exceptional torsion orders in the four fixed pencils.
]

#pagebreak()
= 15. Checking the line cap

Without any centers, a line contains at most six marks by Bézout. If a line with just one center has seven, it must have three points exclusive to each side. Apply the inverse map in Section 13 belonging to that center to the three exclusive second-side points. We obtain three points of $E_g$ on the same line, none in $E_9$. Even two such distinct points contradict the choice of $P$ in Section 14.

The three centers on $x=0$ share that line with exactly three common marks. The line from the fourth center to one of these three meets each cubic at only one real point. For $(0,1,0)$ this follows from $9x^3-3x+2=0$ in $y=1,z=0$. For $(0,1,plus.minus 1)$ it follows from $9x^3-12x-16=0$ in $y=1,z=plus.minus 1$. Each polynomial has its two stationary values strictly on the same side of zero. Reflection gives the second curve. The generic extra points create no rich lines.

This proves the cap of six. The strict comparison in Section 11 now works for $17$ and $19$, completing the proof of Theorem 1. #ending

#labelt[An observation for cap five.] The two largest smooth examples required all four centers. For $p=12,13$ use the same smooth groups but omit one of the three centers on $x=0$, replacing it by a generic point. The coefficient $18$ is still strictly above the required cost. To conclude that the cap is five we must additionally exclude six-point lines with no center and six-point lines with one center. The next section gives this check.

#pagebreak()
= 16. The same groups at cap five

In fact only finitely many real torsion triples on the fixed pair $E,F$ with no outsiders can involve exclusive points of *both* curves. To see this, apply the classification in #web(mix+"#page=5")[_Sharp bounds_, §§4–13]. In Section 3 of that paper use the ordinary Manin–Mumford theorem on the fixed product. The equations and all their translate families are now fixed, so finiteness suffices. A triple with two points on one curve and a third off it belongs to the residual incidence problem there.

There are four exterior projection graphs, by Section 13 here. Thus there are no smooth common centers with graphs, since even one would allow at most two exterior centers. The isomorphism case for moving chords would allow at most one exterior center. The real isogeny cases are incompatible with $N$, a real projective equivalence. There are consequently no contributing real translates. This proves the claimed finiteness.

Take $P$ larger also than the orders of the points in this last finite set. Every second-side point of such a triple in $N E_g$ would belong to $N E_9$, the shared set. This excludes every triple in the union involving exclusive points of both sides. A line with at least four marks from the union would contain exclusive points of both curves and hence such a triple. Thus before adding centers the line cap is three.

Keep the center $(1,0,0)$ and just two centers on $x=0$. The line $x=0$ now has five marks. All other lines have at most four, by Section 15 and the preceding paragraph. This proves
$ m_(5) ((p+1)g-1)<=p g<ceil(x((p+1)g-1)+D) $
for $p=12,13$ and all $g=9P$ with $P$ a sufficiently large prime.

#labelt[Remark.] This application uses the full fixed-variety theorem of Raynaud. The proof of the seventeen exceptions at cap six needed only its curve case for the four pencils in Section 14.

#pagebreak()
= 17. Verification and limitations

+ #web("RationalScreen.lean")[RationalScreen] proves the exclusion of every other numerator and denominator from (2)–(4) and $l<=9$, with $p>q>0$ and $h,j,w>=0$ all integral. It also checks the larger-denominator bound for selected triples, and the arithmetic of all construction rows. #web("MixingCounts.lean")[MixingCounts] connects the coefficients to the indicated geometric alternatives. These proofs do not establish the analytic reduction to those alternatives.
+ #web("PencilNine.lean")[PencilNine] verifies the cubic identities of Sections 12–13, the nine-point intersection, smoothness by the three partial derivatives, and the finite incidence table. In particular it tests repeated arguments by the tangent and, for three equal arguments, by the next coefficient of the cubic along the tangent. The same $9^3$ cases are checked independently by #web("check-fractions.py")[check-fractions.py].
+ #web("MixedRoots.lean")[MixedRoots] and #web("TorsionChords.lean")[TorsionChords] verify the algebraic restrictions used on lines through extra centers. For $p=3$, #web("SixLines.lean")[SixLines] proves the full construction for the original planar definitions.
+ The #web("../verification/mixing.log")[kernel report] and #web("../verification/README.md")[verification guide] detail these checks. The proof of the classification as a whole is a research proposal for independent verification. In particular the geometry of the growing groups, the infinite exclusions using torsion and the inverse theorem remain outside this Lean calculation.

#boxnote[
The rest of the note gives an additional construction at cap six with varying smooth cubics. None of its arguments is needed for Theorems 1 and 3. It shows that the phenomenon for $17$ and $19$ persists even with unbounded orders of the common points.
]

#pagebreak()
= A1. Moving the common points

Use $d>0$ small and put $kappa=d^2/3$. In this appendix we work on
$ E: X^3+Y^3+Z^3-3kappa X Y Z=0, $
with real structure $X$ real and $Y,Z$ conjugate. For $omega=exp(2pi i/3)$ set
$ T=(X,omega Y,omega^2 Z), quad J=(X,Z,Y), quad N=(X,-Y,-Z) $
as images of the coordinate vector. Put $F=N E$. This is a form of the #web(hesse)[Hesse pencil]. One recovers Section 12 by taking $kappa^3=1/9$ and making the change $X=d x$, $Y=y/sqrt(3)+i z$, $Z=y/sqrt(3)-i z$.

Take the flex $O=[0:i:-i]$ as zero. The map $J$ is negation, since it is a nonidentity involution fixing $O$. The map $T$ has no fixed point on $E$, so is translation by a real point of order three. Indeed any other linear group part would make the fixed-point equation solvable on the complex curve.

The nine shared points are
$ T^(j) (O), quad T^(j) (plus.minus U), quad U=[d:i:-i], quad 0<=j<3. $
This follows by subtracting and adding the two equations to get $Y^3+Z^3=0$ and $X(X^2-d^2 Y Z)=0$. The maps $N,N J T^j$ give the projection graphs centered at $O_*=[1:0:0]$ and the three translates under $T$ of $W=[0:1:1]$. Each center is off both curves. These claims follow also directly by subtracting the original coordinate vector.

For $g=3P$, $P$ a sufficiently large prime, we will choose $d$ so that $U$ has order $P$ and no line through any one center contains three members of $E_g$ off $F$.

#pagebreak()
= A2. A sequence of orders

Normalize the angle on the real identity circle to period one. Near $d=0$ choose its sign so the angle $u(d)$ of $U$ is positive for small positive $d$. It is continuous, tends to zero and is asymptotic to a positive constant times $d$. Indeed integrate a nonzero invariant differential from $O$ to $U$ and divide by its period. In the coordinates of A5 the differential is nonvanishing at the origin and depends analytically on the parameter. The period is continuous and nonzero by smoothness of the real circle family near zero.

Choose integers $L=L(P)$ tending to infinity so slowly that $L! / P -> 0$. For instance take the largest integer with factorial below $sqrt P$. Set $M=L!$. For every sufficiently large prime $P$ choose $d$ near zero with
$ u(d)=M/P. $
Such a choice tending to zero exists by the intermediate value theorem and the preceding asymptotic. The point has exact order $P$.

Suppose along a subsequence three distinct members of $E_g$ off $F$ are collinear with a center. Fix which center. Denote the three points by $P_1,P_2,P_3$.

#lemma(4,"A fixed rational multiple",[
  After passing to a subsequence each of the three angles has the form
  $ j_i/3+k_i u(d) mod 1, $
  with $j_i in {0,1,2}$ and $k_i$ a fixed rational number.
])

The key here is to vary both the curve and the numerator of the common point’s angle. In particular we are free to ensure divisibility of $M$ by any fixed integer eventually, even though no uniform bound on that integer is assumed.

#pagebreak()
= A3. Applying relative Manin–Mumford

Take the Zariski closure of the tuples $(U,P_1,P_2)$ in the third fiber power of the elliptic scheme over the parameter $d$, omitting the singular fibers. Work with an irreducible component dominating the base, on which a subsequence is dense. The section $U$ is generically nontorsion by its unbounded orders. The generic endomorphism ring is $ZZ$. Indeed the family has nonconstant $j$ since the nine flexes are fixed as a set, containing a frame. An isomorphism of smooth elliptic curves with chosen flex origins induces a projectivity, so only finitely many members of this pencil can be isomorphic to any one. An elliptic curve in characteristic zero with complex multiplication has constant algebraic $j$.

Extend $U$ by $r$ of the other coordinates to a maximal independent list modulo torsion at the geometric generic point of the component. The projection to these $1+r$ factors has dense multiples. As in #web(grid+"#page=15")[_Two cubic groups_, §14], this follows since a proper subgroup up to finite components gives a nontrivial integer relation when the generic endomorphism ring is $ZZ$. By #web(gao)[Gao and Habegger, Theorem 1], density of fiberwise torsion gives dimension at least $1+r$. The division equations for the dependent coordinates give the opposite bound.

If $r>0$, the projection identity at the fixed center would therefore hold on an entire positive-dimensional translate in the two coordinates of the generic fiber. Indeed over the generic base the dependence equations give translates of dimension $r$ and the identity holds in full dimension on one of them. The case $r=2$ is impossible by finiteness of fibers. The case $r=1$ contradicts the argument of Section 14, with generic endomorphism ring $ZZ$ in place of reality. The identity cannot simply be the diagonal, by distinctness.

Thus $[a_i]P_i=[b_i]U$ with fixed integers $a_i>0,b_i$, also for $P_3$ by the chord law. Eventually $a_i$ divides $M$ and is prime to $P$. The difference of the angle from $(b_i/a_i)M/P$ is killed by both $a_i$ and $3P$, hence by three. This proves Lemma 4. #ending

#pagebreak()
= A4. A center on the flex line

After a rotation we may assume the center is $W=[0:1:1]$. By Lemma 4 the limiting points are flexes on $X=0$. No two can be the same flex. Otherwise the line in the limit would be its tangent by smoothness of the family, and that tangent misses $W$ since $W$ is a different point on the flex line.

The three points can therefore be indexed by $j=0,1,2$ as $T^j P(k_j u)$, where $P(v)$ here denotes the point of angle $v$ on the varying curve and the $k_j$ are fixed. Choose representatives of $P(k_j u)$ with the imaginary part of $Y$ equal to one. Then $X/d -> k_j$ by the differential at $O$. After application of $T^j$ the denominators $Y-Z$ tend respectively to $2i,-i,-i$.

All three points have the same $X/(Y-Z)$ because the line passes through $W$. Dividing also by $d$ and taking the limit gives $k_1=k_2$.

Now the points with indices one and two are translates $T P', T^2 P'$ of the very same point $P'=P(k_1 u)$. The collinearity determinant with $W$ reduces to
$ (omega^2-omega) X(Y+Z)=0 $
at $P'$. A point with $X=0$ or $Y+Z=0$ belongs to the nine shared points. These are permuted by $T$. This contradicts the choice off $F$.

#labelt[The other center.] At $O_*$ all three limits must be on the same ray from $O_*$. At $d=0$ fixing the direction $[Y:Z]$ gives a single real solution of $X^3=-Y^3-Z^3$ for a fixed representative. Thus all three limits are the same flex. Rotate it to $O$. The three angles are now $k_j u$ with no offsets.

#mapref("GreenMixing.Hesse.flex_line")

#pagebreak()
= A5. The expansion at the remaining center

Write the local coordinates as $X=s$, $Y=v+i$, $Z=v-i$. The curve has equation
$ s^3+2v^3-6v-d^2 s(v^2+1)=0. $
The differential
$ (dif s)/(1-v^2+(d^2/3)s v) $
is a constant multiple of the invariant differential, by the plane cubic formula using the $v$-partial. Let $A(s)$ denote its integral from zero at the current $d$. The angle condition gives $A(s_j)=k_j A(d)$.

For $s=O(d)$, implicit solution of the curve equation gives
$ v=(s^3-d^2s)/6+O(d^9). $
In the reciprocal denominator the first correction is $v^2-(d^2/3)s v$. Thus
$ A(s)=s+1/36 (s^7/7 -4 d^2 s^5/5 +d^4 s^3)+O(d^13). $
The expansion is uniform on every fixed bounded range of $s/d$. In particular it applies at all three points, since $s_j/d->k_j$. Inversion gives
$ s_j/d=k_j+(d^6)/36 B(k_j)+O(d^12), $
$ B(k)=12k/35-k^7/7+4k^5/5-k^3. $

The three points lie over the same $v$ because of the projection from $O_*$. Their $s_j$ are the three roots of the displayed cubic in $s$. In particular
$ sum s_j=0, quad sum s_j^2=2d^2(1+v^2). $
Taking limits after division by $d$ and $d^2$, respectively, gives $sum k_j=0$, $sum k_j^2=2$. Write $c=k_0 k_1 k_2$. By Viète’s identities $k_j^3=k_j+c$.

#mapref("GreenMixing.Hesse.angle_term")

#pagebreak()
= A6. A second coefficient is incompatible

It follows that $v=d^3 c/6+O(d^9)$. Insert the expansions from A5 into the identity for the sum of squares. Comparing the coefficients at $d^8$ gives
$ sum k_j B(k_j)=c^2 . $

But for a root $k$ of $k^3-k-c=0$, polynomial division gives
$ 35 k B(k)=-5c^2 k^2 +6c k+18c^2. $
Summing and using the first two power sums yields
$ 35 sum k_j B(k_j)=44 c^2. $
Consequently $c=0$. At least one angle is exactly zero for the entire subsequence. This puts a point at the shared flex, the required contradiction.

This proves the claim of A1. For the cap check the lines through two centers behave as in Section 15. In particular on the ray through $W$ one has just one real root of $X^3-3kappa X+2=0$ for $0<kappa<1$. We can now use the same groups $E_(p g)$ and $N E_g$, the four centers and the four generic marks. This gives another sequence for $17$ and $19$ with the common point $U$ of order $P$ tending to infinity.

#boxnote[
#labelt[Status.] #web("HessePencil.lean")[HessePencil] checks the polynomial identities used in A4–A6, including the deduction that one $k_j$ vanishes from the two power sums and the coefficient comparison. It does not formalize the relative theorem, the specialization of torsion, the angle asymptotics or the construction of the growing groups.
]

#mapref("GreenMixing.Hesse.correction_sum   ·   fixed_flex")
