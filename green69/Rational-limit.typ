#set document(title:"Rational lower limits at line cap three",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[RATIONAL LIMITS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let cap="Cap-three.pdf"
#let rig="Rigid-grids.pdf"
#let one="One-missing.pdf"
#let roundnote="Rounding.pdf"
#let flex="Flecnodes.pdf"
#let pair="Thirteen.pdf"
#let src="RationalLimit.lean"
#let calcfile="check-ratios.py"
#let data="ratios-check.log"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let gh="https://link.springer.com/article/10.1007/s00222-026-01443-3"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let card=math.op("card")
#let eq=eqn
#let err=math.op("err")
#let vol=math.op("area")
#let Li=math.op("L")
#format[Rational lower limits at line cap three]
#v(6pt)
#text(fill:muted,size:11pt)[A rounding rule and a distribution on fractions in Green 69]
#v(7pt)
#text(font:sans,fill:muted,size:9pt)[\@nikcron  ·  13 December 2026  ·  AI-generated research note]
#v(11pt)

For a fixed density of rich pairs above one half, the largest cubic in an extremal configuration has a known leading fraction $x$ in the approach developed here. Forbidding four collinear points changes the next term. We give an exact lower limit when $x$ is rational.

#boxnote[
  #labelt[The rule.] Write $x=p/(p+q)$ in lowest terms with $p>q>0$. Test at most three consecutive integers. For $q=1$ the first one always works with a single exception, $x=13/14$. At that fraction the obstruction is geometric. One extra triple in a pair of finite cubic groups would change the answer.
]

There is also a distribution law. As the denominator bound tends to infinity, the proportion of reduced fractions requiring a change to the first integer tends to $25709/810810$, about $3.17%$. The distribution is the same in every fixed subinterval.

One proof uses a preprint on uniform Mordell–Lang. The #web("Circle-grids.pdf#page=19")[new two-grid argument] avoids this input. The #web(src)[Lean development] proves the arithmetic formula and limit under explicit geometric hypotheses. The analytic passage to a distribution is a written proof with #web(calcfile)[two exact counts].

#v(5pt)
#text(size:10pt,fill:muted)[Prepared with #sys.inputs.agent (#sys.inputs.model). The results are proposed for verification and do not claim independent priority for the qualitative theorem.]

#pagebreak()
= 1. The minimum over configurations

Fix coprime integers $p>q>=1$. Write
$ t=p+q, quad Delta=p-q, quad x=p/t, quad y=q/t, $
$ delta=x^2+y^2, quad D=3/2-6q/Delta, quad H=q/(2Delta). $

Use the conventions of #web(green)[Green’s problem 69]. A rich pair is an ordered pair of distinct points whose line contains another marked point. For an $n$-point set of the real plane, measure its largest intersection with a zero set of a nonzero polynomial of degree at most three. Define $m_(k) (n)$ to be the minimum of this number among sets with at most $k$ points on each line and at least $delta n^2$ rich ordered pairs.

The family is nonempty for large $n$. An order-$n$ subgroup of a smooth real cubic with a flex as origin gives $n^2-3n+O(1)$ rich ordered pairs and has no four collinear. All points can be put in an affine chart. The values of the minimum at any exceptional small indices are immaterial.

Our object is
$ Li_(3) (x)=liminf_(n->infinity)(m_(3) (n)-x n). #eq(1) $
It is unchanged if we ask for $delta n^2$ selected ordered triples of distinct collinear points, because at cap three the rich pair determines the third point uniquely.

The leading fraction $x$ is the upper root of $x^2+(1-x)^2=delta$. See #web("Several-cubics.pdf")[Several cubics] and #web("Second-order.pdf")[Second-order bounds] for the interpretation of this leading term and other density ranges. Here we will use the stronger lower bound $m_(3) (n)>=ceil(x n+D)$ from #web(cap)[The rational lower bound at cap three].

#pagebreak()
= 2. The formula

Put $z_0=ceil(t D)$. For any integer $z$ put $r=z-9p$. Say that $z$ passes if at least one of the following tests holds.
#align(center)[#table(columns:2,align:(left,left),inset:(x:11pt,y:4pt),stroke:0.4pt+slate,
  [$3 divides z$],[$10 divides r$],
  [$gcd(10q,11p) divides r$],[$gcd(11q,10p) divides r$],
  [$gcd(20q,13p) divides r-10q$],[$gcd(13q,20p) divides r+10p$])]

Let $Z$ be the first passing integer at least $z_0$. Multiples of three ensure $Z<=z_0+2$. Define
$ W=cases(
  Z &"if " q>=2,
  z_0 &"if " q=1 " and " p!=13,
  15 &"if " (p,q)=(13,1)
). #eq(2) $

#theorem(1,"Rational lower limit",[
  For each such fraction,
  $ Li_(3) (x)=W/t . $
  In fact $t m_(3) (n)-p n>=W$ eventually, with equality infinitely often.
])

The lower bound also holds when the maximum ranges just over irreducible plane cubics of degree three. The upper examples have their maximum on such a cubic, so this convention gives the same answer.

#labelt[How to compute it.] For instance run #lean("python3 -I check-ratios.py 55 8"). The #web(calcfile)[program] uses exact integer and rational arithmetic. The #web(src)[Lean file] gives the equivalent seven oriented tests, leaving the first box above as two alternatives. The equality between the tests and solvability in integers is part of the proof.

#mapref("GreenLimit.start   ·   GreenLimit.test   ·   GreenLimit.first   ·   GreenLimit.answer")

#pagebreak()
= 3. Examples and proof structure

#align(center)[#table(columns:5,align:center,inset:(x:9pt,y:5pt),stroke:0.4pt+slate,
  table.header([$x$],[$D$],[$z_0$],[$W$],[$Li_(3) (x)$]),
  [$13/14$],[$1$],[14],[15],[$15/14$],
  [$286/287$],[$281/190$],[425],[425],[$425/287$],
  [$45/47$],[$105/86$],[58],[59],[$59/47$],
  [$55/63$],[$45/94$],[31],[33],[$11/21$])]

The first two rows illustrate different issues. At $13/14$ a pair of groups with the required orders exists, but its triples fall just short of the count. At $286/287$ a suitable pair of complete groups does not exist on the first line. An example obtained by deleting a single point works.

To see why integer lines arise, consider the basic example of two finite groups with $m,l$ marks and nine in common. Then
$ n=m+l-9, quad z=t m-p n=q m-p l+9p. #eq(3) $
The tests of §2 describe exactly when the orders in this model can occur for arbitrarily large $m,l$ on the line (3). At equality of the main terms we must also check a constant term.

#labelt[Proof plan.] Sections 4–6 establish the arithmetic. Sections 7–10 prove the lower bound. Near equality, extensions to larger numbers of shared points are impossible by Bézout. We must still handle missing points, extra points and a common divisor of the group orders comparable to the size of the whole configuration. Sections 11–13 supply matching constructions and the limit. Sections 14–20 give the distribution law and its proof.

#mapref("GreenLimit.exceptional_value   ·   GreenLimit.deleted_point_example   ·   GreenLimit.two_shift_example")

#pagebreak()
= 4. The possible orders

A closed coset on the smooth real locus of a plane cubic with flex as origin is a translate $a+H$ of a finite subgroup with $3a in H$. It is closed under third intersection, including tangents. Use #web(pair+"#page=2")[The order-thirteen grid, Theorem 1]. For two distinct smooth or acnodal cubics with nine common marks in closed cosets and no four collinear, the two orders satisfy one of
$ (9 divides m,3 divides l), quad (10 divides m,10 divides l), quad (10 divides m,11 divides l), $
$ (m equiv 10 mod 20,13 divides l) #eq(4) $
up to exchange. Conversely, for sufficiently large orders, each such pair occurs with no mixed triples. The first row uses a subgroup of order nine as the common marks on the first cubic. A mixed triple includes a point exclusive to each curve.

#lemma(2,"The line test",[
  The line (3) has an integer solution satisfying (4) in some orientation if and only if $z$ passes. In that case the two orders can be taken simultaneously arbitrarily large.
])

For $m=A i+u$, $l=B j+v$ the condition is
$ gcd(A q,B p) divides r-q u+p v, $
by the integer linear combination identity for gcd. In the first row the gcds are $3 gcd(3,p)$ and $3 gcd(3,q)$. At least one equals three. This gives $3 divides z$ because $3 divides 9p$. The other rows give the remaining tests.

Add multiples of $(25740p,25740q)$ to a solution. This preserves the line and all congruences since $25740$ is a common multiple of $9,20,11,13$. Both coordinates tend to infinity. #ending

#mapref("GreenLimit.row_iff   ·   GreenLimit.test_iff   ·   GreenLimit.infinitely_many")

#pagebreak()
= 5. A short interval for exclusions

Put
$ err(z)=2 Delta z-(3 Delta-12q)t=2 Delta(z-t D). $
Thus $0<=err(z_0)<2Delta$.

#lemma(3,"Small second order",[
  If $q<=3$ then $Z<=z_0+1$. If $q=1$ and $z_0$ fails, then $286 divides p$ and $err(z_0)=t+22$.
])

If $11$ does not divide $p$, then $gcd(11q,10p)$ divides $gcd(q,10)$, hence divides two. If $13$ does not divide $p$, use $gcd(13q,20p)$ and $gcd(q,20)$ in the same way. Either condition makes one of any two consecutive integers pass, and makes all pass if $q=1$.

It remains to consider $143 divides p$. Since
$ t D=3 Delta/2-3q-(12q^2)/Delta, $
if $Delta>24q^2$ then
$ 2z_0=3Delta-6q+e, quad e in {0,1}. #eq(5) $
Hence $z_0$ or $z_0+1$ is a multiple of three. The only other case is $(p,q)=(143,3)$, where $z_0=201$, itself divisible by three.

For $q=1$, failure requires $e=1$, so $Delta$ is odd and $p$ is even. Equation (5) gives $err(z_0)=Delta+24=t+22$. #ending

#boxnote[
  #labelt[Consequence.] If $z_0<=z<W$, then $err(z)<q t$, or $z/t<D+H$. For $q>=4$ this follows from $z<=z_0+1$ and $4Delta<q t$. For $2<=q<=3$ only $z=z_0$ needs checking. In these cases $z$ fails. For $q=1$ the only possibility is $(p,q,z)=(13,1,14)$.
]

#mapref("GreenLimit.small_q   ·   GreenLimit.one_fail   ·   GreenLimit.before")

#pagebreak()
= 6. The constant term

If $err(z)=0$ then
$ 2 z =3 Delta-6q-k q^2, quad k=24/Delta . $
Here $k$ is integral by coprimality. It must be even. Otherwise $Delta$ is even and $q$ odd, impossible in this equation. Then $Delta$ is even too. Thus
$ Delta in {2,4,6,12}. $
If also $3 divides z$, we cannot have $3 divides Delta$, as this would force $3 divides k$ and $9 divides 24$. Hence in that case $Delta<=4$.

Define $P(z)=75$ if $3 divides z$ and $P(z)=71$ otherwise.

#lemma(4,"Count at a tie",[
  If $err(z)=0$ and $(p,q)!=(13,1)$, then
  $ z^2+(9t-z)^2 >= P(z)t^2. #eq(6) $
])

Indeed $D<=1/2$ unless $Delta>6q$, which would give $Delta=12$ and $q=1$, the excluded case. Thus
$ D^2+(9-D)^2>=72.5. $
When $3 divides z$, we have $Delta<=4$ and $D<=0$, so the displayed expression is at least 81. Multiplying by $t^2$ proves (6). #ending

At $13/14$ we have $D=1$ and the expression is only $65$. In this case the difference of six between $65$ and $71$ corresponds to a single unordered triple. The exact geometric exclusion of such a triple will be needed in §8.

#mapref("GreenLimit.tie_factors   ·   GreenLimit.tie_gaps   ·   GreenLimit.tie_cost")

#pagebreak()
= 7. Structural input for the lower bound

Suppose there is a sequence of sizes tending to infinity with $z=t m_(3) (n)-p n<W$. The #web(cap+"#page=2")[cap-three lower theorem] gives $z>=z_0$ eventually. Pass to a subsequence with $z$ fixed. We spell out the inputs for this reduction.

+ The #web("Several-cubics.pdf#page=5")[qualitative inverse theorem] for selected triples uses the Lean proof of #web(repo+"pull/286368")[\@CongressionalInsights].
+ Stability on finitely many cubics is used in the form of #web("Second-order.pdf#page=4")[Second-order bounds, Theorem 2], building on #web(nt+"#page=48")[Nempnett Thrubwell, §14 and Appendix A].
+ The uniform torsion cover uses #web(hly)[Han, Luo and Yu, Theorem 1.1], a preprint, as explained in #web("Nine-points.pdf#page=9")[Nine shared points, §8]. Alternatively use #web("Circle-grids.pdf#page=19")[Counting grids, §§18–21], which gives the needed estimates by a direct Wronskian argument.

By #web(roundnote+"#page=5")[Integer rounding, §§4–7] and #web(cap+"#page=3")[Cap three, §§2–3], the extremal sets admit two distinct smooth or acnodal cubics $E,F$ with closed cosets. Let $m,l$ count the marks in those cosets and put
$ a=m+h, quad b=l+j, quad n=m+l-s+r. $
Here $a,b$ are the coset sizes, $h,j$ the numbers of holes, $s<=9$ the overlap of the marked subsets, and $r$ the number of outsiders. Let $w<=r$ count outsiders on $E$. Each of $h,j,s,r,w$ is bounded, so take these parameters fixed and set $d=m-x n$.

The maximum equals $m+w$ eventually. Indeed $m=x n+O(1)$ and $l=y n+O(1)$. Any cubic containing neither $E$ nor $F$ meets each in at most nine points and there are only $r$ outsiders. In particular $z=t(d+w)$ and $d$ is fixed.

#pagebreak()
= 8. Nonproportional orders

First suppose $q a!=p b$. Since $q a-p b=O(1)$, the gcd of $a,b$ is bounded. The count from #web(flex+"#page=17")[An explicit bound for mixed triples, §16] gives
$ 2(x-y)(d-D)>=2y(9-s+r)+x h+y j $
in the limit. Equivalently
$ err(z)>=t(2q(9-s+r)+p h+q j+2Delta w). #eq(7) $
For clarity, the internal contribution is at most
$ m^2+l^2-(3+h)m-(3+j)l+O(1). $
The contribution outside the two marked cosets is bounded at bounded gcd. Substituting $m=x n+d$ and $l=y n+s-r-d$ and comparing the coefficient of $n$ gives (7).

By §5 the left side is less than $q t$. Since $p>q$ and the counts are integral, we must have $s=9$, $r=h=j=0$. Hence $w=0$ too. These are precisely the full cosets with nine common marks. Their orders satisfy (4) and $z$ passes by Lemma 2.

This contradicts §5 unless $p=13$, $q=1$, $z=14$. Now $n=14u$, $m=13u+1$, $l=u+8$ for an integer $u$. By #web(rig+"#page=14")[Nine intersections and the last tie, Theorem 4], there are at most $170u^2-2$ rich ordered pairs. The required number is $170u^2$. This gives the contradiction in the last case.

#boxnote[
  #labelt[Why tangencies matter.] The orders have opposite parity and are not both divisible by three. The two rigid pairs in types III and IV of #web(rig)[the classification] are the only possibilities. That paper excludes a mixed triple for both embeddings of each pair.
]

#mapref("GreenLimit.full   ·   GreenLimit.equality_obstruction   ·   GreenLimit.lower")

#pagebreak()
= 9. Exactly proportional orders

It remains to consider $a=p g$, $b=q g$ for a common integer $g$. Put $L=s-r+j$ and $K=2(p^2+q^2)/t$. Then
$ z=p L-q h+t w, quad d=x L-y h. #eq(8) $
Let $U$ count ordered collinear triples internal to neither of the marked subsets. By the same internal estimate as in §8,
$ V:=3t-K L+(3p-K)h+3q j <= liminf U/g . $
We use the projection bounds
$ V<=30, quad "and if" q=1 quad V<=24, #eq(9) $
from #web(cap+"#page=18")[Cap three, §§17–18]. Those bounds on $U/g$ use all the geometric restrictions at cap three. They apply without requiring $d+w<D$. Specifically the estimates are made for fixed $s,r,h,j,w$ and orders $p g,q g$, with $g$ tending to infinity. The later use of $d+w<D$ in that paper is replaced here by $d+w<D+H$.

By (8) and the definition of $D$ we have
$ V=2q(9-s+r)+p h+q j+2Delta(D-d). $
So
$ V>2q(9-s+r)+p h+q j+2Delta w-q. #eq(10) $

If $p<=2q$, then $D+H<=-4$, so
$ p(9-s+r)+q h=9p+p j-t d>13p+4q>17q. $
Thus (10) gives $V>16q$, violating (9) for $q>=2$. The alternative of §5 with $q=1$ has $p=13$, so it is outside this case.

#mapref("GreenLimit.Close   ·   GreenLimit.Close.comparable   ·   GreenThree.identity_one")

#pagebreak()
= 10. Large ratios and small integers

Suppose $p>=2q$. Substituting $L=(t d+q h)/p$ in $V$, using $d<D+H-w$ and writing $u=p/q$, gives
$ V &> q (14+(8u+14)/(u(u-1))) \
    &quad + (p^2-2q^2)/p h +3q j+ (2(p^2+q^2))/p w. #eq(11) $

All extra terms are nonnegative. By (9), $q<=2$. If $q=2$ and $p<=20$, then $2<=u<=10$ and $8u+14>u(u-1)$. This gives $V>30$. Thus only $q=2,p>=21$ and the last possibility $q=1,p=13,z=14$ remain.

In both, $p^2-2q^2>=12p$ and $2(p^2+q^2)>=12p$. So a single positive $h$ or $w$ would give $V>14q+12$, impossible by (9). With $h=w=0$, (8) gives $z=p L$. This is impossible for $p=13,z=14$.

Finally take $q=2,p>=21$. Since $p L/t<D+H<3/2$ and $p/t>=21/23$, the integer $L$ is at most one. But then
$ t V>=3(p+2)^2-2(p^2+4)=p^2+12p+4>30(p+2), $
where the final difference $p^2-18p-56$ is at least seven. This contradicts (9), completing the lower bound in Theorem 1.

#boxnote[
  The precise amount $H$ used here has a second role. It is also the first-order cost of deleting one point of the smaller group at fixed final sizes. That possibility is needed when $q=1$ and the first line fails the order tests.
]

#mapref("GreenLimit.Close.key   ·   GreenLimit.Close.only_two   ·   GreenLimit.Close.impossible")

#pagebreak()
= 11. Complete groups achieve the bound

Suppose $W$ passes. This includes $p=13,q=1$, since $15$ is divisible by three. Obtain arbitrarily large orders $m,l$ satisfying (3) and (4) with $z=W$ by Lemma 2. They satisfy $m>l$ eventually. Use two groups as in §4. The largest cubic size is exactly $m$ for large orders by Bézout. There are $n=m+l-9$ marks.

The number $R$ of rich ordered pairs is at least
$ R>=m^2+l^2-3n-P(z) . #eq(12) $
Indeed each group contributes its squared order minus three times its order, plus twice the size of its three-torsion. In the first row of (4) the common points supply ten triples, both orders are divisible by three, and $3 divides z$. Thus the constant after subtracting the duplicated triples is $-27+12-60=-75$. In each of the other explicit constructions the common points supply eight triples, giving at least $-27+4-48=-71$.

Use the exact identity
$ t^2 (m^2+l^2-3n-delta n^2) \
   = err(z)n+z^2+(9t-z)^2. #eq(13) $
This follows from $t m=p n+z$, $t l=q n+9t-z$.

If $err(z)>0$, it is at least one, so (12) suffices as soon as $n>=75t^2$. This is only a numerical threshold conditional on the existence of the configurations. If $err(z)=0$, apply Lemma 4, since the special case has $err(15)>0$. Thus $R>=delta n^2$ along an unbounded sequence as required.

#mapref("GreenLimit.identity   ·   GreenLimit.enough   ·   GreenLimit.constructions")

#pagebreak()
= 12. One point deleted

Suppose $W$ fails the tests. Then $q=1$, $W=z_0$, and Lemma 3 gives $err(W)=t+22$. Take arbitrarily large $l$ with $10 divides l+1$ and put
$ m=p l+W-9p . $
These orders satisfy (3) with $z=W$. Use #web(one+"#page=2")[Nine intersections with one point removed, Theorem 1]. It gives a complete group of order $m$ on one curve and a group of order $l+1$ with its involution omitted on the other. The nine common points are retained. The union has no four collinear. This construction and the flexible first row of §4 use the #web(gh)[relative Manin–Mumford theorem of Gao and Habegger].

Again $n=m+l-9$ and the largest cubic size is $m$ for large orders. By #web(one+"#page=17")[the exact count in that paper], we have
$ R>=m^2+l^2-3n-l-74. $
Using (13), we now obtain
$ t^(2) (R-delta n^2) >= (err(W)-q t)n \
   + W^2+(9t-W)^2-t(9t-W)-74t^2. $
The coefficient of $n$ is 22. In fact for any integer $z$ on a line of this kind with $err(z)>q t$, the same argument gives the required count once $n>=75t^2$, since $v^2-t v>=-t^2/4$.

Thus a single deletion allows precisely the extra flexibility needed to realize the first line in this case. This finishes the upper examples for Theorem 1. #ending

#mapref("GreenLimit.hole   ·   GreenLimit.constructions   ·   GreenLimit.attained")

#pagebreak()
= 13. The formal theorem and its inputs

The #web(src)[Lean development] uses an arbitrary integer-valued sequence $M(n)$ for the minimum. The target is the lower limit in (1). For $z(n)=t M(n)-p n$ the three assumptions in #lean("GreenLimit.Geometry") are as follows.

+ We have $err(z(n))>=0$ eventually. This is #web(cap)[the cap-three lower theorem], including its external inputs.
+ For each fixed $z$ attained infinitely often, the numerical data of §7 exist and satisfy either (7) or (8)–(9). In the case of (7) with all nine intersections and no edits, the order test and the internal upper count in the opposite-parity case are required as in §8. This is #lean("GreenLimit.feasible").
+ Beyond a fixed lower bound on $l$, for any $m>=l$, the indicated conditions of §11 or §12 with a sufficient count give $M(m+l-9)<=m$. This is a joint formulation of the two existence theorems.

The second input for a fixed discrepancy uses bounded edits. The compactness and counting argument applies to any sequence with that discrepancy, with constants allowed to depend on it. In fact only $z=z_0,z_0+1$ can be needed to exclude an earlier numerator.

From these assumptions Lean proves the eventual lower bound and arbitrarily late equality, and identifies the supremum of all eventual lower bounds for the real discrepancies. Neither the finite inputs nor the distribution law below are inferred by trusting a numerical table.

#boxnote[
  #labelt[Reproduction.] From the research archive root run\
  #lean("python3 -I verify.py PATH RationalLimit")\
  with a built Formal Conjectures checkout at #lean("PATH"). This also checks the local imports #web("GapLaw.lean")[GapLaw] and #web("CapThree.lean")[CapThree]. See the verification report in the archive.
]

#mapref("GreenLimit.eventual   ·   GreenLimit.attained   ·   GreenLimit.rational_limit")

#pagebreak()
= 14. Letting the fraction vary

Define the integer shift $J=W-z_0$ and the scaled excess
$ X=t(Li_(3) (x)-D)=J+U, quad U=ceil(t D)-t D in [0,1). $
For $t>1200$, #web(flex+"#page=16")[the rational rounding theorem for line cap four] gives $Li_(4) (x)=z_0/t$. Indeed $p n$ ranges over every residue modulo $t$, and $m_(4) (n)=ceil(x n+D)$ eventually. Thus $J$ is $t$ times the difference of the two lower limits. The #web("Gap-law.pdf")[gap distribution at a single fixed fraction] concerns a different question, comparing the counts at the same size $n$.

#theorem(5,"Distribution over rational fractions",[
  For reduced fractions in any interval $I subset.eq (1/2,1)$ of positive length, with denominator at most $N$, the limiting probabilities are
  $ (Pr(J=i))_(i=0)^2=(785101,25127,582)/810810, #eq(14) $
  where the entries are in order. Conditional on the shift, $U$ is asymptotically uniform on the unit interval. In particular $X$ has limiting mean $215848/405405$.
])

More precisely, for $i=0,1,2$ and an interval $A subset.eq [0,1)$, the count of $x in I$ with $J=i,U in A$ equals the total number of fractions in $I$ times the corresponding probability in (14) times $abs(A)$, with error
$ O_(epsilon) (N^(5/3+epsilon)) $
for every $epsilon>0$. The error is uniform over both intervals.

The distribution proof uses just the arithmetic of (2). In particular that proof applies unconditionally to the explicit integer function defined there, before interpreting it in terms of planar point sets.

#pagebreak()
= 15. The answer for a fixed denominator

There is a finer result when sampling reduced fractions with denominator exactly $t$. Write $d=gcd(t,1430)$.

#theorem(6,"Denominator classes",[
  Use the following two tail weights for $J$. The count of $x in I$ with either indicated event and $U in A$ equals the total number of reduced fractions in $I$ of denominator $t$, times the corresponding weight and $abs(A)$, up to $O_(epsilon) (t^(2/3+epsilon))$ uniformly.
])

#align(center)[#table(columns:3,align:(left,center,center),inset:(x:11pt,y:5pt),stroke:0.4pt+slate,
  table.header([$d$],[$J>=1$],[$J=2$]),
  [1],[$86846/1533675$],[$1289/1022450$],
  [2],[$128/102245$],[$18/46475$],
  [5],[$40/20449$],[0],
  [11 or 143],[$4/75$],[0],
  [13],[$494/9075$],[$1/1210$],
  [all others],[0],[0])]

For example when $t$ is a large prime, the chance of a positive shift tends to about $5.66%$. When $10 divides t$, in fact every $z$ passes for every reduced fraction of that denominator. To see it, neither $p$ nor $q$ is divisible by two or five, and at least one of them is prime to eleven. Use the two middle gcd tests in §2.

#labelt[Actual counts.] For $t=1000003$ the counts of $J=0,1,2$ in the full interval are $471408,27981,612$. The #web(data)[computed table] includes several other denominators. These finite samples illustrate the law. The proof uses the complete residue calculation below.

The main term dominates the error for each fixed $I$ of positive length and nonzero weight, with $abs(A)>0$, since $phi(t)>=t^(1-o(1))$.

#pagebreak()
= 16. The phase and the modulus

Use the modulus
$ M=4 dot 3 dot 5 dot 11 dot 13=8580. $
In the tests of §2 the gcds divide $M$. For example $gcd(20q,13p)=gcd(20,p) gcd(13,q)$ by coprimality, and the other three factor similarly. Thus the residues of $p,q,z_0$ modulo $M$ determine whether $z_0$ and $z_0+1$ pass, hence $J$ apart from the cases $q=1$. There is at most one such exception per denominator.

For a fixed $t$ vary $q$ with $0<q<t/2$, putting $p=t-q$. The phase in question is
$ F(q)=t D=3t/2-(6t q)/(t-2q) . $
Fix $q$ modulo $M$. The event that $ceil(F(q)) equiv z mod M$ and $U in A$ is just the event that the fractional part of $F(q)/M$ belongs to the circular arc $(z-A)/M$ of length $abs(A)/M$. Include its endpoints according to the given interval convention.

#lemma(7,"Uniformity of the phase",[
  In any fixed residue class of $q mod M$, restrict $q$ by $x in I$ and $gcd(t,q)=1$. For any arc $B$ of the unit circle the count with $F(q)/M mod 1 in B$ differs from $abs(B)$ times the count without this condition by $O_(epsilon) (t^(2/3+epsilon))$, uniformly in both intervals and the residue class.
])

It suffices first to count on an arithmetic progression $q=q_*+M b j$ for any positive integer $b$. We will impose coprimality at the end. Split into intervals
$ Y< (t-2q)/t <=2Y, quad Y=2^(-i), quad i>=1, $
keeping those with $Y>=t^(-1/3)$. The discarded tail contains $O(t^(2/3))$ integers even before imposing the progression.

#pagebreak()
= 17. A uniform exponential sum

On one retained interval let $f(j)=h F(q_*+M b j)/M$ for a positive integer $h$. Denote $exp(2pi i v)$ by $e(v)$. We claim that over the corresponding consecutive integers
$ abs(sum_j e(f(j))) << sqrt(h t/Y), #eq(15) $
where implied constants may depend on the fixed $M$.

Indeed $F'(q)=-6t^2/(t-2q)^2$, $F''(q)=-24t^2/(t-2q)^3$. Thus $f'$ is monotone of magnitude $O(h b/Y^2)$ and $abs(f'')$ is bounded above and below by fixed positive multiples of
$ lambda=(h b^2)/(Y^3 t) . $
If $lambda>=1/16$, the trivial bound $O(1+Y t/b)$ gives (15). Otherwise put $rho=sqrt(lambda)$. Exclude the real intervals where $f'$ is within $rho$ of an integer. There are $O(h b/Y^2)$ such intervals, each of length $O(1/rho)$ by the lower bound on $abs(f'')$. The total number of excluded integer arguments is $O(sqrt(h t/Y))$.

In any remaining interval, the increments $d_j=f(j+1)-f(j)$ between consecutive integer arguments are monotone in some $[m+rho,m+1-rho]$, $m$ integral. The sum over that interval is $O(1/rho)$. To see this, write
$ e(f(j))=(e(f(j+1))-e(f(j)))/(e(d_j)-1). $
The reciprocal of the denominator has constant real part $-1/2$ and imaginary part $-cot(pi d_j)/2$. Its maximum absolute value and total variation are $O(1/rho)$. Summation by parts gives the claim, allowing a final term of modulus one. Adding over intervals proves (15).

#pagebreak()
= 18. From phases to an arc

Here are details of the smoothing argument. Put $eta=t^(-1/3)/Y$. If $eta>=1/4$, the number of terms in this dyadic interval is already $O(t^(2/3))$. Otherwise on the circle convolve the indicator of the arc enlarged by $eta$ at each end with two copies of the normalized indicator of $[-eta/2,eta/2]$. This gives a majorant. Shrinking first gives a minorant. Use the full or empty circle as needed.

Their constant coefficients differ from $abs(B)$ by at most $2eta$. For $h!=0$ their Fourier coefficients in absolute value are bounded by
$ O(abs(h)^(-1) min(1,(eta abs(h))^(-2))). $
This follows by integrating the exponential over each interval. The convolutions are continuous and these bounds give absolute convergence, so we may sum their Fourier series at the sample points. By (15) the error on this interval is at most a constant times
$ eta (1+Y t/b)+sqrt(t/Y) sum_(h>=1) h^(-1/2) min(1,(eta h)^(-2)) $
$ << t^(2/3)+sqrt(t/(Y eta)) << t^(2/3). $

Finally use inclusion-exclusion over divisors $b$ of $t$ prime to $M$. A residue class of $q$ sharing a prime of $M$ with $t$ is empty under the coprimality condition. Otherwise $b divides q$ selects one progression of step $M b$. The number of divisors of $t$ is $O_(epsilon) (t^epsilon)$ for every $epsilon>0$. Indeed $a+1<=p^(epsilon a)$ for every $a>=0$ at all sufficiently large primes, and the finitely many remaining primes cost a bounded factor. Thus the divisors and the dyadic logarithm are absorbed in $t^epsilon$. This proves Lemma 7. #ending

#pagebreak()
= 19. The local probability spaces

At fixed $t$ use the uniform distribution on residues of $q mod M$ such that $gcd(q,t,M)=1$, and put $p=t-q$. Indeed each allowed class contains
$ (abs(I)t)/M product_(ell divides t, ell " prime", ell divides.not M) (1-1/ell)+O_(epsilon) (t^epsilon) $
terms before the phase restriction, by the same inclusion-exclusion. Lemma 7 makes $z_0 mod M$ an additional independent uniform residue, and $U$ independent uniform on $[0,1)$, up to the count errors of Theorem 6.

For the cumulative count with $t<=N$, the base probability space instead consists of uniform pairs $p,q mod M$ with $gcd(p,q,M)=1$. To check this, count points $(p,q)$ in the triangle
$ p,q>0, quad p+q<=N, quad p/(p+q) in I. $
It has area $abs(I) N^2/2$. In any primitive residue pair, inclusion-exclusion over common divisors $b<=N$ prime to $M$ gives the same main term, namely the area times
$ 1/M^2 product_(ell " prime", ell divides.not M)(1-1/ell^2). $
The error is $O(N log(2N))$, since counting on a grid of step $M b$ costs $O(N/b+1)$ boundary squares, and truncation of the absolutely convergent main series costs $O(N)$. This also proves positivity of the main density.

Summing the error of Lemma 7 over the denominators gives $O_(epsilon) (N^(5/3+epsilon))$. Hence in this second probability space too we may adjoin a uniform $z_0$ and independent uniform $U$. The exceptions with $q=1$ contribute at most $N$ terms. For the assertion on $phi(t)$ in §15 use $t/phi(t)<=2^(omega(t))$, bounded by the number of divisors, where $omega$ counts distinct prime factors.

#pagebreak()
= 20. The finite count

For the fixed-denominator counts the only dependence on $t$ is through $gcd(t,1430)$. Here is a way to see this before doing any enumeration. Use $r=z_0-9p$ as the independent uniform residue. At three one asks only whether $3 divides r$ or $3 divides r+1$. At an odd prime among $5,11,13$, it matters just which of $p,q$ is divisible. If the prime divides $t$ then neither is. Otherwise each possibility of exactly one divisible occurs for a single residue of $q$ modulo that prime. The shifts $10q,-10p$ in the last two tests vanish at the odd primes whenever relevant.

At two, when $t$ is even both numbers are odd. When $t$ is odd, exactly one number is even. Each choice of the even number and its residue zero or two modulo four occurs once among the four residues of $q$. The shifts in the last tests are two modulo four whenever that full modulus is required. This proves the claimed dependence.

#labelt[Reproducible calculation.] The #web(calcfile)[script] computes all probabilities twice. First, for each of $3,4,5,11,13$, enumerate primitive local residues with uniform $z_0$, recording the subset of the fourteen oriented row tests for $z_0,z_0+1$ passed locally. Intersect the subsets from independent moduli, multiplying their multiplicities. Only rows passing everywhere survive.

Second, tabulate pairs of gcds with 2860, and for each pair mark the allowed progressions for $r$ in one period of length 8580. Count both unmarked entries and consecutive pairs of unmarked entries, cyclically. The two methods agree exactly. For (14) the three counts are
$ 385892843520, quad 12350423040, quad 286064640. $
Dividing by their sum gives (14). The fixed-denominator calculation gives the table of §15. This proves Theorems 5 and 6. #ending

#text(size:10pt,fill:muted)[Run #lean("python3 -I check-ratios.py") to reproduce the #web(data)[full table]. This calculation uses integer arithmetic and rational probabilities outside Lean.]
