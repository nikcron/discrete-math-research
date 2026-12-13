#set document(title:"An infinite rounding exception at density five eighths",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[A RATIONAL EXCEPTION]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let flec="Flecnodes.pdf"
#let gap="Gap-law.pdf"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let src="SixLines.lean"
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[An infinite rounding exception]
#v(6pt)
#text(fill:muted,size:11pt)[Two nodal cubics at density five eighths · 13 December 2026]
#v(10pt)

How many points can one guarantee on a cubic if at most six are collinear and at least five eighths of the ordered pairs have a third point on their line? The leading proportion is three quarters. At this density there is an obstruction to the integer formula valid at most rational values of the leading proportion.

#boxnote[
  #labelt[An infinite family.] For every positive multiple $g$ of twelve there is a set of $n=4g+3$ distinct real planar points with the following properties.

  + No line contains more than six points.
  + At least $10g^2+15g+30$ ordered pairs have a third point on their line. This exceeds $(5/8)n^2$.
  + The largest subset on a cubic has size exactly $3g$.

  In particular $3g<ceil(3n/4-3/2)=3g+1$.
]

The smallest example has 51 points and exactly 1,650 rich ordered pairs. A cubic contains 36 points and no cubic contains 37.

The general construction and all three assertions in the box have a #web(src)[Lean proof] using the original definitions of Green 69. The proof uses no inverse theorem or uniform torsion theorem. The final sections discuss a different counting question in which all ordered triples on the same line may be selected.

#pagebreak()
= 1. The proposed extension

For $1/2<x<1$ and fixed $k>=3$, let $m_(k) (n)$ be the minimum possible largest cubic size in an $n$-point set of the real plane with line cap $k$ and at least $delta n^2$ rich ordered pairs, where
$ delta=x^2+(1-x)^2. $
A rich pair consists of distinct points whose line has a third mark. We allow all nonzero polynomial equations of degree at most three.

The qualitative question is #web(green)[Green’s problem 69]. For the leading term $x n+o(n)$ see #web(nt+"#page=48")[Thrubwell, §14 and Appendix A] and #web("Several-cubics.pdf")[the sharp profile]. The written arguments in #web(roundnote)[Integer rounding] and #web(flec+"#page=16")[An explicit bound] give for $k>=4$
$ m_(k) (n)=ceil(x n+D), quad D=(18x-15)/(4x-2), #eq(1) $
for all sufficiently large $n$ whenever $x$ is rational with reduced denominator greater than 1200 or is rational and at most $11/21$.

#theorem(1,"A rational exception",[
  For $x=3/4$ and every fixed $k>=6$, formula (1) fails for every $n=48h+3$ with $h>=1$. In fact
  $ liminf_(n->infinity)(m_(k) (n)-3n/4)<=-9/4<-3/2=D. $
])

We disprove the extension of (1) to *all* rational fractions. Green’s original question asks for a positive linear guarantee and is consistent with the example. The exact minimum at these sizes could be still smaller.

The mechanism is a large common divisor of the two group orders. It allows linearly many six-point lines. Three extra points then provide enough additional rich pairs to cross the density threshold while lowering the proportion on the largest cubic.

#pagebreak()
= 2. Two real curves

Use complex projective coordinates $[U:V:W]$ with real structure
$ [U:V:W] |-> [overline(V):overline(U):-overline(W)]. $
This is an ordinary real projective plane in the coordinates
$ U-V, quad "i"(U+V), quad W, $
since the involution conjugates all three and changes their common sign. Here $"i"^2=-1$.

Consider the two cubics
$ E: V^3-U^3=U V W, quad F: V^3-U^3=-U V W. $
They are irreducible since each is linear in $W$ with relatively prime coefficients. Their common node is $[0:0:1]$, with the two coordinate directions exchanged by the real structure. The smooth real points are parametrized by $abs(t)=1$ as
$ P(t)=[t:t^2:t^3-1], quad Q(t)=[t:t^2:1-t^3]. #eq(2) $
Indeed $V/U=t$ gives the inverse on the smooth part. They are real since conjugating and applying the involution recovers the same projective point after scaling. Points of the two curves in (2) coincide exactly when the parameters agree and $t^3=1$.

A line has equation $a U+b V+c W=0$. Upon substitution of (2) the equation for $P$ becomes
$ c t^3+b t^2+a t-c=0. $
The one for $Q$ uses $-c$ in place of $c$. Thus three distinct marks from one of the curves are collinear if and only if the product of their parameters is one. When $c=0$ there is at most one nonzero parameter.

#mapref("OrchardSix.chord   ·   OrchardSix.chord_iff   ·   OrchardSix.Chart.red_chords")

#pagebreak()
= 3. The marks

Write $mu_d$ for the group of complex $d$th roots of unity. Choose a positive multiple $g$ of twelve, a primitive $(3g)$th root $xi$ and put
$ zeta=xi^g, quad H=mu_(3g), quad T=xi mu_g={t:t^g=zeta}. $
The element $zeta$ is a primitive cube root of unity. We have $T subset H$. No $t in T$ has $t^12=1$, since $12 divides g$. Both $H,T$ are closed under $(t,u) |-> (t u)^(-1)$.

Take three sets of marks
$ A={P(t):t in H}, quad B={Q(t):t in T}, $
$ C={R(c)=[1:c:0]:c^3=-1}. #eq(3) $
All are real. In particular $abs(c)=1$ for the third set. The first two sets are disjoint by §2 and the exclusion of $t^3=1$ from $T$. The three points of $C$ are on neither cubic. The total is
$ 3g+g+3=4g+3=n. $

For a common real affine chart, put $U=1$, $V=t$, $W=z$ and choose a nonzero real $a$ such that
$ L(t)=1-t+"i" a(1+t) !=0 $
at every parameter in $H$. This is possible by avoiding a finite set and covers $C$ as well, since $c^6=1$ for its three parameters. Then take
$ x=(1-t)/L(t), quad y=z/L(t). #eq(4) $
These ratios are real by $t overline(z)=-z$ and the analogous identities for $L(t)$ and $1-t$. The coordinate change preserves lines and degrees.

#mapref("OrchardSix.Size   ·   OrchardSix.has_chart   ·   OrchardSix.Chart.marks_card")

#pagebreak()
= 4. Why seven points are impossible

#lemma(2,"The extra directions",[
  No line through a mark of $C$ contains two marks of $B$.
])

Since $3 divides g$, $g+1$ is coprime to $3g$. The substitution $xi |-> xi^(g+1)$ therefore gives an automorphism of the cyclotomic field. This fixes all the parameters $c$ of $C$, since $c^g=1$. It takes every $t in T$ to $zeta t$.

On the points $Q(t)$ this action agrees with the projectivity
$ J: [U:V:W] |-> [zeta U:zeta^2 V:W]. $
In contrast to the field automorphism, $J$ cyclically permutes the points of $C$. If two points of $B$ were collinear with $R(c)$, applying the field automorphism and then $J^(-1)$ would put the same two points on a line with a second member of $C$. These two lines coincide. The line would be $W=0$, disjoint from $B$. #ending

#mapref("OrchardSix.Size.move_equation   ·   OrchardSix.Size.no_axis_pair")

The line $W=0$ has six marks, namely the three in $C$ and the three points $P(t)$ with $t^3=1$. Other lines meet $C$ in at most one mark. With such a mark present they have at most one point of $B$ by Lemma 2, and at most three points of $A$ by the cubic equation. Without a mark of $C$ the bound of six follows directly from the two cubic equations.

In particular the line cap of this configuration is exactly six. The verification in Lean uses equality of the minimal polynomials of $xi$ and $xi^(g+1)$ over $QQ$ to transport a single determinant identity.

#mapref("OrchardSix.Chart.one_blue   ·   OrchardSix.Chart.cap_six")

#pagebreak()
= 5. A family of six-point lines

For each $t in T$ take the line
$ L_t: t^2 U-t^(-2) V+W=0. #eq(5) $
The two parameter equations, up to sign, factor as
$ (u^2+t^2)(u-t^(-2))=0 quad "on" E, $
$ (u^2-t^2)(u+t^(-2))=0 quad "on" F. $
Thus on $L_t$ we have
$ P("i"t), quad P(-"i"t), quad P(t^(-2)), $
$ Q(t), quad Q(-t), quad Q(-t^(-2)). $
All six parameters are in $T$, since $4 divides g$ and $zeta^(-2)=zeta$. The three parameters in either row are distinct, since any collision would give $t^12=1$. The points from the two rows are distinct by §3.

Two such lines coincide exactly when their indices have equal squares, by the coefficients in (5). The two parameters $t,-t$ both belong to $T$, so there are $g/2$ distinct lines.

Each supplies $2 dot 3 dot 3=18$ ordered rich pairs with one point from each of $A,B$. No pair is repeated between distinct lines. Thus these lines alone give
$ 9g $
ordered pairs between the groups. We use only this contribution from (5) for now. Section 10 uses the much larger number of ordered triples on the same lines.

#mapref("OrchardSix.Size.first_size   ·   OrchardSix.Size.second_size   ·   OrchardSix.Chart.long_size")

#boxnote[
  The groups have sizes $3g,g$. This is an example where a term linear in the common divisor in a mixed-triple estimate is necessary. It comes from an identity valid for every nonzero complex parameter, restricted to a set of roots of unity.
]

#pagebreak()
= 6. The three extra marks

For every $R(c) in C$ and $t in T$, the following are collinear.
$ R(c), quad Q(t), quad P(-1/(c t)). #eq(6) $
The last parameter belongs to $H$. To check the identity write $b=-1/c$, so $b^3=1$. After multiplying the coordinates of $P(b/t)$ in (2) by $t^3$ its vector becomes
$ [b t^2:b^2 t:1-t^3]. $
Subtract the vector of $Q(t)$. The last coordinate vanishes and the ratio of the second to the first is $-1/b=c$. The two vectors are distinct since $t^3!=1$.

All three unordered pairs in (6) are new for this choice of $(c,t)$. With $R(c)$ given, either other point determines $t$. Given $Q(t)$ and the first-curve point, the parameter $-1/(c t)$ determines $c$. The first-curve point used here has parameter with $g$th power $zeta^(-1)$, so cannot be any first-curve point in §5. Its parameter also cannot have cube one.

There are $3g$ choices in (6), contributing $18g$ ordered pairs without any overlap with those already counted. On the fixed line $W=0$ we get another six ordered pairs internal to $C$ and eighteen between $C$ and the three first-curve flexes. These are again new by the preceding exclusions.

#mapref("OrchardSix.partner_line   ·   OrchardSix.Chart.mixed   ·   OrchardSix.Chart.separate")

The three additional marks cost a fixed number of points in the configuration. Each one contributes pairs with every point of the smaller group. The resulting linear contribution is essential to the density bound at the specified size.

#pagebreak()
= 7. The count

In either parameter set of size $v$, the product-one rule gives $v^2$ ordered triples before the requirement of distinct entries. Each pairwise equality excludes $v$ triples. Each intersection of two such exclusions, and the intersection of all three, consists of the triples with one repeated parameter satisfying $t^3=1$.

There are three such parameters for $H$ and none for $T$. Since each ordered pair internal to a group has only one formal completion in that group, we obtain the following lower bounds on rich ordered pairs.

#align(center)[#table(columns:2,align:(left,right),inset:(x:13pt,y:4pt),stroke:0.4pt+slate,
  table.header([Pairs counted],[Number]),
  [Internal to $A$],[$9g^2-9g+6$],
  [Internal to $B$],[$g^2-3g$],
  [Between $A,B$ in §5],[$9g$],
  [All ordered pairs from (6)],[$18g$],
  [Remaining pairs on $W=0$],[$24$],
  [*Total*],[$10g^2+15g+30$])]

Consequently the excess over the required count is at least
$ 10g^2+15g+30-5/8 (4g+3)^2 = 195/8. $
We have only used pairs whose richness was explicitly established. Other lines can increase the margin.

The cubic $E$ has exactly $3g$ marks. By Bézout any other curve of degree at most three which does not contain $E$ has at most nine of these and at most $g+3$ other marks. This gives at most $g+12 < 3g$. A degree-at-most-three equation containing $E$ must be a scalar multiple of its own. This proves Theorem 1. #ending

#mapref("OrchardSix.Chart.total_rich   ·   OrchardSix.six_lines   ·   OrchardSix.infinite_exception")

#pagebreak()
= 8. Checking the cubic maximum without Bézout

Here is the algebraic argument in the Lean proof. In the chart (4), set $k=a^2>0$. The first curve is the rational graph
$ D(x)y=N(x), $
$ D(x)=1-2x+(k+1)x^2, quad N(x)=-3x+6x^2+(k-3)x^3. $
In fact, using $x=(1-t)/L(t)$, $y=z/L(t)$, one has
$ L(t)^3 (N(x)-D(x)y)=4a^2 (1-t^3+t z). $
The right-hand side vanishes at exactly the first-curve marks in the configuration. The denominator $D(x)=(1-x)^2+k x^2$ is strictly positive on the real line. Also $N=4k x^3-3x D$, so the two polynomials are relatively prime.

Write an arbitrary cubic in the form
$ A(x)+B(x)y+F(x)y^2+J y^3, $
with degrees at most $3,2,1,0$ respectively. Ten points on the graph satisfying this equation give ten different roots of
$ A D^3+B N D^2+F N^2 D+J N^3. $
This polynomial of degree at most nine must vanish identically. Reducing modulo $D$ gives $D divides J$, hence $J=0$. Divide by $D$ and repeat to get $F=0$. A further division gives $D divides B$, so $B$ is a scalar times $D$, and $A$ is the negative of that scalar times $N$.

Thus a nonzero polynomial of degree at most three vanishing at ten of the first-curve marks has exactly the same zero set as the graph. Every putative larger cubic subset would contain at least ten such marks. This gives the bound for all the polynomials in the definition of Green 69.

#mapref("OrchardSix.Shows.on_graph   ·   OrchardSix.eliminate   ·   OrchardSix.cubic_rigidity")

#pagebreak()
= 9. Two independent verifications

The file #web(src)[SixLines.lean] starts with a general positive multiple $g$ of twelve. Its two final theorems use the original definitions of #web(green)[Green 69] in the pinned Formal Conjectures library. The second theorem quantifies over *every* lower bound on the size of the set.

The #web("verify-six.py")[replay] checks the file hash, compiles in an isolated directory and checks all 147 stated lemmas and theorems for dependency on axioms beyond propositional extensionality, classical choice and the quotient axiom. It then invokes the standalone kernel checker. The #web("six-audit.log")[log] includes the full statements. The argument in §§1–8 does not assume any result about the optimal guarantee. The separate results in §§10–11 below are written deductions.

The #web("check-six.py")[finite calculation] independently works in the quotient by the cyclotomic polynomial of order $3g$. It evaluates determinants exactly and counts every line at its first pair. It gives the following totals. Each column headed by an integer counts lines of that size.

#align(center)[#table(columns:7,align:right,inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  table.header([$g$],[$n$],[2],[3],[4],[6],[Rich pairs]),
  [12],[51],[450],[240],[0],[7],[1650],
  [24],[99],[1758],[954],[6],[13],[6186],
  [36],[147],[3966],[2160],[0],[19],[13530])]

For example the six additional four-point lines at $g=24$ show why the pair count in §7 is stated as a lower bound. The #web("six-check.log")[output] includes the mixed lines of the first example.

#boxnote[
  #labelt[Reproduction.] From this directory run #lean("python3 -I verify-six.py PATH") with the pinned Formal Conjectures checkout as #lean("PATH"). Run #lean("python3 -I check-six.py") for the finite check. The latter requires only the Python standard library.
]

#pagebreak()
= 10. A larger loss for selected triples

One can require $delta n^2$ ordered triples of distinct collinear marks instead of rich ordered pairs. Define $m'_(k) (n)$ with this alternative condition. The first-order fraction in #web("Several-cubics.pdf")[Several cubics] and the high-denominator formula of #web(flec+"#page=16")[An explicit bound] apply to it as well. At a small denominator, however, the extra completions of one pair can make a substantial difference.

#theorem(3,"Eight steps below the ceiling",[
  For $delta=5/8$, $k>=6$ and any positive multiple $g$ of twelve,
  $ m'_(k) (4g+12)<=3g. $
  The integer in (1) at this size is $3g+8$.
])

Use all ordered triples in the previous construction. The internal counts in §7 already count triples. Each six-point line of §5 supplies $6 dot 5 dot 4=120$ ordered triples, of which $2 dot 6$ are internal to the groups. The line $W=0$ supplies another $120-6=114$ beyond the internal triples. Each triple in (6) supplies six orderings. All the indicated extra triples are disjoint, since each determines a line and those in (6) contain a point of each of the three sets.

The total is at least
$ 10g^2-12g+6+108 g/2+114+18g=10g^2+60g+120. $
Add nine further marks off both curves, each avoiding all lines determined by the previous marks. This is possible by avoiding a finite union of proper algebraic subsets at each step. The line cap remains six. A cubic different from $E$ has at most $9+g+12<3g$ marks since $g>=12$. The required triple count is
$ 5/8(4g+12)^2=10g^2+60g+90. $
The original triples suffice. #ending

#pagebreak()
= 11. The transition at thirteen eighteenths

Let $p>q$ be coprime positive integers. Write $t=p+q$, $x=p/t$ and $delta=(p^2+q^2)/t^2$. For the two parameter sets in (2) now take
$ xi mu_(p g), quad xi mu_(q g), $
using the same $xi$ as in §3. They are closed under completion and both contain $T=xi mu_g$. Their intersection as parameter sets is precisely $T$ by coprimality. Since $T$ contains no cube root of one the two planar sets are disjoint. Omit the three extra marks in (3).

Every six-point line of §5 remains. With $r>=0$ fixed further marks chosen as in §10 the configuration has $n=t g+r$, cap six, maximum cubic size $p g$ for large $g$, and at least
$ (p^2+q^2)g^2+(54-3t)g $
ordered triples. This follows by the same subtraction of twelve internal triples per six-point line. The required count is at most this whenever
$ (54-3t-2delta t r)g>=delta r^2. #eq(7) $

In particular take $p=5$, $q=1$, $r=4$. Here $delta=13/18$, $x=5/6$ and $D=0$, the sign transition of the additive term. Inequality (7) holds for every $g>=12$, giving
$ m'_(6) (6g+4)<=5g, quad ceil(x n+D)=5g+4. $
The cubic bound here also holds starting at $g=12$ by $9+g+4<5g$.

More generally if $p>5q$ and $p+q<=18$, take $r=0$. Then $D>0$ and (7) holds, so (1) fails in this formulation for all these fractions along the indicated sequences. These conclusions in §§10–11 concern the triple condition. The rich-pair exception proved in §§1–8 uses the additional three points and the separate pair count.
