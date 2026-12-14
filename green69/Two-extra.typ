#set document(title:"Two more marks on the nodal construction",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[TWO EXTRA MARKS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let res="Residues.pdf"
#let ff="Four-five.pdf"
#let eig="Eight-terms.pdf"
#let proof="FourFifths.lean"
#let fixed="check-fixed.py"
#let verify="check-four-fifths.py"
#let ord=math.op("ord")
#let lcm=math.op("lcm")
#format[Two more marks on the \ nodal construction]
#v(6pt)
#text(fill:muted,size:11pt)[A sharp result over a fixed field · 14 December 2026]
#v(9pt)

Two nodal cubics and three extra points give an infinite family for #web(green)[Green 69]. We want two more points while keeping the maximum on a cubic and allowing at most four points on a line. How many rich ordered pairs can these two points add?

#boxnote[
  #labelt[An exact gain.] In the normalized coordinates of this note, if both points are defined over $QQ(exp(2 pi i/12))$, the maximum gain is #labelt[54] for every order considered here. The same two points always attain it. The resulting 77-point example has 4,038 rich pairs and a maximum of 60 on a cubic.
]

The proof reduces the optimization at infinitely many orders to one calculation on 15 points. It uses a classification of secants through a fixed-field point and a finite computation with cyclotomic integers. See Sections 6–13. The field restriction matters.

Without any field requirement a simple construction gives at least 18 more pairs. With this choice #web(proof)[the Lean proof] gives the infinite family for the two-mark saving in #web(res)[_The rounding error in every residue class_]. An example has 197 points and at least 26,394 rich ordered pairs. The fixed-field upper bound is a written proof with exact computations.

#pagebreak()
= 1. Two theorems

Let $g=3N$ with $N$ positive and coprime to six. A rich pair is an ordered pair of different marks whose line contains another mark. Write $R$ for their number. The maximum on a cubic includes every nonzero polynomial of total degree at most three.

#theorem(1,"Two extra marks",[
For $g>=39$ there is a set of $n=5g+2$ points in the real affine plane with line cap four, maximum $4g$ on a cubic and
$ R >= 17g^2+15g-48 > 17/25 n^2. $
])

For density $17/25=(4/5)^2+(1/5)^2$ the rounded baseline of #web(res)[_The rounding error_] is
$ ceil(4/5 n-1/2)=4g+2. $
Theorem 1 gives infinitely many savings of two marks. It is unconditional and verified in Lean. In particular $g=39$ gives $n=197$, maximum 156 and baseline 158.

#theorem(2,"A fixed pair for all orders",[
Start with the $5g$ marks in Section 2. Add any two distinct real points defined over $K=QQ(exp(2 pi i/12))$ in those coordinates, off the first cubic and distinct from all earlier marks. Subject to line cap four, the largest possible value is
$ R = 17g^2+15g-12. $
For $g>=15$ it is attained with maximum $4g$ on a cubic and beats $17/25 n^2$.
])

Here the same pair realizes every size. Both results are about a specific construction. The general upper bounds on possible savings for large $n$ are addressed separately in #web(res)[_The rounding error_].

#mapref("OrchardFour.four_fifths   ·   example_197   ·   infinite_saving")

#pagebreak()
= 2. Coordinates and shared marks

Let $mu_s$ denote the complex $s$-th roots of unity. Set
$ xi=exp(2pi i/12), quad gamma=xi^2, quad kappa=xi^4, quad rho=exp(2pi i/9). $
In the chart $[1:t:z]$ take
$ P(x)&=(x,f(x)), quad f(x)=x^2+gamma/x, quad x in H=mu_(4g), \
  Q(y)&=(y,k(y)), quad k(y)=gamma y^2+1/y, quad y in G=mu_g, \
  W_c&=(c,0), quad c^3=-1. $
Write $A,B,W$ for the three sets. The homogeneous equations in $[u:v:w]$ are $u v w=v^3+gamma u^3$ and $u v w=gamma v^3+u^3$. Their common node is $[0:0:1]$.

These points are real for the real structure
$ [u:v:w] mapsto [overline(v):overline(u):gamma overline(w)] . $
A real point away from the node has $abs(t)=1$ and $z=gamma t overline(z)$. To see an ordinary real affine drawing put $T=rho t$, $Z=rho^2 z$. Then $T overline(Z)=-Z$. Take any real $a!=0$ avoiding the finitely many zeros of $D=1-T+i a(1+T)$ for the chosen points. Both
$ (1-T)/D, quad Z/D $
are real and give an invertible projective change. On the first cubic $Z=T^2-1/T$. This curve is irreducible since its original polynomial in $w$ is primitive and linear over $CC[u,v]$.

The two marked groups meet at precisely $S=P(mu_3)=Q(mu_3)$. The line $z=0$ misses both groups since $9$ does not divide $4g$ and $-gamma,-1/gamma$ are primitive cube roots. Thus there are $5g$ marks. Membership in $K$ is always tested before changing the chart.

#mapref("FourGroups   ·   FourPlane   ·   FourMarks   ·   SixLines")

#pagebreak()
= 3. Lines with four marks

Internal collinearity of three distinct labels on $A$ means $x_1 x_2 x_3=-gamma$, and on $B$ it means $y_1 y_2 y_3=-1/gamma$. These are the constant terms of the two monic cubic equations on a line, with sign reversed. In particular a pair in one group has a third intersection in the group, possibly coincident. The three common labels have product one. Each pair of them has a repeated third intersection on both curves.

A nonvertical line has equation $z+b t+a=0$. If it joins two marks from one group and a mark exclusive to the other, then
$ a b=gamma. #eqn(1) $
This is the conic test of #web(eig+"#page=19")[_Eight terms_, §18]. Use $3m=4g$. Then $m=4N$ is even and $gamma^m != 1$. The odd order of $G$ gives one of the two odd-order tests in either orientation, after dividing the coefficients by $gamma$ on reversing the roles. The result is checked in Lean, including the classification of the vanishing sum on which the test rests.

Put $v=-b$. The line is $z=v t+gamma/v$. The possible labels are
$ P: x=v " or " x^2 v=gamma, quad Q: gamma y=v " or " y^2 v=1. #eqn(2) $
The two alternatives for the small group give respectively $v^g=-1$ and $v^g=1$. Each gives at most one label. A center would require $v^2 c=-gamma$, impossible on taking $g$-th powers.

If a line has five marks it has at most one center and at least four marks of the two groups. Each group contributes at most three, so (1) applies and yields a contradiction. This proves the cap.

#mapref("FourNets   ·   FourCoefficients   ·   Picture.cap")

#pagebreak()
= 4. Counting the first $5g$ marks

In a group of order $m$ the internal triples account for $m^2-3m$ ordered pairs. Remove the diagonal and the pairs for which the third intersection coincides with the first or the second mark. All three lists have size $m$ and are disjoint because there are no flexes among the marks. The two internal counts have no overlap since no shared pair is rich internally.

For each exclusive $Q(y)$, take $v=gamma y$ and $v=1/y^2$. Both belong to $mu_(2g)$. Each gives three distinct exclusive marks on $A$ in (2). Indeed $gamma/v$ has two square roots in $H$ and $v^3!=gamma$ since $9$ does not divide $4g$. Also $v^3!=plus.minus 1$ since $y^3!=1$ and $g$ is odd. The lines are distinct and each gives six further ordered pairs.

The three centers give six ordered pairs on their common line. They give a further 18 on the three sides of the common triangle. Indeed
$ W_c, quad Q(y), quad P(c^2/y) #eqn(3) $
are collinear by substitution, and for distinct common labels $x,y$ take $c=-(x y)^2$. For each of the $g-3$ exclusive small marks all three choices in (3) give exclusive partners. Count six ordered pairs for each match. These pairs do not overlap since each center map is injective, and two given exclusive endpoints determine the center. No conic line in the preceding count contains a center.

Thus
$ R >= (4g)^2-12g +g^2-3g+12(g-3) \
  +6+18+18(g-3) = 17g^2+15g-66. #eqn(4) $
In Section 11 we prove equality. The inequality is enough for the Lean result.

#mapref("FourCenters   ·   FourTriangle   ·   FourConic   ·   NineMatches")

#pagebreak()
= 5. Eighteen more pairs

Use the real affine drawing of Section 2. Choose two different exclusive labels $y_1,y_2$ of the small group. On either vertical $t=y_j$ the only marks are $P(y_j)$ and $Q(y_j)$. Indeed $y_j$ cannot be a center parameter. The change to the real chart takes these lines to verticals with different first coordinates.

Take $r=P(1)$. Choose a line of variable finite slope through $r$ and mark its two intersections $p,q$ with these verticals. As the slope varies each new ordinate ranges bijectively over the reals. Exclude old points and all intersections with nonvertical lines through two old points. This forbids only finitely many choices of slope.

#boxnote[
  Three lines account for the entire increase. The old pair on each vertical gains a third mark, giving six rich ordered pairs. The triple $p,q,r$ gives six more. All other pairs involving a new point are ordinary.
]

Each new vertical has three marks. A nonvertical line meeting a new mark has at most one old mark and at most two new marks. Both new marks are off the first cubic since each vertical meets its graph only once in the affine chart.

The first cubic thus contains exactly $4g$ marks. A different cubic has at most nine of these and hence at most $9+g+2$ marks in total by Bézout. In Lean this uses the polynomial restriction argument of #web("Six-lines.pdf")[_An infinite rounding exception_]. Now subtract the density threshold from (4) plus 18. The resulting lower bound is
$ (35g-1268)/25>0 quad (g>=39). $
This proves Theorem 1. #ending

#mapref("VerticalPair   ·   PairGain   ·   FourFifths")

#pagebreak()
= 6. Which secants pass through a fixed point?

Call a mark of the initial configuration basic if its label belongs to $mu_12$, including the three centers. There are just 15 basic marks, since $G inter mu_12=mu_3$. They form the configuration at $g=3$. For the rest of the proof a fixed point means a real projective point defined over $K$ in the coordinates of Section 2.

#theorem(3,"Fixed points of secants",[
If a line joins two distinct marks from $A union B$ and at least one of the two marks is not basic, every fixed point on the line satisfies the following conditions according to the two labels used.

+ For two $P$ labels it is a basic point of $A$.
+ For two $Q$ labels it is a basic point of $B$.
+ For one of each it is a basic endpoint, the node with $x=y$, or a center $W_c$ with $x y=c^2$.
])

First, a line defined over $K$ can contain no nonbasic mark. In fact for a parameter $t in H$ let $d=ord(t^12)$. Then $d divides N$ and $t$ belongs to $mu_(12d)$. The field $K(t)$ is the full cyclotomic field of order $12d$ since $t^12$ has order $d$ prime to 12. Its degree over $K$ is $phi(d)$ by the cyclotomic degree formula. For $d>1$ this is at least four. A line gives a nonzero polynomial in $t$ of degree at most three on each curve.

This observation settles joins having a basic endpoint. Two distinct fixed points would determine a fixed line. It also settles lines through the node, which require identical labels. Henceforth assume the two labels are nonbasic and write the further fixed point as $(b,Z)$ with $b!=0$.

#pagebreak()
= 7. A test at each prime

Take the two labels $x,y$ and put
$ d=lcm(ord(x^12),ord(y^12)), quad m=12d. $
Write $x=zeta^i$, $y=zeta^j$ with $zeta=exp(2pi i/m)$. Then $gcd(i,j,d)=1$. All equations in the next two sections have coefficients in $K$.

Fix a prime $p divides d$. A Laurent polynomial relation with at most ten monomials can be grouped by the values
$ i u + j v mod p $
of the exponent pairs $(u,v)$. Let $B_s$ denote the sum of all the terms in class $s$, including their coefficients. The automorphisms given by raising $zeta$ to the powers $1+t m/p$, for $t$ modulo $p$ with $1+t m/p$ prime to $m$, fix $K$. With $omega=zeta^(m/p)$ the conjugate equations are
$ sum_(s=0)^(p-1) B_s omega^(s t)=0. $

#lemma(4,"Separation of classes",[
If $p^2 divides d$ or $p>=11$, all the class sums vanish individually.
])

If $p^2 divides d$ every $t$ works. Otherwise only one $t$ is missing. In the first case use Fourier inversion. In the second the vector of sums must be a scalar multiple of a character. At least one class is empty since $p>10$, so the scalar vanishes. #ending

If such a prime exists, no nonempty class can consist of a single nonzero term. We apply this test with projection direction $(1,r)$ where $r=j/i$ modulo $p$ when $i$ is nonzero modulo $p$, and direction $(0,1)$, denoted by $infinity$, otherwise. The remaining possibilities $d=5,7,35$ are checked in Section 10.

#pagebreak()
= 8. Two labels on the same curve

Use a curve with ordinate $f_(lambda) (x)=x^2+lambda/x$, where $lambda=gamma$ on the first curve. For the second, divide all ordinates by $gamma$ and use $lambda=1/gamma$. Denote the fixed ordinate after this change by $Z$. Since $x!=y$, collinearity after division by $x-y$ gives
$ x y-lambda/x-lambda/y-b x-b y+b lambda/(x y)+Z=0. #eqn(5) $
The only directions without a singleton for a prime as in Lemma 4 are
$ 0, quad infinity, quad -1. $
This holds with or without the constant term.

At direction zero the terms of class one give $x(y-b)=0$, so $b=y$, which forces the second label to be basic. Direction $infinity$ is symmetric. At direction $-1$ the class of $x$ gives $-b x-lambda/y=0$. Hence $x y=-lambda/b$. The remaining equation gives $Z=f_lambda (b)$. This is the third intersection. It is in the designated group by closure, and is basic by the degree argument of Section 6.

#labelt[Checking the directions.] For (5) and the next equation the script #web(fixed)[check-fixed.py] tests every direction for $p=5,7,11,13,17,19$. This suffices at all larger primes. Indeed all components of exponent differences have absolute value at most three. Two such differences are parallel modulo $p>18$ precisely when they are parallel over the rationals, by the determinant bound 18. A direction producing any coincidence must annihilate some such difference. For each possible difference the entire partition into equal classes is therefore the same as for $p=19$. The directions zero, infinity and $plus.minus 1$ correspond to the same rational directions at every such prime.

#pagebreak()
= 9. One label on each curve

With $P(x)$ and $Q(y)$ the equation is
$ gamma x y^2+x/y-b gamma y^2-b/y-x^2 y \
  -gamma y/x+b x^2+b gamma/x-Z x+Z y=0. #eqn(6) $
Now the directions are $0,infinity,1,-1$, together with $2,1/2$ only at $p=7$ and $Z!=0$. Use the check in Section 8.

The first two would force $b=y$ or $b=x$ from the quadratic terms. At direction one, the classes of weights three and two give respectively
$ gamma y=x, quad x^2=gamma y^2, $
which is impossible since $gamma!=1$.

At direction $-1$ the weight-two equation gives $b x y= -1$. Those of weights one and minus one give
$ Z=b^2+1/b, quad Z=gamma(b^2+1/b). $
Hence $b^3=-1$, $Z=0$ and $x y=b^2$. This gives exactly the center possibility.

At $p=7$ and direction two, the classes five and six give
$ gamma x y^3=b, quad x^2=-b gamma y. $
It follows that $x=-gamma^2 y^4$ and $b=-gamma^3 y^7=y^7$. Since $b$ belongs to $K$ and is a root of unity in $H$, it belongs to $mu_12$. Consequently $y^84=x^84=1$ and $d divides 7$. But Lemma 4 at $p=7$ required $49 divides d$. For direction $1/2$ interchange the groups, dividing the ordinate by $gamma$ and replacing $gamma$ by $gamma^(-1)$. Again the coefficient has cube $-1$, giving the same contradiction.

This proves Theorem 3 whenever there is a prime to which Lemma 4 applies.

#pagebreak()
= 10. The three remaining orders

Take $d=5,7,35$ in Section 7. For two large labels run over unordered distinct exponents modulo $12d$. For two small labels use multiples of four. For mixed pairs use a general first exponent and a multiple of four for the second. In every case require $gcd(i,j,d)=1$. All pairs of labels in the original groups with this $d$ occur since $gcd(12d,g)=3d$.

For each pair consider the lines obtained by multiplying both exponents by every unit modulo $12d$ congruent to one modulo twelve. A fixed point on the original line would lie on all these lines.

#align(center)[#table(columns:5,inset:(x:10pt,y:7pt),stroke:0.45pt+slate,align:center,
  table.header([$d$],[Pairs $P P$],[Pairs $Q Q$],[Pairs $P Q$],[Rank three]),
  [5],[1,704],[102],[864],[1,416],
  [7],[3,420],[207],[1,728],[3,474],
  [35],[82,800],[5,148],[41,472],[121,896])]

The last column counts pairs over the three types whose conjugate line equations have rank three. These numbers and the remaining cases are checked in #web(fixed)[check-fixed.py]. See the #web("fixed-check.log")[log] for the primes and the complete split.

#labelt[Certificates.] Reduce a primitive root of order $12d$ to a residue of precisely that order modulo a certified prime. Compute a line by a cross product. In every orbit two reduced lines are distinct. A third line missing their intersection proves rank three in characteristic zero. In every other case the program gives the fixed point by an exact exponent identity. It is an endpoint, the third parameter, the node or a center as in (3). These identities prove membership over the complex numbers. Since that point is fixed and two lines are distinct, it is the only one. This proves Theorem 3. #ending

#pagebreak()
= 11. The exact count before either addition

We now check that (4) has no omissions. First consider the lines missing the centers. An internal rich line already counted on either curve acquires an extra mark only on the conic of (1). Indeed it then has two marks on one side and another exclusive to the other. The same test applies to a rich line on the union of the curves with no internal triple. But (2) permits at most one small label, and this label must be exclusive when the line contributes anything new. Such a line was counted in Section 4, with three large labels and exactly one small label.

Consider a line containing a center. If it contains two basic marks and a nonbasic one, this contradicts Section 6 since the line is defined over $K$. With only basic marks the rich lines through centers are the line of centers and the three sides of the common triangle. This follows by the 15-point check of Section 13, or by the group count below.

Otherwise a rich line here would need a center and at least two nonbasic marks. If both marks are on one curve, this contradicts Theorem 3 since the center is off both curves. For one on each curve the theorem forces (3). Thus there is exactly one match on this line. All these cases are disjoint.

#boxnote[
  #labelt[The 15-point check by counting.] At $g=3$ there are 18 internal triples on the large group and none on the small group. In addition the line of centers and the three sides give four triples. The computation gives exactly 22 triples and no larger lines.
]

Consequently the number of ordered rich pairs before the two additions is exactly
$ R_0=17g^2+15g-66. $

#pagebreak()
= 12. All new rich lines are basic

For any finite set of distinct fixed additions outside the original marks and off the first cubic, a rich line meeting an addition consists entirely of fixed points. Indeed if it contains two fixed points the line is defined over $K$. If it contains just one fixed point, it joins two nonbasic marks and we can use Theorem 3. Every possibility listed there is either an old mark or the node. The latter is on the first cubic.

Thus the change in the number of rich pairs is exactly the change made by the same additions to the basic 15 points. The resulting line cap is at most four if and only if this holds for the basic points with their additions. In particular any gains from this fixed set of additions are independent of $N$. The initial configuration already has the required cap.

#labelt[Two additions.] There are 39 ordinary lines and 22 three-point lines in the basic configuration. Call them the 61 old lines. Write $h(p)$ for the number of old lines through a new point $p$. For additions $p,q$ preserving the line cap, let $s$ be the number of original points on their join. The exact gain in ordered rich pairs is
$ 6(h(p)+h(q)+bold(1)_(s=1)). #eqn(7) $

In fact growing an ordinary line from two marks to three, or a triple from three to four, adds six rich ordered pairs. If $s=2$ the ordinary line is counted twice and correctly gains twelve. If $s=1$ the new line gains six and was previously absent. If $s=0$ it gains nothing. The other cases are ruled out by the cap.

#pagebreak()
= 13. The optimum is nine units

Consider intersections of pairs of the 61 old lines away from the 15 old marks. The following counts are certified by #web(fixed)[check-fixed.py].

#align(center)[#table(columns:5,inset:(x:13pt,y:7pt),stroke:0.45pt+slate,align:center,
  [Lines at the intersection],[2],[3],[4],[5],
  [Number of intersections],[1,011],[40],[6],[3])]

For an upper bound it suffices to do this calculation after reduction. Every pair of old lines with disjoint old marks stays distinct and intersects away from the old marks, since every reduced incidence of the old marks lifts. Hence a new point meeting at least two old lines reduces to one of the recorded intersections. This proves $h<=5$.

For a gain above nine units of six both new points must have $h>=4$. At each of the nine candidate intersections every incident reduced line lifts through the same point, by exact determinants over the cyclotomic integers. In particular distinct candidate points cannot coalesce under this reduction. For each of the 36 pairs check the join, lifting all its reduced old incidences. Six pairs violate the cap. Six give eight units, and 24 give nine units.

Take the additions
$ (-1,kappa), quad (xi^(-1),1+xi). $
They satisfy the real structure of Section 2, are off the first cubic, have $h=5,4$ respectively and have no old point on their join. They give 54 pairs. For $g>=15$ the largest cubic size follows as in Section 5. Subtracting $17n^2/25$ from $R_0+54$ gives
$ (35g-368)/25>0 quad (g>=15). $
This proves Theorem 2. #ending

#pagebreak()
= 14. Checking the examples

#align(center)[#table(columns:6,inset:(x:9pt,y:7pt),stroke:0.45pt+slate,align:center,
  table.header([Size],[Gain],[2 marks],[3 marks],[4 marks],[Rich pairs]),
  [77],[54],[907],[619],[27],[4,038],
  [107],[54],[1,771],[1,222],[39],[7,800],
  [197],[18],[6,109],[4,255],[72],[26,394],
  [197],[54],[6,091],[4,255],[75],[26,430],
  [257],[54],[10,411],[7,297],[99],[44,970])]

Each of the three middle counts gives the number of lines of the indicated size. For the gain of 18 in this table use $t=exp(2 pi i/g)$ and its square as the two verticals. Take the line
$ z=101-100 gamma+(101 gamma-100)t. $
It passes through $P(1)$ and is real for the real structure in Section 2. These particular coefficients are only for the finite check. The general construction in Section 5 chooses a slope by avoiding a finite list.

#web(verify)[check-four-fifths.py] recomputes all the incidence tables. It first groups rays in a finite field, where the marks stay distinct. It then verifies every reported collinearity in characteristic zero by reduction modulo the cyclotomic polynomial. This checks both inclusion directions. See the #web("four-fifths-check.log")[full counts]. Keep #web("check-small-caps.py")[check-small-caps.py], check-six.py and check-fractions.py in the same directory.

#boxnote[
  The entry for 197 points with gain 18 has
  $ 2 dot 6109+6 dot 4255+12 dot 72 = 197 dot 196 $
  and surplus $26 394-(17/25)197^2=97/25$ ordered pairs over the required real threshold.
]

#pagebreak()
= 15. What is verified

#labelt[Lean.] The proof of Theorem 1 is in #web(proof)[FourFifths.lean] and its imports. It constructs real points, bounds every collinear subset, counts rich ordered pairs in the original definition, exhibits a largest cubic and bounds every nonzero polynomial of total degree at most three. It proves a lower bound for the rich ordered pairs. The 197-point instance is existential. The proof does not depend on the qualitative solution, the stability theory, or the numerical checks here.

Rebuild from the archive root with a built checkout of the pinned Formal Conjectures version. The #web("../verification/four-fifths.log")[verification log] records the source hashes, kernel replays and axiom checks.

#lean("python3 -I verify.py PATH FourFifths")

#labelt[Written.] Theorems 2 and 3, the exact count (4) and the optimality argument for (7) are mathematical arguments outside Lean. The finite reductions are part of these arguments. From the directory of this note run

#lean("python3 -I check-fixed.py") \
#lean("python3 -I check-four-fifths.py")

#labelt[Background.] The two groups, three centers and the initial $4/5$ example are from #web(ff)[_Rounding at four or five points per line_] and #web(res)[_The rounding error in every residue class_]. The conic criterion uses #web(eig)[_Eight terms and a deficit of eighteen pairs_]. The broader question of additive errors is motivated by #web("https://hexagonmath.org/pdf/2612.01655v1")[Nempnett Thrubwell, _Collinear triples, cubic curves and visibility Ramsey_]. The qualitative Lean solution of Green 69 is due to #web(repo+"pull/286368")[\@CongressionalInsights]. See the separate #web("Revision.md")[revision guide] for credits and the exact theorem.
