#set document(title:"Eight terms and a deficit of eighteen pairs",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[EIGHT TERMS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let tr=math.op("tr")
#let mix="Sharp-mixing.pdf"
#format[Eight terms and a deficit \ of eighteen pairs]
#v(6pt)
#text(fill:muted,size:11pt)[A torsion calculation for Green 69 · 14 December 2026]
#v(9pt)

There is a borderline case in the problem of forcing many points onto one cubic by counting lines with at least three points. Two groups on different cubics have sizes $7g$ and $g$. Their internal counts fall short by $24g$ ordered pairs. The lines joining the groups can supply exactly this much to first order.

#boxnote[
The constant term decides the question. In the normalized configuration below there are $8g$ points. With at most five points per line, the number of rich ordered pairs is at most
$ 50g^2-18. $
This is sharp, for instance with $gamma$ of order six and $g=30P$ for primes $P>5$. With at most four points per line the exact count is $50g^2-66$.
]

The calculation uses an equation in eight roots of unity, sorted into three classes by a power map. Its exceptional chords come from triangles or regular pentagons. Distinguishing them also gives a way to construct examples with many four-point lines at other densities.

The root-of-unity classification, the label bounds and specific counting implications have Lean proofs. The passage through the geometry of the two curves is a written proof. See Section 19 for the precise division.

#pagebreak()
= 1. The configuration

Write $mu_n$ for the complex $n$-th roots of unity. Let $6 divides g$, $g>0$, and choose $gamma in mu_g$ which is neither a square nor a cube *in that group*. Thus the order of $gamma$ has the full two-part and three-part of $g$. Take
$ P(x)&=[x:x^2:x^3+gamma], quad x in mu_(7g), \
  Q(y)&=[y:y^2:gamma y^3+1], quad y in mu_g, \
  W_c&=[1:c:0], quad c^3=-1. #eqn(1) $

A rich ordered pair consists of different marks whose line contains another mark. Write $R$ for their number. The two sets of marks on the curves share exactly the three marks $S$ of parameters in $mu_3$. The $W_c$ are three additional marks. These are real planar configurations in the sense of Section 2.

#theorem(1,"The exact borderline",[
If every line has at most five marks, then $R<=50g^2-18$. For $gamma$ of order six the line cap of five always holds, and
$ R=cases(50g^2-18 & "if" 5 divides g, 50g^2-66 & "if" 5 divides.not g). $
The maximum line size is five in the first case and at most four in the second. For every other permitted $gamma$ at cap five we have $R<=50g^2-42$ and some line has five marks.
])

Here the density required at the fraction $7/8$ is
$ ((7/8)^2+(1/8)^2)(8g)^2=50g^2. $
The theorem concerns this specific configuration. The reduction from general sets is given in the accompanying paper on line caps four and five.

#pagebreak()
= 2. Two real cubics

Use coordinates $[U:V:W]$. The involution
$ [U:V:W] |-> [overline(V):overline(U):gamma overline(W)] $
defines a real plane. Indeed we can use coordinates $U+V$, $i(U-V)$ and $W/sqrt(gamma)$, choosing either square root. All the indicated projective points are fixed by the involution. A real line at infinity avoiding the finite set gives a real affine configuration with the same incidences.

The curves $E,F$ parametrized by $P,Q$ have equations
$ U V W= V^3+gamma U^3, quad U V W=gamma V^3+U^3. $
They are irreducible since each equation is linear in $W$ with relatively prime coefficients. Their common node $[0:0:1]$ is unmarked. A line through the node has at most one smooth point on each curve, with the same parameter, and at most one of the centers $W_c$.

Away from the node the two parametrizations are injective, with inverse $V/U$. Their common parameters satisfy $x^3=1$. The line $W=0$ has just the three centers among our marks. Indeed $x^3=-gamma$ and $y^3=-1/gamma$ are impossible in $mu_(7g)$ since $gamma$ is a noncube, $-1$ is a cube, and the index seven is prime to three.

On a line missing the node the three intersection parameters on $E$ multiply to $-gamma$, and those on $F$ to $-1/gamma$. Thus any two marked intersections on one side supply the third in that group, allowing repetitions. Neither group has a marked flex.

#pagebreak()
= 3. Lines and labels

A line off the node has equation $a U+b V+W=0$. Its two polynomials are
$ T^3+b T^2+a T+gamma, quad gamma T^3+b T^2+a T+1. $
The conic $a b=gamma$ of lines will be counted separately. A pair of opposite roots of either polynomial forces this relation. For example, on $E$ the polynomial then factors as $(T^2+a)(T+b)$.

Take three roots $x u,y u,z u$ of the first polynomial, allowing multiplicity, and a root $u$ of the second, off $E$. Thus $u^3!=1$. The ratios $x,y,z$ differ from one. Vieta’s relations give
$ x y z u^3&=-gamma, \
  a&=(x y+x z+y z)u^2, quad b=-(x+y+z)u. $
Substitution at $u$ gives
$ gamma-x-y-z+y z+x z+x y-(x y z)/gamma=0. #eqn(2) $

A *label* is the triple $(u,a,b)$ for a line off the conic with two different marked points on $E$ and a marked point $Q(u)$ off $E$. The same line can have several labels. We sometimes enlarge both groups to $mu_(7g)$, still excluding $u^3=1$.

There is also a reverse orientation. Divide the last coordinate by $gamma$ and interchange the two sides. The parameter $gamma$ becomes $1/gamma$. Both equations and the conic condition have the same form.

#mapref("GreenMixing.Cycles.Mixed.toRay   ·   Label.coeff")

#pagebreak()
= 4. A general label theorem

The following statement will also apply to different group sizes. Let $m$ be positive and even. Assume $gamma in mu_(3m)$ and $gamma^m != 1$. Allow all of $mu_(3m)$ on both sides. A label requires two distinct points on the first cubic and a point off it on the second, as in Section 3.

#theorem(2,"Exceptional labels",[
+ If $gamma^3=-1$ there are at most twelve labels. On each labelled line the three roots on the first side are different. Exactly one has cube one. The other two and $u$ have fifteenth power $-1$, with $u^3!=-1$.
+ If $gamma^15!=-1$ there are at most three labels on lines which contain fewer than two of the common points.
+ If $gamma^15=-1$ and $gamma^3!=-1$, the order of $gamma$ is thirty.
])

For Theorem 1 we use $3m=7g$. In the third case the group $mu_g$ itself must contain all thirtieth roots. Section 12 gives a line of size seven.

#boxnote[
The arithmetic condition on $m$ selects one term of (2) whose image under a cubic character is nontrivial. It allows a short classification via Galois conjugacy. The one external algebraic input beyond elementary field theory is the irreducibility over the rationals of the cyclotomic polynomial, included in the Lean argument.
]

#pagebreak()
= 5. Four reciprocal pairs

Put $rho^2=-x y z=gamma/u^3$ and divide (2) by $rho$. Its terms are four numbers and their reciprocals. Write
$ A=gamma/rho, quad B=-x/rho, quad C=-y/rho, quad D=-z/rho. $
All lie in $mu_(6m)$, and
$ A B C D=u^3, quad A^2=gamma u^3, quad A/(B C D)=gamma. #eqn(3) $
In particular $A^(2m)=gamma^m!=1$. We also have
$ x C D=y B D=z B C=-1. $

There is no cancellation between $A$ and either entry of a different pair. Indeed (2) gives
$ (gamma-x)(gamma+y z)=-gamma(x-1)(y+z). $
The right-hand side is nonzero off the conic. The same holds for the other two ratios.

Put $tr T=T+T^(-1)$ for nonzero $T$. Our system is now
$ tr A+tr B+tr C+tr D=0, quad (A B C D)^(2m)=1. $
The next three sections classify this system using only the root orders, the distinguished class of $A$ and the six noncancellations just established.

#mapref("GreenMixing.Cycles.Ray.separate   ·   Ray.reciprocal")

#pagebreak()
= 6. Comparing the classes

Write $n=2m$, $w=A^n$. The $n$-th powers of the eight terms are $1,w,w^(-1)$ with $w$ a primitive cube root. Write $H,J,K$ for the sums of the terms in classes $w,w^(-1),1$ respectively.

For an integer $s>=1$ with $3 divides.not 1+s n$, raising each term to the power $1+s n$ preserves their zero sum. Indeed the exponent is coprime to $3n$. Express the original sum as a polynomial with integer coefficients evaluated at a primitive $(3n)$-th root. The minimal polynomial divides that polynomial. The new evaluation point is another root of the same minimal polynomial.

Consequently
$ H+J+K=0, quad w^s H+w^(-s) J+K=0. $
For $s=1$ or $2$ this gives $H=w^s K$ whenever allowed, by eliminating $J$ and using $1+w+w^2=0$. If $3 divides n$ we may use both and get $H=K=0$. Otherwise choose $s$ with $s n equiv 1 mod 3$. Thus
$ H=0 quad "or" quad (3 divides.not n, quad H=t K, quad t^n=w), #eqn(4) $
where $t=w^s$ is primitive of order three.

If $3 divides.not n$, every term of the $w$ class divided by $t$ belongs to $mu_n$. In particular, cubing these quotients preserves any vanishing sum of them and elements of $mu_n$. We use this a second time in the next section.

#mapref("power_sum   ·   all_powers   ·   Classes.conclusion")

#pagebreak()
= 7. Two short vanishing sums

Here $n$ is even with $3 divides.not n$.

#lemma(3,"Five terms",[
Five elements of $mu_n$ with zero sum form a regular pentagon.
])

Let $p_j$ be the sum of their $j$-th powers and $e_i$ the elementary symmetric functions. Then $p_1=p_3=0$. The identity
$ p_3=e_1^3-3e_1 e_2+3e_3 $
gives $e_1=e_3=0$. Conjugate to get the same vanishing for the reciprocal roots. This gives $e_4=e_2=0$, since their product $e_5$ is nonzero. The polynomial with these five roots is $X^5-e_5$. All its roots are simple. #ending

#lemma(4,"Three traces",[
Let $a,b,c in mu_n$. If $tr a=tr b+tr c != 0$, then $tr b=0$ or $tr c=0$.
])

Cube each of the six terms by the same Galois argument. For $r=tr x$, we have $tr (x^3)=r^3-3r$. The linear terms cancel, leaving
$ (tr b+tr c)^3=(tr b)^3+(tr c)^3. $
Thus their product vanishes. #ending

We also use two elementary facts. Four unit complex numbers summing to zero form two opposite pairs. Indeed the monic quartic of these roots has vanishing cubic and linear coefficients, by conjugation. Two units with nonzero real sum are conjugate, since their sum is unchanged on dividing it by their product.

#mapref("pentagon   ·   Five.first   ·   three_traces   ·   four   ·   two_units")

#pagebreak()
= 8. The possibilities for the eight terms

Count the representatives $A,B,C,D$ with nontrivial $n$-th power. Their product is in $mu_n$ and $A^n=w$. There are three cases up to cyclic permutation of $B,C,D$.

#labelt[Four.] The classes are $w,w,w^(-1),w^(-1)$. Now $K=0$, so $H=A+B+C^(-1)+D^(-1)=0$. This forces a cancellation with $A$, which is excluded.

#labelt[Three.] The classes are $w,w,w,1$. If $H=0$, then $A+B+C=0$ and $tr D=0$. If $H!=0$, apply (4) and Lemma 3. The entries
$ A/t, quad B/t, quad C/t, quad -D, quad -D^(-1) #eqn(5) $
form a regular pentagon.

#labelt[Two.] The classes are $w,w^(-1),1,1$. We have $H=A+B^(-1)!=0$, so (4) applies with $H=t K$. Now $A/t$ and $B^(-1)/t$ are units with nonzero real sum $tr C+tr D$. Thus they are reciprocal. Write $A=t a$, $B=t^(-1)a$. Then
$ tr a=tr C+tr D, quad A+B=-a. $
By Lemma 4 one trace on the right vanishes. Say $tr D=0$. Either $C=a$ or $C^(-1)=a$, since a trace determines a number up to inversion. Hence we have a triangle using $A,B$ and one of the two entries of the third pair. The case $tr C=0$ gives the same description after permuting.

These are all the possibilities. In a triangle containing $A$ we use at most one inverse.

#mapref("Data.two   ·   Data.three   ·   Data.four_classes   ·   Data.classify")

#pagebreak()
= 9. Turning triangles into chords

Assume $tr D=0$, so $D^2=-1$.

#labelt[No inverse.] If $A+B+C=0$, then $B=A lambda$, $C=A lambda^2$ for a primitive cube root $lambda$. Indeed three unit vectors of sum zero form a regular triangle. By (3) and Section 5,
$ u^3=A^3 D, quad (x u)^3=(y u)^3=1, quad gamma^3 u^3=-1. $
The parameters $x u,y u$ are different. The line contains two of the three common marks. If $gamma^3=-1$ this case is impossible by $u^3!=1$.

#labelt[One inverse.] After a possible interchange of $B,C$, the equation is $A+B+C^(-1)=0$. Write $B=A lambda$, $C^(-1)=A lambda^2$. Then $B C=lambda^2$, $gamma D=B$ and
$ x=-gamma lambda, quad y=1/gamma, quad z=-lambda, quad u^3=-gamma lambda. #eqn(6) $

At most one choice of $lambda$ is possible. Indeed $(-gamma lambda)^m=1$. If $3 divides m$ this contradicts $gamma^m!=1$ since $m$ is even. Otherwise raising to $m$ permutes the cube roots. In this case $gamma^3=-1$ would give $(u^3)^3=1$ and again $u^3=1$.

Equation (6) prescribes the three ratios as an unordered set and allows at most three choices of $u$. For each choice the line coefficients follow from Section 3.

#mapref("Coordinates.triangles   ·   Prescribed.fixed   ·   Simple.excluded")

#pagebreak()
= 10. Turning pentagons into chords

Assume (5). The product of its last two entries is one. Thus its common factor, modulo fifth roots, has square one modulo fifth roots. Equivalently, a factor $sigma=plus.minus 1$ suffices. For example take $sigma$ to be the product of all five entries. It equals the fifth power of every entry and $sigma^2=1$.

Write
$ A=sigma t alpha, quad B=sigma t beta, quad C=sigma t eta, quad D=-sigma epsilon. $
Now $alpha,beta,eta,epsilon,epsilon^(-1)$ are the five distinct fifth roots and $alpha beta eta=1$. In particular $epsilon!=1$. Substitution gives
$ u^3&=-epsilon, quad gamma t epsilon=-alpha^2, \
  x&=1/(t eta epsilon), quad y=1/(t beta epsilon), quad z=-t alpha. #eqn(7) $

It follows that $(gamma t)^5=-1$, so $gamma^15=-1$. The order of $gamma$ divides thirty and does not divide fifteen. It is also divisible by three because $gamma^m!=1$ and $gamma^(3m)=1$. Thus its order is six or thirty.

When $gamma^3=-1$, we have $gamma t=-1$ and $alpha^2=epsilon$. Then $(z u)^3=1$, while
$ (x u)^15=(y u)^15=u^15=-1. $
Also $x!=y$. This proves all assertions about the three roots on the first cubic. In particular both exclusive roots on it are distinct from the common one.

#mapref("Five.standard   ·   Coordinates.regular   ·   Exceptional.common")

#pagebreak()
= 11. Counting the labels

At order six the only possible labels are in (7). For each $u$ the value of $epsilon$ is fixed, as is $t=-1/gamma$. Taking a square root in the group of fifth roots fixes $alpha$. The two remaining roots $beta,eta$ may be interchanged, leaving the line unchanged.

Consequently the map $(u,a,b) |-> u$ on labels is injective. The possible $u$ satisfy
$ u^15=-1, quad u^3!=-1. $
There are at most twelve since they are roots of
$ T^12-T^9+T^6-T^3+1. $
Together with the triangle analysis in Section 9 this proves Theorem 2. #ending

#boxnote[
#labelt[An order test.] At order six we also see that $5 divides m$ is necessary for any label. Indeed $-u^3$ is a nonidentity fifth root in $mu_m$. This test and the fifteenth powers in Section 10 will provide a convenient line cap for the constructions in the next paper.
]

#labelt[Labels with enlarged groups.] Return to $3m=7g$ in Theorem 1. In either triangle case the labelled line has *all* its parameters on the first cubic in $mu_g$ and its opposite parameter in $mu_g$. In the first case $u^3=-1/gamma^3$, with two common points and the third supplied by the chord rule. In the second use (6). In both cases $u^3 in mu_g$ implies $u in mu_g$ since the index is seven.

In the pentagon case $5 divides 7g$ forces $5 divides g$. Then (7) gives the same conclusion. This observation will let us work with the center maps even where they initially yield a point outside the smaller list.

#mapref("Ray.six_orders   ·   twelve   ·   three_labels")

#pagebreak()
= 12. The centers and order thirty

For $c^3=-1$ the projective involution
$ M_c [U:V:W]=[c^2 V:-c U:W] $
takes $P(x)$ to $Q(c^2/x)$ and vice versa. It preserves every line through $W_c$, as the difference between its matrix and the identity has image the vector line of $W_c$.

If $gamma$ has order thirty, put $t=gamma$. The first curve has three marks of parameters $t,t^7,t^8$ on one line since $t^16=-gamma$. This line contains $W_(t^5)$ by
$ t^8+t^9+t^15=t^5 (t+t^7+t^8). $
To check the identity, the difference factors as
$ (t^7-t^6)(t^8+t^7-t^5-t^4-t^3+t+1). $
The second factor is the thirtieth cyclotomic polynomial. The involution supplies three distinct marks on the other curve of parameters $t^9,t^3,t^2$. All six parameters have cube different from one. These seven marks contradict our cap of five.

Thus in the rest of the proof we have $gamma^3=-1$ or $gamma^15!=-1$.

#labelt[Common points.] Each $M_c$ acts on $S$ by one transposition, fixing the parameter $-c$. The joins of the three pairs from $S$ therefore contain one different center each. They are distinct from $W=0$. The three common points are noncollinear because $gamma!=-1$.

#mapref("seven_line")

#pagebreak()
= 13. The internal count and the conic

On a closed group of $h$ marks with no flexes, there are $h^2-3h$ rich ordered pairs internal to the group. Start with $h(h-1)$ ordered pairs. Each tangent at a mark leaves one other, distinct, mark on that line. Subtract two per tangent. Two tangencies cannot occur on one line.

In (1), adding the two internal counts gives $50g^2-24g$ before removing any overlap. We count the remaining contributions in ordered pairs.

A line on the conic $a b=gamma$ is uniquely written as
$ -(gamma/v)U-v V+W=0. $
Its roots are
$ E: x^2=gamma/v, x=v, quad F: y^2=1/v, y=v/gamma. $
Any mark from $F$ forces $v in mu_g$. Conversely for every such $v$ both single roots are available. Exactly one pair is available. Indeed $gamma$ is a nonsquare in both groups, and the index seven is odd. The single roots on their own sides are distinct from the paired roots, by the noncube condition.

If a line of this conic passes through a center then $v^2=-gamma/c$, impossible for $v in mu_(7g)$ since $-c$ is a cube root of unity and hence a square. Any mark on either group would put $v$ in $mu_(7g)$.

For $v in mu_3$ or $v in gamma mu_3$ the single mark on one side coincides with a mark of the other, giving just an internal triple. These two sets are disjoint. At all other $v in mu_g$ there are four distinct marks, giving six additional ordered pairs. This accounts for exactly $6(g-6)$.

#pagebreak()
= 14. Remaining lines through a center

Call a mark exclusive if it is on just one of $E,F$. The line $W=0$ gives six rich ordered pairs. On other lines count first the matches
$ W_c, quad Q(y), quad P(c^2/y) $
for $Q(y)$ exclusive. There are $3(g-3)$ choices. A line with just this match contributes six additional pairs. We allow this full cost as an upper bound and handle larger lines separately below.

In fact on any line through one center with at least two other marks the numbers of exclusive marks from $E,F$ are equal.

+ Every exclusive mark of $F$ yields one of $E$ by the involution.
+ If two or more marks are on $E$, one exclusive, apply the involution to the latter. We obtain a label for the enlarged groups, since a line with two marks on $E$ misses the node, and Section 13 excludes the conic. Section 11 puts every parameter in $mu_g$. Thus the involution matches all exclusive marks.
+ If there is only one mark from $E$ and it is exclusive, the second mark must be exclusive on $F$. The first observation forces a match. If no mark from $E$ is exclusive, the same observation leaves no exclusive mark from $F$.

#boxnote[
A mixed line without a center and without two members of $S$, beyond those already counted, must have a label in at least one orientation. Indeed three marks on it require two on one side. If the third also belongs to this side, any additional mark off it supplies a label.
]

#pagebreak()
= 15. Outside order six

Here $gamma^15!=-1$. On a line through two common points the third intersection on each side is exclusive, since $-gamma$ and $-1/gamma$ are outside $mu_3$. Thus there are five marks including the center. The two internal counts overlap in the pair of common points. Over all three lines subtract six from the internal total.

On each of these lines ten ordered pairs are rich internally to at least one group. Thus ten more pairs suffice. Each line uses one match of Section 14, leaving at most $3(g-4)$ other matches.

For remaining lines label charges suffice whenever there is more than a single match. Let $i,j$ count the exclusive marks on the two sides, and $s,w$ count common marks and centers, each zero or one. We need $i,j>=1$, and at least one side has at least two marks. If $w=1$ then $i=j$ by Section 14. Write $T=i+j+s+w$.

#lemma(5,"Cost per label",[
At most six additional ordered pairs per label suffice.
])

If both sides have at least two marks there are $i+j$ labels. For $w=0$, $T(T-1)<=6(i+j)$ since $T<=5$ and $i+j>=T-1$. For $w=1$ the possibilities are $i=j=1,s=1$ and $i=j=2,s=0$, giving $12<=12$ and $20<=24$. If only one side has at least two marks then $s=w=0$, and two or three on that side with one opposite point cost six after the internal count. #ending

By Theorem 2 there are at most three labels in each orientation on these remaining lines.

#mapref("charge   ·   three_labels")

#pagebreak()
= 16. The strict loss

Adding the terms in Sections 13–15 gives
$ R <= & 50g^2-24g-6 && "(internal union)" \
        &+6(g-6) && "(conic)" \
        &+6 && "(line of centers)" \
        &+3 dot 10 && "(pairs from S)" \
        &+18(g-4) && "(remaining matches)" \
        &+6 dot 6 && "(other labels)" \
  = &50g^2-42. $
The use of the maximum line size here includes the earlier exclusion of order thirty. The count is valid if a line receives more than one allowance.

#labelt[At order six.] Now through two common points there is just the pair of common points on each curve, with one a double intersection. Indeed the missing parameter of $mu_3$ gets multiplied by $-gamma$ or $-1/gamma$, both primitive cube roots, so it becomes one of the chosen parameters. Thus the two internal counts have no overlap. The three lines through pairs from $S$ add six ordered pairs each.

Every labelled line has one common point, two exclusive marks on the first cubic and at least one on the second, by Section 10. The common point and one exclusive mark on the second side now supply the two roots for the reverse orientation. Thus there are two exclusive marks there as well. This gives five marks, and exactly two labels in each orientation. Theorem 2 bounds the number of such lines by six.

#mapref("Exceptional.orders   ·   Exceptional.common   ·   stronger_loss")

#pagebreak()
= 17. Sharpness at order six

No labelled line at order six contains a center. Otherwise the involution fixes its unique common point. Rotate by a cube root of unity to make this point $P(1)$ and the center $W_(-1)$. Now $a=b=-(1+gamma)/2$. The two remaining roots on $E$ must sum to $(gamma-1)/2$.

But $gamma-1$ is a root of unity since $gamma^2-gamma+1=0$. A sum of roots of unity is an algebraic integer, while dividing a root of unity by two cannot give an algebraic integer. Otherwise multiplying by the inverse unit would make $1/2$ integral. This contradiction proves the assertion independently of any line cap.

It follows that all matches of Section 14 are distinct three-point lines. All lines have at most five marks. Each labelled line adds eight ordered pairs, since it has two internal triples with one point in common. If $p$ is the number of these lines we have proved
$ R &=50g^2-24g+6(g-6)+6+18+18(g-3)+8p \
   &=50g^2-66+8p, quad 0<=p<=6. $
If $5 divides.not g$, there are no labels by Section 11. If $5 divides g$, choose a primitive thirtieth root $t$ with $t^5=gamma$. The following exponents give the other four marks on two lines through $P(1)$.

#align(center)[#table(columns:2,inset:(x:18pt,y:3pt),stroke:0.45pt+slate,
  table.header([On $E$],[On $F$]),
  [$1,19$],[$17,23$],[$7,13$],[$11,29$])]

For entries $i,j$ and $k,l$, the two products are $-gamma$ and $-1/gamma$ and $1+t^i+t^j=gamma(1+t^k+t^l)$ by the polynomial in Section 12. These determine the same line since it contains the common point. Rotating by $mu_3$ gives six lines. Thus $p=6$ and Theorem 1 follows. #ending

#pagebreak()
= 18. A test for constructing four-point lines

We record a useful consequence of the proof of Theorem 2. Here the orders need not be in the ratio seven to one.

#theorem(6,"Conic test",[
Suppose $m$ is even, $gamma in mu_(3m)$ has order six and $gamma^m!=1$. Mark parameters from $mu_(3m)$ on $E,F$. Take a line with two different marks on one cubic and a mark of the other off it. The line lies on the conic of Section 13 in any of the following situations.
+ $5 divides.not m$.
+ The opposite mark has odd order.
+ Both initial marks have odd order.
])

The two initial marks supply a third root of order dividing $3m$ by the chord rule. If the line misses the conic, use (7). The first alternative is excluded by Section 11. The second contradicts $u^15=-1$. Of the two initial marks at least one has fifteenth power $-1$, excluding the third alternative. These arguments apply also to $1/gamma$ on reversing the roles. #ending

#labelt[Example.] With orders $20g$ and $g$ and $g$ odd, any mixed line with at least four distinct marks on the union of the curves has two on one side and another off that side. The odd-order tests apply if the hypotheses on $3m=20g$ hold. This permits $5 divides m$, the case where the first test alone cannot give a conclusion.

#mapref("GreenMixing.Cycles.Mixed.conic")

#pagebreak()
= 19. What Lean checks

All Lean files below use the namespace #lean("GreenMixing.Cycles"). The #web("../verification/eighteen.log")[replay] checks the sources with their dependencies in the pinned environment. The elementary Vieta, Galois and trace arguments are included.

+ #web("Pentagon.lean")[Pentagon] and #web("ThreeClasses.lean")[ThreeClasses] give the power-sum rule and the class comparison. #web("EightTerms.lean")[EightTerms] proves the classification of the reciprocal pairs, #lean("Data.classify").
+ #web("RayEquation.lean")[RayEquation], #web("TriangleRays.lean")[TriangleRays] and #web("PentagonRays.lean")[PentagonRays] turn polynomial identities into the explicit alternatives. #web("ShortOrders.lean")[ShortOrders] proves restrictions at order six and the identities of the order-thirty obstruction.
+ #web("NormalizedChords.lean")[NormalizedChords] proves the conic test. #web("ChordCounts.lean")[ChordCounts] proves the label bounds, #lean("twelve") and #lean("three_labels"), for finite lists without repetition. They apply under the defining line equations.
+ #web("SevenEighths.lean")[SevenEighths] and #web("SharpEighteen.lean")[SharpEighteen] check the costs, the final inequalities *given the indicated accounting*, the obstruction at a fixed common point and the two five-point line calculations in Section 17.

The full geometric Theorem 1, including the partition of lines, is a written proof. The #web("check-small-caps.py")[independent calculation] checks the #web("small-caps-check.log")[exact counts] for several sizes. In particular at $g=30$ the order-six example has 240 marks, six five-point lines and 44,982 rich ordered pairs. At the same size the order-thirty example has three lines of size seven.

For the context of (1) see #web(mix+"#page=19")[_Sharp bounds for mixed triples_, §§18–20]. The qualitative Lean solution of Green 69 is due to #web(repo+"pull/286368")[CongressionalInsights]. Its revision and credits are described #web("Revision.md")[separately]. The exact calculation in this note is independent of the qualitative theorem.
