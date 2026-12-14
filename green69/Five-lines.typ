#set document(title:"Five mixed lines on two elliptic curves",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[FIVE MIXED LINES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let th="Thirteen.pdf"
#let up="Universal-pair.pdf"
#let grid="Grid-pencils.pdf"
#let res="Residues.pdf"
#let twenty="TwentyFour.lean"
#let halve="Halves.lean"
#let check="check-fourteen.py"
#let ray="https://assets.cambridge.org/97811074/62496/excerpt/9781107462496_excerpt.pdf#page=2"
#let serre="https://www.math.mcgill.ca/darmon/courses/18-19/gs/serre-mcgill.pdf#page=151"
#let froh="https://math.mit.edu/classes/18.783/2022/LectureSlides8.pdf#page=5"
#let freitas="https://www.numdam.org/item/10.5802/jtnb.894.pdf#page=3"
#let card=math.op("card")
#format[Five mixed lines on two \ elliptic curves]
#v(6pt)
#text(fill:muted,size:11pt)[A construction at the $13/14$ boundary in Green 69 · 14 December 2026]
#v(9pt)

Mark all real torsion points of two particular smooth plane cubics. Nine marks belong to both. Call a line mixed if it contains at least three marks, including a point exclusive to each curve.

#boxnote[
  #labelt[There are exactly five mixed lines.] Each contains four marks. Four of the lines are tangents to the second cubic. The fifth carries all four nonidentity real points of order two on the two curves taken together.
]

The smallest groups carrying the four tangents give 24 points. Exactly 450 ordered pairs have a third point on their line. No cubic contains more than 20 marks. These finite conclusions have a #web(twenty)[Lean proof] in the definitions of #web(green)[Green’s problem].

The four tangents also supply 24 extra ordered pairs in arbitrarily large configurations. At a critical rounding boundary this changes a shortfall of two or six into a surplus of 22 or 18. The construction works with at most four points per line.

There are two routes to the application. A short proof for infinitely many sizes uses the classical Manin–Mumford theorem and only the small configuration. The full classification uses Galois action and a certified interval computation. Both are written arguments.

#pagebreak()
= 1. The curves and the marks

Use $d=(-5+sqrt(17))/4$ and $K=QQ(d)$. In the real projective plane take the two cubics
$ h U^3+a U^2 V+c U V^2+V^3=(h U+V)W^2 #eqn(1) $
with coefficients as follows.
#align(center)[#table(columns:4,inset:(x:9pt,y:5pt),align:center,stroke:0.4pt+slate,
  [],[$h$],[$a$],[$c$],
  [$E$],[$(5d+11)/2$],[$7d+18$],[$(13d+23)/2$],
  [$F$],[$(13d+27)/8$],[$(7d+21)/4$],[$(21d+35)/8$])]

These are the curves forced by a cap-three configuration in #web(th+"#page=5")[_The order-thirteen grid_, §§4–6]. Here we allow four marks per line. We recall the data needed below.

The common flex $O=[0:0:1]$ is the origin of both group laws. The point $A=[1:0:1]$ has order ten on $E$ and thirteen on $F$. Put $T=5A$ on $E$ and $R=[1:-2d-2:0]$. Then $T,R$ are distinct nonzero involutions on $E$. Use subscripts
$ E_(i+10j)=i A+j R, quad 0<=i<10, quad j=0,1, $
$ F_i=i A, quad 0<=i<13. $
The two lists share nine points, exhausting the common locus by Bézout. Their indices match as shown.
#align(center)[#table(columns:10,align:center,inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  [$E$],[0],[1],[2],[3],[4],[6],[7],[8],[9],
  [$F$],[0],[1],[4],[5],[6],[7],[8],[9],[12])]

Negation on both curves is induced by replacing $W$ by $-W$. Call $W=0$ the axis. Apart from $O$, a point is fixed by negation exactly when it is on this axis.

#pagebreak()
= 2. A finite list for infinite groups

Write $E^0$ for the identity component of $E(RR)$ and use $C[s]$ for the kernel of multiplication by $s$ on any group $C$. Here $E(RR)$ has two components, with $R in E^0$ and $T in.not E^0$. The group $F(RR)$ is connected. Both identity components are circles. Section 6 gives coordinates.

#theorem(1,"Five lines",[
Mark all real torsion on both curves. The mixed lines are the four rows of this table and the axis. The first column gives all three indices on $E$. The second gives the index on $F$ of the fourth mark.

#align(center)[#table(columns:3,align:center,inset:(x:14pt,y:4pt),stroke:0.4pt+slate,
  table.header([$E$],[$F$ exclusive],[Tangent to $F$ at]),
  [1, 10, 19],[11],[$F_1$],
  [3, 12, 15],[3],[$F_5$],
  [7, 15, 18],[10],[$F_8$],
  [9, 10, 11],[2],[$F_(12)$])]
The axis has $E_5,E_(10),E_(15)$ and the unique nonzero real involution of $F$. There is no fifth mark on any line.
])

For $20 divides m$ and $13 divides l$ take
$ H_m=⟨T⟩+E^0[m/2], quad K_l=F(RR)[l]. #eqn(2) $
The sum is direct. Since $A-T=-4A$ on $E$ has order five in $E^0$, these groups contain the two lists. The four tangents are present for all these orders, and the axis has its fourth mark just when $l$ is even.

#labelt[The distinction from cap three.] With $m equiv 10 mod 20$ the nonzero involution in $E^0$ is absent. Each of the four rows loses at least two of its marks. The absence of mixed triples in the restricted groups was proved in #web(th+"#page=8")[_The order-thirteen grid_, Theorem 3].

#pagebreak()
= 3. Counting pairs

Let $P=H_m union K_l$ from (2) and $n=m+l-9$. Write $R(P)$ for the number of ordered pairs of different marks whose line contains another mark. Write $c=2 gcd(m,3)+2 gcd(l,3)$.

#theorem(2,"The gain from the tangents",[
  For every pair of orders in (2), $P$ has at most four collinear marks, maximum cubic size $max(m,l)$ and
  $ R(P)=m^2+l^2-3n-51+c+6 bold(1)_(2 divides l). #eqn(3) $
])

On a single group of order $m$ the count is $m^2-3m+2 gcd(m,3)$. Indeed the third point is uniquely determined by the first two, with repetitions allowed. Exclude the three pairwise equalities by inclusion-exclusion. The simultaneous equality count is the size of the three-torsion subgroup. For $H_m$ this is $gcd(m/2,3)=gcd(m,3)$, even though $H_m$ is noncyclic.

The shared points have eight unordered collinear triples. For instance count increasing triples in ${0,1,2,3,4,6,7,8,9}$ with sum divisible by ten. The two internal counts therefore duplicate 48 ordered pairs. No line through two shared marks has distinct exclusive completions on both sides, by Theorem 1.

On each of the four tangents, the internal counts already include the six ordered pairs on the first cubic and none on the second. The axis gives the same correction when $l$ is even. Each such line adds six, proving (3).

Every different cubic meets the union in at most eighteen points by Bézout, also for a reducible curve of degree at most three. We have $m>=20$. Moving the line at infinity off this finite set gives the affine result. #ending

#pagebreak()
= 4. A tie becomes a surplus

Take a positive integer $u equiv 83 mod 260$, and put
$ m=13u+1, quad l=u+8, quad n=14u. $
Then $20 divides m$, $13 divides l$ and $l$ is odd. At $x=13/14$ the density threshold of interest is
$ (x^2+(1-x)^2)n^2=170u^2. $
The construction with nine common marks in #web(grid+"#page=2")[_Two cubic groups_, Theorem 1] has
$ m^2+l^2-3n-75+c = 170u^2-10+c $
rich ordered pairs. Here $c=4$ or $8$, since $m$ and $l$ cannot both be divisible by three.

#boxnote[
  For the same group sizes, (3) gives
  $ R(P)=170u^2+14+c>=170u^2+18. $
  Both constructions have cubic maximum $13u+1$ and line cap four. Changing the incidences at constant order decides whether the first integer at the boundary can be reached.
]

For a fixed line cap $k>=4$, let $m_(k) (n)$ minimize the maximum on a cubic over all configurations meeting this density threshold. The #web(res)[residue theorem] gives the matching eventual lower bound $m_(k) (14u)>=13u+1$ even outside this progression. Thus
$ liminf_(u -> infinity) (m_(k) (14u)-13u)=1. $
At cap three the corresponding difference has a different obstruction. See #web("Rational-limit.pdf")[_The rational lower limit_] and #web("Rigid-grids.pdf")[_Nine intersections and the last tie_].

#mapref("GreenMixing.Fourteen.progression   ·   balance")

#pagebreak()
= 5. The small configuration

Take $m=20,l=13$. From the two lists in §1 form
$ E_0,dots,E_(19), F_2,F_3,F_(10),F_(11). $
These are all 24 points. It is convenient to use the affine chart
$ (x,y)=(2228928 U,2228928 V)/(W-3U). $
Its denominators are nonzero and the coordinates belong to $ZZ[sqrt(17)]$. The #web(check)[calculation over $K$] checks that the array in #web(twenty)[the Lean file] agrees entry by entry with this construction.

#theorem(3,"Twenty-four points",[
  The set in this chart has line cap four, 450 rich ordered pairs and largest cubic size twenty. Its mixed lines are exactly the four tangents of Theorem 1.
])

Check the determinants of triples in the indicated ring. There are 51 lines with two marks, 67 with three and four with four. Thus
$ 2 dot 51+6 dot 67+12 dot 4=24 dot 23, quad
  6 dot 67+12 dot 4=450. $
All mixed lines are identified by their index sets. For example $E_1,E_(10),E_(19)$ sum to zero. At $F_1=E_1$, the tangent has the fourth point $F_(11)$ because $2+11=13$. Its direction agrees with the line of the three $E$ points. Check the other rows in the same way, using the index table of §1 and the determinants. The twenty $E$ points lie on (1). By Bézout another cubic meets their set at most nine times. #ending

The Lean proof verifies the real-plane statement without requiring Bézout or any elliptic curve theory. The mixed-line and chord tables are separate finite statements over the quadratic ring.

#mapref("Fourteen.twenty_four   ·   membership   ·   left_table   ·   right_table   ·   mixed_table")

#pagebreak()
= 6. Two monic models

For a curve (1) set
$ c_3=h-a h+c h^2-h^3, quad a_2=a-2c h+3h^2, quad a_4=c_(3) (c-3h). $
With $X=c_3 U/(h U+V)$ and $Y=c_3 W/(h U+V)$ the new equation is
$ Y^2=X^3+a_2 X^2+a_4 X+c_3^2. #eqn(4) $
The inverse is $[U:V:W]=[X:c_3-h X:Y]$ away from $O$. The data are verified by substitution and #web("check-thirteen-data.py")[arithmetic in $K$]. In particular the discriminants of the two monic cubics are positive on $E$ and negative on $F$, and
$ j_E=141420761/9216, quad j_F=-60698457/40960. $

On $E$ the three roots, listed in increasing order for the chosen embedding, are
$ e_1=-17-7d, quad e_3=(95+41d)/8, quad e_2=16+7d. $
They correspond to $T,T+R,R$, respectively. The unbounded component in this chart gives $E^0$, proving the assertions about components in §2.

#labelt[Nonisogeny.] At the inert prime above three, $v(j_E)=-2$, so $E$ has bad reduction after every finite extension. The model of $F$ has good reduction there by the discriminant norm $25/64$. Good reduction is preserved under isogeny by the #web(serre)[Néron–Ogg–Shafarevich criterion]. Hence there is no isogeny even over the algebraic closure. This also precludes an isogeny over $CC$, since a finite kernel would consist of algebraic torsion points and an isomorphism of the resulting quotient with $F$ would already exist over the algebraic closure.

#pagebreak()
= 7. A short proof for infinitely many sizes

We first show that the full set of mixed triples is finite, without an effective bound. Work over $CC$. Let $C,D$ be our two curves in either order. Consider triples $(P,Q,w) in C times C times D$ with $P!=Q$ and $w in.not C$, collinear. Each mixed triple can be so arranged.

Suppose infinitely many such triples were torsion. By #web(ray)[Raynaud’s theorem] a positive-dimensional translate of an abelian subvariety lies in the collinearity locus with the two open conditions holding generically. Indeed apply the theorem to a positive-dimensional irreducible component of the Zariski closure of the torsion triples.

If projection to $D$ is nonconstant, the subgroup contains $0 times 0 times D$. To see this, project the subgroup to $C^2$. A finite kernel would give, via an inverse isogeny up to multiplication, a nonzero map from an abelian subvariety of $C^2$ to $D$. Such a subvariety is either $C^2$ or a curve isogenous to $C$, contrary to §6. Varying $w$ alone now puts $D$ on a line.

If $w$ is constant, project $C$ from $w$ and take the residual curve of pairs having equal images, after removing the diagonal. By #web(up+"#page=3")[_A universal pair_, §§2–3] this is an irreducible curve of self-intersection six, since $j_C!=0$. It cannot be an elliptic translate, whose self-intersection would be zero. This proves finiteness.

#labelt[Why finiteness suffices.] Avoid introducing any point of these finitely many triples outside $H_(20) union K_(13)$. It is enough to prescribe finitely many prime divisibilities of the orders. Section 8 gives the calculation.

#pagebreak()
= 8. Choosing a progression

Write $u=83+260v$. Then
$ m=20(54+169v), quad l=13(7+20v). $
For each prime dividing one of the torsion orders in the finite set of §7, require that both factors in parentheses be prime to it. Include $2,5,13$ in the list too.

For an odd prime these two linear factors exclude at most two residue classes. Neither has a common divisor of its coefficients. At two, only the first can vanish, so take $v$ odd. By the Chinese remainder theorem the allowed values contain an infinite arithmetic progression of positive integers.

Every point of a mixed triple retained in $H_m$ now has the form $epsilon T+Z$ with $epsilon in {0,1}$ and $Z in E^0[10]$. Indeed $Z$ is killed by $m/2$, and the primes of its order are in the list since the component difference is killed by two. Likewise every such point of $K_l$ belongs to $K_(13)$.

#boxnote[
Thus every mixed triple of the new union lies in the small configuration. All four tangents are present by inclusion. Any extra mark on one would itself occur in a mixed triple. No line can have five marks, since already four require exclusive marks of both kinds. The calculation in §3 therefore applies, using just Theorem 3 and the finiteness argument.
]

This proves the upper construction for the lower limit in §4. In particular that application does not depend on the Galois-image calculations or on the interval enumeration in the rest of the paper. We turn to the stronger uniform assertion over *all* real torsion, which also makes the progression explicit.

#pagebreak()
= 9. Two Galois orbit tests

Fix a mixed triple as in §7, now of real torsion points. All three are algebraic over $K$. An action on a primary torsion module is called separate here when it fixes the other modules in use. We recall two tests from #web(th+"#page=9")[_The order-thirteen grid_, §8], with a distinction needed when using all real torsion.

+ A separate shear acting on one side cannot move a primary part by successive multiples of a vector of order greater than six.
+ At an odd prime, a separate action transitive on all primitive vectors at the maximal primary order on one side is impossible if that order is greater than one.

For the singleton $w$, use the three intersections of $D$ with a fixed line. For the pair, use the residual curve $Y subset C^2$ of §7. A shear translates both entries successively by fixed vectors. At seven or more distinct pairs this forces $Y$ to agree with its translate, since $Y^2=6$. Any stabilizing translation $(u,v)$ satisfies $2v=-u$ and $2u=-v$ by adding the two other points in the fiber over a general first or second entry. Hence $u=v$ and $3u=0$.

For transitivity at $s=ell^a$, write the two entries as $(P_0+Z,Q_0+b Z)$, with $Z$ of order $s$. This is possible since every finite odd-order subgroup of either real group is cyclic. Given a primitive $u$, at least $(ell^2-2)ell^(2a-2)>=7$ vectors $Z$ remain primitive after adding $u$. Thus $(u,b u)$ stabilizes $Y$. The only possibility is $s=3$, $b equiv 1 mod 3$, but then eight pairs lie on a translate of the diagonal, whose intersection with $Y$ is six.

The shear argument works unchanged on a noncyclic two-primary group. This is the case that matters on $E$.

#pagebreak()
= 10. The reduction away from two

With this distinction the calculations in #web(th+"#page=10")[_The order-thirteen grid_, §§9–14] give the following bounds for every entry of the triple. Its odd part on $E$ is killed by 25, and its entire part on $F$ is killed by 208. We detail the dependence on the two-primary action of $E$.

+ At $ell>=5$, irreducible residual factors give separate special linear groups by §12 of that note. The large-prime exclusion uses #web(freitas)[Freitas and Siksek, Theorem 1] and the #web("thirteen-data.log")[reduction data]. The two-primary factors are solvable at all levels, since $"GL"_(2) (bb(F)_2)$ has order six with a two-group reduction kernel at higher levels. Including all of $E[2^a]$ leaves the separation argument valid. Apply the transitive test of §9.
+ To remove three on $F$, inertia at five fixes all the two-primary torsion of $E$ by good reduction. To remove three on $E$, use the simultaneous Tate descriptions at two over the extension of §13 of that note. On the full two-primary modules the local images have order a power of two, since the residual action preserves a line. Killing them by a power of two preserves a unit shear coefficient at three.
+ For the factors at five on $E$ and thirteen on $F$, use inertia at three and five, respectively, and the absence of a stable cyclic subgroup of order $25$ or $169$. The shear argument of §14 of that note bounds the two exponents by two and one. For the two-primary part of $F$, inertia at five acts trivially on every $E[2^a]$ and again gives exponent at most four.

Only the two-primary part of $E$ still needs a bound. The residual representation here is trivial, so one must look above level two.

#pagebreak()
= 11. No invariant cyclic subgroup of order four

#lemma(4,"A computation modulo eight",[
  The action over $K$ on $E[4]$ has no invariant cyclic subgroup of order four.
])

The roots in §6 show that all of $E[2]$ is rational over $K$. At the good prime of norm 19 with $d equiv 2$, (4) becomes
$ Y^2=X^3+5 X^2+5 X+4. $
There are 19 affine solutions, hence 20 points. By the #web(froh)[Frobenius characteristic equation] and good reduction, a Frobenius element $G$ on $E[8]$ has
$ G^2=-19 I, quad G equiv I mod 2. $

Suppose the asserted invariant subgroup existed. Lift a generator to a point $z$ of order eight, so that $2z$ is the generator. The action on a generator of a cyclic group of order four is by $plus.minus 1$. Replace $G$ by $-G$ if necessary and write
$ G z=z+4w, quad G w=w+2v $
with $w,v in E[8]$. Then
$ -19z=G^2 z=z+4w+4(w+2v)=z. $
This would give $4z=0$, a contradiction. #ending

#boxnote[
  #labelt[Formal check.] The #web(halve)[Lean file] counts points, checks nonsingularity of the reduced cubic, and proves the assertion about the action in any abelian group of exponent dividing eight. The identification with Frobenius on the elliptic curve uses good reduction and the characteristic equation as written inputs.
]

#mapref("Fourteen.count19   ·   nonsingular19   ·   no_four")

#pagebreak()
= 12. A bound on the two-primary order

Suppose the largest two-primary order on $E$ in the triple is $2^a$, with $a>=5$. Use the place above three. The model (4) is integral there with multiplicative reduction and $-v(j_E)=2$. Inertia supplies the action
$ z |-> z+2 det(z,v)v #eqn(5) $
on $E[2^a]$ for a primitive direction $v$. Indeed over the maximal unramified extension the Tate parameter has valuation two, its unit factor admits the required prime-to-three roots, and adjoining roots of a uniformizer gives the indicated coefficient.

The action can be taken separately. All remaining levels are prime to three. Good reduction fixes those of $F$, and on $E$ the Chinese remainder theorem allows the coefficient to vanish at the odd levels. These facts apply after conjugating the action as well.

By Lemma 4 some conjugate direction $v'$ has $det(v,v')!=0 mod 4$. Otherwise the span of $v$ modulo four would be invariant. For a point $z$ of the maximal order, one of $det(z,v),det(z,v')$ is nonzero modulo four. Indeed in a basis starting with $z$ divisibility of both by four would imply the same for $det(v,v')$.

Use the shear (5) or that conjugate. Its order of translation on $z$ is at least $2^(a-2)>=8$, since the relevant coefficient has valuation at most two and both directions are primitive. This contradicts §9.

#boxnote[
  #labelt[Resulting finite test.] All marks of a mixed triple must lie in the two groups
  $ E(RR)[400]=E^0[25]+E^0[16]+⟨T⟩, quad F(RR)[208]. $
  These have sizes 800 and 208, with nine points in common.
]

#pagebreak()
= 13. Generating the 999 marks

Use the points $Q_E,Q_F$ of orders 25 and 208 from #web(th+"#page=16")[_The order-thirteen grid_, §15]. The #web("check-thirteen.py")[calculation] brackets two abscissae with negative ordinate and proves by opposite endpoint signs that $5Q_E=8A$ and $16Q_F=9A$ on the respective curves. The multiple formulas are continuous on those intervals, with the required ordinate signs. Separation of successive multiples proves the exact orders, and
$ A=10Q_E+T " on " E, quad A=48Q_F " on " F. $

For the remaining generator halve $R$ three times. If the current point on (4) is $(x,-a b c)$, take
$ a=sqrt(x-e_1), quad b=sqrt(x-e_3), quad c=sqrt(x-e_2). $
The first time $c=0$. Define
$ u=x+a b+a c+b c, quad v=-(a+b)(a+c)(b+c), $
$ L(z)=a b c-(a+b+c)(z-x). $
Then $L(u)=v$ and
$ product_(i=1)^3 (z-e_i)-L(z)^2=(z-x)(z-u)^2. $
The line therefore meets the cubic at the opposite of the old point and twice at $(u,v)$. The half is in $E^0$, has negative ordinate and satisfies $u>e_2$. After three steps we have a generator $J$ of $E^0[16]$ with $8J=R$.

Index the first group by $i Q_E+j J+k T$ modulo $25,16,2$ and the second by multiples of $Q_F$. The points $E_s$ of §1 have indices $(10s mod 25, 8 floor(s/10),s mod 2)$. The second list uses $48s mod 208$.

#mapref("GreenMixing.Fourteen.half")

#pagebreak()
= 14. Certifying the lines

Take one copy of each common point using the preceding indices. Use the chart
$ (x,y)=(U+13V,V)/(11U+7V+W). $
Every divisor used in the computation avoids zero, and all 999 abscissa intervals are disjoint. The #web(check)[program] uses the #web("check-divisions.py")[interval operations] with integer endpoints in units of $10^(-110)$, rounding outwards at each step. Square roots use integer floor square roots and a one-unit enlargement on the upper side.

At each of the 791 marks exclusive to $E$ form slope intervals to the 998 other marks. Sort by lower endpoint and group overlapping intervals, joining chains of overlaps by maintaining the largest upper endpoint so far in the group. Equal slopes must be grouped together. Retain groups of two or more intervals including at least one of the 199 marks exclusive to $F$.

Among $791 dot 199=157409$ exclusive joins, the only possible mixed lines are the four rows of Theorem 1 and the axis, each with exactly the indicated four candidates. The rows are actual lines by §5. The axis has the three nonzero involutions of $E$ and index 104 on $F$, so this line too is exact. This proves Theorem 1. #ending

#boxnote[
  #labelt[Reproduction.] Run #lean("python3 -I check-fourteen.py") with the companion scripts and #web(twenty)[the Lean array] present. The #web("fourteen-check.log")[log] gives the short and long counts. The interval computation and the reduction to it are outside Lean. The check needs only Python’s standard library. See also the independent Lean checks on the next page.
]

#pagebreak()
= 15. Two disjoint tests for cubic size

Here is how to check the upper bound in Theorem 3 by linear algebra. Index the points of §5 from 0 to 23 in that order. Use the rows
$ r(x,y)=(1,x,y,x^2,x y,y^2,x^3,x^2y,x y^2,y^3) $
on the following two lists.
#align(center)[#table(columns:11,inset:(x:7pt,y:4pt),align:center,stroke:0.4pt+slate,
  [0],[4],[5],[9],[12],[13],[15],[16],[18],[20],[21],
  [1],[2],[3],[6],[7],[8],[10],[11],[17],[22],[23])]

For either list write $U$ for the matrix of the first ten rows of values. The #web(twenty)[file] supplies a matrix $B$ and a vector $D$ with every coordinate nonzero such that $B U="diag"(D)$. It also supplies a linear relation on all eleven rows with every coefficient nonzero. These identities are checked over $ZZ[sqrt(17)]$. The embedding into the reals is injective.

A nonzero real coefficient vector cannot vanish against all the rows in a list, by the first identity. It cannot give just one nonzero evaluation either, by the second. The lists are disjoint, so every nonzero polynomial of total degree at most three misses at least four marks. For the other direction substitute the first twenty marks in the equation of $E$ in the affine chart of §5.

#boxnote[
  #labelt[Replaying Lean.] From the research archive use #lean("python3 -I verify.py PATH TwentyFour Halves") with the pinned Formal Conjectures checkout as #lean("PATH"). The checks on the real-plane configuration use the definitions of Green 69 and the elementary geometry of #web("SixLines.lean")[SixLines]. See the #web("../verification/fourteen.log")[kernel report] and #web("../verification/README.md")[environment instructions].
]

#mapref("Fourteen.two_misses   ·   upper   ·   lower   ·   twenty_four")
