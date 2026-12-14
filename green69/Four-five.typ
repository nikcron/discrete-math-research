#set document(title:"Rounding at four or five points per line",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[SMALL LINE CAPS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let prev="Seventeen.pdf"
#let mix="Sharp-mixing.pdf"
#let eig="Eight-terms.pdf"
#let cap="Cap-three.pdf"
#let rnd="Rounding.pdf"
#let circ="Circle-grids.pdf"
#let grid="Grid-pencils.pdf"
#let th="https://hexagonmath.org/pdf/2612.01655v1"
#let gao="https://link.springer.com/article/10.1007/s00222-026-01443-3"
#format[Rounding at four or five \ points per line]
#v(6pt)
#text(fill:muted,size:11pt)[Seven exceptional fractions in Green 69 · 14 December 2026]
#v(9pt)

Let $m_(k) (n)$ be the smallest possible maximum number of marks on one cubic among $n$ real planar marks with at most $k$ on a line and at least $delta n^2$ rich ordered pairs. A pair of different marks is rich if their line contains a third mark. Take coprime integers $p>q>=1$ and set
$ x=p/(p+q), quad delta=x^2+(1-x)^2, quad D=3/2-(6q)/(p-q). $

#boxnote[
For $k=4$ and $k=5$ the formula
$ m_(k) (n)=ceil(x n+D) $
holds for all sufficiently large $n$ except at exactly seven fractions. The lower bound fails infinitely often if and only if
$ q=1, quad p in {4,8,12,13,14,16,20}. $
]

The same constructions work for both caps. Excluding $7/8$ requires counting to constant order. The underlying group calculation misses the required density by at least eighteen ordered pairs, a sharp bound proved in the companion note.

This is a written theorem using prior geometric arguments. Lean checks the integer tests, specific projective identities and the key calculation with roots of unity. Section 21 gives details.

#pagebreak()
= 1. Statement

Use all zero sets of nonzero real polynomials of degree at most three. A maximum over cubics for a given configuration is well defined since the possible counts form a finite set. Put
$ cal(L)={4,8,12,13,14,16,20}. $

#theorem(1,"The two small caps",[
Fix $k in {4,5}$ and the rational parameter $x$ on the first page. There are arbitrarily large $n$ with $m_(k) (n)<ceil(x n+D)$ exactly for $q=1$, $p in cal(L)$. For every other fraction there is equality for all sufficiently large $n$.
])

The statement is unchanged if we take the maximum only over irreducible degree-three cubics. This follows also from the proof below. At larger fixed caps the list grows to seventeen, as in #web(prev)[_Seventeen exceptional fractions_]. At cap three the same lower bound holds eventually at every rational fraction by #web(cap)[_The rational lower bound at cap three_].

Theorem 1 concerns the rich-pair version of #web(green)[Green’s problem 69]. Counting ordered collinear triples gives a different finite problem once the line cap exceeds three.

#labelt[Guide.] Sections 2–3 recall the reduction. Sections 4–12 sharpen the count for the two curves that remain. Sections 13–14 isolate and exclude a single equality case. Sections 15–19 give examples and the matching upper bound. Section 20 gives exact checks on finite configurations.

#pagebreak()
= 2. What is used from the earlier work

Suppose there is a sequence of strict deficits tending to infinity. We use #web(prev+"#page=3")[_Seventeen_, §§2–6]. Its necessary conditions apply for any fixed line cap. Here are the inputs and the scope of their use.

+ The inverse argument uses the qualitative theorem of #web(repo+"pull/286368")[CongressionalInsights] and its whole-line form, as explained in the #web("Revision.md")[revision guide]. The profile and stability arguments are in #web("Second-order.pdf")[_Second-order bounds_] and #web("Nine-points.pdf")[_Nine shared points_]. These use the near-closure argument in #web(th+"#page=49")[N. Thrubwell, §14].
+ The group approximation and bounded edits use #web(rnd)[_Integer rounding_] with #web(circ+"#page=23")[_Counting grids_, §22]. The counting input in #web(mix+"#page=4")[_Sharp bounds for mixed triples_, §3] can use either a uniform torsion cover or the alternative polylogarithmic remainder there. We only require errors $o(n)$.
+ The matching construction for fractions outside the list uses #web(grid)[_Two cubic groups of prescribed sizes_], which applies the relative Manin–Mumford theorem of #web(gao)[Gao and Habegger].

Pass to a subsequence as in _Seventeen_. There are two distinct irreducible smooth or acnodal cubics $E,F$ with closed cosets $Z_A,Z_B$ of their real smooth groups. Closed means that the third intersection determined by a chord remains in the coset, allowing tangency. All but a bounded number $r$ of the marks belong to the retained parts $A,B$ of the two cosets, after $h,j$ deletions respectively.

#pagebreak()
= 3. Necessary arithmetic

By the previous necessary test we have $q=1$, the two orders are $a=p g$, $b=g$ with $g$ tending to infinity, and
$ p in {3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,22}. $
Write $s=card(A ∩ B)<=9$, $l=s-r$, $M=l+h+j$, and $w$ for the number of marks on $E$ outside $A$. Take $r,h,j,s,w$ constant on our subsequence. Then
$ n=(p+1)g-M, quad d=card A-x n=p M/(p+1)-h, $
$ d+w<D. #eqn(1) $
The last inequality is strict even at a rounding tie, since $card A + w$ is an integer.

Let $V$ count rich ordered pairs rich internally to neither $A$ nor $B$. Each internal count before deletions is the square of its order minus three times the order up to $O(1)$. Each deletion costs three times that order up to $O(1)$. Comparing with $delta n^2$ gives
$ V >= L g-O(1), quad
L=3(p+1+p h+j)-(2(p^2+1))/(p+1) M . #eqn(2) $
Equivalently
$ L=2(9-l)+p h+j+2(p-1)(D-d). $

The bound from #web(mix+"#page=3")[_Sharp bounds_, Theorem 2] gives $L<=36$. For $w=0$ it also gives
$ L <= cases(24 & quad p "odd",27 & quad p "even") + cases(0 & quad l>=1, 3 & quad l<=0). $
This is the starting point for our improvement.

#mapref("GreenMixing.Screen.necessary")

#pagebreak()
= 4. Fixed centers and moving lines

We recall the classification in #web(mix+"#page=5")[_Sharp bounds_, §§4–21]. In this note every coefficient is in *ordered pairs* per unit $g$, and bounds carry an error $o(g)$ unless explicitly exact.

A projection graph is an isomorphism up to translation between the smooth groups, identifying the two projections to a common pencil of lines. Let
+ $o$ count marked exterior centers, off both cubics, with a projection graph meeting $Z_A times Z_B$,
+ $c$ count common smooth centers admitting graphs, marked or otherwise,
+ $z$ count a marked common node with a graph.

The fixed-center contribution to $V$ has coefficient at most
$ 6(o+z)+12c, quad "or" quad 6(o+z+c) "if" w=0. #eqn(3) $
Here each graph has at most $g$ matches. There are two graphs at a common smooth center, of opposite signs according to the homomorphism part. When $w=0$ every such marked center belongs to $A$. A second intersection on $E$ supplies its mate by the chord rule. Charging also the deleted mates then gives the smaller bound.

The remaining contributions come from boundedly many algebraic families of lines meeting one cubic in three moving points and the other in at least one moving point. These arise from translates of connected subgroups. The isolated error in the classification is uniform in the curves. A pair internal to neither part is accounted for by some mixed triple, so the resulting line counts suffice.

We may take further subsequences among the finitely many alternatives and integer counts below.

#pagebreak()
= 5. Smooth curves and distinct nodes

With no moving family, suppose first that both curves are smooth or they are acnodal with distinct nodes. Then $z=0$, $c<=2$, $o<=4$. If $c=2$ then $o=0$, and if $c=1$ then $o<=2$. These are the coincidence bounds from #web(cap+"#page=11")[_Cap three_, §10].

Thus (3) gives at most $24$. If $w=0$ the bound is at most $18$ except when $o=4$. We will exclude this case for $h=0$ in Section 6.

#labelt[Moving families.] The smooth cases are as follows by #web(mix+"#page=10")[_Sharp bounds_, §§9–13, 18–20].

+ A family from an isomorphism admits at most one exterior center and no common smooth center with a graph. Its moving contribution is at most six. For a degree-two isogeny there are no fixed graphs and the moving contribution is at most twelve.
+ For the shared dual cubic there are no fixed graphs. If only one side has the required involution in its subgroup of differences, at most $3g$ choices of parameter contribute, at cost six each.
+ If both involutions are present, parameters with both pairs have six distinct marks except for boundedly many tangencies, intersections or deleted entries. Hence these common parameters number $O(1)$ by the line cap. The two counts left are at most $gcd(a/2,2b)<=2g$ and $gcd(b/2,2a)<=g/2$. By Section 19 of that paper the coefficient is at most $15$.

A mixed smooth and nodal pair has no such contributions. Distinct nodal centers of the curves preclude moving families by the limiting lines at the two ends of the group.

#pagebreak()
= 6. Four exterior centers

Suppose $h=0$. We show that $o=4$ is impossible. A graph at an exterior center is a projectivity, normalized to differ from the identity by rank one. Use the real three-torsion group and its projective generator $T$, as in #web(cap+"#page=9")[_Cap three_, §§8–9].

Two maps of one sign have centers on the real flex line. They preserve that line and fix the vector of the remaining real eigenpoint of $T$. For a given sign there are at most three maps. Four maps would have to split three and one. We give the exclusion of two and two next.

Compare all maps with one fixed map, using flexes as origins. The preimages of $Z_B$ are translates of the same subgroup $H'$ of order $g$. If $Z_A=u+H$ write $K=H+H'$. Two maps of one sign differ by a nonzero flex translation on the source. Both give a match, so their preimage translates agree modulo $K$ and $K$ contains the three real flexes.

For maps of opposite signs, preimages of the same point sum to a flex. Their translates therefore give $2u in K$. Also $3u in H$ by closure. Hence $u in K$.

The order of $K\/H$ is prime to three. Indeed each real group has a unique subgroup of each odd order, from the identity circle and component group of order at most two. The three-primary part of $H'$ lies in $H$ since $g divides p g$. Thus $u in H$ and all three real flexes belong to $H$. As $h=0$ the three flexes are marked. The three centers of one sign on their line make at least six marks, a contradiction.

#pagebreak()
= 7. Why two of each sign cannot occur

The calculation in #web(cap+"#page=15")[_Cap three_, §14] extends to this setting. Suppose we had two maps of each sign. Choose one as reference $M$. Use the eigenbasis of $T$ in which its two nonreal eigenvectors are conjugate.

By Section 6 all four normalized projectivities preserve the flex line and fix the complementary vector. On the first two eigenvectors, which span the complexification of this line, write the block of $M^(-1)$ as
$ mat(u,v;overline(v),overline(u)). $

The four maps are $M$ multiplied on the right by two flex translations and two automorphisms inverting $T$. Their respective blocks have the form
$ mat(a,0;0,overline(a)), quad mat(0,b;overline(b),0). $
Here $a$ runs over two members of $mu_3$, and $b$ over two members of $b_* mu_3$ for a fixed unit complex number $b_*$. Indeed a real negation fixing the complementary vector has square the identity and interchanges the conjugate eigenlines. There is no scalar freedom after fixing this vector.

Subtracting each of the four blocks from that of $M^(-1)$ gives a singular matrix. Thus $abs(u-a)^2=abs(v)^2$ and $abs(v-b)^2=abs(u)^2$. If $a_0,b_0$ are the respective omitted values, the perpendicular bisectors give $u=A a_0$, $v=C b_0$ with $A,C$ real. It follows that
$ A^2+A+1=C^2, quad C^2+C+1=A^2. $
Adding and subtracting forces $A=C=-1$. This contradicts invertibility of the block. #ending

#pagebreak()
= 8. A common node with distinct tangent pairs

Write $P(t)=[t:t^2:t^3-1]$ for the first cubic, using the coordinates and real form in #web(mix+"#page=15")[_Sharp bounds_, §14]. Write the second cubic as $M P(t)$ with
$ M=mat(A,B,0;C,D,0;L,K,1), quad D=overline(A), quad C=overline(B), quad K=-overline(L). $
In Sections 8–10 capital letters denote matrix entries. Here $A,B,C,D$ are nonzero since the pairs of branch tangents differ. We have $z=0$, $c<=2$, $o<=3$ and $c=2$ forces $o=0$ by #web(cap+"#page=14")[_Cap three_, §§13–14].

For a common smooth center $P(s)$ choose the graph $P(t) |-> M P(u t)$ of the indicated sign. The chord of $P(s),P(t)$ has coefficients
$ (s t+1/s+1/t, -s-t-1/(s t), 1). $
Applying them to $M P(u t)$, the coefficients at $t^3,1,t$ give respectively
$ u=D-s B, quad u(A s-C)=s, quad L s=u^2-A+s^2 C. #eqn(4) $

If $M$ is an exterior map, then $u!=1$ by uniqueness of the center for the graph. The rank-one condition gives $(A-1)(D-1)=B C$, so (4) gives $u=D/A$.

There cannot be two exterior maps of one sign in the presence of a smooth center. The second map would be $M "diag"(omega,omega^2,1)$ for a primitive cube root $omega$. Its formula would give $u'=omega u$ whereas the same smooth graph requires $u=omega u'$. Thus $c=1$ implies $o<=2$.

#mapref("GreenMixing.Nodal.center_ratio   ·   clear_of_pair")

#pagebreak()
= 9. A moving family at the same node

Suppose there is a moving family. Interchange the two sides if necessary. By #web(mix+"#page=16")[_Sharp bounds_, §§15,17] the lines are
$ theta U-theta^(-1) V+W=0 $
and the opposite point on the second cubic is $M P(k theta)$ after possibly inverting its group parameter. All moving families together contribute at most nine to the coefficient in (2), allowing both orientations.

Substitution at powers $3,0,1,2$ of $theta$ gives
$ B=-k, quad C=-1/k, quad L=-D B, quad K=A C. #eqn(5) $
In particular $B C=1$. If there is a common smooth center, (4) gives
$ A B s^2-A D s+D C&=0, \
  (B^2+C)s^2-D B s+D^2-A&=0. $
Two different solutions $s,t$ would give $B(s+t)=D$ and $(B^2+C)(s+t)=D B$. This is impossible. Thus $c<=1$.

Two exterior maps of one sign would imply equality of the flex lines. Then every projective identification preserves $W=0$, contradicting (5). For two exterior maps of opposite signs, choose $M$ to be the one of the sign in (5), absorbing a flex translation into $k$. The other would be $M J "diag"(omega,omega^2,1)$ for $omega^3=1$, where $J$ interchanges and negates the first two coordinates.

Put $f=L/K=(A-1)/B$. The rank condition for the other map gives $(B omega+1)f=A omega$, so $f=omega$. The first map has $D(A-1)=A$ and $f^3=-(A-1)$ by (5) and the rank condition. Thus $A=0$, impossible. This proves $o<=1$.

#mapref("one_smooth   ·   Exterior.clear_of_reverse")

#pagebreak()
= 10. The two types of centers cannot coexist here

Still assume a moving family. If there is an exterior map use it as $M$. If it has the sign in (5), then $B C=1$. Otherwise use (5) on $M J$, allowing a flex translation as before. This gives $A D=1$. In *both* cases $L=-D B$, $K=A C$ for $M$ itself.

Suppose we also have a smooth center. Put $f=L/K$ as before. The exterior rank condition and (4) give
$ B f=A-1, quad (D-1)f=C, quad A C f=-D B, $
$ u=D/A != 1, quad s=f u. $
Thus $f C=-u B$. Substituting into the last identity of (4) gives
$ (A-1)u^3-(A^2-A+1)u^2+A=0. #eqn(6) $

If $B C=1$ then $u(A-1)=1$. Clearing denominators in (6) gives $A(A-1)(A-2)=0$, which is impossible since $u!=1$ and $A!=0$.

If $A D=1$ then $u=1/A^2$. Multiplying (6) by $A^6$ gives
$ (A-1)(A^6+A^5+A^4+A^2+1)=0. $
The second factor must vanish. Conjugate and multiply by $A^6$, using $overline(A)=1/A$. Subtraction gives $A^5=A$, hence $A^2=-1$ since $u!=1$. This contradicts the vanishing of the second factor.

Therefore $c+o<=1$ in this moving case. The total coefficient is at most $12+9=21$, and at most $6+9=15$ if $w=0$. Without motion, Section 8 and (3) give at most $24$, and at most $18$ if $w=0$.

#mapref("Exterior.cubic   ·   Exterior.clear_of_smooth")

#pagebreak()
= 11. When the tangent pairs agree

In this case use $P(t)$ as before and write the other cubic as
$ Q(y)=[y:y^2: gamma y^3+beta y^2-overline(beta)y-overline(gamma)]. $
From #web(cap+"#page=16")[_Cap three_, §15] and #web(mix+"#page=17")[_Sharp bounds_, §§16–18], a moving family requires $beta=0$. If $beta!=0$ then $o,c,z<=1$, with $z=0$ for $w=0$. If $beta=0$ and $abs(gamma)!=1$ then $c=o=0$, $z<=1$, and the moving families contribute at most twelve.

#lemma(2,"First alternative",[
Outside the case $beta=0$, $abs(gamma)=1$ in these coordinates we have
$ L<=24, quad L<=18 " if " h=w=0. $
])

This follows from Sections 5–10 and the preceding paragraph, using (2). In the second inequality the only need for $h=0$ is Section 6. #ending

#labelt[The remaining pair.] Now $beta=0$, $abs(gamma)=1$ and $gamma!=1$ since the curves are different. Then $c=0$, $z<=1$, $o<=3$. There are at most three common smooth points, given by $t^3=-1/gamma$. Thus
$ o<=r=s-l<=3-l. #eqn(7) $
The moving lines form the shared conic of Section 9. Their intersection parameters are
$ E: t^2=-theta, t=1/theta, quad F: y^2=-theta/gamma, y=1/(gamma theta). $

We next bound the contribution from this conic using the line cap of five.

#pagebreak()
= 12. Disjoint families of pairs

Write $X_A=-Z_A^2$, $Y_A=Z_A^(-1)$ for the parameters $theta$ giving at least one member of the pair and giving the single intersection on the first side. Put $X_B=-gamma Z_B^2$, $Y_B=1/(gamma Z_B)$ on the second side. Powers of a set here are pointwise.

A pair is available if its group order is even. When available $X subset.eq Y$ on that side by closure. Two marks on a side require the pair. For a line with at least two on one side and at most one on the other, the additional ordered pair count is at most six.

If $g$ is even, both pairs are available. The intersection $X_A ∩ X_B$ would give $g/2$ parameters if nonempty, each with six distinct marks except for boundedly many special or deleted entries. Hence it is empty for large $g$. Contributing lines now require
$ theta in (X_A ∩ Y_B) union (X_B ∩ Y_A). $
The second intersection has size at most $g/2$. For odd $p$ the first also has size at most $g/2$ by the gcd of $p g/2$ and $g$. For even $p$ a nonempty first intersection would contain $Y_B$, hence $X_B$, which is impossible.

If $g$ is odd, only the first pair can be available. This requires even $p$. We need $theta in X_A ∩ (X_B union Y_B)$. Here $X_B=-Y_B$ by the closure condition $y_0^3 in gamma^(-2) mu_g$ on $Z_B=y_0 mu_g$. Both sets have size $g$. When $p equiv 2 mod 4$, the size $p g/2$ of $X_A$ is odd, a multiple of $g$. It can meet at most one of these two cosets.

Thus the moving coefficient is at most twelve for $4 divides p$ and at most six otherwise.

#pagebreak()
= 13. A finite list and a tie

Suppose $o=3$, $l>=-1$ and $h=0$ in the remaining case. We have $s=l+r>=2$, so both groups contain two common parameters, and $3 divides g$. Take one common parameter $t_0$. Since $t_0^3=-1/gamma$ and $Z_B=t_0 mu_g$ is closed, $t_0^3 in mu_g$. If $3 divides p$ then $t_0 in mu_(p g)$, so $A=mu_(p g)$ contains all three real flexes of $E$. The three exterior centers are on the same line since their maps have the same sign. This would give six marks.

#lemma(3,"Second alternative",[
In the remaining case we have
$ 0<=o<=min(3,3-l), quad L<=6o+cases(12 & quad 4 divides p, 6 & quad 4 divides.not p)+cases(0 & quad w=0, 6 & quad w>=1). $
Also $o=3$, $l>=-1$ and $h=0$ imply $3 divides.not p$.
])

This follows by (3), (7) and Section 12, since a marked node requires $w>=1$.

Apply (1)–(2) with the previous necessary test and either Lemma 2 or Lemma 3. This leaves $p in cal(L)$ and just one further case
$ p=7, quad h=j=w=l=0, quad o=3, quad L=24. #eqn(8) $
For a direct finite check loop over the seventeen values of $p$ and $h,j>=0$, $l<=9$ with $2(9-l)+p h+j<36$. Test $w=0,1$ since a larger value only tightens the test at one. Use $o=0,1,2,3$ in Lemma 3. Lemma 2 by itself leaves $4,12,13$.

#mapref("GreenMixing.Screen.ordinary_only   ·   last_case   ·   small_caps")

#pagebreak()
= 14. The last eighteen pairs

In (8) we have $s=r=3$, so the three common marks have parameters $t_0 mu_3$ and the three outsiders are the exterior centers. The cosets are $t_0 mu_(7g)$ and $t_0 mu_g$. The line of centers is the flex line. Since $A$ is full, $t_0$ cannot be in $mu_(7g)$. Hence $gamma$ is a noncube in $mu_g$ using $t_0^3=-1/gamma$.

Both group orders must be even. Otherwise there is no moving contribution and $L<=18$. Thus $6 divides g$. Divide the three coordinates by $t_0,t_0^2,t_0^3$ respectively, giving
$ P(x)&=[x:x^2:x^3+gamma], quad x in mu_(7g), \
  Q(y)&=[y:y^2:gamma y^3+1], quad y in mu_g. $
The three centers are $W_c=[1:c:0]$, $c^3=-1$. Indeed the involutions in #web(eig+"#page=13")[_Eight terms_, §12] preserve the pencils at these three exterior points. There are at most three exterior graphs in total by #web(cap+"#page=16")[_Cap three_, §15].

If $gamma$ were a square in $mu_g$, the conic would have $g/2$ lines supplying six marks up to bounded exceptions. Use $v in (mu_g)^2$ in #web(eig+"#page=14")[_Eight terms_, §13]. Therefore $gamma$ is a nonsquare as well.

The exact count of #web(eig+"#page=2")[_Eight terms and a deficit of eighteen pairs_, Theorem 1] now gives
$ R<=50g^2-18<delta(8g)^2. $
This contradicts the hypothesis and proves necessity in Theorem 1.

#pagebreak()
= 15. Seven constructions at cap four

Use the normalized cubics of Section 14, now with group orders $p g$ and $g$. They are real as in #web(eig+"#page=3")[_Eight terms_, §2]. In the table $N$ tends to infinity through primes greater than five.

#align(center)[#table(columns:7,inset:(x:9pt,y:4pt),align:center,stroke:0.45pt+slate,
  table.header([$p$],[$g$],[$"ord"(gamma)$],[$r$],[$o$],[$j$],[$l$]),
  [$4$],[$3N$],[$6$],[$4$],[$3$],[$0$],[$-1$],
  [$8$],[$3N$],[$6$],[$3$],[$3$],[$0$],[$0$],
  [$12$],[$3N$],[$2$],[$2$],[$1$],[$0$],[$1$],
  [$13$],[$6N$],[$6$],[$2$],[$2$],[$0$],[$1$],
  [$14$],[$3N$],[$6$],[$3$],[$3$],[$1$],[$0$],
  [$16$],[$3N$],[$6$],[$2$],[$2$],[$0$],[$1$],
  [$20$],[$3N$],[$6$],[$3$],[$3$],[$1$],[$0$])]

Take all $p g$ marks on $E$ and all $g$ on $F$, with parameters from the respective groups of roots of unity. Both groups are closed for the chord rule since $-gamma in mu_3$. They share three marks. If $j=1$ remove one exclusive mark on $F$. Add $o$ of the centers $W_c$ and $r-o$ further generic marks off both curves, each avoiding all lines determined by earlier marks. Thus $s=3$, $h=w=0$, $l=3-r$.

The maximum on a cubic is $p g$ for large $N$. Indeed a cubic not containing $E$ has at most nine marks from $E$ by Bézout and at most $g+r$ further marks. The first cubic itself contains the full larger group.

#pagebreak()
= 16. Why there are no five-point lines

The line of the centers has at most three marks when $gamma$ has order six. Indeed the flex equations require a cube root of a primitive third root, while $9 divides.not p g$ in these rows. For $p=12$ the line has three common flexes and one center.

Every other line with five marks would have at least four on the union of the curves. A line through the node cannot do this. Elsewhere two marks of one curve must be joined to a mark of the other off that curve.

+ At order six use #web(eig+"#page=19")[_Eight terms_, Theorem 6] with $3m=p g$. Here $m$ is even with $gamma^m!=1$. If $p=13$ we have $5 divides.not m$. In the other rows at least one group has odd order, so one of the two odd-order tests applies.
+ At $p=12$ the coefficient is $gamma=-1$. Use the exact chord calculation for the reflected pair in #web(mix+"#page=24")[_Sharp bounds_, §23].

Thus the line must be on the conic, with parameter $v$ and roots
$ E: x^2=gamma/v, x=v, quad F: y^2=1/v, y=v/gamma. #eqn(9) $
For odd $g$ only one mark from $F$ is possible by closure and the absence of opposite pairs. For $p=13$, the two pairs cannot both occur, since $gamma$ is a nonsquare in $mu_(p g)$. Thus the union contributes at most four.

To hit $F$ we need $v in mu_g union gamma mu_g$. To hit a center we need $v^2=-gamma/c$, impossible in this union. Indeed for odd $g$ that union lies in $mu_(2g)$ and the right side is a nonsquare there. For $p=13$ use $mu_g$ instead. This proves the cap.

#pagebreak()
= 17. Counting the mixed lines in the constructions

First take the groups before the deletion. Count contributions from (9) away from the boundedly many tangencies and lines through common points. The tangency conditions are cubic equations in $v$, and a fixed point belongs to at most two members of a nondegenerate conic of lines.

#labelt[Odd $g$.] For $v in gamma mu_g$ the second curve gives its single point and $gamma/v in mu_g$, so the pair on $E$ is present since $p$ is even. By closure the single point on $E$ is also present. Thus these $g$ parameters give three marks on $E$ and one on $F$ up to bounded errors.

For $4 divides p$ we may also take $v in mu_g$. One of the roots of $y^2=1/v$ belongs to $mu_g$. Also $gamma/v in mu_(2g)$ has two square roots in $mu_(p g)$, so there are three marks on $E$. The two lists of $v$ are disjoint since $gamma$ has even order.

#labelt[Even $g$, $p=13$.] Use all $v in mu_g$. As in #web(eig+"#page=14")[_Eight terms_, §13] exactly one pair is present and both single points are present, giving three marks on one side and one on the other.

Each such line adds six ordered pairs. Finally for every chosen center use the matches $Q(y),P(c^2/y)$ for exclusive $Q(y)$. Both parameters lie in the marked groups and the images are exclusive. Each match supplies six ordered pairs, distinct over the matches and disjoint from the conic contribution. Indeed a pair of matched marks fixes its center, and fixing a center gives a bijection on parameters. A center never lies on a contributing conic line.

#pagebreak()
= 18. Margins

The single deletion, where required, affects a bounded number of counted mixed lines. We have already accounted in (2) for the larger change in the internal count. The internal overlap is also bounded since there are just three common marks. The coefficient supplied by Section 17 is at least
$ B=6o+cases(12 & quad 4 divides p,6 & quad 4 divides.not p). $

#align(center)[#table(columns:6,inset:(x:11pt,y:7pt),align:center,stroke:0.45pt+slate,
  table.header([$p$],[$d$],[$D$],[$L$],[$B$],[$B-L$]),
  [$4$],[$-4/5$],[$-1/2$],[$109/5$],[$30$],[$41/5$],
  [$8$],[$0$],[$9/14$],[$27$],[$30$],[$3$],
  [$12$],[$12/13$],[$21/22$],[$217/13$],[$18$],[$17/13$],
  [$13$],[$13/14$],[$1$],[$124/7$],[$18$],[$2/7$],
  [$14$],[$14/15$],[$27/26$],[$326/15$],[$24$],[$34/15$],
  [$16$],[$16/17$],[$11/10$],[$353/17$],[$24$],[$55/17$],
  [$20$],[$20/21$],[$45/38$],[$584/21$],[$30$],[$46/21$])]

For example, the narrowest coefficient margin is at $p=13$, where $n=14g-1$. The maximum cubic size is $13g$ while the proposed ceiling is $13g+1$. The construction uses two exterior centers and makes use of both orientations of the conic.

In every row the difference $R-delta n^2$ is at least $(B-L)g-O(1)$ and is eventually positive. The largest cubic size $x n+d$ is strictly less than $x n+D$. Thus every claimed exception occurs for infinitely many sizes already at cap four.

#mapref("GreenMixing.Screen.four_examples")

#pagebreak()
= 19. The other fractions

For completeness, recall the attainment argument of #web(prev+"#page=9")[_Seventeen_, §8]. The construction of #web(grid+"#page=19")[_Two cubic groups_, §18] has line cap four for large $n$. Prescribe
$ m=ceil(x n+D), quad b'=n+9-m, quad d_n=m-x n. $
It has largest cubic size $m$. Its surplus of rich pairs is
$ 2(2x-1)(d_n-D)n+d_n^2+(9-d_n)^2-75+c, $
where $c=2 gcd(m,3)+2 gcd(b',3)>=4$.

The positive values of $d_n-D$ are bounded away from zero at a fixed rational fraction. Thus we need to check only ties. Put $Delta=p-q$. A tie gives
$ (p+q)D=3 Delta/2-3q-(12q^2)/Delta in ZZ. $
Consequently $Delta divides 24$. Odd divisors and the divisors $8,24$ give half-integers in this display, using coprimality. For the remaining values $2,4,6,12$ we have $D<=1/2$ except at $p=13,q=1$, which is in our list.

For $D<=1/2$ the constant expression at a tie is at least $2D^2-18D+10>=3/2$. This proves attainment at all sufficiently large sizes outside our list. Together with necessity and the examples this finishes Theorem 1. #ending

#boxnote[
The assertion at an exceptional fraction is a strict drop infinitely often. Determining the exact optimum in each residue class there would require a finer analysis.
]

#pagebreak()
= 20. Exact finite checks

The #web("check-small-caps.py")[check program] verifies the following examples over the cyclotomic integers. Its #web("small-caps-check.log")[log] includes the counts by line size and the rational margins.

#align(center)[#table(columns:5,inset:(x:9pt,y:4pt),align:center,stroke:0.45pt+slate,
  table.header([$p$],[$g$],[$n$],[Four-point lines],[$R$]),
  [$4$],[$21$],[$106$],[$36$],[$7746$],
  [$8$],[$39$],[$351$],[$78$],[$98952$],
  [$12$],[$57$],[$740$],[$109$],[$469866$],
  [$13$],[$222$],[$3107$],[$216$],[$8372892$],
  [$14$],[$57$],[$854$],[$53$],[$638622$],
  [$16$],[$39$],[$662$],[$76$],[$389808$],
  [$20$],[$69$],[$1448$],[$130$],[$1906590$])]

The program uses $gamma=exp(2pi i/"ord"(gamma))$, the first $o$ values $c=-exp(2pi i j/3)$ starting at zero, and parameter $exp(2pi i/g)$ for the deletion when present. A generic extra mark is treated symbolically since it avoids all secants.

For each list choose a prime congruent to one modulo $p g$ and a residue of exact order $p g$. Distinctness of the reduced points is checked. Projecting from each mark in this finite field finds every collinear triple, possibly with extras. The program checks each resulting line on the original points, using the chord rule for internal triples and exact determinants modulo the cyclotomic polynomial otherwise. Any extraneous incidence makes the check fail.

A line of size $j$ contributes once to each suffix count from two through $j$, projecting at the first mark of the suffix. Differencing gives the exact histogram. At $p=13$ the rich count exceeds the required real threshold by only $251/98$.

#pagebreak()
= 21. Verification and dependencies

#labelt[Lean.] The #web("SmallCaps.lean")[integer proof] verifies the exclusion from the displayed geometric budgets and the costs of all seven examples. The #web("NodalCenters.lean")[center proof] checks the polynomial and rank deductions for different tangent pairs in Sections 8–10. The labels in #web(eig+"#page=20")[_Eight terms_, §19] identify the scope of the separate Lean proof for the conic test, the counting of exceptional parameters and the eighteen-pair loss given the line accounting. See the #web("../verification/small-caps.log")[first replay] and #web("../verification/eighteen.log")[extended replay].

#labelt[Written.] These checks do not establish the full geometric reduction, the passage from real curves to the matrix conditions, or the coverage and multiplicities in the line counts. Both Theorem 1 and the sharpness assertion of the companion paper require these arguments. The developments in the previous papers, including uses of recent preprints, remain inputs to be assessed with them.

#labelt[Credit.] The solution of the qualitative problem in Lean is due to #web(repo+"pull/286368")[CongressionalInsights] with the prior work credited in the #web("Revision.md")[revision guide]. The present refinements of the density problem are separate research results. See the #web("../AUTHORS.md")[archive credits] for sources and attribution.

#labelt[Reproduction.] The #web("../verification/README.md")[instructions] describe the pinned toolchain and the checks. For the two new notes the Lean roots to test are #lean("SmallCaps"), #lean("NodalCenters") and #lean("SharpEighteen"). The exact finite program uses only the Python standard library and the adjacent check programs.
