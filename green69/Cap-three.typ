#set document(title:"The rational lower bound at cap three in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[CAP THREE]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let six="Six-lines.pdf"
#let flex="Flexible-nine.pdf"
#let flec="Flecnodes.pdf"
#let gap="Gap-law.pdf"
#let thirt="Thirteen.pdf"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let gt="https://arxiv.org/pdf/1208.4714#page=15"
#let silver="https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let src="CapThree.lean"
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[The rational lower bound at cap three]
#v(6pt)
#text(fill:muted,size:11pt)[Finitely many projection centers and real flexes · 13 December 2026]
#v(10pt)

Suppose no four of $n$ real planar marks are collinear. Call an ordered pair rich if there is another mark on the line it determines. A fixed positive proportion of rich pairs forces a linear number of marks on a cubic. We study the next term when the proportion is above one half.

#boxnote[
  #labelt[The lower bound.] Let $1/2<x<1$ be any rational number. If at least $(x^2+(1-x)^2)n^2$ ordered pairs are rich, then for all sufficiently large $n$ some irreducible cubic contains at least
  $ ceil(x n+(18x-15)/(4x-2)) $
  marks. There are no exceptional rational fractions in this statement.
]

The assumption on lines matters. At $x=3/4$ this gives $3g+1$ for $n=4g+3$. For every positive multiple $g$ of twelve the #web(six)[two nodal cubics construction] has no more than six on a line and maximum cubic size exactly $3g$ at the same density.

The argument bounds the exceptional projections between two cubics. Several such projections could improve the pair count by a linear term. We show that when enough of them are present one of their centers becomes a fourth point on the line through the three real flexes.

This is a written proof using the inputs in §2. The numerical exclusions and the group argument from explicit hypotheses have a #web(src)[Lean verification].

#pagebreak()
= 1. Statement

Put
$ x=p/t, quad y=q/t, quad t=p+q, quad p>q>=1, quad gcd(p,q)=1, $
$ delta=x^2+y^2, quad D=(3-18y)/(2(x-y))=3/2-(6q)/(p-q). $
For each fixed $k>=3$ let $m_(k) (n)$ be the minimum possible largest cubic size in an $n$-point set of the real plane with at most $k$ points per line and at least $delta n^2$ rich ordered pairs. We allow all nonzero polynomial zero sets of degree at most three, as in #web(green)[Green 69].

#theorem(1,"Every rational fraction",[
  For fixed $p,q$ we have eventually
  $ m_(3) (n)>=ceil(x n+D). #eq(1) $
  This also holds if the maximum uses only irreducible plane cubics of degree three.
])

For line cap three the rich ordered pairs are in bijection with the ordered triples of distinct collinear points, by taking the third mark. Thus (1) holds equally if one requires a selected family of at least $delta n^2$ ordered triples.

The theorem addresses a lower bound. Equality need not hold at every size. For instance the gap in #web(gap)[The distribution of the line-cap gap] can require a larger integer. In the other direction #web(flex)[Flexible orders] gives
$ ceil(t D)/t <= liminf_(n->infinity)(m_(3) (n)-x n) <= D+3/t $
when combined with (1). We give consequences for particular parameters in §21.

The unresolved issue in the earlier lower argument was the case where two large finite groups have sizes exactly proportional to $p,q$. Their common divisor is then linear in $n$. The examples for cap six show that ignoring the corresponding contributions to the count would be unsound.

#pagebreak()
= 2. Inputs and reduction

Assume a sequence violating (1), with $n->infinity$. We use the reduction in #web(roundnote+"#page=5")[Integer rounding, §§4–7]. Here are its inputs for clarity.

+ The qualitative inverse theorem for selected triples, as deduced from the locally replayed proof of CongressionalInsights in #web("Several-cubics.pdf#page=5")[Several cubics, §4].
+ Stability on finitely many cubics, using #web(nt+"#page=48")[Thrubwell, §14 and Appendix A] in the form of #web("Second-order.pdf#page=4")[Second-order bounds, Theorem 2].
+ Uniformity of the torsion cover in #web(nine+"#page=9")[Nine shared points, §8], using #web(hly)[Han, Luo and Yu, Theorem 1.1]. This is a recent preprint used as an external result.

After passing to subsequences we have two distinct smooth or acnodal plane cubics $E,F$ with closed cosets $Z_E,Z_F$ on their smooth real groups. A closed coset is $z+H$ for a finite subgroup $H$ and $3z in H$, with a real flex as zero. It consists of torsion points and is closed under $(P,Q) |-> -P-Q$.

For the marked set $P$ let
$ A=P ∩ Z_E, quad B=P ∩ Z_F, quad m=card A, quad l=card B, $
$ a=card Z_E=m+h, quad b=card Z_F=l+j, $
$ s=card(A ∩ B), quad r=card(P without (A ∪ B)), quad g=gcd(a,b). $
The missing coset points are called holes. The $r$ marks outside both cosets are called outsiders. Here $h,j,r$ are bounded, $s<=9$, $d=m-x n$ is bounded, and $l=y n+s-r-d$. We take $s,r,h,j,d$ fixed by discreteness.

Let $w$ be the number of outsiders on $E$, also fixed after passage to a subsequence. Since $m+w$ is an integer below the ceiling in (1),
$ d+w<D. #eq(2) $

#pagebreak()
= 3. Exact proportionality

The case $q a!=p b$ is impossible. Indeed $g<=abs(q a-p b)=O(1)$ and the bound in #web(roundnote+"#page=7")[Integer rounding, equation (6)] would give $d>=D$ in the limit. Hence
$ a=p g, quad b=q g, quad n=t g-s+r-h-j, $
$ d=x(s-r+j)-y h. #eq(3) $

Write $U$ for the number of ordered distinct collinear triples internal to neither $A$ nor $B$. The internal counts are bounded above in sum by
$ (p^2+q^2)g^2-3(t+p h+q j)g+O(1), $
by the single-coset count and the loss of $3a+O(1)$ per hole on the first cubic, and similarly on the second. See #web(nine+"#page=15")[Nine shared points, §14].

Subtract the internal bound from $delta n^2$. For
$ K=2(p^2+q^2)/t, quad L=s-r+j, $
we obtain
$ V<=liminf U/g, quad V=3t-K L+(3p-K)h+3q j. #eq(4) $
An equivalent expression is
$ V=2q(9-s+r)+p h+q j+2(p-q)(D-d). #eq(5) $

We will first bound $U/g$ with explicit constants depending on which projections between $E,F$ can be identified. We need only coefficients of $g$. The bounded error terms in these estimates may depend on the fixed number of holes or outsiders. No estimate uniform in $p,q$ on the onset of the asymptotic formula will be needed.

#boxnote[
  #labelt[Counting convention.] Each unordered triple contributes six ordered triples. At cap three a line with such a triple supports only that unordered triple. In counting lines through a missing point there will be two possible choices of one of the marks. We divide by two in exactly that situation.
]

#pagebreak()
= 4. Where the triples come from

Triples involving at least two outsiders cost $O(r^2)$. With one outsider as center and two marks on the same side, the count is bounded by the fixed-center lemma of #web(nine+"#page=10")[Nine shared points, §9] if the center is off that cubic. A center on the curve is impossible by closure or the intersection bound at a singularity.

With one outsider and one mark from each side, we need only count pairs with equal projections from the outsider to its pencil of lines.

Now consider a triple without outsiders. We may choose two points of $A$ and a third of $B$ off $E$, or interchange the curves. Indeed if the third point were on $E$, the two distinct marks would force it to be smooth and to belong to $Z_E$ by closure, hence to $A$. We may ignore cases in which one of the two first points is a geometric intersection of $E,F$, as explained below.

The formal third point on $E$ determined by the two points of $A$ belongs to $Z_E$. It cannot be another distinct mark, by the line cap. Two cases remain.

+ It is one of the two endpoints. The line is tangent to $E$ there, and we ask whether that tangent contains a torsion point on $F$.
+ It is a hole on $E$. Projection of the two marks of $A$ and the third mark on $F$ from the hole has the same value.

In these two cases a fixed intersection of $E,F$ among the first two points contributes a bounded count. For a hole the line is already determined. For a tangent the fixed point is either the point of tangency or its negative double, leaving at most four possible points of tangency. Bézout and the bounded number of holes finish the estimate.

There is one further way in which a bounded number of exceptions enters the argument. We make it precise in §5.

#pagebreak()
= 5. Real curves of solutions

Use the smooth projective models $X_E,X_F$ and their open algebraic groups. For the acnodal case the model is $bb(P)^1$ with $bb(G)_m$ as open group, with two omitted points mapping to the node. We may choose coordinates as in #web(six+"#page=3")[An infinite rounding exception, §2].

In every two-factor equation in §4 the torsion solutions lie in a bounded number of points and translates of connected algebraic subgroups contained in that equation. We apply #web(hly)[Han, Luo and Yu, Theorem 1.1] as in #web(nine+"#page=9")[Nine shared points, §8]. The projection equations have bounded degree, using sections of degree at most three on each factor after removal of base points. The tangency condition is a gradient dotted with a point, of degrees at most six and three.

The equations are nontrivial. Projections have finite fibers. For the tangent condition, any fixed tangent meets the opposite cubic in finitely many points. A fixed center belongs to finitely many tangents by intersecting the polar conic with the cubic. The polar is nonzero, since a homogeneous ternary cubic in characteristic zero with a vanishing directional derivative would become a binary form after a coordinate change.

Thus only curve components need to be considered. Those differing from their complex conjugates contribute $O(1)$ real points by Bézout. Indeed the closures of the components have uniformly bounded degree on the product of the models by the displayed degree bounds.

Any contributing coset curve has both projections nonconstant, hence given by isogenies followed by translations. A torus cannot be isogenous to an elliptic curve, so when one cubic is smooth and one acnodal the estimate is already $U=O(1)$. Below, whenever there is such a curve, both groups have the same type.

All bounds on the number of isolated solutions are uniform in the curves. This property is essential because they are allowed to vary along the sequence.

#pagebreak()
= 6. Projection graphs

Projection from a point has degree three off a cubic, degree two at a smooth point and degree one at a node. In no case is the projection invariant under a nonidentity group translation. In the elliptic case a quotient by such a translation followed by a map to the line would have degree at least four. In the torus case a factorization in degree two or three through a power map would contradict equality of the values at the two ends of the torus. This applies when the center is off the node. Degree one is immediate.

Consequently any coset curve in the equality of two projections must be the graph of an isomorphism of groups followed by translation. Indeed a nonidentity member of one projection kernel would give a nonidentity translation preserving the other map. The two projection degrees agree by the graph identity. This is the kernel argument of #web(flec+"#page=13")[An explicit bound, §12].

Call two real graph maps of the same sign if their group homomorphism parts agree. There are at most two signs, since the real group automorphisms fixing the origin are the identity and negation. For the elliptic case an origin-preserving automorphism is determined by its derivative, which is a real root of unity. For a torus use the two powers of exponent $plus.minus 1$.

#lemma(2,"The number of matches",[
  Every such graph meets $Z_E times Z_F$ in at most $g$ points. For a fixed pair of cosets, all nonempty intersections have the same size, a divisor of $g$.
])

If the map has homomorphism part $phi$, the intersection projects on the first group to a translate of
$ H_E ∩ phi^(-1) H_F, $
where $H_E,H_F$ are the respective groups of differences. Its order divides both $a$ and $b$, and changing $phi$ to $-phi$ does not change it. #ending

When $q=1$ and the size is $g$, every point of the smaller coset has its preimage in the larger. This fact will be used at the end of the proof.

#pagebreak()
= 7. Three kinds of centers

#labelt[Outside both curves.] In degree three, such an identification is induced by a projective equivalence $M:E -> F$. Indeed the hyperplane line bundles agree under the isomorphism, being the pullbacks of the same bundle from the pencil. The plane systems are complete on smooth cubics. On acnodal cubics the isomorphism matches the two omitted points, and the common pencil determines the linear relation between the two endpoint evaluations defining the plane system. See #web(flec+"#page=14")[An explicit bound, §13].

The quadratic equation $det(x,M x,w)=0$ holds on $E$, so it holds on the whole plane. Thus the map preserves each line through its center $w$. In coordinates with $w=[0:0:1]$, the first two outputs are the same scalar times the first two inputs. After scaling, $M-I$ has rank one with image the vector line of $w$. The map is nonidentity since $E!=F$.

There is at most one real identifying graph for a given center of this kind. Otherwise a nontrivial real deck map of a degree-three projection would have order three. Its group automorphism part has order at most two, so this would be a translation, already excluded in §6.

#labelt[On both smooth loci.] If there is a graph, there are exactly two, one of each sign. Indeed composition with the fiber involution on the second curve gives the other one, with negative homomorphism part by the chord law. A generic fiber bounds their number by two.

#labelt[At a common node.] In degree one there is at most one graph. Moreover it exists only if the two pairs of branch tangents coincide. The omitted points on the two models must be matched, and projection from the node sends them to the two tangent directions.

We count graphs and centers only for real identities of the indicated algebraic maps. No torsion hypothesis on the translation part is needed for an upper bound.

#pagebreak()
= 8. Two centers of the same sign

Let $o$ be the number of outsiders off both cubics with a projection graph meeting $Z_E times Z_F$. Let $c$ count the common smooth points, marked or otherwise, where a real projection graph exists. Clearly $o<=r$. The following observation is key.

#lemma(3,"The flex line",[
  Two centers counted by $o$ with maps of the same sign lie on the line through the three real flexes of $E$. Each map preserves this line.
])

Use real flex origins. A projective equivalence between the curves takes flex to flex and induces a group isomorphism up to translation by a flex. The three real flexes on each curve form a cyclic group of order three and are collinear. These facts follow from the chord law and the real group description in #web(gt)[Green and Tao, §2].

Translation by a nonzero real three-torsion point on $E$ is represented by a real projectivity $T$. For a smooth cubic the hyperplane system is the complete system of $3[O]$, preserved by the divisor criterion in #web(silver+"#page=81")[Silverman, III.3.5]. For an acnodal cubic use multiplication by a cube root of unity in (2) of #web(six+"#page=3")[the nodal construction].

Scale its real matrix so $T^3=I$. Its eigenvalues are $1,omega,omega^2$, with $omega$ a primitive cube root of unity. Indeed it is a nonscalar real matrix of order three. The two-dimensional image of $I-T$ projectivizes to the unique real invariant line, hence to the flex line. Denote the fixed real eigenpoint by $O_*$.

For two normalized maps of the same sign $M,N$ we have $N=lambda M T$ for some nonzero real $lambda$, choosing the generator $T$ suitably. The difference $M-N$ has rank at most two by §7, so $lambda=1$ by the eigenvalues.

#pagebreak()
= 9. Bounding the number of exterior centers

The rank of $M-N$ is now exactly two. Its image is the span of the two center vectors, since it lies in that span. In particular these vectors are independent. This span is preserved by $M$, since the image of $M-I$ lies in it. Applying $M^(-1)$ shows that the span equals the image of $I-T$. The same holds for $N$, proving Lemma 3. #ending

Both maps also fix a representative of $O_*$, since $(M-I)O_*=(N-I)O_*$ is in both rank-one images.

#lemma(4,"Exterior count",[
  We have $o<=4$, with at most three maps of a given sign.
])

For one sign there are at most three choices because the image of a flex can be chosen in three ways. If all three occur, write the normalized maps as $M,M T,M T^2$ by §8. In the eigenbasis of $T$, $M^(-1)$ has block form $1 ⊕ B$ by the preceding observations. Here $B$ is a two by two complex matrix. The three rank conditions give
$ det(B-"diag"(omega^i,omega^(-i)))=0, quad i=0,1,2. $
Thus both diagonal entries are zero and $det B=-1$, by the three independent characters of the cyclic group. The two off-diagonal entries have product one.

Negation on $E$ is a real projectivity $J$, which conjugates $T$ to its inverse. It fixes $O_*$ and exchanges the two nonreal eigenlines. Normalize it to fix the chosen vector at $O_*$, so $J^2=I$. Thus the three projective candidates of the opposite sign, $M J T^i$, are diagonal with entries
$ 1, quad z omega^i, quad z^(-1) omega^(-i) $
for one nonzero $z$. A repeated eigenvalue is necessary for the rank condition. The value $z omega^i=1$ gives the identity, impossible here. The other possibility is $z omega^i=-1$, at most once. #ending

#mapref("GreenThree.diagonal")

#pagebreak()
= 10. Graphs and the nine intersections

Take a projection graph of degree $k=2$ or $3$, meaning that the common map to the pencil has degree $k$. On its projective model write $P(t),Q(t)$ for the two plane maps. Their coordinate vectors are given by sections of bundles of degree three. The cross product giving their join has degree six before subtracting common zeros.

The resulting line map is just the projection to the pencil, viewed as a line in the dual plane. Thus the base divisor of the cross product has degree $6-k$. It occurs at the coincidences $P(t)=Q(t)$.

At a smooth coincidence the order of the common zero is at most the local intersection multiplicity of $E,F$. Indeed in an affine chart the two coordinate differences vanish to at least that order. Substituting $P(t)$ in the equation of $F$ shows vanishing to at least that order, since $Q(t)$ lies on $F$. The first map parametrizes $E$ locally without ramification. This proves the bound, allowing nontransverse intersections.

Graphs of the same sign are disjoint on the open groups when distinct, because they differ by a nonzero translation. They cannot use the same smooth coincidence, since each common smooth point has a unique pair of preimages. Also a graph determines its center uniquely, by the nonconstant pencil of joins.

If both curves are smooth or if both are acnodal with distinct nodes, all coincidences on these graphs are smooth. In the latter case the two omitted points of one model go to the two omitted points of the other, whose node is different. Bézout now gives, separately for either sign,
$ 4c+3o_"sign" <= 9. #eq(6) $
Here $o_"sign"$ counts just that sign among the $o$ maps. We used one graph of each sign at every common smooth center counted by $c$.

In particular $c<=2$. If $c=2$ there is no exterior center, and if $c=1$ there are at most two.

#pagebreak()
= 11. Tangent families on smooth curves

There is no coset curve of mixed tangent solutions on two distinct smooth cubics. We include the proof since the common points need not be transverse.

Suppose a coset curve gives a moving $P$ on $E$ with $W$ on $F$ on the tangent at $P$. The maps to $P,W$ from the parameter elliptic curve have degrees $u,v>=1$. The tangent map has degree $6u$ with respect to a dual line, by the quadratic partial derivatives on the smooth cubic.

Put $R=-2P$, of degree $4u$. The cross product of $R,W$ gives the same line map with cancellation of degree $12u+3v-6u=6u+3v$. Each coincidence of their images comes from at most one parameter. Indeed the difference of two such parameters would give a translation preserving both maps. At generic values these two distinct points determine the line. There is only one possible point of tangency to $E$ on that line by Bézout. So the translation also preserves $P$, and must be trivial since the two original maps embed the coset in the product.

Both maps to $R,W$ are unramified. By the local argument in §10 the cancellation is at most nine, giving $u=v=1$. Now the cross product of $P,W$ has degree six before any cancellation and defines a map of degree six. Thus the tensor product of their hyperplane bundles is the square of the first bundle by the tangent description. The two hyperplane bundles agree.

Both embeddings are complete, so $W=M P$ for a projectivity. Writing $f$ for the equation of $E$, we get $(nabla f)(x) dot M x=lambda f(x)$ as polynomials, by vanishing on $E$ and degree. Along $x(t)=exp(t M)x$ this makes $f(x(t))=exp(lambda t) f(x)$. The one-parameter group preserves $E$. Its projective stabilizer is finite, since it permutes the flexes which contain a projective frame. Thus $M$ is scalar, impossible.

#pagebreak()
= 12. Two acnodal cubics

Use the real structure of #web(six+"#page=3")[An infinite rounding exception, §2] with
$ P(t)=[t:t^2:t^3-1] $
on $E$. Suppose a coset curve gives tangents at $P$ containing $W$ on $F$. Both maps from the parameter torus are powers times constants. At its two ends $W$ tends to the node of $F$, and $P$ tends to the two branches at the node of $E$. Both distinct tangent lines there contain the node of $F$. Thus the nodes coincide.

We show that the two pairs of branch tangents then coincide too. The two pairs are exchanged within each pair by the real structure. Hence if they differ they have no line in common. Choose torus parameters so that the first entry is $P(u^a)$ for $a>0$, absorbing constants by rescaling $u$. Up to inversion of the second parameter the other map has the form
$ W=[A u^b+B u^(2b):C u^b+D u^(2b):L u^b+K u^(2b)+G u^(3b)+J] $
with $b>0$. This follows by applying a projectivity fixing the node to the standard nodal parametrization. The constants $G,J$ are nonzero. When the tangent pairs differ, $A,B,C,D$ are all nonzero because the two branch directions of $F$ are $[A:C]$ and $[B:D]$.

The tangent at $P(t)$ has coefficients
$ (t^2+2/t,-2t-1/t^2,1). #eq(7) $
On substituting $t=u^a$ and the point $W$, the highest exponent must be shared between $2a+2b$ and $3b$. Thus $b=2a$. But the term of exponent $5a$ now comes only from $-2D u^(a+2b)$, impossible.

There is no positive-dimensional tangent contribution unless both the node and the branch directions agree. The number of isolated exceptional pairs remains bounded by §5.

#pagebreak()
= 13. A common node with different directions

In this case there is no identifying graph for the projection at the node. We have $o<=3$. Indeed three exterior maps of one sign would give the antidiagonal block of §9 and hence preservation of the two tangent directions at the node, which are the two nonreal eigendirections of $T$. This rules out three such maps of the same sign. We give the additional argument needed to exclude two of each sign below.

For common smooth centers, the graph calculation of §10 charges four coincidences per graph. Two are at the ends of the normalization and have order exactly one because the branches of the two curves have different tangents. The node contributes intersection multiplicity four, so only five smooth coincidences are available, counted with multiplicity. Using one sign gives $2c<=5$.

If there is any exterior map, take one such $M$ from $E$ to $F$. It takes the common node to itself. This is a fixed point on the axis because its center is off both curves. Normalize as in §7 and write its matrix
$ M=mat(A,B,0; C,D,0; L,K,1). $
The first four entries $A,B,C,D$ are nonzero by the tangent directions. We have $A D-B C=A+D-1$ since $M-I$ has rank one.

For a common smooth center $P(s)$ choose the identifying graph with the same sign as $M$. It sends $P(t)$ to $M P(u t)$ for some $u!=0$. Here $u!=1$ since a graph determines its center. The chord of $P(s),P(t)$ has coefficients
$ (s t+1/s+1/t,-s-t-1/(s t),1). #eq(8) $
Applying (8) to $M P(u t)$, its highest and constant terms give $u=D-s B$ and $u(A-C/s)=1$. Thus
$ (u-1)(A u-D)=0. $
This determines $u$ and then $s$. Consequently $c<=1$ if $o>0$.

#mapref("GreenThree.second_center   ·   GreenThree.only_center")

#pagebreak()
= 14. Two maps of each sign

Continue with different tangent pairs and suppose there were two exterior maps of each sign. Choose one as reference $M$. By Lemma 3 and §9 the matrices $M,M^(-1)$ preserve the flex line and fix the vector of the common node. So do all four maps. The resulting block of $M^(-1)$ on the first two coordinates has the form
$ B=mat(u,v;overline(v),overline(u)) $
by the real structure. The representative fixing the node vector commutes with the real structure, since the scalar relating it to its real conjugate must equal one on that vector.

On these two coordinates the flex translations are diagonal with entries $a,overline(a)$, $a in mu_3$, where $mu_3$ denotes the cube roots of unity. The other three automorphisms preserving the plane system have antidiagonal entries $b,overline(b)$ for $b in -mu_3$. Indeed inversion $t |-> 1/t$ acts by swapping the first two coordinates and negating both when the last coordinate is fixed.

The four matrices in question are $M$ multiplied on the right by two automorphisms of each kind. There is no additional scalar since they all fix the node vector. Subtracting these automorphisms from $M^(-1)$ must give singular two by two blocks, so
$ abs(u-a)^2=abs(v)^2, quad abs(v-b)^2=abs(u)^2 $
for two values of $a$ and two of $b$.

Write $a_0,b_0$ for the omitted values. The perpendicular bisectors of the two pairs imply $u=A a_0$, $v=C b_0$ for real $A,C$. Thus
$ A^2+A+1=C^2, quad C^2+C+1=A^2. $
Adding gives $A+C=-2$, and subtracting then gives $A=C$. But $det B=A^2-C^2$ cannot vanish. This proves the claimed $o<=3$.

#pagebreak()
= 15. When the tangent pairs agree

In this case we may write
$ F(z)=[z:z^2:gamma z^3+beta z^2-overline(beta) z-overline(gamma)], quad gamma!=0. #eq(9) $
Indeed the equation is linear in the last coordinate, with its coefficient proportional to $U V$ by the tangent cone at the node. The four remaining coefficients have the displayed relation by reality. Equivalently, use the standard nodal parametrization followed by a real projectivity preserving the node and its two branch lines. The parameter $z$ is a group parameter up to a constant and has absolute value one at real smooth points.

An exterior map must preserve or swap the two branch lines. Normalize its matrix as in §13. If the upper block is diagonal, its two entries are conjugates. The rank condition forces both to be one, leaving only the node as a possible center. Thus all exterior maps interchange the directions and have the same sign. The upper block is antidiagonal with entries $B,overline(B)$ and $abs(B)=1$ by the rank condition. In particular $o<=3$. If $o>=2$ the flex line is preserved by these maps. The three real flexes of $F$ then have last coordinate zero, forcing $beta=0$ since one reads their parameters from $z^3=overline(gamma)/gamma$.

For a common smooth center $P(s)$ choose the graph $P(t) |-> F(u t)$ for some $u!=0$. Substituting into (8) gives
$ gamma u=1, quad u=overline(gamma), quad
(1-u)/s=overline(beta), quad s(1-u)=-beta u. $
Thus $u!=1$ since otherwise the curves agree. We have $c<=1$, with $c=0$ if $beta=0$.

Finally any exterior map also requires $abs(gamma)=1$. Indeed the antidiagonal block above sends $P(t)$ to a point of direction $z=B^(-2)/t$. Multiplying its coordinates by $B^(-3)t^(-3)$ to obtain (9) gives last coordinate with constant term $B^(-3)$. This proves the assertion.

#mapref("GreenThree.aligned_center")

#pagebreak()
= 16. The possible moving tangent

Take a coset curve of mixed tangent solutions, with tangency on $E$. Use (9). Write $t=v^a$, $z=c v^b$ for nonzero integers $a,b$ with $a>0$, using a torus parameter $v$. Here $c$ is a nonzero constant local to this calculation. As soon as one real pair occurs, $abs(c)=1$.

Equation (7) for the tangent becomes, after division by $z$,
$ t^2+2/t-(2t+t^(-2))z+gamma z^2+beta z-overline(beta)-overline(gamma)/z=0. $

For $b>0$ the largest of $2a,a+b,2b$ must occur at least twice, so $a=b$. Comparing coefficients gives $beta=0$ and
$ gamma=2/c-1/c^2. $
The value $c=1$ gives identical cubics. Otherwise $abs(gamma)=abs(2-1/c)>1$. There is at most one possible $c$, since a second distinct reciprocal would have to be $2-1/c$, which lies off the unit circle.

For $b<0$ the highest exponents force $-b=2a$. The term of exponent $-a$ then gives $c=1$, and the extremes and the term of exponent $-2a$ give $gamma=1$, $beta=0$. This is impossible.

Thus there is at most one graph for tangency on $E$. In that case tangency on $F$ cannot give another family. Indeed in (9) with $beta=0$, choose $rho^3=overline(gamma)/gamma$ and put $z=rho v$. Rescaling the three coordinates by $1/rho,1/rho^2,1/overline(gamma)$ makes $F$ standard, and replaces the coefficient of the opposite curve by $1/gamma$. Its modulus is less than one.

We have proved that any moving tangent has a single identifying graph, since $z=c t$. Both $o,c$ in the notation of §8 must then vanish by §15.

#mapref("GreenThree.tangent_expands   ·   GreenThree.tangent_unique")

#pagebreak()
= 17. Combining the projection bounds

Let $z=1$ if a marked common node has an identifying graph and zero otherwise. Let $b_*=1$ if there is a moving tangent family contributing real pairs and zero otherwise. Use $o,c$ as in §8. The possibilities proved in §§7–16 are covered by these rows.

#align(center)[#table(columns:4,align:center,inset:(x:11pt,y:3pt),stroke:0.4pt+slate,
  table.header([$o$],[$c$],[$z$],[$b_*$]),
  [$<=4$],[0],[0],[0],
  [$<=3$],[$<=1$],[0],[0],
  [0],[$<=2$],[0],[0],
  [$<=3$],[0],[$<=1$],[0],
  [$<=1$],[$<=1$],[$<=1$],[0],
  [0],[0],[$<=1$],[$<=1$])]

Also, if all $o$ maps have the same sign then $o<=3$, and $o=3$ forces $c=0$. For distinct nodes or smooth cubics use (6), for a common node with different directions use §13, and for coincident directions use §15.

The $o$ maps contribute at most $o g$ unordered triples plus a bounded error. The node contributes at most $z g$, and §16 gives $b_* g$ for moving tangents, by Lemma 2. At a smooth common center we have at most two graphs, hence at most $2g$ pairs. If that center is a marked outsider, each pair gives at most one unordered triple. If it is a hole, a pair and the center determine the line and therefore at most one unordered triple because of the cap.

Take a subsequence fixing the finite data of the table. Including the bounded errors from §§4–5,
$ V<=liminf U/g <=6(o+2c+z+b_*)<=30. #eq(10) $

#mapref("GreenThree.catalogue   ·   GreenThree.Budgets")

#pagebreak()
= 18. The case of the smaller order

Suppose $q=1$, so $b=g$. At a smooth common center each contributing line uses at least one mark of $B$ different from the center. For a fixed center these lines are all different, with at most one triple per line. This bounds their number by $g$ even when two identifying graphs are present. Hence
$ V<=6(o+c+z+b_*)<=24. #eq(11) $

If also $w=h=0$, a common center can only contribute as a hole on the smaller side. Indeed no outsider is on $E$, and no point is missing on the first side. Thus the center must join *two* marks of $B$ on any contributing line, so at most $g/2$ lines arise per center. The node is absent. We have
$ V<=6o+3c+6b_*. #eq(12) $
If the graph intersections at the exterior centers have size strictly less than $g$, Lemma 2 gives the further bound
$ V<=3o+3c+6b_*. #eq(13) $
These uses of full or smaller size can again be fixed by passing to subsequences.

We now give the arithmetic exclusions needed to exploit (10)–(13). They are also proved in #web(src)[CapThree.lean].

#lemma(5,"The remaining parameters",[
  The inequalities imply $q=1,w=h=0$. We have $V>15+3j$. If $V<=18$ then $j=0$ and $s>r$.
])

If $q>=2$ and $p<=2q$ then $D<=-9/2$, so
$ x(9-s+r)+y h>=9x-d>9. $
By (5), using $x<=1$ and $2q y<=p$, we get $V>18q>30$. This contradicts (10).

#pagebreak()
= 19. Excluding deletions on the larger side

For $p>=2q$ put $u=p/q$. Substituting $L=(d+y h)/x$ in (4) and using (2) gives
$ V>q(15+(9u+15)/(u(u-1)))+(p^2-2q^2)/p h+3q j+K/x w. #eq(14) $
This excludes $q>=2$ by (10), leaving $q=1$ and (11). It also gives $V>15+3j$.

The first term at $q=1$ is $v_0=15+(9p+15)/(p(p-1))$. For $p=2$ this exceeds 24. For $p>=3$ we have $v_0+2p+2/p>24$, so $w=0$. Also $v_0+2(p-2/p)>24$, so $h<=1$. These inequalities follow directly for $p=3,4$ and from $v_0>15$ for $p>=5$.

For $h=1$ the bound $v_0+p-2/p<=24$ requires $p=4,5,6,7$. Check through nine directly and use $p-2/p>9$ from ten onwards. For those four remaining values, $x L-y<D$ implies respectively
$ L<=-1, quad L<=0, quad L<=0, quad L<=0. $
Inserting in (4) gives lower bounds $27, 24+1/3, 28+3/7, 32+1/2$ respectively. All are impossible.

Finally $V<=18$ implies $j=0$ and $p>=6$ since $v_0>=18$ through $p=5$. If $s<=r$, (4) then gives $V>=3t>=21$. This proves Lemma 5. #ending

#mapref("GreenThree.Edits.large_q   ·   GreenThree.Edits.no_holes   ·   GreenThree.Edits.many_shared")

Since $V>15$, (12) and the table force $o>=3$. Also (13) is impossible. Consequently all $o$ exterior graphs match the whole smaller coset into the first under their inverses. In particular $M^(-1) Z_F subset.eq Z_E=A$ for every such $M$.

#pagebreak()
= 20. The flex contradiction

There are at least two exterior maps of the same sign. By Lemma 3 the line through the three real flexes of $E$ already contains an exterior mark. Hence $A$ cannot contain all three flexes. Write $A=z_0+H_E$. Taking preimages of any one member of $Z_F$ by those two maps gives two members of $A$ differing by a nonzero real three-torsion point. Thus $H_E$ contains all three flexes.

If both signs occur, two preimages of opposite signs have sum a flex, by the form of projective equivalences on the groups. Consequently $2z_0 in H_E$. Since $3z_0 in H_E$ as well, the coset is the subgroup and all three flexes are present, impossible.

If only one sign occurs then $o=3$, $c=b_*=0$. By (12) and Lemma 5 we have $s>r>=3$. Choose a shared mark $S$. Its preimages $U,V$ under two of the maps lie in $A$, are different and satisfy $3U=3V$ on $E$.

Either $U=S$, or the marked center, $U$ and $S$ are distinct collinear points. Closure within $A$ and the line cap then force one of the two tangencies. Thus
$ U=S quad "or" quad U=-2S quad "or" quad 2U=-S. $
The same holds for $V$. If both satisfy the last alternative then both two and three kill $U-V$, impossible. They cannot both equal $S$ or both equal $-2S$. For any two different alternatives, substitution in $3U=3V$, doubling when needed, gives $9S=0$.

All $s>=4$ shared points thus belong to the group of real nine-torsion points of $E$, of size nine by the real circle description. Their differences generate a subgroup of size at least four, hence all nine, inside $H_E$. As $A$ contains a shared point it again contains all three flexes. This contradiction proves Theorem 1. #ending

#mapref("GreenThree.ninth   ·   GreenThree.entire_nine   ·   GreenThree.cap_three_lower")

#pagebreak()
= 21. Consequences at two densities

#labelt[Five eighths.] At $p=3,q=1$ the lower term is $D=-3/2$. By Theorem 1 and #web(six+"#page=2")[the verified nodal example], for every sufficiently large positive multiple $g$ of twelve and $n=4g+3$,
$ m_(3) (n) >=3g+1>3g>=m_(6) (n). $
This is an infinite separation at one fixed rational fraction, with spacing 48 between the exhibited sizes.

The lower limit at cap three equals $-3/2$. To see attainability, take orders $m=27u-33$, $l=9u$ for large positive integers $u$. They belong, after exchange, to the first row of #web(thirt)[the order criterion]. Their sum minus nine is $n$, with $m-3n/4=-3/2$. The #web(flex)[construction] has at most three points per line. The internal counts give at least
$ m^2+l^2-3n-87+12 $
rich ordered pairs, since the nine shared marks form the full order-nine group on the smaller cubic and hence have 60 ordered triples, while both orders are divisible by three. This exceeds $delta n^2$ by $(3/2)^2+(21/2)^2-75>0$.

#labelt[Thirteen eighteenths.] At $p=5,q=1$ the additive term is zero. Use $m=45+45u$ and $l=18+9u$. Again the first row applies and $m-5n/6=0$. The same count exceeds the threshold by $81-75=6$. Together with Theorem 1 this gives
$ liminf_(n->infinity)(m_(3) (n)-5n/6)=0. $
The selected-triple example of #web(six+"#page=12")[An infinite rounding exception, §11] shows instead an upper limit along a subsequence of at most $-10/3$ for the analogous difference when the cap is six and multiple completions of one pair are counted.

#pagebreak()
= 22. Scope of the formal verification

The #web(src)[Lean development] clears the positive denominator $t$ in (4) and $2(p-q)t$ in (2), and works with integer parameters. No search over possible denominators or truncation of the edit sizes is used. It verifies the following steps.

+ The two identities in §§3 and 19 and the numerical inequalities reducing the problem to $q=1$, no holes on $E$, no outsiders on $E$, and at least three exterior maps matching the whole smaller coset.
+ The implication that if the exterior maps all have one sign, then at least four marks are shared.
+ Several algebraic tests in §§9, 13, 15 and 16, including the uniqueness of the possible scale of a moving tangent family.
+ The deduction of $9S=0$ from the three alternatives in §20, the subgroup argument on the nine-torsion group, and the simpler opposite-sign case.

The final theorem #lean("GreenThree.cap_three_lower") gives $d+w>=D$ with denominators cleared. Its input #lean("GreenThree.Budgets") includes the table, the bounds (10)–(13) in their respective ranges and the restrictions in the single-sign case. The conditional input #lean("GreenThree.Labels") records the consequences of the exterior maps in §20, including that the coset is missing a flex because of the fourth mark on the flex line. The proof shows these conditions are incompatible with a deficit.

The derivation of the bounds on the projection centers, the incidence interpretation of the labels and the asymptotic passage are written arguments. For those parts the formal check verifies only the explicit steps just listed.

#boxnote[
  #labelt[Reproduction.] Run #lean("python3 -I verify-cap.py PATH") from this directory, giving the pinned Formal Conjectures checkout as #lean("PATH"). The #web("verify-cap.py")[verifier] builds the file in isolation and checks the axioms of 26 declarations. The #web("cap-audit.log")[audit] includes definitions of the inputs, the final theorem and an independent kernel replay.
]
