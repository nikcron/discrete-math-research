#set document(title:"An explicit bound for mixed triples in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[MIXED TRIPLES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let gk="https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p02-p.pdf#page=13"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let gt="https://arxiv.org/pdf/1208.4714#page=15"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let grid="Grid-pencils.pdf"
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[An explicit bound for mixed triples]
#v(6pt)
#text(fill:muted,size:11pt)[A third derivative test for Green 69 · 13 December 2026]
#v(10pt)

Place finite closed cosets of orders $a,b$ on two different real plane cubics. Count the ordered triples of distinct collinear marks internal to neither coset. A common divisor can matter even when the two orders are large.

#boxnote[
  #labelt[The bound.] For smooth or acnodal cubics, after any bounded number of deletions and additions, the count is at most
  $ 1200 gcd(a,b)+O(1). $
  Here we count triples internal to neither retained part. The coefficient is independent of the number of changes. Only the additive bound is ineffective.
]

The proof counts curves on the surface of collinear triples. A derivative test in the logarithms of the three group coordinates produces a divisor containing all the curves that are translates of subgroups. Over a generic point of the second cubic their combined degree is at most 88. This part is independent of any arithmetic theorem.

An application to the optimal single-cubic guarantee replaces “all but finitely many rational fractions” with an explicit range. In particular it removes the possible exceptions near density one half.

The torsion count uses #web(hly)[Han, Luo and Yu, Theorem 1.1], a preprint, as an external theorem. The bound and its application are written proofs. We make no claim of optimality for the coefficient 1200.

#pagebreak()
= 1. The setup

Let $E,F$ be distinct real plane cubics, each smooth or acnodal. In the latter case the curve is irreducible with an isolated real node. We use the group on the smooth locus with a real flex as zero. A closed coset is $z+H$ for a finite subgroup $H$ and $3z in H$. All its members are torsion and it is closed under $(P,Q) |-> -P-Q$.

Take closed cosets $Z_E,Z_F$ of orders $a,b$ and let $P_*$ be a finite marked set. Put
$ A=P_* ∩ Z_E, quad B=P_* ∩ Z_F, quad S=P_* without (A ∪ B), quad r=card S. $
In particular a retained common point is counted on both curves. Let $U$ count ordered collinear triples of distinct marks belonging to neither $A^3$ nor $B^3$. Assume at most $k$ marks on a line. Write $g=gcd(a,b)$.

#theorem(1,"The common divisor",[
  For any such sets
  $ U<= min(1056g,264(a+b))+144g+O_(k,r) (1). #eq(1) $
  With $r=0$ the term $144g$ can be omitted. No bound on the number of deletions is needed.
])

The use of an absolute coefficient instead of a bound depending on $r$ is important. For the application, the size of the exceptional set is bounded at each fixed fraction. There is no uniform bound known to us as the fraction varies.

We first work over $CC$. Let $X$ be the smooth projective model of $E$, and $X'$ that of $F$. Write $G,G'$ for their respective open groups. In the smooth case the model is the whole group. For an acnodal cubic it is $bb(P)^1$ with $bb(G)_m$ as open group, and the two omitted points map to the node. We use the same letter for a group point and its plane image when there is no ambiguity.

#pagebreak()
= 2. A residual surface

On $V=X times X times X'$ take the determinant of the three plane points $P,Q,W$. Each entry is given by sections of a line bundle of degree three on the corresponding factor. The determinant vanishes on the diagonal $P=Q$. Subtract that divisor once and call the resulting effective divisor $D$. Let $cal(L)$ be its line bundle.

Write $D_i$ for the class of a fiber of the $i$th projection to a curve, and $Delta$ for the diagonal of the first two factors pulled back to $V$. Numerically
$ cal(L) equiv 3D_1+3D_2+3D_3-Delta. #eq(2) $

#lemma(2,"The residual surface",[
  The surface $D$ is irreducible and generically reduced. Its restriction to the open group has finite stabilizer under translations.
])

Fix generic $W$. Projection of $E$ from $W$ gives a map $f:X -> bb(P)^1$ of degree three. Its fiber product with itself has the diagonal with multiplicity one, because the generic fiber consists of three distinct points. The residual correspondence $Y_W$ has degree two over each copy of $X$.

If reducible, this correspondence has a component of degree one over the first copy. That gives the graph of a nonidentity map $sigma$ preserving $f$, necessarily an automorphism by degrees. Its order divides three by the fixed-field theorem.

The covering would then be cyclic of degree three. By Riemann–Hurwitz it has at least two ramification points, each totally ramified. Each requires a line through $W$ meeting $E$ to order three at one point of the normalization. At a branch of a node this is impossible since the other branch contributes at least one intersection too. At smooth points the lines must be flex tangents.

#pagebreak()
= 3. Translations of the surface

There are finitely many flexes. For a smooth cubic there are nine over $CC$. For an acnodal cubic one can use the parametrization $[t:t^2:1+t^3]$ of #web("Tangent-orders.pdf#page=4")[Tangent orders, §3], in which a line with a triple contact prescribes $t^3=-1$. Two different flex tangents intersect in one point, so only finitely many $W$ could have the property in §2.

This proves generic irreducibility of $Y_W$. The general residual fiber is also generically reduced, by separability. There is no component of $D$ over a fixed $W$, as such a surface would be the whole copy of $X times X$ and would put $W$ on every chord. Thus $D$ is irreducible and occurs with multiplicity one. On the smooth threefold it is a reduced Cartier divisor.

Suppose translation by $(u,v,z)$ preserves $D$ on the open group. For generic $P,W$, the two possible $Q$ have sum $-P$ in the cubic group. Translating carries them to the two values for $P+u,W+z$, with sum $-P-u$. Hence
$ 2v=-u, quad 2u=-v. $
The second equality follows by switching the first two coordinates. Thus $u=v$ and $3u=0$. If $u=v=0$, all the generic lines through $W$ determined by the residual pairs pass through $W+z$ as well. This forces $z=0$. The stabilizer therefore injects into a finite group. #ending

#boxnote[
  A two-dimensional coset contained in the open part of $D$ would give a positive-dimensional stabilizer, by irreducibility and dimension. Consequently all positive-dimensional cosets in this surface are curves.
]

#pagebreak()
= 4. A third derivative test

Here and below a coset curve means a translate of a connected one-dimensional algebraic subgroup. We give an adaptation of the classical flecnode test of Cayley and Salmon. See #web(gk)[Guth and Katz, p. 167] for its use in point-line incidence questions.

#theorem(3,"A divisor containing the coset curves",[
  On $D$ there is a nonzero section of $cal(L)^(⊗ 11)$ restricted to $D$ vanishing on every coset curve in the open part of $D$.
])

Choose a nonzero invariant vector field on each group factor. It extends regularly to the model. In the torus case one can take $t partial_t$, which in the reciprocal coordinate $s$ becomes $-s partial_s$. Lift these three commuting vector fields to $V$ and write $partial_v$ for their linear combination with coefficients $v=(v_1,v_2,v_3)$.

Take a local equation $f$ for $D$. At a point of $D$ define three ternary forms in $v$ by
$ L(v)=partial_v f, quad Q(v)=partial_v^2 f, quad T(v)=partial_v^3 f. $
Their degrees in $v$ are one, two and three. We use the resultant
$ cal(R)(L,Q,T), $
homogeneous of degrees $6,3,2$ in their respective coefficient lists. We spell out the construction and change-of-equation rule in §5.

At a smooth point of $D$ on the open group the first form is nonzero. The resultant vanishes precisely when a nonzero $v$ kills all three forms. In local logarithms of the group this is the condition that a straight line through the point has contact through order three. In particular the test vanishes on every coset curve, since the exponential of its tangent direction stays on the curve.

#pagebreak()
= 5. The resultant is a section

When $L!=0$, choose a basis $u,w$ of its kernel and write $u times w=lambda L$ using the coordinate cross product. Restrict $Q,T$ to $s u+t w$ and form their binary resultant. Divide by $lambda^6$ to define $cal(R)$.

Indeed for binary forms of degrees two and three the resultant is the determinant of
$ (B,C) |-> B Q + C T, $
where $B,C$ have degrees two and one, with target the quartics. Both spaces have dimension five. The determinant vanishes exactly for a common projective zero, by factoring the two forms. It has coefficient degrees three and two. Under a binary change of variables it scales by the sixth power of the determinant, from $10-3-1=6$ on the three spaces of forms. The division makes the answer independent of basis.

For $L=(a,b,c)$ one choice is $u=(-b,a,0)$ and $w=(-c,0,a)$ with $lambda=a$. This gives a polynomial numerator of degree twelve in $L$, divided by $a^6$. One can likewise divide only by powers of $b$ or $c$, so the common expression is polynomial by unique factorization. It has degree six in $L$ and vanishes at $L=0$.

On replacing $f$ by $h f$ with $h$ a unit, all three forms on $D$ are multiplied by $h$, with additions of homogeneous multiples of preceding forms. The multiples of $L$ disappear on restriction. Adding a multiple of $Q$ to $T$ leaves the binary determinant unchanged. Thus the change multiplies $cal(R)$ by $h^(6+3+2)=h^11$.

This gives a section of $cal(L)^(⊗ 11)$ on all of $D$, including its singular points and the boundary of the group. At singular points $L=0$, so no regularity of a coset curve within the smooth locus of $D$ is required.

#pagebreak()
= 6. If the test vanished everywhere

Suppose the section were identically zero. Take a small analytic patch in the smooth part of the open surface. In linear coordinates on its logarithms it is the graph $z=f(x,y)$ of a holomorphic function. The three vector fields are constant in these coordinates. If all second derivatives vanish identically, the graph already contains straight lines through all its points.

Otherwise change coordinates and shrink the patch so $f_(y y)!=0$. A tangent line with the required third-order contact cannot have vertical direction in the $(x,y)$ plane. Write its direction there as $(1,p)$. We require
$ q(x,y,p)=f_(x x)+2p f_(x y)+p^2 f_(y y)=0, $
$ q_x+p q_y=0, #eq(3) $
where the subscripts on $q$ denote differentiation holding $p$ fixed. The second test is precisely the third directional derivative in the graph equation. Multiplying that equation by a local unit does not change the common-zero condition.

On a smaller patch there is a holomorphic choice of root $p(x,y)$ satisfying both equations. For identically repeated roots this follows from the quadratic formula. Otherwise take a patch avoiding the discriminant and with both roots holomorphic. The product of the two evaluations of the second test vanishes identically, so one factor vanishes identically.

Put $D_p=partial_x+p(x,y)partial_y$. Differentiating $q(x,y,p(x,y))=0$ along this field and using (3) gives
$ q_p D_p p=0. $
In the simple-root case $D_p p=0$. In the repeated-root case $q_p=0$ identically at the root, so differentiation of the first identity in $y$ gives $q_y=0$ there. Differentiating $q_p$ along the field now gives
$ 0=q_(p x)+p q_(p y)+q_(p p)D_p p=2q_y+2 f_(y y) D_p p. $
Again $D_p p=0$.

#pagebreak()
= 7. A contradiction to finite stabilizer

On the integral curves of this holomorphic vector field the slope $p$ is constant. Thus the curves are straight in the $(x,y)$ plane. The vanishing second directional derivative makes the graph affine along them. The surface in logarithms contains a straight line segment through each point of a nonempty open patch.

After exponentiation this puts a germ of a translate of a nonconstant complex one-parameter group through each such point. The whole translate lies in the open part of $D$, by analytic continuation on the complex parameter plane. Its Zariski closure is a translate of a positive-dimensional algebraic subgroup. Indeed the closure of a subgroup is a subgroup by continuity of inversion and translation.

Such a subgroup has torsion of arbitrarily large order. To see this in the present products, take the identity component and project to the elliptic factors. If the kernel is positive-dimensional it contains a torus. Otherwise the image is a positive-dimensional abelian subvariety and the map has finite kernel. Preimages of torsion points of the image are then torsion.

There are only countably many torsion points in the ambient group. For every point of the patch choose a torsion translation $u$ on its subgroup outside the finite stabilizer from Lemma 2. That point lies on both the surface and its translate by $u$. Each such intersection is a proper algebraic subset, since the surface is irreducible.

A countable union of these intersections cannot cover the patch, by the Baire category theorem. Indeed a proper algebraic subset has empty interior on a smooth analytic open piece of an irreducible variety. This proves Theorem 3. #ending

#boxnote[
  The only facts specific to this surface in the nonvanishing argument were irreducibility and finite stabilizer. The use of invariant vector fields keeps the test regular when one or more of the groups is a torus.
]

#pagebreak()
= 8. Counting all moving cosets

For each coset curve $Z$ contained in the open part of $D$, write $d_(i) (Z)$ for the degree of its $i$th projection, taking zero for a constant map. A nonconstant projection is a translate of an isogeny, so this is also the number of points of any fiber in the open group.

#lemma(4,"A sum of degrees",[
  There are only finitely many such coset curves and
  $ sum_Z d_(3) (Z) <=88, quad sum_Z d_(1) (Z)<=132, quad sum_Z d_(2) (Z)<=132. #eq(4) $
  If $E$ is smooth the first bound improves to 66.
])

Each distinct coset curve closes up to a distinct component of the divisor of the nonzero section in Theorem 3. The degree sums are bounded by intersecting that divisor with the corresponding fibers $D_i$. These fibers have nonnegative degree on every curve, so extra components and multiplicities only increase the bounds.

The resulting numbers are $11 cal(L)^2 dot D_i$. For the third projection, the restriction of $cal(L)$ to the fiber has class $3D_1+3D_2-Delta$ on $X times X$. Its square is
$ 18-12+(2-2g_X) <=8, $
where $g_X$ is the genus of $X$. The last summand is the self-intersection of the diagonal, whose normal bundle is the tangent bundle of $X$. For either other projection the restricted class on $X times X'$ has bidegree $(2,3)$, with square twelve. This proves (4). #ending

For clarity, these bounds use only the divisor of a section of a line bundle on an integral surface. They can equally be obtained by restricting the section to a generic fiber. On a given coset curve, projection degrees can be computed on its normalization, where the maps extend to the smooth projective models.

#pagebreak()
= 9. Where uniformity enters

Apply the uniform torsion cover of #web(nine+"#page=9")[Nine shared points, Lemma 3], using #web(hly)[Han, Luo and Yu, Theorem 1.1]. In the products here, a bounded-degree collinearity equation has all its torsion points covered by an absolutely bounded number of cosets of connected algebraic subgroups contained in the equation. This applies also to the equality of two projections to a pencil.

In fact the compactification and the boundary line bundles in that theorem use precisely the projective-line completion of the torus factors. On the elliptic factors use a degree-one product polarization. The equations involve line bundles of degree at most three per factor. Subtracting the diagonal in (2) also gives an absolute degree bound, by intersecting with the chosen ample class. We take the torsion subgroup, of rank zero.

Consider ordered triples $(P,Q,W)$ with $P,Q in A$, $P!=Q$ and $W in B$ off $E$. Each belongs to the open part of $D$. Only a bounded number of them need be counted outside coset curves. We may also discard, at a bounded cost, the following curves.

+ For constant $W$ off $E$, #web(nine+"#page=10")[Nine shared points, Lemma 4] bounds all real torsion pairs by an absolute constant. Its argument rules out nontrivial real deck transformations of the degree-three projection coming from a group isomorphism followed by a translation.
+ For a curve differing from its complex conjugate, real points lie on both curves. Their number is bounded by Bézout. Indeed (4) bounds the degree in a product embedding using very ample bundles of degree three on the smooth models. In the torus case use the degree-three embedding of the normalization itself for this estimate.

Thus we need only count real coset curves with $W$ varying. Those contributing have a real point and generically distinct $P,Q$. At least one of $P,Q$ varies, since a fixed line has finite intersection with $F$.

#pagebreak()
= 10. Two maps on a real group

Fix one such curve. Choose a real point as origin to write it as a translate of a real algebraic group $J$ with coordinate homomorphisms
$ f_1,f_2:J -> G, quad f_3:J -> G'. $
Its real identity component is a circle. Indeed the third map is a local isomorphism to a real circle on identity components, by separability. Its image is an open subgroup, hence the whole circle. Its kernel is finite, so this is a finite covering.

Restrict $f_1,f_2$ to this circle. They become integer multipliers to the identity circle of $G$. Divide both integers by their greatest common divisor to obtain relatively prime integers $u,v$, and choose $i,j$ with $i u+j v=1$. Then
$ f=i f_1+j f_2, quad f_1=u f, quad f_2=v f. $
These identities on the real circle extend to $J$ by Zariski density. Here one of $u,v$ may be zero.

#lemma(5,"A kernel of size at most two",[
  The kernel of $f$ has order $e<=2$.
])

This kernel is the common kernel of the first two homomorphisms. The third is injective on it, because the whole group embeds in the threefold. Translating a generic triple by the kernel keeps the first two points fixed. Consequently the $e$ different third points all lie on the same line. We get $e<=3$.

If there were three, their group sum on $F$ would be zero by the chord law. They form a coset of a subgroup of order three with representative $W$, so their sum is $3W$. This is impossible for varying $W$. #ending

The passage through a real circle is used to express $f$ as an *integer combination* on the first cubic. A bound on the two individual projection degrees alone would give a weaker coefficient.

#pagebreak()
= 11. Counting the finite intersections

Intersect the coset curve from §10 with $Z_E times Z_E times Z_F$. If nonempty, this is a translate of a finite subgroup $J_0$ of $J$. Under $f$ the subgroup maps into the group of differences of $Z_E$, since $f$ is the indicated integer combination. Under $f_3$ it maps into the group of differences of $Z_F$.

With $d=d_(3) (Z)$ for this coset curve we have
$ card J_0 divides e a, quad card J_0 divides d b. $
Indeed the kernel in $J_0$ of either map has order dividing the full kernel size, and the respective image sizes divide $a,b$. Hence
$ card J_0 <= min(d b,e d g) <= min(d b,2d g). $
The common-divisor estimate follows by multiplying the two divisibilities by $d$ and $e$ respectively.

By (4) and §9 the number of ordered triples in the indicated roles is at most
$ min(88 b,176 g)+O(1). $
Interchanging the curves gives $min(88a,176 g)+O(1)$.

Every triple in $A ∪ B$ internal to neither set has such an orientation after permuting its entries and possibly interchanging the curves. Indeed choose two on the same side, say $A$. The remaining point of $B$ is outside $A$. It cannot belong to $E$, since a singular point cannot be collinear with two other points of that cubic, and a smooth third intersection would already be in $Z_E$ by closure. Every ambient mark of $Z_E$ belongs to $A$.

There are three choices of position for the singleton. The other two positions have already been counted in order. Thus the part of $U$ entirely in $A ∪ B$ is at most
$ min(264(a+b),1056g)+O(1). #eq(5) $

#pagebreak()
= 12. Exceptional centers of projection

For a fixed $w in S$ and one point on each side, take the projections of $X,X'$ from $w$ to its pencil of lines. Extend each projection across any base points. Its degree is three for a center off the curve, two at a smooth point and one at a node.

No projection is invariant under a nonidentity translation. In degree one this is immediate. Otherwise any such translation has finite order by finiteness of fibers. The quotient of an elliptic curve by this translation has genus one, so factoring through that quotient would give degree at least four. On a torus, factoring a degree two or three projection through a power map would leave just a fractional linear map. This is impossible since the two ends of the torus have the same image when the center is off the node.

Apply the uniform cover in §9 to the equation of equal projections. Any positive-dimensional coset is the graph of a group isomorphism followed by a translation. Indeed both projections from it are finite and surjective. A nonidentity element of one kernel would induce a forbidden translation on the other curve. The kernels are therefore trivial.

Such an isomorphism of open groups up to translation extends to the projective models, and the two projection degrees agree. Each graph contributes at most $g$ pairs by the finite subgroup argument in §11 with trivial kernels.

If the center belongs to either cubic, it must then belong to both. There are at most nine such centers and at most two graphs per center since the degree is at most two. To see the graph count, take a generic point of the first curve, where different graphs give different values. All graphs lie in the same equation of equal projections.

For other centers we can discard nonreal graphs at an absolutely bounded cost per center, by intersecting each graph with its conjugate as in §9. We next show that at most six real graphs occur in total with centers off the curves.

#pagebreak()
= 13. Centers outside both cubics

Suppose a real graph as in §12 identifies the projections from $w$ off both curves. The isomorphism of models identifies the two pulled-back line bundles of degree three, since each is the pullback of $cal(O)(1)$ from the pencil. It also identifies the two spaces of pencil sections.

If the curves are smooth, the plane embeddings use complete linear systems of degree three. Hence the isomorphism is given by a projective equivalence $M$ carrying $E$ to $F$.

In the acnodal case the isomorphism matches the two omitted points on the normalizations, up to exchange. The plane sections on each model form the three-dimensional space given by one relation between the two endpoint evaluations, as in #web("Tangent-orders.pdf#page=4")[Tangent orders, §3]. These relations agree under the identification. Indeed the common pencil has a section nonzero at the node, so its two endpoint values determine the ratio in the relation. Again the full plane systems agree and give $M$. A smooth curve and an acnodal one cannot have isomorphic projective models.

The conic equation $det(x,M x,w)=0$ holds on $E$ and therefore identically on the plane. There is only one possible center for $M$. With two centers, $M x$ would equal $x$ for every $x$ off their join, impossible since the two cubics differ.

Finally there are at most six real projective equivalences between the two cubics. On a smooth cubic one may choose the image of a real flex in three ways. An automorphism fixing the origin of a real elliptic curve is determined by its derivative there, which is a real root of unity and hence $plus.minus 1$. For the acnodal model, preserving the node pair gives $t |-> a t$ or $a/t$. Preservation of the three-dimensional plane system requires $a^3=1$ in the coordinates of §3. These bounds on curve maps also bound projectivities since the cubic contains a projective frame.

#pagebreak()
= 14. Completing the estimate

At most $18+6=24$ relevant graphs occur from §§12–13. Each gives at most $g$ pairs. Thus the total over all $r$ centers in $S$, with the roles of the three points fixed, is
$ 24g+O(r) $
as an upper bound. The implied constant is absolute. It covers point cosets and the discarded intersections of graphs with their conjugates.

For one center $w in S$ and a pair from the same coset, if $w$ is off the cubic there are at most an absolute number of pairs by #web(nine+"#page=10")[Nine shared points, Lemma 4]. If on the curve, the triple is impossible by closure and the singular intersection bound used in §11.

For a triple with at least two points in $S$, choose such a pair and use the line cap. This contributes $O(k r^2)$ even after accounting for the ordered roles. Altogether the triples involving $S$ cost at most
$ 6 dot 24g+O(r+k r^2) $
when $r>=1$. With (5) this proves Theorem 1. #ending

#boxnote[
  #labelt[Separation of inputs.] The section in Theorem 3 and both degree bounds of Lemma 4 are purely geometric. The preprint is used to bound the number of isolated torsion solutions uniformly as the curves and centers vary. For a fixed pair of curves without additional centers, qualitative Manin–Mumford gives a bound of the same form with an additive constant allowed to depend on those curves.
]

#pagebreak()
= 15. An explicit range of rational fractions

Fix $1/2<x<1$ and define
$ y=1-x, quad delta=x^2+y^2, quad H=y/(2(x-y)), quad D=3/2-12H. $
We use $D$ henceforth for this number. For a fixed integer $k>=3$ consider $n$ distinct points in the real plane with at most $k$ on a line and at least $delta n^2$ rich ordered pairs. A pair is rich if its line has a third mark. Let $m_(k) (n)$ be the minimum possible largest number of marks on a cubic.

#theorem(6,"Rational rounding",[
  Suppose $x=p/t$ is reduced and
  $ t>1200 quad "or" quad H>=5. $
  For every sufficiently large $n$,
  $ m_(k) (n)>=ceil(x n+D), $
  with equality for each fixed $k>=4$.
])

This includes $1/2<x<=11/21$ without any denominator restriction. As in #web(roundnote)[Integer rounding in Green 69], the result holds for all nonzero polynomial zero sets of degree at most three or just irreducible plane cubics of degree three. It also holds with the density hypothesis replaced by the existence of at least $delta n^2$ selected ordered triples of distinct collinear points.

We use the stability and construction inputs in #web(roundnote+"#page=4")[Integer rounding, §3]. In particular the first two cubics and their finite cosets come from an asymptotic inverse theorem. The resulting threshold on $n$ is ineffective. The new ingredient is the explicit bound in Theorem 1 on the coefficient of a common divisor, even when a bounded number of exceptional marks occur.

In the range $H>=5$ the argument also controls the next $H$ units of error beyond $D$. This is useful when comparing line caps three and four.

#pagebreak()
= 16. The inequality for the two cosets

Take any sequence of configurations as in §15 with largest cubic size at most $x n+O(1)$. Choose one completion per rich pair if needed. By #web(roundnote+"#page=5")[Integer rounding, §§4–6], after taking subsequences we have the situation in §1. With $m=card A$, $l=card B$, define
$ h=a-m, quad j=b-l, quad s=card(A ∩ B), quad d=m-x n. $
The integers $h,j,r$ are bounded, $s<=9$, $d=O(1)$ and
$ l=y n+s-r-d. $

Each full coset has $a^2-3a+O(1)$ or $b^2-3b+O(1)$ internal ordered triples. Removing $h$ points costs $3h a+O(1)$ on the first by inclusion-exclusion, and similarly for the second. Thus the number of ordered triples is at most
$ m^2+l^2-(3+h)m-(3+j)l+1200g+O(1) $
by Theorem 1. Subtracting $delta n^2$ gives
$ 2(x-y)(d-D)>=2y(9-s+r)+x h+y j-1200g/n-O(1/n). #eq(6) $

Here $d$ is restricted to a finite set for fixed rational $x$, so we may fix it as well as all four integer parameters. Write $q=t-p$, $Delta=p-q$. If $q a!=p b$ then $g<=abs(q a-p b)=O(1)$, giving in the limit
$ d-D>=H(2(9-s+r)+x/y h+j). #eq(7) $

In particular $d>=D$. If $d<D+H$ then $s=9$ and $r=h=j=0$, so *the entire set* consists of the two closed cosets with nine points in common.

#pagebreak()
= 17. Exact proportionality

The alternative is $a=p g$, $b=q g$, with $g/n->1/t$. Using $a+b=n+s-r+h+j$ we obtain
$ d=x(s-r)-y h+x j. #eq(8) $
Multiplying (6) by $t$ and passing to the limit gives
$ 2q(9-s+r)+p h+q j+2Delta(D-d)<=1200. #eq(9) $

#lemma(7,"Two exclusions",[
  When $t>1200$, exact proportionality is impossible for $d<=D$. When $H>=5$ it is impossible even for $d<=D+H$.
])

First suppose $d<=D$ and $t>1200$. If $h>=1$, the first three terms of (9) already give at least $t=p+q$ unless $h=1$, $s=9$, $r=j=0$. In that case $d=9x-y>D$.

When $h=0$, the integer $s-r+j$ is at most one by (8), since $D<3x/2$. Thus $9-s+r>=8$ and $d<=x$. The left side of (9) is at least
$ 16q+2Delta(D-x)=4q+(3-2x)Delta > 2q+Delta=t, $
also impossible.

For the second assertion take $H>=5$, so $q>=10$ and $p/q<=11/10$. Suppose $d<=D+H<=-107/2$. From (8) we have $x r+y h>=-d$. Since $2q>=p^2/q$, (9) implies
$ 1200+q &>= 2q r+p h >= (t p)/q (x r+y h) \
          &>= (2q+3) 107/2 > 1200+q. $
Here $2Delta H=q$ and $t p/q=2q+3Delta+Delta^2/q$. This contradiction proves the lemma. #ending

#pagebreak()
= 18. Attaining the first integer

If the lower bound in Theorem 6 were violated infinitely often, take that subsequence. Then $m<ceil(x n+D)$ gives $d<D$. Both alternatives of §§16–17 are impossible.

Now set $m=ceil(x n+D)$, $d=m-x n$ and $l=n+9-m$. For $k>=4$ the construction of #web(grid+"#page=2")[Two cubic groups, Theorem 1] has maximum cubic size $m$ and rich-pair excess over the threshold
$ 2(x-y)(d-D)n +d^2+(9-d)^2-75+c, $
where $c=2 gcd(m,3)+2 gcd(l,3)$. For $d>D$ the first term dominates eventually, since $d$ ranges over a finite set.

If $d=D$ then $t D$ is an integer. In the case $H>=5$ we have $D<=-117/2$, so the constant term is positive. For $t>1200$ use
$ t D=3Delta/2-3q-(12q^2)/Delta. $
It follows that $Delta$ divides $24q^2$ and hence divides 24. Then $q=(t-Delta)/2>588$ and $H=q/(2Delta)>5$ as well. This proves Theorem 6. #ending

#boxnote[
  #labelt[The stronger conclusion.] For rational $x$ with $H>=5$, every configuration with largest cubic size strictly below $x n+D+H$ must eventually be two entire closed cosets with nine shared marks. Indeed apply Lemma 7, then (7), along any sequence of counterexamples. The irreducible cubics in this description are smooth or acnodal. The comparison remains true with exactly the same constants for the selected-triple formulation.
]
