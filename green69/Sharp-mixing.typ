#set document(title:"Sharp bounds for mixed triples",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
#let flec="Flecnodes.pdf"
#let cap="Cap-three.pdf"
#let refp="Reflected.pdf"
#let nine="Nine-points.pdf"
#let circ="Circle-grids.pdf"
#let six="Six-lines.pdf"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let silver="https://www.maths.ens.psl.eu/~obenoist/refs/Silverman.pdf"
#let card=math.op("card")
#format[Sharp bounds for mixed triples]
#v(6pt)
#text(fill:muted,size:11pt)[Two cubic groups, two different counts · 14 December 2026]
#v(8pt)

Two finite groups on different plane cubics can create many new collinear triples. The same lines also give new pairs which have a third mark on their line. These two counts have different sharp constants.

#boxnote[
Let $a,b$ be the group orders and $g=gcd(a,b)$. Allow closed cosets, deletions and a bounded number of extra marks. Up to bounded errors the following upper bounds hold.

+ There are at most $87g$ ordered collinear triples internal to neither part.
+ There are at most $36g$ rich ordered pairs with no internal completion.

A single sequence attains both coefficients, with no seven collinear marks.
]

The bounds improve the coefficient $1200$ of #web(flec)[_An explicit bound for mixed triples_]. The method is to classify moving families of chords. In one case the lines themselves form a smooth cubic in the dual plane. In the example giving equality they form a conic.

The bounded error uses a uniform torsion theorem from a preprint by #web(hly)[Han, Luo and Yu]. There is also a version with a polylogarithmic error using published inputs. The sharpness example needs neither theorem. Lean checks the elementary root-of-unity test for this example and several counting deductions. The geometric upper bound is a written proof.

#pagebreak()
= 1. Statement

Let $E,F$ be distinct real plane cubics, each smooth or irreducible with an isolated real node. On the smooth locus use the group law with a real flex as zero. A closed coset is $z+H$, with $H$ a finite subgroup and $3z in H$. This makes the coset closed under the third-intersection rule $(P,Q) mapsto -P-Q$.

Take such cosets $Z_A,Z_B$ on $E,F$ of orders $a,b$ respectively. Let $S$ be a finite marked set, and put
$ A=S ∩ Z_A, quad B=S ∩ Z_B, quad r=card(S without (A ∪ B)). $
Write $g=gcd(a,b)$ and let each line contain at most $k$ marks.

Count only distinct entries. Let $U$ count ordered collinear triples belonging to neither $A^3$ nor $B^3$. Call an ordered pair rich if there is another mark on its line. Let $V$ count rich pairs which are rich in neither $A$ nor $B$. Thus a pair admitting several completions is omitted from $V$ as soon as one is internal.

#theorem(1,"Two sharp coefficients",[
  For any such data
  $ U<=87g+O_(k,r) (1), quad V<=36g+O_(k,r) (1). #eqn(1) $
  One can replace both remainders by $O_(k,r) (log^C (2(a+b)))$ with an absolute $C$ to use the alternative inputs of Section 3.
])

The error is uniform in the curves, orders, cosets and deletions. The example in Sections 22–26 has $r=4$ and attains both leading coefficients for $k=6$. The bounds do not assert sharpness separately for each $r$ or for smaller line caps.

#pagebreak()
= 2. A refinement for pairs

Write $a=p g$, $b=q g$, and put
$ s=card(A ∩ B), quad l=s-r, quad w=card((S ∩ E) without A). $
The first curve is distinguished here. For the other version simply exchange the two.

#theorem(2,"No extra marks on the first cubic",[
  If $w=0$, then $V<=B_* g+O_(k,r) (1)$ with the following $B_*$. The same alternative error as in Theorem 1 is available.
  #align(center)[#table(columns:3,align:center,inset:(x:11pt,y:4pt),stroke:0.4pt+slate,
    table.header([Conditions],[$l>=1$],[$l<=0$]),
    [Both $p,q$ odd],[24],[27],
    [One even],[27],[30])]
])

For the proof use unordered triples and pairs. A line with $d$ marks contributes $binom(d,3)$ triples, and contributes $binom(d,2)$ rich pairs if $d>=3$, zero otherwise. Internal contributions must be removed. Count a contribution twice in an upper bound if it has two different explanations.

The proof has three main steps.

+ On lines through a fixed center, count pairs in fibers of a projection. The common divisor controls the number of matches.
+ On moving lines use the algebraic group laws and the degrees of the maps to the two curves. Count the resulting families of lines, with special attention to a family shared by both curves.
+ For the reverse inequality make both types occur together, using two cubics with the same node.

#labelt[Notation.] In the upper bound a bounded error will be understood in estimates on counts. Under the alternative in Section 3 use the stated polylogarithmic error throughout. The changes from an unordered triple to its six orderings and from a pair to its two orderings are made at the end.

#pagebreak()
= 3. Uniformity input

Work on the complex normalizations. In the smooth case the open group is elliptic, and in the nodal case it is $bb(G)_m$ in $bb(P)^1$. The points of the closed cosets are torsion. We use the following conclusion of #web(flec+"#page=10")[_An explicit bound_, §§2–10], including its hypotheses on the two different cubics.

Consider collinear $(P,Q,W)$ with $P,Q in A$, $P!=Q$ and $W in B$ off $E$. Outside a uniformly bounded set, all such triples are on a bounded number of real translates of connected one-dimensional subgroups of the three-factor product, each contained in the incidence equation. We can assume $W$ varies. We use here and below the same statement with the two sides exchanged.

The underlying surface is the determinant equation minus the automatic diagonal. Its irreducibility and finite translation stabilizer exclude a subgroup surface. The divisor in §§4–8 of the cited note bounds the degrees of all translate curves, including nonreal ones. A nonreal one has only boundedly many real points by intersection with its conjugate. For uniformity of the remaining isolated torsion solutions we invoke #web(hly)[Han, Luo and Yu, Theorem 1.1] as in that note. The same input applies to two-factor projection equations.

#labelt[Alternative.] Use #web(circ+"#page=17")[_Counting grids_, §§15–17 and 22] instead. Its counting argument bounds the number of solutions outside positive-dimensional translates by $O(log^(C) (2(a+b)))$. It applies to the residual incidence surface and to the two-factor equations here. The curves of translates still have bounded number and degree by the divisor argument. We need no uniform bound on the orders of individual torsion points.

All further arguments concern actual identities on translates. We use the alternative only for the corresponding weaker remainder.

#pagebreak()
= 4. Fixed centers

Triples with at least two outsiders cost $O_(k) (r^2)$. For one outsider and two marks on the same side there is only the error of Section 3 per outsider. Indeed a center on the curve would have to be the third point of the coset, hence a member of its retained part. A line through a node cannot contain two more smooth points of that cubic. Off the curve use the exclusion of real translate components for two different points having the same projection, recalled below.

With one outsider and one mark on either side take the outsider as center. With no outsider, a triple not internal has two marks in one part and the third outside that part. By closure this third mark is off that cubic. Write it as $(P,Q,W)$ as in Section 3, and set $R=-P-Q$. The moving line meets $E$ at $P,Q,R$ with multiplicities.

If one of $P,Q,R$ is fixed, take it as the center. A nonconstant point on $E$ and $W$ have identical projections from the center. If two were fixed, the whole line would be fixed, impossible since $W$ varies. It remains to study families in which all three vary, from Section 7 onwards.

For these projection statements use #web(cap+"#page=7")[_The rational lower bound at cap three_, §§6–7]. A projection to a pencil has degree three, two or one according as the center is off the curve, smooth on it or its node. It is never invariant by a nonidentity translation. Thus the kernels of the two isogenies giving the identity agree. This gives a graph of an isomorphism followed by translation, with equal projection degrees. A real self-identification of degree three would be a deck map of order three. Its linear group part has order at most two, hence it would be a translation, already excluded.

#pagebreak()
= 5. Projection counts

Each graph between the two curves gives at most $g$ marked pairs. The preimages on the first curve lie in a translate of the intersection of subgroups of orders $a,b$. An exterior center has at most one graph by the deck argument. At a common node there is at most one. At a smooth common center there are two or none, since the involution of a degree-two projection supplies the second. These two graphs cover the entire general fiber product.

Use $o$ for the number of exterior centers with such graphs among the marked outsiders, $z$ for the corresponding count of common nodes, and $c$ for the number of smooth common centers with graphs, marked or otherwise. Each of the $o+z$ centers accounts for at most $g$ unordered mixed triples and $3g$ additional rich pairs. Indeed we count only a triple with this center and one matched pair. If several triples on a line are needed, count the pairs in their union.

For one of the $c$ centers, away from boundedly many special lines let $u,v<=2$ count the retained marks of the two sides off the center. We may exclude the lines through any other intersection or outsider and tangent fibers. A contributing line meets both sides, and summed over the lines, $u v$ is at most $2g$.

+ Without a marked center there are at most $u v$ mixed triples and $3 u v /2$ additional rich pairs.
+ With a marked center add at most $u v$ triples. Two retained marks of the same side force the center to belong to that side. The additional pair count is at most $3 u v$, and at most $3u v/2$ if $u=2$.

When $w=0$, a marked center belongs to $A$. If $u=1$, count the missing mate on $E$ in the graph budget. It is in $Z_A$ by closure. Now the charge of at most $3v$ pairs uses $2v$ matches. Thus even with deletions we get at most $3g$ pairs per smooth center, in place of $6g$.

#mapref("GreenMixing.Counts.two_each   ·   centered")

#pagebreak()
= 6. How many centers?

We record the geometric inputs from #web(cap+"#page=9")[_Cap three_, §§8–15]. The line cap of three plays no part in those center estimates.

#align(center)[#table(columns:3,align:(left,center,center),inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  table.header([Situation],[Smooth centers],[Other centers]),
  [Both smooth or distinct nodes],[$c<=2$],[$o<=4, z=0$],
  [Same node, different tangent pairs],[$c<=2$],[$o<=3,z=0$],
  [Same node and tangent pairs],[$c<=1$],[$o<=3,z<=1$])]

In the first row $c=2$ forces $o=0$ and $c=1$ gives $o<=2$. Indeed graphs of the same sign, according to their group homomorphism, have disjoint smooth coincidences. Each graph consumes $6-k'$ intersections with multiplicity, where $k'$ is the common projection degree. This gives $4c+3o_"sign"<=9$ separately for each sign. In the second row $c=2$ again forces $o=0$.

Two maps at exterior centers of the same sign preserve the flex line. This is #web(cap+"#page=9")[Lemma 3 of that note]. Each map is projective, inducing an isomorphism of the two plane embeddings. Their relative projectivity on the first cubic is translation by a nonzero real three-torsion point. The centers span its invariant line through the three real flexes.

For the last row, the coordinate form in Section 14 gives more precise restrictions. One smooth and one nodal cubic give no graph of this kind and no family with all three points moving. The two open groups are then of different types.

#labelt[Totals so far.] The fixed centers cost at most $(4c+o+z)g$ unordered mixed triples and $(6c+3o+3z)g$ additional unordered pairs. For $w=0$ the second cost is at most $3(c+o+z)g$.

#pagebreak()
= 7. A moving line on a smooth cubic

Assume first that both curves are smooth. Take a real translate as in Section 3 with all three intersections on $E$ moving and $W$ moving on $F$. Choose a real point on the translate. Its parameter curve $J$ is now an elliptic curve over $RR$. We work over $CC$ for degrees and kernels.

By #web(flec+"#page=11")[_An explicit bound_, §10], the three maps to $E$ have homomorphism parts equal to relatively prime integer multiples of one isogeny $f:J->E$. Indeed use integer winding numbers on the real identity circles and a Bézout combination. Equalities there extend over the complex curve.

Their sum is zero. Permute the entries and change the sign of $f$ so that
$ P=P_0+[i]f, quad Q=Q_0+[j]f, quad R=-P-Q, $
with $i,j$ positive coprime integers. We allow $P=Q$ after reordering. Write $W=W_0+psi$ with $psi:J->F$ another isogeny. Set $e=deg f$, $v=deg psi$. The kernels of $f,psi$ intersect trivially since the original translate was a subgroup with a translation, parametrized without multiplicity.

The line map $L:J->bb(P)^(2*)$ has degree, measured by pullback of a line,
$ D=e(i^2+j^2+(i+j)^2). #eqn(2) $
Indeed the cross product of $P,Q$ has degree $3e(i^2+j^2)$ before subtracting the $e(i-j)^2$ simple coincidences if $i!=j$. If $i=j$ the two maps have no coincidences unless they agree identically. In that case the quadratic gradient gives the tangent line and the same degree. See also #web(refp+"#page=7")[_A reflected pair_, §6].

#pagebreak()
= 8. At most two common shifts

Set $d=card(ker([i+j]f) ∩ ker psi)$. The cross product of $R,W$ gives the same line map as in (2). The number of coincidences counted with multiplicity is therefore
$ 3e(i+j)^2+3v-D=e(i^2+4i j+j^2)+3v <= 9d. #eqn(3) $

At each common point of the two cubics there are at most $d$ parameters with $R=W$ there. The common vanishing order at one parameter is at most the local intersection multiplicity. Indeed take an affine chart and subtract the two coordinate pairs. Substituting $R$ in the equation of $F$ gives vanishing of at least the minimum order of these differences, since the equation vanishes at $W$. The parameter map to $R$ is unramified. Now apply Bézout.

A shift in the common kernel fixes $R,W$, hence the line. It permutes $P,Q$ counting multiplicities after subtracting the fixed intersection $R$. No nonidentity shift fixes $P$ because $i$ and $i+j$ are coprime and $f,psi$ have disjoint kernels. Thus $d<=2$. If $d=2$ the nonidentity shift exchanges $P,Q$ identically, since the parameter curve is irreducible. This forces $i=j=1$ and $Q=P+B$ with $B$ a nonzero real point of order two.

If $d=1$, (3) gives $i=j=e=v=1$. If $d=2$, then $2e+v<=6$ and $v$ is even. Also $v>=e$ by computing (2) from $P,W$ before any cancellation. Thus
$ (e,v) in {(1,2),(1,4),(2,2)}. $

#pagebreak()
= 9. When the single point is an isomorphism

Suppose $d=1$. The argument in #web(refp+"#page=8")[_A reflected pair_, §§7–8] applies without transversality. We give the details to explain the count of families.

The embeddings $P,Q,W$ of $J$ have degree three. Joins of $P,W$ and $Q,W$ have degree six by (2), so there are no base points. The resulting line bundle is therefore the product of those of $P,W$ and also of $Q,W$. Thus the bundles of $P,Q$ are isomorphic. The join of $P,Q$ or the tangent in the identical case gives the square of this bundle, so the one for $W$ is also isomorphic.

These are complete linear systems. Consequently $W=M P$ for a real projectivity $M$, and $Q=P+B$ where $3B=O$. Here we use the elliptic divisor criterion of #web(silver+"#page=81")[Silverman, III.3.5].

We cannot have $B=O$. Otherwise, with $G$ a homogeneous cubic defining $E$, the cubic $nabla G(x) dot M x$ vanishes on $E$ and equals a scalar multiple of $G$. Differentiating $G(exp(t M)x)$ now shows that $exp(t M)$ preserves $E$ for all real $t$. The projective stabilizer is finite by its action on the nine complex flexes containing a frame. Thus $M$ is scalar, impossible.

Let $T$ be translation by $B$, a projectivity. Its three eigenvalues are distinct, since a fixed projective line would meet the cubic. The cubic $det(x,T x,M x)$ vanishes on $E$ and at all eigenpoints of $T$, which are off $E$. Hence it vanishes identically. The coordinate planes of an eigenbasis are then preserved by $M$, and the identity on the vector with all three coordinates one gives
$ M=lambda I+mu T, quad lambda mu !=0. $

#pagebreak()
= 10. Uniqueness and exterior centers

Choose the order of $P,Q$ so that $T$ is the fixed generator of the real flex translations, and normalize $T^3=I$. Two projectivities as in Section 9 differ on the right by a projective automorphism of $E$ commuting with $T$. It must be a flex translation, since the other real automorphisms preserving the plane system invert $T$. Multiplication by $T$ or $T^2$ introduces a nonzero coefficient at $T^2$ in $M$. Hence there is at most one such family.

There is no reverse family. The same $T$ acts by translation on $F=M E$. A reverse map would be $M^(-1)$ times a power of $T$, but
$ (lambda^3+mu^3) M^(-1) = lambda^2 I - lambda mu T + mu^2 T^2 $
has all three coefficients nonzero.

The smooth common centers are permuted freely by $T$, so $c=0$. Also $o<=1$. To check this, an exterior graph is $M$ composed on the right with a real projective automorphism of $E$. Its matrix must have a repeated eigenvalue since it equals a scalar matrix plus a matrix of rank one. Write the eigenvalues of $T$ as $1,omega,omega^2$. For $M T^j$, a repetition is possible only for $j=1$ and $lambda=mu$. Indeed the conjugate eigenvalues must be real. For an automorphism inverting $T$, normalize to act as one on the first eigenline. It interchanges the other two, with factors of product one since it squares to the identity. The two eigenvalues on this block after applying $M$ are opposite, with square $abs(lambda+mu omega)^2$. Equality with $(lambda+mu)^2$ would give $3lambda mu=0$.

The matches of $P$ with $W$ number at most $g$. Any two original marked points on $E$ ensure that all three intersections belong to $Z_A$. Thus we may test the match even when $P$ itself has been deleted.

#pagebreak()
= 11. A pair differing by an involution

Suppose now $d=2$. The lines through $P,P+B$ are parametrized by the elliptic quotient $C=E\/⟨B⟩$. The line map from $C$ has degree three by (2). Its image cannot be a pencil. A fixed center on $E$ would make the varying third intersection constant, and a center off $E$ would give an invariant degree-three projection. A nondegenerate degree-three system on an elliptic curve embeds it, so $C$ is a smooth cubic in the dual plane.

Write $L(t)$ for the line indexed by $t in C$. There are maps
$ pi_E : E -> C, quad rho_E : C -> E $
of degree two. For a general $t$ the three intersections are the two members of $pi_E^(-1) (t)$ and the single point $rho_(E) (t)$. Indeed $pi_E$ is the quotient and $rho_(E) (pi_(E) (P))=-2P-B$. The compositions have homomorphism part multiplication by $-2$.

Let $e=1$. The map to $W$ descends to $C$, since the order-two shift fixing $W$ exchanges $P,Q$. The map $C -> F$ has degree $v/2$.

+ If $v=2$ this map is an isomorphism. It is unique. Two possibilities on the same $C$ with equal linear part differ by translation. Their join, if distinct, has degree six, contradicting degree three of the line map. Opposite linear parts give a fixed third intersection, hence an impossible pencil.
+ If $v=4$, call the map $rho_F$. Its kernel, meaning the kernel of its homomorphism part, is generated by a nonzero two-torsion point $S_F$. The point $rho_(F) (t)$ is the intersection of $L(t)$ and $L(t+S_F)$. This determines it uniquely from $S_F$.

#pagebreak()
= 12. The second pair

Continue with $e=1,v=4$. On the plane cubic $C$ of line parameters write its chord rule as $t_1+t_2+t_3=eta$ for a fixed $eta$. Thus $L(z),L(z+S_F)$ meet on $L(t)$ if
$ t=eta-2z-S_F . $
The right side descends under $rho_F$ to a map $pi_F:F -> C$ of degree two, with the indicated composition having linear part $-2$. Its two preimages of $t$ lie on $L(t)$, since each is the intersection of the first two lines. They differ by a fixed involution. They are distinct from $rho_(F) (t)$ for general $t$, since $pi_F rho_F$ has linear part $-2$.

If $e=v=2$ we arrive at the very same description. Indeed the subgroup of shifts in $J$ that fixes the parameter in $C$ is the preimage of $⟨B⟩$ under $f$, of order four. It contains the order-two kernel of $psi$ by $d=2$. The map from $J$ to $C$ thus descends through $W$ to $pi_F:F -> C$ of degree two. Its fibers are pairs of intersections on $L(t)$ differing by a fixed involution. The third intersection gives $rho_F$ as in Section 11.

In both cases the kernels of $rho_E,rho_F$ are different. If the same nonzero shift fixed both, the two distinct lines at parameters differing by it would meet at both points for general $t$. This would imply $E=F$.

#labelt[Exceptions.] Only boundedly many $t$ are lost in these descriptions. For example $pi_F rho_(F) (t)=t$ is an equation of degree nine, using the homomorphism part of the difference. A specified point in the plane belongs to at most three lines of this family by the degree of $C$.

#pagebreak()
= 13. Distinct possibilities for smooth cubics

All real homomorphisms between two fixed real elliptic curves, if nonzero, are proportional over the rationals. This follows by restriction to the identity circles as in Section 7. Two of equal degree differ by sign, and the ratio of two degrees must be a rational square.

The possibilities just obtained are mutually exclusive.

+ Section 9 gives a real isomorphism between the two curves.
+ In Section 11 with $v=2$ we obtain a degree-two isogeny from $E$ to $F$ after translations. Such a map determines the kernel of $pi_E$, hence the family of lines. There is at most one family for this orientation and one for the reverse. Reversing the direction of an isogeny by taking its dual preserves the degree.
+ Section 12 gives a cyclic real isogeny of degree four from $E$ to $F$, from the composition $rho_F pi_E$. Indeed under the linear part of $pi_E$ the image of $E[2]$ has order two and is the kernel of $rho_E$. The different kernel of $rho_F$ means the composite does not kill $E[2]$, so its kernel is cyclic. A real isomorphism would instead make every real degree-four map a translate of twice that isomorphism.

In the last case the involution $B$ is forced. It generates the unique order-two subgroup of that cyclic kernel. This determines the dual cubic and its family of lines, including any found starting on the other side. The two isogeny cases exclude all fixed projection graphs between the curves.

For a degree-two map of the second type, both marked points on $E$ force $B$ into the difference group and place $t$ in $pi_(E) (Z_A)$ of size $a/2$. The isomorphism to $F$ gives at most $gcd(a/2,b)<=g$ matches. Thus even allowing both orientations there are at most $2g$ such choices of line with specified opposite point.

#pagebreak()
= 14. Two nodal cubics

Use the usual real form in #web(six+"#page=3")[_An infinite rounding exception_, §2] with coordinates $[U:V:W]$ and conjugation $[overline(V):overline(U):-overline(W)]$. Put $P(t)=[t:t^2:t^3-1]$ on $E$. Use $W'$ for a moving point on $F$. The parameters of real smooth points on $E$ have modulus one.

A moving line meeting $E$ in three moving points can be written using the parameters $r_1 z^i,r_2 z^j$ with $i>=j>0$, $abs(r_1)=abs(r_2)=1$. This follows from the integer powers for homomorphisms on the torus, after permuting the three entries whose parameter product is one. The line is $a U+b V+W=0$ with
$ a &= r_1 r_2 z^(i+j)+r_1^(-1) z^(-i)+r_2^(-1) z^(-j), \
  b &= -r_1 z^i-r_2 z^j-(r_1 r_2)^(-1) z^(-i-j). #eqn(4) $

The two limiting lines as $z$ tends to zero and infinity are the axes $V=0,U=0$. Both contain the node of $F$, as $W'$ moves to a missing end in either limit. The nodes coincide.

When the tangent pairs agree, use
$ F(w)=[w:w^2:gamma w^3+beta w^2-overline(beta) w-overline(gamma)], quad gamma!=0 . #eqn(5) $
This follows from the real form and tangent cone as in #web(cap+"#page=16")[_Cap three_, §15]. The parameter $w$ is a group parameter up to a constant. In these coordinates $o>0$ requires $abs(gamma)=1$, while $o>=2$ forces $beta=0$. Also $c=0$ if $beta=0$.

#pagebreak()
= 15. Different tangent pairs

Write the varying $W'$ as
$ [A z^h+B z^(2h):C z^h+D z^(2h):
    G z^(3h)+K z^(2h)+L z^h+J], $
where $h>0$ and $G J!=0$. This is a fixed projectivity of the standard parametrization, with a constant multiple of a power as input and inversion absorbed into the projectivity if necessary. The first block is invertible. Here $A,B,C,D$ are all nonzero since the pairs of conjugate tangents are different.

Substitute in (4). The largest exponent must be shared between $i+j+2h$ and $3h$, hence $h=i+j$. At exponent $i+2h$ the term from $D$ must cancel. All terms except those coming from $-D(r_1 z^i+r_2 z^j)z^(2h)$ have smaller exponent after the leading cancellation. Therefore $i=j$ and $r_2=-r_1$.

The line is now
$ L_theta : theta U-theta^(-1) V+W=0, quad theta=-r_1^2 z^(2i). #eqn(6) $
Here $W'$ is an isomorphism from the open parameter $theta$ to the opposite group, up to translation. At exponent $2h$ we get the nonzero term from $A$ times $r_1 r_2$, so $K!=0$. Thus $o>=3$ is impossible. Otherwise two exterior maps of one sign would make the flex lines coincide. Every projective equivalence of the two curves would then preserve the line $W=0$, so $K=L=0$.

There is at most one such $W'$ map. Two opposite signs force a fixed third point, impossible for the conic (6). Two distinct maps of the same sign give a line map of degree four by (4) applied on $F$ with $i=j=1$, since the extreme terms survive after clearing powers. But (6) has degree two.

#pagebreak()
= 16. Matching tangent pairs

Use (5). Absorb an input constant by rescaling $z$ so that $w=z^h$ or $w=z^(-h)$ for $h>0$. At real points the rescaling can have modulus one. The equation for $W'=F(w)$ after division by $w$ is
$ a+b w+gamma w^2+beta w-overline(beta)-overline(gamma)/w=0. $

For the positive power the largest of $i+j,i+h,2h$ must occur at least twice. For $i>j$, if $h=j$ the coefficient at $i+j$ forces $r_2=1$. If $h=i$ consider the coefficient at $i+j$ after the leading cancellation. It gives $r_1=1$. In each case $W'$ has the same direction from the node as a moving intersection on $E$, so coincides with it since the line misses the node. This is impossible for distinct curves.

Thus $i=j=h$, and comparison gives
$ beta=0, quad gamma=r_1+r_2-r_1 r_2 . #eqn(7) $
The value $gamma=1$ is excluded. The unordered pair is uniquely determined, since $r_1 r_2=(1-gamma)/(1-overline(gamma))$. Moreover $abs(gamma)=1$ precisely when $r_1=-r_2$. Indeed for $r_1,r_2=exp(i(u plus.minus v))$ the equation for the modulus is $cos v (cos v-cos u)=0$ and the second factor would force one input to be one. Here the $i$ inside the exponential is the imaginary unit.

For the negative power we must have $h=i+j$. The part at exponents $-i,-j$ is
$ (1/r_1-r_2)z^(-i)+(1/r_2-r_1)z^(-j). $
Unless $i=j$ and $r_1=-r_2$, this forces $r_1 r_2=1$, giving the same direction as the third intersection. In the remaining case $beta=0$ and $gamma=1/(r_1 r_2)$, of modulus one.

#pagebreak()
= 17. Lines with a specified opposite point

For (7) of modulus different from one there is at most one unordered choice of the two ratios. For each value of $w$ the intersections in the first two positions are thus prescribed. Testing just the first against $Z_A$ and $w$ against $Z_B$ gives at most $g$ choices. There is the same bound in the reverse orientation. Indeed when $beta=0$ the reversed normalization replaces $gamma$ by $1/gamma$, as in #web(cap+"#page=17")[_Cap three_, §16]. A moving family requires $beta=0$ in either normalization, since the two flex lines must then coincide.

For different tangent pairs in Section 15 the two positions on $E$ are antipodal. Thus $a$, again denoting the group order, must be even. The parameter $theta$ for these lines is in a coset of size $a/2$, and the specified point on $F$ is a translate of an isomorphism in $theta$. Hence the bound in this orientation is
$ m_1 <= gcd(a/2,b). $
Use zero if $a$ is odd. The reverse bound is $m_2<=gcd(b/2,a)$, with the analogous convention. If $a=p g$, $b=q g$, we have
$ m_1+m_2 <= cases(g & quad p "and" q "both odd", 3g/2 & quad "otherwise"). #eqn(8) $
For example if $p$ is odd and $a$ even the first gcd is $g/2$, since $p,q$ are coprime.

For one choice of a line and a specified opposite mark, charge at most three unordered mixed triples and three additional unordered pairs. Indeed with two retained points on the first side we have only three pairs to consider. With three retained points their mutual pairs are already rich internally. This bound works separately for each opposite mark, even if it is one of several on the line. A moving line meeting a specified intersection of the curves can be discarded at bounded cost, since our families here are nonconstant, of bounded degree and are not pencils.

#pagebreak()
= 18. A family on both sides

There are two cases left to count.

+ For the smooth pair of Section 12 the parameter is on the dual cubic $C$. The two maps $pi_E,rho_E$ have degree two, and likewise on the other side.
+ In (5) with $beta=0$, $abs(gamma)=1$, every moving line is of the form (6). In fact (4) has $r_1=-r_2$ in either orientation, and substitution gives all the intersections
$ E: t^2=-theta, quad t=1/theta, \
  F: w^2=-theta/gamma, quad w=1/(gamma theta). #eqn(9) $
  Here $pi_(E) (t)=-t^2$, $pi_(F) (w)=-gamma w^2$ and $rho_E,rho_F$ are the respective single entries. The same lines are obtained by starting with the opposite cubic. Directly, the chord of $F(w),F(-w)$ has coefficients $(-gamma w^2,1/(gamma w^2),1)$.

Use additive notation for the parameter group in both cases. Each map is a homomorphism up to translation and $pi_E rho_E$ has linear part $-2$, as does the opposite composition on the parameter group for $F$. Put
$ X_A=pi_(E) (Z_A), quad Y_A=rho_E^(-1) (Z_A) $
and similarly on the other side. We take complex preimages, which can only increase the counts. Let $d$ be the size of the kernel of doubling on the parameter group. Thus $d=4$ on the dual cubic, $d=2$ on the conic parameter torus.

We say the pair on a side is available if the nonzero element in the kernel of the corresponding $pi$ belongs to the subgroup of differences of the coset. Then $card X_A=a/2$ on that side and $X_A subset.eq Y_A$ by the chord rule. All statements apply away from the bounded special fibers already described. The chord rule itself holds counting multiplicities everywhere.

#pagebreak()
= 19. Counting the shared family

Any two marks on one side force its pair to be available, since its three intersections must all belong to that closed coset.

Suppose first only the pair on the first side is available. To have one mark of the other side we need membership in $Y_B$ or $X_B$. These two sets have sizes at most $2b,b$, respectively, on the dual cubic, and $b,b$ on the torus. Thus at most $3g$ parameters work on the cubic and $2g$ on the torus. We used $gcd(a/2,2b)<=2g$ and $gcd(a/2,b)<=g$. Each costs at most three of each unordered count as in Section 17. The reverse is symmetric.

Now take both pairs available. Define
$ M=X_A ∩ Y_B, quad N=X_B ∩ Y_A, $
$ m=card M, quad n=card N, quad x=card(M ∩ N)<=g/2. $
The last intersection is exactly $X_A ∩ X_B$. A contributing parameter is in $M ∪ N$. Off their intersection there is at most one mark on one side. On their intersection there are at most three of each. Thus the costs in unordered units are bounded by
$ 3(m+n)+12x quad "and" quad 3(m+n)+3x #eqn(10) $
for triples and pairs, respectively. Indeed the largest values on a common line are eighteen and nine, even with deletions. The two sets of marks on a general line are disjoint.

#boxnote[
If $x>0$, then $m+n<=(d+1)x$. To see this, translate a common parameter to zero. Now $X_A,Y_A,X_B,Y_B$ are subgroups. Since $pi_E rho_E$ has linear part $-2$, doubling maps $Y_A$ into $X_A$, and similarly for the other side. Thus doubling sends $M ∪ N$ into $M ∩ N$ with at most $d$ preimages of any element. Add the size of the intersection.
]

#mapref("GreenMixing.Counts.common   ·   charge   ·   sum_intersections")

#pagebreak()
= 20. The resulting coefficients

Write $u,v$ for the unordered triple and pair costs excluding the error of Section 3.

For the smooth shared family, if $x=0$ then $m+n<=4g$, and otherwise $m+n<=5x$. By (10), and including the one-sided case,
$ 2u<=27g, quad v<=12g. $
No fixed center contribution is possible by Section 13.

For the shared conic, if $x=0$ then $m+n<=2g$, and otherwise $m+n<=3x$. Thus its moving lines contribute at most
$ 21g/2 quad "and" quad 6g $
respectively. If $p,q$ are both odd, the latter improves to $9g/2$. Indeed either both orders are odd so neither pair is available, or both are even and both pairs are available since the finite subgroups of a circle are cyclic. In the latter case $m,n<=g/2$ by (8), using the degree-one single entries in (9).

In this conic case $c=0$, $o<=3$ and $z<=1$. Consequently
$ u<=29g/2, quad v<=18g. $
If $w=0$ in Section 2, the node is unmarked. Also $s<=3$ by (5), since $gamma!=1$ and the smooth intersections are given by a cubic in the common parameter. Thus $o<=min(3,3-l)$. The contribution of fixed centers to $v$ is at most $9g$ if $l<=0$ and at most $6g$ if $l>=1$. These bounds give the table of Theorem 2 after multiplication by two, or a stronger estimate in some entries.

#labelt[Why the coefficient can be larger on the conic.] Here a moving family creating six-point lines can coexist with three exterior centers and a common node. For the smooth shared family the isogeny type prevents any of the fixed graphs.

#pagebreak()
= 21. Completing the upper bounds

For all remaining cases put $C=c g$, $P=(o+z)g$ and let $D$ bound the number of choices of moving line with specified opposite point, as in Section 17. We have
$ C<=2g, quad C+P<=4g, quad D<=2g, $
$ D>0 quad ==> quad 2C+P<=4g. $

Here is a check of the last assertion and the extra restrictions for Theorem 2.

+ For the smooth isomorphism in Section 9, $c=0,o<=1$ by Section 10. For the smooth degree-two isogeny there are no fixed graphs. For matching tangent pairs with a moving family left in Section 17, $beta=0$, $abs(gamma)!=1$, hence $c=o=0$. In all these cases $C+P<=2g$.
+ For different tangent pairs the presence of a moving family forces $o<=2$ by Section 15. If $c=2$ then $o=0$ by Section 6. Thus $C+P<=3g$, $2C+P<=4g$, and $D$ satisfies (8).

Combining Sections 5 and 17 gives
$ u<=4C+P+3D<=14g, quad v<=6C+3P+3D<=18g. $
For $w=0$, $v<=3(C+P+D)$. By the cases above this is at most $12g$ when $p,q$ are odd, and $27g/2$ otherwise. This also covers $D=0$.

Finally each rich pair counted in $V$ belongs to a triple counted in $U$, so accounting for the new pairs on all the indicated triples is sufficient. Restoring order and the error gives both theorems. #ending

#mapref("GreenMixing.Counts.Budget   ·   sharp")

#pagebreak()
= 22. Three roots of unity

We turn to the example. In the complex algebraic integers we have the following useful test.

#lemma(3,"Divisibility by two",[
  Suppose $x,y,z$ are roots of unity and $2$ divides $(1-x)(1-y)(1-z)$. At least one of $x,y,z$ is a fourth root of unity.
])

Suppose $x^4!=1$. We claim $(1-x)^4$ divides $2M$ for some odd positive integer $M$. Write $n$ for the order of $x^4$.

If $n$ is odd then $1-x$ divides $n$. Indeed the geometric sum of the $n$ powers of $x^4$ is zero and each power is one modulo $1-x$. Take $M=n^4$.

If $n=2k$, put $t=x^k$. Then $t^4=-1$. We have
$ (1-t)(1-t^5)(1-t^3)(1-t^7)=2. $
All four factors are divisible by $1-x$. This proves the claim with $M=1$.

If none is a fourth root, multiply the three divisibilities. The fourth power of the product in the lemma is simultaneously a multiple of sixteen and a divisor of eight times an odd integer. But two cannot divide an odd integer in the algebraic integers, since a rational algebraic integer is an integer. #ending

#boxnote[
The same calculation works in any integral domain in which two is a nonunit. In characteristic two one of the original three factors must be zero. Otherwise cancel the factor eight and use that the odd integer has the form $1+2j$.
]

#mapref("GreenMixing.fourth_root   ·   product_test")

#pagebreak()
= 23. All the mixed chords in the example

Take the reflected pair in the coordinates of Section 14,
$ P(t)=[t:t^2:t^3-1], quad Q(t)=[t:t^2:1-t^3]. $
Use only roots of unity as parameters. A line through two different $P$ points misses the node, so write it as $a U+b V+W=0$. Let $x,y,r$ be the parameters of its three intersections on the first cubic, including multiplicity. They are the roots of
$ T^3+b T^2+a T-1=0, $
so $x y r=1$. Suppose $Q(z)$ lies on the same line and is off the first cubic. Then $z^3!=1$ and the polynomial takes the value $2(z^3-1)$ there.

Put $X=x/z,Y=y/z,Z=r/z$. We obtain
$ (1-X)(1-Y)(1-Z)=2(1-X Y Z). #eqn(11) $
By Lemma 3 assume $X^4=1$. We cannot have $X=1$. If $X=-1$ then $Y+Z=0$. If $X^2=-1$ then
$ (1+X)(X+Y)(X+Z)=0 $
by expansion of (11). Again two of the three roots are opposite.

Thus $a b=-1$, which also follows by comparing coefficients of a cubic with two opposite roots. Conversely in this case
$ T^3+b T^2+a T-1=(T^2+a)(T+b). $
Interchanging the two cubics replaces $(a,b)$ by $(-a,-b)$, so the very same conic of lines (6) suffices for both orientations. This proves an exact restriction for arbitrary torsion parameters, independent of the order sizes.

#mapref("GreenMixing.mixed_chord   ·   conic_points")

#pagebreak()
= 24. Three extra centers and the node

Let $g$ be a positive multiple of twelve. Take as marks
$ A=P(mu_(2g)), quad B=Q(mu_g), quad D=[0:0:1], $
$ W_c=[1:c:0] quad (c^3=-1), $
where $mu_h$ denotes the complex $h$th roots of unity. Both groups are closed. Their intersection consists precisely of the three common flexes at $t^3=1$. The centers are distinct from these marks. There are $3g+1$ marks in all, real for the real structure of Section 14. A real affine chart containing them exists by avoiding finitely many points with the line at infinity.

Consider a line through $W_c$ with two points of $A$ away from the node, so $a+b c=0$. We claim it is either the flex line $W=0$ or on the conic of Section 23. Rotate parameters by a cube root of unity to normalize $c=-1$. Then $a=b$. At $T=-1$ the polynomial of Section 23 gives
$ (1+x)(1+y)(1+r)=2. $
Apply Lemma 3 to the negatives, and assume $x^4=1$. The value $-1$ is impossible. The value one forces $a=b=0$. For $x^2=-1$ we have $y r=-x$, so expansion gives $(1+x)(y+r)=0$. This proves the claim. Rotation preserves the opposite pair condition. The argument for $B$ is identical.

Off the flex line, a point $Q(t)$ determines a point $P(c^2/t)$ on its join with $W_c$, by substitution. Here $c^2/t in mu_g$ if $t in mu_g$. Therefore if this line contains only one mark of each curve their parameters match by this rule. If one is a flex the line through it and $W_c$ is the flex line itself.

#mapref("GreenMixing.center_chord   ·   reflection_identity")

#pagebreak()
= 25. Partition of the lines

Write $i=1$ if $24$ divides $g$, and $i=0$ otherwise. We count the lines contributing to either of our two quantities.

+ On a line $L_theta$ of (6), the intersections have parameters
  $ P: plus.minus sqrt(-theta), 1/theta, quad Q: plus.minus sqrt(theta), -1/theta. $
  At least two marks on one curve force $theta in mu_g$. For this range we have all three first parameters and the last single one on the second side. The other two on that side are present exactly for $theta in mu_(g/2)$.
+ If $theta^3=plus.minus 1$, one curve has a tangency and two distinct marks, the other three. They share one flex, giving four marks on the line. These six parameters belong to $mu_(g/2)$.
+ Exactly the six $theta$ with $theta^6=-1$ give lines through a $W_c$, with $c=theta^2$. They lie in $mu_(g/2)$ precisely for $i=1$. The line then has seven marks, and it has five for $i=0$. All other $L_theta$ under consideration have four or six marks.
+ The flex line has six marks. Through $D$ we get $g-3$ lines with marks of both curves at a common parameter off $mu_3$. Three have one additional $W_c$, the rest have three marks.
+ At a fixed $W_c$ there are $g-3$ matching pairs of Section 24 off the flex line. One lies on the line to $D$. On each of the two special $L_theta$ through $W_c$ there are exactly $1+2i$ matches. Thus $g-6-4i$ pairs remain, on distinct lines of size three.

There are no further contributions, by Sections 23–24 and the lines through the node. In particular every other line has at most three marks. The maximum line size is $6+i$.

#pagebreak()
= 26. Exact counts

Use $u=U/6$, $v=V/2$. The last two columns give contributions *per line*, subtracting any internal triples and internal rich pairs, with common internal contributions subtracted only once.

#align(center)[#table(columns:4,align:(left,center,center,center),inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  table.header([Type],[Number],[$u$],[$v$]),
  [Ordinary six],[$g/2-6-6i$],[18],[9],
  [Ordinary four],[$g/2-6(1-i)$],[3],[3],
  [$theta^3=plus.minus 1$],[6],[3],[3],
  [$theta^6=-1$],[6],[$9+24i$],[$7+8i$],
  [Flex line],[1],[19],[12],
  [Node and $W_c$],[3],[4],[6],
  [Other node lines],[$g-6$],[1],[3],
  [Other $W_c$ lines],[$3(g-6-4i)$],[1],[3])]

Adding gives
$ U=87g-282+252i, quad V=36g-108-48i. #eqn(12) $
Taking $g$ congruent to twelve modulo twenty-four proves sharpness of both coefficients with line cap six. This completes the example. #ending

The internal counts are the same for ordered triples and rich ordered pairs. They total $5g^2-9g+6$, since a full cyclic group of order $m$ has $m^2-3m+2gcd(m,3)$ proper ordered triples, and the flex triple is common. For $g=12$ we obtain $37$ points, $1380$ ordered triples and $942$ rich ordered pairs.

The different increments in (12) illustrate why the point problem needs both counts. On a line with seven marks an unordered pair has five possible completions. A proof counting all ordered triples can overestimate the gain in rich pairs by a linear term.

#mapref("GreenMixing.Counts.example_table")

#pagebreak()
= 27. What is checked

#labelt[Lean.] The following proofs are part of the #web("../verification/README.md")[common verification] for the archive.

+ #web("MixedRoots.lean")[MixedRoots] proves Lemma 3 including the reduction to algebraic integers. It also checks the consequences of (11) and the analogous central equation.
+ #web("TorsionChords.lean")[TorsionChords] gives the conic criterion and converse factorization in line coordinates, the restriction through a center $W_c$, and the matching identity. These results concern complex parameters satisfying the stated hypotheses.
+ #web("MixingCounts.lean")[MixingCounts] proves the small counting inequalities, the doubling argument, the deduction of the constants from the three cases of #lean("Budget"), and the arithmetic of the example table. The conditions of #lean("Budget") are *inputs*. For the one-sided cases in Section 19 take the intersection count zero and use the stated bound on the number of choices. For the common cases use $L=m+n$ and $X=x$.

#labelt[Exact computation.] #web("check-mixing.py")[The enumeration] constructs the marks in the cyclotomic field of order $2g$. It checks every line by a determinant reduced modulo the cyclotomic polynomial. The integer packing uses base larger than twelve times the maximum absolute reduced coefficient of one monomial, since a determinant has at most twelve terms after expansion. A nonzero least coefficient cannot be cancelled by higher powers of this base. #web("mixing-check.log")[The output] tests (12) at every multiple of twelve through $72$.

#labelt[Written.] The uniformity input, the classification of real families, passage from those families to the counting hypotheses, and the partition of the example into the rows of the table require mathematical review. In particular Lean has not derived (1) for arbitrary cubics.

#pagebreak()
= 28. Dependencies

The real cubic groups and the identification of three collinear smooth points with the group sum are as in #web("https://arxiv.org/pdf/1208.4714#page=15")[Green and Tao, _On sets defining few ordinary lines_, §2]. For the elliptic group facts see #web(silver)[Silverman, _The Arithmetic of Elliptic Curves_], especially Chapter III.

The upper argument uses results of these earlier research notes.

+ #web(flec)[_An explicit bound for mixed triples_] controls translates in the residual surface and explains how to apply the uniform theorem of #web(hly)[Han, Luo and Yu, _Uniform Mordell–Lang for semiabelian varieties_]. The latter is a preprint.
+ #web(circ)[_Counting grids on real cubic groups_] gives a route using a polylogarithmic error instead. That note specifies the inputs to its three-factor estimate, including work of Binyamini, Novikov and Zak and of Peterzil and Starchenko.
+ #web(cap)[_The rational lower bound at cap three_] gives the restrictions on projection graphs and their centers. Its proof of those restrictions is independent of the results here.
+ #web(refp)[_A reflected pair_] uses the degree calculation for one smooth pair. Sections 7–13 here extend it to different isogeny degrees and allow nontransverse intersections.
+ #web(six)[_An infinite rounding exception_] uses a different choice of finite parameters on the reflected nodal pair. Its infinite example for density $5/8$ has a separate Lean proof.

These notes form part of a study of #web(green)[Green’s problem 69]. The sharp coefficients here are separate from the qualitative Lean proof by #web(repo+"pull/286368")[CongressionalInsights]. See the #web("Revision.md")[revision guide] for that proof.
