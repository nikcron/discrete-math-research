#set document(title:"Counting grids on real cubic groups",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[CIRCLE GRIDS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let uniform="Nine-points.pdf"
#let logic="Flecnodes.pdf"
#let cnt="Second-order.pdf"
#let cap="Cap-three.pdf"
#let ref="Rational-limit.pdf"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let bny="https://annals.math.princeton.edu/2024/199-2/p05"
#let bpdf="https://www.wisdom.weizmann.ac.il/~dnovikov/Papers/Pfaff_Wilkie.pdf#page=2"
#let alw="https://ems.press/content/serial-article-files/44349?nt=1#page=3"
#let pz="https://arxiv.org/abs/0802.4016"
#let jones="https://arxiv.org/abs/2301.09883"
#let pw="https://www.math.ens.psl.eu/~chatzidakis/papiers/o-min-21/Pila-WIlkie.pdf#page=7"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let card=math.op("card")
#let eq=eqn
#let lg=math.op("log")
#format[Counting grids on real cubic groups]
#v(6pt)
#text(fill:muted,size:11pt)[Two ways to avoid a uniform Mordell–Lang input in Green 69]
#v(10pt)

Place equally spaced points on each of two real cubic groups, with any initial phases. Consider a fixed-degree algebraic correspondence between the curves. How often can the two grids meet on the correspondence?

#boxnote[
  #labelt[The bound.] Outside translates of algebraic subgroups, a curve of bounded bidegree contains $O(log^(6) (2N))$ pairs from grids of size at most $N$. The constant is uniform in the curves, the correspondence and the two phases.
]

We give a proof by Wronskians and rational determinants. The logarithms of the two coordinates need not be algebraic. Their derivatives on the normalization are meromorphic, and a change of integration constants preserves every Wronskian we need.

For three or more grids we give a different argument using #web(bny)[Binyamini, Novikov and Zak] and #web(alw)[Peterzil and Starchenko]. An application is a count of triples from three distinct cubics in terms of pairwise common divisors.

We use the estimates to give alternative proofs of the asymptotic inputs to the companion notes, including the #web(ref)[rational lower limits] at line cap three. The arguments of this paper are written mathematics. We make no priority claim for the counting methods.

#pagebreak()
= 1. Circle groups and grids

All algebraic curves are considered over $CC$, with real forms specified for the real loci. A factor $G$ is either a real elliptic curve or a one-dimensional nonsplit real torus. Its smooth projective model $X$ is the elliptic curve itself or a genus-zero curve obtained by adjoining the two conjugate ends of the torus. These are precisely the two types needed for smooth and acnodal plane cubics with their chord groups.

On the real identity circle choose an additive angle in $RR/ZZ$. Its differential is an invariant differential with real period one. Other real components carry its translates. Each component of the real group meets a finite subgroup coset in an equally spaced grid, if at all. In fact the intersection is a translate of the intersection of the finite subgroup with the identity circle. There are at most two real components.

#theorem(1,"Two grids",[
  Let $C subset.eq X_1 times X_2$ be an irreducible curve with both projections nonconstant and of degrees at most $d$. Unless its open part is a translate of a connected algebraic subgroup, for any cosets $A_i subset.eq G_(i) (RR)$ of finite subgroups of sizes at most $N$ we have
  $ card (C ∩ (A_1 times A_2)) <<_d log^(6) (2N). #eq(1) $
])

A constant projection on an irreducible curve gives a fiber, which is itself a translate when it meets the group. Reducible fixed-degree equations can be treated by summing over components. The phases of the $A_i$ are arbitrary. They need not be torsion.

In (1) and below the notation $<<_d$ means that the multiplicative constant depends only on the indicated bound. In particular no lower bound for the distance of an elliptic curve from singular moduli is assumed.

#pagebreak()
= 2. Passing to the normalization

Work on the normalization $S$ of $C$. Its genus is bounded in terms of $d$. To see this embed both models by bundles of degree three and use the Segre embedding. The curve has degree at most $6d$, so a generic plane projection and the plane genus bound suffice. The number of singular points of $C$ is likewise bounded, by the same projection or the genus formula.

If the curve is different from its complex conjugate, Bézout with the conjugate already gives (1). We henceforth take it to be real and discard its singular points. The normalization is then defined over the reals and each real nonsingular point lifts to a real point.

Let $alpha,beta$ be the pullbacks to $S$ of the two invariant differentials of §1, in that order. Their zero and pole divisors have degrees bounded in terms of $d$. Indeed invariant differentials on elliptic curves have no poles or zeros. In the torus case the poles are simple at the two ends of the model, with the pullback still having only simple poles. Use the degree of the canonical divisor for the zero count. Neither differential vanishes identically.

#labelt[Real arcs.] Remove finitely many points to obtain real arcs with both angles single valued in $(0,1)$, denoted by $x,y$. The number of arcs is bounded in terms of $d$. Cut at zeros and poles of the two forms and at the preimages of an angle cut on each component of the two models. Each component of the real locus of $S$ contains a cut point. Otherwise projection to the first model is a local diffeomorphism of a compact circle into an open arc, which is impossible.

Each remaining arc is a graph $y=f(x)$ with $0<f<1$. After constant shifts on the two axes the grid points have denominators dividing $m,n$ respectively with $m,n<=N$. We will never need uniform bounds for the shifts or for the two periods before normalization.

#pagebreak()
= 3. No polynomial relation in angles

#lemma(2,"A period test",[
  If $x,y$ satisfy a nontrivial polynomial identity with complex coefficients on an open subarc, $C$ is the closure of a group translate.
])

Take an irreducible polynomial vanishing on the subarc, giving an irreducible affine curve $B$ in the two additive coordinates. Continue the integrals of $alpha,beta$ along paths on $S$ avoiding the poles. The identity continues as well. After a loop the two integrals change by their periods.

There is a loop for which the first period is nonzero. A pole of $alpha$ is simple, giving the assertion by a small circle. If there are no poles, vanishing of all periods would give a single-valued holomorphic primitive on a compact Riemann surface, necessarily constant. The same loop may be taken to avoid the finitely many poles of $beta$.

Thus a nonzero translation takes a germ on $B$ back to $B$, hence preserves $B$ by irreducibility. The integer multiples of the translation vector are Zariski dense in its complex line. Therefore $B$ contains a line and equals it.

On an open subarc, then, the two additive coordinates vary affinely in one parameter. The map back to the product group is a translate of the complex exponential on a line in the Lie algebra. By analytic continuation the image of that entire line is contained in the open part of $C$. Its Zariski closure there is a translate of a connected algebraic subgroup. Indeed the closure of a subgroup is a subgroup, and the analytic image is connected. The closure has positive dimension and must be the whole irreducible curve in the group. #ending

The period argument is enough for the two-variable result. In §11 we will use a more general theorem when the lifted analytic sets have higher dimension.

#pagebreak()
= 4. Meromorphic Wronskians

Let $D>=1$ be an integer and list the $s=(D+1)(D+2)/2$ monomials $g_i=x^a y^b$ of total degree at most $D$, in order of increasing total degree. Resolve ties arbitrarily. Put
$ partial = d/(alpha), quad
  W_k=det(partial^(j-1) g_i)_(1<=i,j<=k), quad W_0=1. $
Here $partial$ means the derivation obtained by dividing the differential of a function by $alpha$. On a real arc this is differentiation in $x$.

#lemma(3,"Uniform zero counts",[
  Every $W_k$ is a nonzero meromorphic function on $S$, with $O_(d) (k^2)$ zeros counted with multiplicity.
])

Indeed for any prefix the analytic germs are linearly independent over $CC$ by Lemma 2. Hence their Wronskian does not vanish identically. For example one can eliminate Taylor coefficients to get distinct orders of vanishing. The leading coefficient of the Wronskian then has a nonzero Vandermonde factor in those orders.

Translation of either of $x,y$ by a constant gives a unitriangular change in each prefix, leaving its determinant unchanged. To evaluate at a given ordinary point translate both primitives to vanish there. Only their positive-order derivatives enter, besides constants. These are meromorphic and, for derivative order $j>=1$, their poles are bounded by $j A$ for one effective divisor $A$ of degree $O_(d) (1)$ independent of $j$. For $j=1$ the functions are $1,beta/alpha$. Each further derivative can increase a pole order only by one plus the order of a zero of $alpha$, and new poles can occur only at such zeros.

Consequently $W_k$ is single valued. The product rule bounds every term by the pole divisor $binom(k,2)A$, since derivative orders in the determinant sum to $binom(k,2)$. This proves the lemma. #ending

#pagebreak()
= 5. Zeros on many intervals at once

Let $I_1,dots,I_L$ be disjoint open subintervals of the real arcs of §2. Choose a different nonzero polynomial of total degree at most $D$ on each interval, with the choice arbitrary. Count its distinct zeros along the lifted graph over that interval.

#lemma(4,"A common charge for zeros",[
  The total of these counts is $O_(d) (s L+s^3)$.
])

To prove it, fix one interval, write its polynomial on the graph as $F=sum_(i=1)^m c_i g_i$ with $c_m!=0$, and put
$ R_k=W(g_1,dots,g_(k-1),F), quad 1<=k<=m, $
where $W$ denotes a Wronskian. Then $R_1=F$, $R_m=c_m W_m$ and the Wronskian determinant identity gives
$ (R_k/W_k)' = R_(k+1) W_(k-1)/W_k^2, quad k<m. #eq(2) $
Indeed the numerator after the quotient rule is the two-by-two minor identity for the last two functions and derivative orders in $R_(k+1)$. Differentiating a Wronskian differentiates only its highest-order column, as the others give repeated columns.

Write $Z$ for the zero count on the interval. Remove the zeros of $W_k$, apply Rolle’s theorem on the remaining components and restore the removed points. By (2),
$ Z(R_k)<=Z(R_(k+1))+Z(W_(k-1))+2 Z(W_k)+1. $
Use real coefficients here, which suffice for our application. For complex coefficients take a nonzero real or imaginary part first, an upper bound on the common zeros. The count on one interval is at most $s+4 sum_(k<=s) Z(W_k)$.

When these inequalities are added, the Wronskians are the same meromorphic functions on every interval. Lemma 3 thus contributes $O_(d) (s^3)$ in total, independently of $L$. #ending

#pagebreak()
= 6. Controlling all derivatives with few cuts

We will form the intervals of Lemma 4 by a determinant argument. First cut the real arcs at the zeros of
$ f^((m+1)), quad m=1,2,4,8,dots,2^ceil(log_2 s). $
The derivatives are meromorphic by §4, with $O_(d) (m+1)$ zeros. None vanishes identically since this would give a polynomial relation in $x,y$. The number of resulting intervals is $O_(d) (s)$.

#lemma(5,"Derivative bounds",[
  For a point $x$ at distance at least $rho$ from the ends of its interval and $1<=j<s$, with an absolute constant $C$,
  $ abs(f^((j))(x))/j! <= (C/rho)^j . #eq(3) $
])

Choose a power of two $m$ with $j<=m<2j$. The derivative of order $m$ is monotone. For any $z$ with $abs(z-x)<=rho/2$, take the order-$m$ finite difference with step $rho/(4m)$, going forward or backward on the side where that derivative keeps its sign and is at least as large in magnitude as at $z$. A zero at $z$ needs no estimate. The difference is bounded by $2^m$ since $abs(f)<=1$. Dividing by the step to power $m$ gives a derivative at some intermediate point. Thus
$ abs(f^((m))(z))/m! <= (8e/rho)^m. $

For $j<m$ the Taylor polynomial of degree $m-1$ about $x$ is bounded by two on $abs(z-x)<=rho/(16e)$ by the remainder estimate. After rescaling to $[-1,1]$ its coefficients are bounded by $C_0^m$ for an absolute $C_0$. Indeed its expansion in Chebyshev polynomials has coefficients at most four by cosine orthogonality, and the recurrence gives coefficient sum in absolute value at most $3^i$ in degree $i$. Rescale back and use $m<2j$. #ending

#pagebreak()
= 7. A determinant on a short interval

Take an interval of length $h$ all of whose points are at distance at least $rho$ from the cuts of §6. Evaluate all $s$ monomials at $s$ distinct grid points of the graph there and let $M$ be the resulting square matrix.

#lemma(6,"Small intervals",[
  For a sufficiently small absolute $c>0$, if
  $ h <= c rho N^(-8/(3(D+3))) , #eq(4) $
  then $det M=0$.
])

Shift the two angle coordinates to make the grid a subset of $m^(-1) ZZ times n^(-1) ZZ$ with $m,n<=N$. This does not change the determinant by §4. Clearing denominators by monomial gives, if nonzero,
$ abs(det M)>=N^(-R), quad
 R=sum_(a+b<=D)(a+b)=2D s/3. $

For the upper bound use the original angles. By (3) and the product rule, for a monomial $g$,
$ abs(g^((j)))/j! <=2^(j+D) (C/rho)^j, quad 0<=j<s, $
increasing $C$ to at least one. Indeed splitting $j$ derivatives between at most $D$ factors gives at most $2^(j+D)$ weak compositions.

Replace successive evaluation rows by divided differences on successive prefixes of the abscissae. This divides the determinant by the Vandermonde product, of magnitude at most $h^B$, $B=s(s-1)/2$. The mean value theorem for divided differences bounds each new entry by the corresponding derivative bound. Thus
$ abs(det M)<=s! 2^(D s) (2C h/rho)^B. $
Since $R/B=8/(3(D+3))$ and $(s! 2^(D s))^(1/B)$ is absolutely bounded, (4) makes the upper bound strictly smaller than $N^(-R)$. #ending

#pagebreak()
= 8. Proof of the two-grid bound

Take $D=ceil(log(2N))$. In each interval of §6 the points within distance $1/N$ of an end contribute $O(1)$, by the first grid spacing. Decompose the rest on each side of its midpoint according to dyadic ranges $[rho,2rho]$ of the distance from the nearer endpoint. There are $O(log(2N))$ ranges. Each has length at most $rho$.

The factor $N^(-8/(3(D+3)))$ is bounded below by an absolute positive constant. Thus a bounded number of subdivisions in every range suffice for (4). We have
$ L=O_(d) (s log(2N)) $
open intervals in all. Their endpoints cost $O(L+s)$ additional grid points since the arcs are graphs and the total number of cuts is controlled.

On each interval the matrix of all the evaluations has rank less than $s$ by Lemma 6, also when the number of grid points is below $s$. A nonzero real polynomial of degree at most $D$ therefore vanishes at those grid points. Apply Lemma 4, getting
$ O_(d) (s L+s^3)=O_(d) (log^(6) (2N)). $
This proves Theorem 1. #ending

#boxnote[
  #labelt[Where the exponent comes from.] Counting separately on each interval after all Wronskian cuts would cost an additional factor. Instead we charge each Wronskian zero a bounded number of times across the entire normalization. The other saving is the use of monotone derivatives only at dyadic orders in §6.
]

The theorem gives a concrete logarithmic exponent by a direct curve argument. In the next sections we give a different method which works for higher-dimensional loci. Its exponent will remain unspecified.

#pagebreak()
= 9. Grids in a fixed product

#theorem(7,"Outside the translates",[
  Fix the number of factors and an upper bound on the complexity of equations in projective models of §1. In each factor take a coset of a real finite subgroup of order at most $N$. Let $V$ be the locus in the product of the open groups given by these equations. The number of grid points of $V$ lying in *no* positive-dimensional translate of a connected complex algebraic subgroup contained in $V$ is
  $ O((log(2N))^C). #eq(5) $
  The constant and $C$ depend only on the indicated bounds.
])

For specificity one may use plane Weierstrass models and the standard compactified torus. Complexity bounds the number and degrees of polynomial equations in fixed affine charts. We allow all coefficients and initial phases to vary. Plane homogeneous equations on cubic curves are covered after a projectivity or the degree-three nodal parametrization.

The proof follows the strategy of #web(pz)[Pila and Zannier]. It needs two facts from the literature.

+ For a restricted sub-Pfaffian set of fixed format and degree, the number of rational points of height at most $N$ outside its algebraic part is bounded by a fixed polynomial in $log(2N)$. This is #web(bpdf)[Binyamini, Novikov and Zak, Theorem 1]. Its uniformity in the complexity is essential.
+ For an irreducible complex algebraic variety in the Lie algebra of a connected semiabelian variety, the Zariski closure of its exponential is an algebraic group translate. See #web(alw)[Peterzil and Starchenko, Theorem 1.3].

We describe the sets and the passage to positive-dimensional translates next. We need rational points of bounded height only in the angle coordinates, irrespective of the arithmetic nature of any plane coordinates.

#pagebreak()
= 10. Pfaffian coordinates on real arcs

Separate the real components, then translate each angle so that its grid consists of rationals with denominator dividing the number of grid points there. Work in a unit interval for that angle, with one endpoint omitted. Each grid point has height at most $N$ in this coordinate.

Put an elliptic curve in real Weierstrass form $v^2=P(u)$, with $P$ monic cubic and separable. Separate the real roots and the point at infinity. On each other real arc of fixed sign of $v$, the angle $z$ has, up to scale and direction, derivative $P(u)^(-1/2)$. This follows from the invariant differential. Cut once more where the translated angle wraps. The two functions
$ w=P(u)^(-1/2), quad z $
form a Pfaffian chain, since
$ w'=-P'(u)w^3/2, quad z'=c w $
for a real constant $c$. The point coordinates are algebraic in the parameters, with $v=plus.minus P(u)w$.

On the real torus circle use a stereographic coordinate $u$. Its point coordinates are rational, and the same description works with $w=1/(1+u^2)$, $w'=-2u w^2$. The omitted point is handled separately.

On each product of arcs restrict each $u$ to a closed interval inside its domain containing all the finitely many relevant grid coordinates on the arc. Intervals without grid points may be ignored. Treat isolated endpoints as constants with their own angle. The number of cases is bounded independently of $N$. After affine rescaling the restricted chains are analytic on neighborhoods of unit boxes. The format and degrees are bounded irrespective of the sizes of the coefficients or of the neighborhoods.

Impose the given algebraic equations and project to the angle variables. These are restricted sub-Pfaffian sets of bounded format and degree. The coordinates $u$ have been used as auxiliary variables, so no closure assertion about compositional inverses of Pfaffian functions is needed.

#pagebreak()
= 11. From an arc to a group translate

The algebraic part of a definable set here is the union of its connected semialgebraic subsets of positive dimension. By the counting theorem of §9, all but $O((log(2N))^C)$ of the rational angle tuples in question lie in this part.

Fix such a tuple. There is a nonconstant real semialgebraic analytic arc in the set approaching it. Indeed a point of a connected semialgebraic set of positive dimension is not isolated. Apply semialgebraic curve selection and shorten the arc to have analytic coordinate functions in its interior. Their complex germs are algebraic in the arc parameter. In particular the complex Zariski closure of an open subarc is an irreducible algebraic curve. Equivalently, one can take the component carrying the germ and use the analytic identity principle along the arc.

On each product of angle charts the map back to the group is the restriction of a translate of the complex group exponential composed with an invertible complex linear map. The linear map scales each coordinate by its nonzero period, allowing a choice of sign. The component and angular shifts contribute the translation. A coordinate kept constant in §10 can be included in this same description.

By analytic continuation the image of the complex algebraic curve lies in $V$. More precisely, pull back the algebraic locus to the normalization of the curve by this holomorphic map. The preimage is analytic and contains an arc, so is the whole connected normalization. Now apply the geometric Ax–Lindemann–Weierstrass theorem in §9 to the linearly transformed curve. The Zariski closure of its image is a translate of an algebraic subgroup. It is irreducible and positive dimensional, since the exponential is locally invertible. It lies in $V$ and contains the original grid point by continuity.

Summing the transcendental-part bound over the bounded number of products proves Theorem 7. #ending

#pagebreak()
= 12. Three distinct plane cubics

Let $E_i$ be three pairwise distinct smooth or acnodal plane cubics, and let $A_i$ be real finite subgroup cosets in their smooth groups, of orders $a_i<=N$. We count ordered collinear triples with one point from each set in the specified order. All three points must be distinct.

#theorem(8,"A common-divisor estimate",[
  The number of such triples is at most
  $ 198^2 sum_(i<j) gcd(a_i,a_j) + O((log(2N))^C) #eq(6) $
  for an absolute $C$ and implied constant. If every curve translate in the collinearity locus contributing to the count has three nonconstant projections, the first term can be replaced by
  $ 198^3 gcd(a_1,a_2,a_3). $
])

No restriction on collinearities within the union is imposed. The initial phases can again be arbitrary. The sum in (6) accommodates families with a fixed center on one of the curves.

Write $X_i$ for the smooth projective models. On their product consider the divisor $D$ of the collinearity determinant. Each set of plane coordinates comes from sections of degree three. Its line bundle is therefore numerically
$ cal(L) equiv 3D_1+3D_2+3D_3, $
where $D_i$ is a fiber over one point of $X_i$. Points corresponding to nodes are outside our counts, but we work on the complete models when intersecting divisors.

We first verify that this surface satisfies the hypotheses of the derivative argument of #web(logic+"#page=5")[An explicit bound for mixed triples, §§4–7]. That argument was given there for the residual divisor when the first two cubics coincide.

#pagebreak()
= 13. Irreducibility and translation stabilizer

Choose a generic point $P$ of the first cubic. Projection to its pencil gives degree-three maps from $X_2,X_3$ to a projective line. Their fiber product is the fiber of $D$ over $P$. It is generically reduced by separability. Both projections from the fiber product are finite of degree three.

If reducible, one component has degree one over $X_2$. It gives a rational map from $X_2$ to $X_3$ extending on the smooth models. Comparing degrees with the pencil maps shows that it is an isomorphism identifying those maps. Their branch values must then coincide.

This cannot happen for generic $P$. The two plane curves have only finitely many common tangent lines, by duality and Bézout. A tangent at a branch of a node also belongs to the dual curve. The degree-three pencil maps have branch values by Riemann–Hurwitz. A common branch value would give a common tangent through $P$, and the first cubic is contained in no finite union of lines.

Thus the general fiber is irreducible and generically reduced. No component is contained over one point of $X_1$, since that would put the point of the first cubic on all lines joining the second and third cubics. This proves irreducibility and multiplicity one for $D$.

Suppose translation by $(u_1,u_2,u_3)$ preserves $D$ on the group. With two coordinates generic the three values of the last coordinate are the intersections with the joining line, and their sum is zero for a flex origin. Translation maps these three points onto the corresponding fiber over the translated pair. Thus $3u_3=0$. Repeating in each coordinate shows that the stabilizer is finite.

In particular no two-dimensional translate lies on the surface, since it would be the whole surface on the group and would give a positive-dimensional stabilizer.

#pagebreak()
= 14. Containing the curves in a divisor

Write $d_(i) (Z)$ for the degree of the $i$th projection on the closure of a group translate curve $Z$, with zero for a constant map. We have
$ sum_Z d_(i) (Z) <=198 quad (1<=i<=3), #eq(7) $
where the sum is over all such curves in the open part of $D$.

Here is the argument, with the change in the intersection calculation made explicit. Apply #web(logic+"#page=5")[the third-derivative test] to the irreducible surface of §13. The invariant vector fields of the three factors extend to the smooth projective models. The resultant of the first, second and third directional derivatives of a local equation gives a section of $cal(L)^(⊗11)$ on $D$. It vanishes on all the translates. It is nonzero by the finite stabilizer.

For the last assertion, the argument in §§6–7 of the cited paper works for this surface verbatim. An identically vanishing test gives a local straight ruling in logarithmic coordinates, hence a positive-dimensional translate through every point of an open patch. Each such translate is preserved by a torsion element outside the finite stabilizer. The countably many resulting proper intersections cannot cover the patch.

The closure of each distinct translate is a component of the divisor cut out by this nonzero section. Every curve has nonnegative degree against $D_i$. Hence
$ sum_Z d_(i) (Z) <=11 cal(L)^2 dot D_i=11 dot 2 dot 3 dot 3=198 . $
In particular the sum is finite. Unlike the case of two equal cubics, no diagonal was removed here. This accounts for the change in the numerical bound.

The use of torsion elements in the stabilizer argument is only the elementary existence of elements of arbitrarily high order in a positive-dimensional connected semiabelian variety. It imposes no torsion requirement on the individual grid points.

#pagebreak()
= 15. Counting three-grid intersections

Each contributing curve has at least two nonconstant projections. If two fixed points are distinct their joining line has only finitely many intersections with the remaining cubic. If they coincide, the curve contributes no triples of distinct points.

For such a curve $Z$, the intersection with the three cosets, if nonempty, is a translate of a finite subgroup $H$ of its underlying one-dimensional group. For each nonconstant projection we have
$ card H divides a_i d_(i) (Z). #eq(8) $
Indeed the kernel in $H$ has order dividing the full kernel size $d_(i) (Z)$, and the image is in a group of order $a_i$. A nonconstant projection of connected one-dimensional algebraic groups is a surjective homomorphism with finite kernel. All fibers in the open group have the same size, since the maps are separable.

Choosing two nonconstant projections $i,j$, (8) gives
$ card H<=d_(i) (Z)d_(j) (Z) gcd(a_i,a_j) . $
Sum first for each choice of pair and apply (7), using that the sum of products is bounded by the product of sums. When all three projections vary, use instead
$ card H<=d_(1) (Z)d_(2) (Z)d_(3) (Z) gcd(a_1,a_2,a_3). $
For example the right side is a multiple of $card H$ by three applications of (8) and the integer linear combination identity for gcd.

By Theorem 7 the points off all translates contribute $O((log(2N))^C)$. The preceding bounds therefore prove Theorem 8. #ending

#boxnote[
  #labelt[Why shifts were allowed.] The estimates hold for arbitrary cosets, so we may change the phase of a grid even by a point of infinite order. In the applications below the additional condition of closure under the chord rule will be used to count completions.
]

#pagebreak()
= 16. Two on one cubic

Let two distinct cubics $E,F$ of the indicated types have cosets of orders $a,b<=N$, and put $g=gcd(a,b)$. Count ordered triples $P,Q,W$ with $P,Q$ from the first coset distinct and $W$ from the second coset off $E$. There are at most
$ min(88 b,176 g)+O((log(2N))^C) #eq(9) $
such collinear triples.

Here are the changes in the proof of #web(logic+"#page=10")[An explicit bound for mixed triples, §§9–11]. Use the residual surface after removing the diagonal $P=Q$. Its equation has uniformly bounded complexity. For the purpose of applying Theorem 7 we can even keep the diagonal and use the original determinant. Any translate through a point with $P!=Q$ lies in the residual surface, since it is irreducible. Thus Theorem 7 bounds the remainder. The degree sums of §8 in that paper hold independently of this count.

A curve translate with $W$ fixed off $E$ contributes no real distinct pair on a real graph, by the degree-three projection argument recalled in §17. Nonreal translates cost $O(1)$ each by intersecting with their conjugates. Only boundedly many occur, of bounded degree, by those degree sums.

For the remaining real translates with varying $W$, recall the key estimate. On the identity circle of the source the two homomorphisms to the group of $E$ are integer multiples of a common map obtained as an integer combination of them. These identities extend by Zariski density. The common kernel has order at most two. Indeed it gives that many distinct third points on the same line, and three of them would have sum zero, forcing $3W=0$ for varying $W$.

Consequently (8) applied to the common map and the third projection bounds each intersection by $min(b,2g)d_3$. The sum of $d_3$ is at most 88. This gives (9).

#pagebreak()
= 17. Pairs on a pencil

For a fixed center $w$, collinear pairs on two cosets satisfy an equality of projections to its pencil. The projections on the smooth models have degrees three, two or one, according as the center is off the curve, smooth on it or a node. Remove base points. The resulting correspondence has bounded bidegree, so by Theorem 1 the pairs off the translate curves number $O(log^(6) (2N))$.

We recall the geometric facts in #web(logic+"#page=13")[An explicit bound, §§12–13]. A projection cannot be invariant under a nonidentity group translation. In degree one this is clear. Otherwise a translation quotient of an elliptic curve followed by a map to the line would give degree at least four. A torus quotient would force different values at the two ends of the model, which both project from the node image to the same pencil value when the center is off the node.

The kernel argument therefore makes each translate the graph of an isomorphism up to translation. The two projection degrees agree. Nonreal graphs contribute only a bounded number of real pairs by Bézout. For the same cubic with center off it, a real graph gives only the diagonal. Indeed a nonidentity deck map would have order three. Its group automorphism part is the identity since it acts on the real tangent by a real cube root of unity. This would give a forbidden translation.

For different cubics there are at most two graphs at each of at most nine common centers. Centers outside both cubics give at most six real graphs in total. Indeed each such graph comes from a real projective equivalence identifying the pencils and determines its center. See the cited §13 for the plane bundle and nodal arguments. Each graph accounts for at most $g$ grid pairs by (8).

This proves a uniform pair estimate even in the presence of arbitrary real phase shifts.

#pagebreak()
= 18. An improvement at line cap three

Let $Z_E,Z_F$ be finite subgroup cosets of orders $a,b<=N$, closed under third intersection, and let $P$ be a set of at most $N$ planar marks with no four collinear. Write
$ A=P ∩ Z_E, quad B=P ∩ Z_F, quad g=gcd(a,b), $
$ h=a-card A, quad j=b-card B, quad r=card(P without (A ∪ B)). $
Write $U$ for the number of ordered collinear triples of distinct marks internal to neither $A$ nor $B$.

#theorem(9,"Only curves are needed",[
  Uniformly in these parameters,
  $ U << N+(h+j+r) log^(6) (2N)+r^2. #eq(10) $
  When $h,j,r$ are bounded, with constants allowed to depend on their bound, we have
  $ U << g+log^(6) (2N). #eq(11) $
  Both estimates follow from the two-grid theorem. Neither uses the higher-dimensional counting theorem.
])

With at least two outsiders, counting the pair of outsiders costs $O(r^2)$ by the line cap. For one outsider and two marks on one side, closure rules out a center on that curve. A singular center would contradict Bézout. For centers off the curve use §17. With one mark from each side use §17 again, allowing $O(g)$ for the bounded total number of graphs. Thus outsiders cost
$ O(r^2+r log^(6) (2N)+g). $

For the remaining triples take $P_1,P_2 in A$ and $W in B without A$, or exchange the curves. The point $W$ lies off $E$. Otherwise closure or the singular intersection bound gives a contradiction. The formal completion of $P_1,P_2$ on $E$ belongs to $Z_E$.

#pagebreak()
= 19. Holes and tangents

If the formal completion is distinct from the two points, it must be a hole of the first coset since otherwise we would have four marks on the line. Use that hole as center and count $P_1,W$ by §17. For every choice, $P_2$ is determined. A center on $E$ with a graph must be common to both curves. These graphs cost $O(g)$ in total, so all hole cases on the two sides cost
$ O(g+(h+j) log^(6) (2N)). $

The only remaining possibility is a tangent at one of the two marked points. There are $O(N)$ choices trivially since every such tangent meets the opposite cubic in at most three points. This proves (10).

For (11), the tangent determination is an equation in a contact point and the point on the opposite curve. Its bidegrees are at most six and three, from the gradient dotted with a point. Both projections on a component are nonconstant. With a fixed contact point use the line intersection bound. With a fixed opposite point use the polar conic, which is nonzero since the cubic is irreducible in characteristic zero.

Theorem 1 bounds the nontranslate contribution by $O(log^(6) (2N))$. On each translate the two projection degrees are bounded, and the same two divisibilities as in (8) give $O(g)$ points. This proves (11). #ending

#boxnote[
  #labelt[Linear coefficients.] When $g$ is comparable to $N$, retaining the actual translates gives the finer constants in #web(cap)[The rational lower bound at cap three]. All contributions from the remaining points are $o(N)$ for bounded edits, which is the precision needed there. We justify bounded edits next.
]

#pagebreak()
= 20. Recovering boundedly many edits

Let $1/2<x<1$, $y=1-x$, $delta=x^2+y^2$ and let $P$ have $n$ points, at least $delta n^2$ rich ordered pairs and largest cubic size at most $x n+O(1)$. Choose one completion per rich ordered pair. By #web(uniform+"#page=6")[Nine shared points, §§5–7] we may pass to subsequences and use the cosets of §18 with
$ m=card A=x n+o(n), quad l=card B=y n+o(n), $
$ s=card(A ∩ B)<=9, quad h+j+r=o(n). $
This step uses the #web(repo+"pull/286368")[qualitative Lean proof] and the elementary near-closure argument of #web(nt+"#page=49")[Thrubwell, §14]. It works for rational as well as irrational fractions. It precedes the uniformity input in that paper.

Put $d=m-x n$, so that $l=y n+s-r-d$. The positive part of $d$ is bounded above. In $A$ a missing completion prevents at least $a-2h$ ordered pairs from beginning an internal triple. Indeed the completion prescribes the second point given the first, and each deleted point rules out at most two of the $a$ choices. Different completions use disjoint pairs. Consequently
$ delta n^2<=m^2+l^2-h(a-2h)-j(b-2j)+U. $
Use (10) with $N=2n$. If $T=h+j+r+abs(d)$, the right side is at most
$ delta n^2+O(n)-c n T+O(T^2+T log^(6) (2n)) $
for a constant $c>0$ depending on $x$. Indeed the first-order losses in $r,h,j$ and the negative part of $d$ have coefficients $2y,x,y,2(x-y)$ respectively. Since $T=o(n)$ this forces $T=O(1)$.

This argument used the line cap of three for (10). Section 22 gives a version at all fixed caps.

#pagebreak()
= 21. Consequences for the rational formula

In the two-factor equations of #web(cap+"#page=5")[Cap three, §§4–5], replace the uniform torsion cover by Theorem 1 applied to every nontranslate component. The number of components and their projection degrees are bounded by the fixed degrees of the equations. Nonreal translates cost a bounded amount by Bézout. All remaining translates are actual curve components. The arguments of §§6–17 there already treat graphs of algebraic homomorphisms up to arbitrary translation, including the moving tangent case.

With the bounded edits from §20, the following statements result.

+ If $g=o(n)$, then $U=o(n)$ by (11). In particular this holds on the nonproportional subsequences used in #web(ref+"#page=9")[Rational lower limits, §8].
+ If $a=p g$, $b=q g$ for fixed coprime $p>q$, then $g$ is comparable to $n$. The extra $O(log^(6) (2n))$ remainder divided by $g$ tends to zero. Thus every one of the limiting projection inequalities in #web(cap+"#page=18")[Cap three, §§17–20] still holds, including those after the final case splits.

The cap-three lower theorem and the sharper #web(ref)[rational formula] therefore follow with this replacement. The uniformity of the constants in Theorem 1 is what permits the cubic groups to vary with $n$. Upper constructions, including the argument using relative Manin–Mumford and the finite-field tests of #web("Rigid-grids.pdf")[Nine intersections and the last tie], are unchanged.

#labelt[Scope.] This gives a route to the rational formula without the recent uniform Mordell–Lang preprint and without the higher-dimensional counting argument. It does not remove every arithmetic input to the constructions. The Lean proof of #web("RationalLimit.lean")[the arithmetic implication] has exactly the same hypotheses as before.

#pagebreak()
= 22. General fixed line cap

Now allow at most $k$ points per line, $k>=3$ fixed. The same setup of two cosets gives
$ U<=1200 g+O_(k) ((log(2N))^C+r log^(6) (2N)+r^2) . #eq(12) $
Indeed for triples with no outsiders, take two marks on one cubic and the third mark off it. This orientation exists by closure and Bézout. Allow three positions of the singleton, and either choice of cubic for the pair. Equation (9) gives $6 dot 176g$ plus its logarithmic error.

The contribution with precisely one outsider and one mark on each side is at most $6 dot 24g+O(r log^(6) (2N))$, by §17. With the two marks on one side only the logarithmic error is needed. Two or more outsiders cost $O_(k) (r^2)$ as before. This proves (12).

Since $g<=N$, the argument of §20 now works at each fixed cap. The lower bound on the number of ordered triples follows from choosing one completion per rich ordered pair. For a prescribed family of at least $delta n^2$ selected ordered triples one can simply use their number. Hence the same bounded modification statement follows in both settings.

#labelt[Bounding only the triple maximum.] The argument still works if just the largest square root of the number of selected triples captured by an irreducible cubic is bounded by $x n+O(1)$. For $d>0$ use this squared bound instead of the internal count on $A$. The second term $l^2$ then gives a loss $2y n(r+d)$ up to quadratic errors and $O(n)$. To retain the hole terms as well, take a small positive convex weight $lambda<y/x$ on the old upper bound for $A$ and the remaining weight on the new bound. The coefficient $2(y-lambda x)$ stays positive. For $d<=0$ §20 is unchanged.

#pagebreak()
= 23. Which conclusions survive?

For bounded edits the remainder in (12) is $o(n)$. Thus the linear inequalities in #web("Rounding.pdf")[Integer rounding] and #web(logic)[An explicit bound] are unchanged. In particular the eventual rational rounding result for $t>1200$ or $H>=5$ at caps four and above, the irrational lower limit in #web(uniform)[Nine shared points] and the density-one assertions in #web("Gap-law.pdf")[The distribution of the line-cap gap] have this alternative input.

For the irrational lower limit, $g=o(n)$ since the ratio of the two orders tends to an irrational number. Equality in the linear comparison still forces all nine common points and no edits. For the rational rounding inequality, when the orders are proportional the coefficient $1200$ has not changed. Otherwise $g$ is bounded, so the entire term is $o(n)$ and integrality at fixed denominator suffices.

#labelt[Several large groups.] The same replacement also works for the mixed-triple estimate in #web(cnt+"#page=13")[Second-order bounds, §12]. There are a bounded number of groups. Three good points from three different groups contribute $O(n)$ by Theorem 8, since each gcd is $O(n)$. With two from a common group use (9), since the good groups exclude intersections with other cubics. With two good points and one exceptional point apply §17. Projection from a point on the very same cubic can contribute only at one of the removed intersections, by closure. With $b=o(n)$ exceptional points the total bound is
$ O_(k) (n+b log^(6) (2n)+b^2), $
with constants also depending on the number of groups. As in that proof, violating the whole-line condition also gives one of these triples and costs a bounded factor. This suffices for the bounded-error argument there.

These replacements use published counting results. They require no result on uniform boundedness of torsion of unbounded order.

#pagebreak()
= 24. Rates and the limits of the method

Here are two quantitative comparisons with #web("Gap-law.pdf")[The distribution of the line-cap gap]. Suppose $x$ is badly approximable, meaning $abs(x-p/t)>=c/t^2$ for a fixed positive $c$ and all rational numbers $p/t$, $t>0$.

#labelt[Cap four or higher.] The $O(N^(1/3))$ upper bound on the number of exceptional sizes up to $N$ in §15 there remains valid. To check this, consider a block $Y<=n<2Y$ with full cosets and nine common marks, as in that proof. By (12) the error on its right side in (10) is now $O((g+log^(C) (2Y))/Y)$, where $g$ is the common divisor. When $g>=log^(C) (2Y)$ this is the same bound up to a constant. For the remaining $g$, the fractional part of $x n+D$ must lie within $O(log^(C) (2Y)/Y)$ of zero. The spacing $c/Y$ gives $O(log^(C) (2Y))$ possible sizes in total for this small-$g$ case. This is absorbed in $O(Y^(1/3))$.

#labelt[Cap three.] In the range of the gap rule, the proof in §§7–9 of that note rules out a translate component in the tangent equation for two cubics with nine common smooth marks. Applying Theorem 1 here gives $O(log^(6) (2Y))$ instead of $O(1)$ for those mixed incidences. With all intersections shared, any hole is off the other cubic. Its projection pair has unequal degrees, hence no translate component either. The same spacing argument gives an $O(log^(7) (2N))$ upper bound on exceptional sizes, while the logarithmic lower bound there is unchanged.

#boxnote[
  #labelt[Distinction.] The sharper logarithmic upper bound in that note, its bounded remainder in the selected count, and the constant remainder in the torsion-cover argument of #web(logic)[An explicit bound] use additional uniformity. This paper does not deduce those stronger remainders from polylogarithmic counting.
]

#pagebreak()
= 25. Sources and dependencies

#labelt[Direct curve method.] The determinant method builds on E. Bombieri and J. Pila, #web("https://people.maths.ox.ac.uk/pila/Ovals.pdf")[_The number of integral points on arcs and ovals_]. The Wronskian estimates in §§3–8 use the meromorphic pullbacks of the two invariant differentials. No general theorem about counting rational or torsion points is used for Theorem 1.

#labelt[Counting in a product.]

+ J. Pila and A. Wilkie, #web(pw)[_The rational points of a definable set_, Theorem 1.10]. This is the general definable-family counting result. We use the stronger Pfaffian version below.
+ J. Pila and U. Zannier, #web(pz)[_Rational points in periodic analytic sets and the Manin–Mumford conjecture_]. See also #web(jones)[G. Binyamini, G. Jones, H. Schmidt and M. Thomas] for effective counting and applications.
+ G. Binyamini, D. Novikov and B. Zak, #web(bny)[_Wilkie’s conjecture for Pfaffian structures_], Annals of Mathematics 199 (2024), 795–821. See #web(bpdf)[Theorem 1 in the authors’ version]. The constants depend only on complexity. The exhaustion by compact intervals in §10 uses this point.
+ Y. Peterzil and S. Starchenko, #web(alw)[_A note on o-minimal flows and the Ax–Lindemann–Weierstrass theorem for semi-abelian varieties over the complex numbers_], Enseignement Mathématique 63 (2017), 251–261, Theorem 1.3.

#labelt[Orchard application.] The earlier arguments in this series include #web(hly)[Han, Luo and Yu, Theorem 1.1] as an external preprint input. Sections 18–24 specify the replacement and its limits. For the background to the stability and projection arguments see #web(nt+"#page=48")[N. Thrubwell, §14 and Appendix A]. The qualitative Lean proof is by #web(repo+"pull/286368")[\@CongressionalInsights]. Only the statements in the corresponding Lean files have been kernel verified. Theorems 1, 7, 8 and 9 here are written proofs.
