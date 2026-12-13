#set document(title:"Quadratic identities and strip averages in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[STRIP AVERAGES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let lin="https://doi.org/10.1007/s002220100162"
#let erg="https://www.mat.univie.ac.at/~kschmidt/Publications/decomposition.pdf#page=3"
#let source="LiftedChords.lean"
#let vol="Local-witness.pdf"
#format[Quadratic identities and strip averages in the inverse orchard problem]
#v(6pt)
#text(fill:muted,size:11pt)[A rigidity argument for stationary arrangements · 13 December 2026]
#v(10pt)

A marked triple of concurrent lines gives three pairs of coefficients $(s,u)$ satisfying one affine relation. Here $s$ is slope and $u$ intercept. Suppose two more line labels $b,h$ obey the same interpolation rule. If $2s b+s^2 h$ also obeys it, one of two things happens on each triple. Either $h$ is constant there or any two labels determine the third by a fixed rational operation.

#boxnote[
  #labelt[Why this matters.] The second alternative, if frequent in a local limit, forces a cubic in the original finite point set by a theorem on arbitrary auxiliary labels. The first alternative gives precisely the scalar differential identities of an infinitesimal projectivity.
]

This note develops the rigidity part of #web(nt)[Nempnett Thrubwell’s proposed solution] to Green 69. We follow the strategy of §§7–9 there, including the projective lift and the normalization of a tangent. We give a proof using a basis of all bounded solutions, a direct comparison of products of strip averages with their smoothings, and the rational calculation above. One scalar differential equation suffices.

The result here is the passage from a stationary obstruction to a realization over a fixed number field. The initial geometric limit and the final arithmetic contradiction are separate steps. #web(source)[LiftedChords.lean] verifies the finite four-label theorem and its algebraic implications. The analytic passage is a written proof.

#pagebreak()
= 1. Statement

Consider a stationary ergodic random arrangement of distinct lines in the real plane. A site is a marked point assigned a triple of concurrent lines, one in each of three disjoint families. Additional lines may pass through it. Suppose the following conditions hold almost surely.

+ Each compact disk meets finitely many lines, with finite expectation. Sites have a fixed positive minimum separation and positive intensity.
+ The three families have slopes in three disjoint compact real intervals. Write $y=s_i x+u_i$ for line $i$.
+ The exclusion in Section 2 holds for the marked incidences. This last condition is inherited from finite drawings after erasure.

#theorem(1,"Stationary rigidity",[
  One can retain a stationary ergodic system with positive site intensity, allowing an extension of the probability space, and give each remaining line a bounded vector
  $ w_i=(1,s_i,w_(i,2),dots,w_(i,m-1))^top $
  unchanged by translation. The projective points $[w_i:u_i]$ are distinct, span their space and are collinear at each marked triple. Every infinitesimal motion preserving these collinearities is induced by a single projectivity to first order.

  A measurable projective change gives all these points coordinates in a fixed real number field $K$. Translating the origin acts on the unnormalized vectors $(w_i,u_i)$ by a common shear.
])

All lines in the retained system will have a fixed positive lower bound on their site rates per unit length. The shear replaces $u_i$ by $u_i+s_i a-b$ on moving the origin to $(a,b)$. Its entries depend only on the translation, even when the higher coordinates of $w$ are present.

The conclusion of Theorem 1 imposes no meaning on the higher coordinates in the original finite realization. That freedom is useful for the next step.

#pagebreak()
= 2. A forbidden finite pattern

On a triple $(i,j,l)$ with distinct slopes write $Delta f=0$ if
$ (s_j-s_i)(f_l-f_i)=(s_l-s_i)(f_j-f_i). $
Equivalently $f_l=f_i+lambda(f_j-f_i)$ with $lambda=(s_l-s_i)/(s_j-s_i)$. A solution obeys this identity at every marked triple. In particular $1,s,u$ are solutions.

#labelt[Four-label pattern.] On a finite collection of marked triples allow *any* four real numbers $s_i,b_i,h_i,u_i$ per label. Require the pairs $(s_i,u_i)$ to be distinct. On each triple the three values of $s$ are distinct, and
$ Delta b=Delta h=Delta u=Delta(2s b+s^2 h)=0, quad h_j != h_i . $
The conditions are symmetric in the three roles because a nonconstant affine function on three distinct arguments has three distinct values.

#labelt[Exclusion.] For every positive integer $C$, there is an $M$ so that no disk of integer radius $r>=M$ contains a subsystem with at least $r^2/C$ sites on at most $C r$ distinct lines admitting such a pattern. We require this for all centers. An integer bound depending on the realization would suffice.

This is a property of the incidences alone. For a finite list of labelled triples the existence of the four-label pattern is an ordinary yes or no condition on a finite combinatorial type. All events used here are measurable. For a disk test involving equalities at the boundary, one can enlarge the radius by two, weaken the numerical constant and use rational centers. The absence of arbitrarily large examples at fixed density is unchanged.

Exclusion persists under deleting sites or lines, preserving the three labels of each retained site. Adding data to a line also preserves it.

#mapref("GreenChords.drawing   ·   GreenChords.success")

#pagebreak()
= 3. Rational recovery in four coordinates

Take one marked triple $(i,j,l)$ as in Section 2. Put
$ D=(s_j-s_i)(h_j-h_i), quad
  N=2(b_i-b_j)+2 s_i h_i-(s_i+s_j)h_j . $

#lemma(2,"Recovery",[
  For each coordinate $v$ of $(s,b,h,u)$ we have
  $ D(v_l-v_i)=N(v_j-v_i), quad D != 0 . $
])

Let $s(t)=s_i+t(s_j-s_i)$ and use the same convention for $b,h$. The polynomial
$ 2 s(t)b(t) + s(t)^2 h(t) $
agrees with its affine interpolant at $t=0,1,lambda$. The leading coefficient of their difference is $(s_j-s_i)^2(h_j-h_i)$. The quadratic coefficient is
$ (s_j-s_i) (2(b_j-b_i)+(s_j-s_i) h_i+2s_(i) (h_j-h_i)). $
The sum of the three roots gives $lambda D=N$. Multiplication by $v_j-v_i$ proves the formula. Exchanging $j,l$ gives the reverse formula since $h_l!=h_i$. #ending

#labelt[Consequence in the original plane.] Let $A$ be $n$ real points with at most $k$ on a line and $T$ any set of at least $n^2/C$ selected ordered collinear triples of distinct points. Suppose they admit the four-label pattern. For fixed $k,C$ and all sufficiently large $n$, a single irreducible cubic contains all three marks of at least $c n^2$ selected records.

Indeed at a fixed first mark every output coordinate is rational of degree at most three in the four input coordinates. The same holds in reverse. Apply the #web("Frames.pdf")[finite-dimensional label theorem] with one piece, a linear equation in each output coordinate and input degree three. Its conclusion concerns the points of $A$ irrespective of the four auxiliary labels.

#mapref("GreenChords.chord_identity   ·   GreenChords.four_capture")

#pagebreak()
= 4. Passing the exclusion to a limit

Suppose every finite list of sites of a sample in a disk of radius $r$ can be copied into a window of lattice radius at most $L(r+1)$ in some finite diagram surviving the #web(vol)[erasure theorem]. Here $L$ is fixed, the line cap and erasure cutoff are fixed, and the incidence names are identified injectively. No convergence of any of the four labels under those copies is required.

A violation of exclusion then transfers the four numbers on each name *verbatim*. For arbitrarily large integer $r$ choose a window with the list of violating sites and use integer radius $m=ceil(L(r+1))$ there, increasing $L$ to at least one if necessary. There are at most $C m$ participating names and at least $m^2/(9 L^2 C)$ records. Section 3 on these names contradicts the uniform single-window exclusion of #web(vol)[Local witness, §9]. In Lean this entire finite implication is #lean("clear_no_drawing").

#labelt[Counting an actual defect.] Consider any fixed choice of stationary solutions $b,h$ in the line process such that $2s b+s^2 h$ is a solution. If the event that some marked triple has nonconstant $h$ has positive probability, these triples have positive intensity. To see this, cover the plane by countably many translates of a unit square. Positive probability of a site in one such square gives positive expected count there.

In an ergodic law with this choice of solutions, there are then $Omega(R^2)$ such triples in large centered disks of radius $R$. They use $O(R)$ labels by Section 5. Their actual slopes and intercepts distinguish the labels because the lines are distinct. These sites give a forbidden four-label pattern. Thus $h$ must be constant along every triple almost surely.

This argument needs ergodicity only on the decorated law in use. Section 10 explains how deterministic equations of the intensity measure can be tested using this argument.

#mapref("GreenChords.clear_few   ·   GreenChords.no_recurrence")

#pagebreak()
= 5. Spatial averages

Write $D_R$ for the closed disk of radius $R$ at zero and $D$ for the open unit disk. The length intensity of a family of lines is its expected total length in a unit square. This is finite by the mean count assumption. For any stationary decoration, let $nu$ denote the corresponding finite measure on the space of line parameters that stay fixed on translating the picture. The integral of a weight against $nu$ is the length intensity with that weight.

We use the pointwise ergodic theorem for translations in disks or rectangles, for instance #web(lin)[Lindenstrauss] applied to the dilates of a fixed disk or rectangle along the positive integers. These are tempered Følner sequences. In applications to positive measures, convolution with a nonnegative function of compact support of integral one gives the same limits by squeezing between slightly enlarged and shrunken sets. Rational boxes and finite approximation give vague convergence under rescaling. In particular these conclusions hold along *all* real radii tending to infinity, by local approximation on the rescaled plane or monotonicity for centered counts.

The same assertions apply to fixed stationary restrictions, invariant line decorations and measurable spatial tests, with integrability in each case. We will apply them simultaneously to countably many tests. The conclusions for continuous functions on compact parameter spaces follow from a countable dense set and the bound on total mass.

Consequently, in a typical ergodic realization sites of positive intensity have order $R^2$ in $D_R$. Only $O(R)$ lines meet that disk since each contributes length at least $R$ in $D_(2R)$.

For decomposition we can work in the space of locally finite counting measures on line and site parameters with decorations. Translations are continuous on the ambient spaces. Use #web(erg)[Greschonig and Schmidt, Theorem 1.4] for the rational translation subgroup with zero logarithmic cocycle. Invariance under this dense subgroup implies full invariance by continuity, and subgroup ergodicity suffices. Almost every component projects to any prescribed ergodic marginal by extremality.

#pagebreak()
= 6. A uniform lower rate

Root at an arclength element of a line. To define the probability law, integrate over all such elements in a unit square in the stationary law, move the element to the origin and retain the identity of its line. Normalize by total length intensity. A positive site intensity implies that the normalizing constant is positive.

Moving this root along the line by a fixed signed distance preserves its law. Indeed, integrating instead over a square of side $R$ and dividing by $R^2$ gives the same functional by translation invariance. Moving the element changes the integral of a bounded test only at the two ends of the segment, with expected absolute error $O(R)$ before division. Here the expected number of lines meeting the large square is $O(R)$ by the length bound.

Orient using increasing first coordinate. Count sites using the selected line on the next half-open unit segment. This bounded random variable has a two-sided Birkhoff limit for integer steps, its conditional expectation on the invariant sigma algebra. Uniform separation makes the endpoint error negligible for every real starting position and real length. Denote the rate by $lambda_i$. The rate exists on every line in almost every sample, since the defining property passes along the line and countably many squares cover the plane.

The integral of these rates against length intensity equals the incidence intensity. This follows by integrating the unit-segment count along the lines in a large square and comparing it to the count of incidences there. The expected boundary error is $O(R)$ by stationarity. The formula holds with any stationary subfamily of lines specified.

Choose $delta>0$ with $delta$ times total length intensity less than half the site intensity. Repeatedly delete lines of current rate below $delta$ and every site using such a line. The losses in site intensity sum to at most $delta$ times the original length intensity, by the formula for the disjoint families removed. At the countable intersection the rate on survivors is at least $delta$. Indeed the conditional expectations of the decreasing unit counts converge to the conditional expectation of their limit, all taken in the original rooted law. The surviving system is a factor of the original ergodic system.

#pagebreak()
= 7. A finite set determines all solutions

Write $J_R$ for the lines meeting $D_R$. A selected line $i in J_R$ has a nearest point to the origin. On that line consider the central segment of length $2a R$ about this point. Let $omega>0$ be a common lower bound for the acute angles between the families. Choose $a>0$ and $rho<1$ with $cos omega + a < rho$. Every partner at a site in the central segment belongs to $J_(rho R)$, by projection onto its unit normal.

Let $Gamma_R$ consist of the lines of $J_R$ having at least $kappa R$ sites in their central segments, where $0<kappa<a delta/2$. Almost surely
$ abs(J_R without Gamma_R)=o(R). #eqn(1) $

To check this, call a length element poor if any segment centered there of length at least $L$ has rate below $delta/2$. Rational lengths and a harmless open-end convention suffice for the tests. The length intensity of poor elements tends to zero as $L$ increases. A failed central segment has its middle half poor when $a R>=L$, by using segments of length $a R$. Apply the spatial theorem to poor length in an enlarged disk of fixed relative radius and then let $L$ increase. This proves (1).

Fix a sufficiently large $R_0$. Supply the values of a scalar solution on all of $J_(R_0)$. Increase the radius successively by the factor $1/rho$. To determine a target in $Gamma_R$, at most $o(R)$ earlier partners are unavailable by (1), since every member of $Gamma_(rho R)$ is already known. Each unavailable partner spoils at most one site on the target. At each remaining site the interpolation equation determines the target. In fact there are at least two such sites, which we will use again later.

Each fixed line eventually lies in $Gamma_R$ by its positive rate. Thus the space of solutions has finite dimension. This is the finite determination step of #web(nt+"#page=30")[Thrubwell, Lemma 7.1].

#pagebreak()
= 8. Choosing a stationary bounded basis

The indicator of a connected component of the incidence graph is a solution. There are finitely many components by Section 7. Choose one uniformly conditional on the picture. The choice is stationary and leaves positive expected site count, since every site has positive conditional probability of retention. Take an ergodic component with positive intensity. The rates have not changed. The argument of Section 7 applies on this connected system.

Write $E$ for the space of *all bounded* solutions in a sample. Its dimension $m$ is a finite invariant integer and thus constant almost surely. It contains $1$ and $s$, which are independent since the families have separated slopes. Put normalized Lebesgue measure on the closed unit ball of $E$ for the supremum norm. Conditional on the sample, draw $m-2$ independent points from this measure. Almost surely these complete $1,s$ to a basis. The law of this construction is stationary because the normalized volume of the ball is intrinsic under linear isometries.

For measurability, enumerate the lines by distance with ties broken by their coordinates. The unit ball is a compact subset of $[-1,1]^NN$ given by countably many closed linear constraints. Its projections onto any fixed finite list are decreasing intersections of the projections obtained using only the first finitely many constraints. The latter are compact polytopes measurable in the constraints, for example by finite linear elimination. Tests against closed rational boxes pass to the intersection by compactness.

The dimension is the largest number of coordinates with a projection of positive volume. Take the first such tuple of length $m$. Projection to it is injective on the ball by dimension. The inverse coordinate functions are measurable, by testing the joint projections with one extra coordinate against closed intervals. Uniform volume on the projected ball and this inverse give the claimed measurable law.

Take an ergodic component of the extension with the basis property and project to the line and site arrangement with the basis marks. Write $w_i$ for the column of the $m$ evaluations. The vectors are uniformly bounded. Every bounded scalar solution on the realized countable system is $w_i^top a$ for some unique vector $a$.

#pagebreak()
= 9. Normal data in a large disk

Keep this ergodic law for the rest of the proof. Let $nu$ be the length measure on $(s,w)$. The essential span of $w$ is all of $RR^m$. Otherwise a nonzero linear combination vanishes on a family of full length intensity, hence on every line almost surely, contrary to the basis property. Here and below a stationary family of length intensity zero is empty almost surely by integration on countably many squares.

Deleting any single slope from the measure still leaves full span. A linear combination vanishing off that slope vanishes also there by interpolation from the two other slopes at any incident site. Every line has sites.

Use signed normal coordinates
$ n_s=1/sqrt(1+s^2) (-s,1)^top, quad d_i=u_i/sqrt(1+s_i^2). $
The empirical measures satisfy, almost surely,
$ 1/R sum_i delta_(s_i,w_i,d_i/R) "  →  " nu(d s,d w) dif d #eqn(2) $
vaguely, with Lebesgue measure in the last coordinate. To see this, integrate a test of the three parameters against arclength with a continuous compactly supported weight of integral one in the rescaled tangential coordinate. For a line this produces $R$ times the test. For the whole picture divide by $R^2$ and apply the spatial averages of Section 5 with the normal and tangential coordinates as functions of rescaled position. A rotation in each slope gives (2).

Restriction to $abs(d_i)<=R$ has a null boundary in (2). Therefore the same limit on that range holds for $Gamma_R$ by (1).

#labelt[Separated pieces.] Choose finitely many disjoint compact slope intervals $I_1,dots,I_p$ at positive distances from one another with null endpoints such that even on omitting any one interval the remaining $w$ span in measure. For each slope, the Gram matrix integrating $w w^top$ outside a sufficiently small neighborhood is positive definite. Compactness gives a finite cover by such neighborhoods. Partition the slope range into short intervals subordinate to this cover using null endpoints, then shrink them slightly while retaining these finitely many strict positivity conditions.

#pagebreak()
= 10. The scalar identities

Let $e_0,e_1$ be coordinate vectors, so $w^top e_0=1$ and $w^top e_1=s$. For any fixed columns $A,B,C$ suppose
$ w^top (A+2s B+s^2 C)=0 #eqn(3) $
for $nu$-almost every $(s,w)$. Evaluating on a fresh sample of the law gives the identity simultaneously on all lines. Set $h=w^top C$ and $b=w^top B$. Both are solutions, as is $2s b+s^2 h=-w^top A$. Section 4 now shows that $h$ is constant along each triple. By connectivity it is a single constant $c$, deterministic by ergodicity.

On a triple parameterize $b$ as $b_0+b_1 s$. The quadratic $2s b+s^2 c$ agrees with an affine function at three distinct arguments. Thus $2 b_1+c=0$. Consequently $2b+s c$ is also constant along each triple, hence a single deterministic $d$. From the spanning property,
$ C=c e_0, quad 2B=d e_0-c e_1, quad A=-d e_1. #eqn(4) $

Likewise if $w^top (A+s B)=0$ almost everywhere, interpolation of $s w^top B$ along a triple makes $w^top B$ constant there. It follows that
$ B=c e_0, quad A= -c e_1 . #eqn(5) $

These are implications about the deterministic measure $nu$. There is no exceptional set of samples to control as the coefficients subsequently vary.

Compared with #web(nt+"#page=34")[Thrubwell, Proposition 8.2], equation (3) alone suffices under the exclusion in Section 2. In particular we need neither an eigenvalue restriction nor a decomposition of $nu$ into pieces of different transcendence degrees.

#mapref("GreenChords.scalar_linear   ·   GreenChords.scalar_quadratic")

#pagebreak()
= 11. Compatibility and projective fields

Let $F$ be a smooth $RR^m$-valued function of $(x,y)$ and write $D_s=partial_x+s partial_y$. If $w^top D_s^2 F=0$ in the sense of (3) at each point, its Hessian has form (4). In fact the two first derivatives of this identity imply that every third derivative is zero.

To check the last assertion at a point put
$ (J,B,H,L)=(F_(x x x),F_(x x y),F_(x y y),F_(y y y)). $
Applying (4) twice gives
$ H=c e_0, quad 2 B=d e_0-c e_1, quad J=-d e_1, $
$ L=a e_0, quad 2 H=b e_0-a e_1, quad B=-b e_1. $
Comparison gives $a=d=0$, $b=2c$ and $2b=c$, hence all are zero. With the first-order identity (5) in place of (4), a Hessian vanishes by comparing its mixed derivative in the same way.

Thus on a disk the two spaces of fields are
$ cal(P)_1 = setof(A+(y e_0-x e_1)c), $
$ cal(P)_2 = setof(A+x B+y C+(y e_0-x e_1)(a x+b y)), #eqn(6) $
where all displayed coefficients are constant. The sets are taken over all columns and scalars of the indicated kinds.

#labelt[Approximate equations.] In a fixed finite-dimensional space the distance to the kernel of a linear map is bounded by a constant times the norm of its image, by compactness of the unit sphere in the orthogonal complement. Thus if the first- or second-order identity and its first derivatives tend uniformly to zero in $L^(2) (nu)$, then the next derivatives of $F$ tend uniformly to zero. Taylor expansion about the center, projecting the top coefficient onto (5) or (4), gives uniform approximation by the corresponding space in (6) on a fixed closed disk.

#mapref("GreenChords.first_compat   ·   GreenChords.second_compat")

#pagebreak()
= 12. The comparison to prove

Fix a realization with (1), (2) and the spatial averages used below. Let $R$ tend to infinity through any sequence and rescale space by $1/R$, writing $t=(x,y)$ for rescaled position. Give each $i in Gamma_R$ a function
$ v_(i) (t)=a_i+b_i x $
with uniformly bounded coefficients, allowed to depend on $R$. Take $j=1$ for constant functions and $j=2$ for affine functions.

Suppose that, off a set of $o(R)$ exceptional lines, the interpolation defect at sites is $o(1)$ uniformly on compact subdisks. More precisely, require this at every marked triple wholly in the remaining part of $Gamma_R$ and evaluate all three functions at its rescaled site. One may increase the exceptional set separately for each fixed subdisk.

#theorem(3,"Fitting the chords",[
  For any fixed $0<rho<1$ there are $P_R in cal(P)_j$ with bounded coefficients such that, except on $o(R)$ lines of $Gamma_R$ meeting $D_(rho R)$,
  $ v_(i) (x,y) = w_i^top P_(R) (x,y) + o(1) $
  in the coefficients of the polynomials in $x$ on $y=s_i x+u_i/R$.
])

Throughout, an assertion of uniform error $o(1)$ off $o(R)$ lines can equivalently be tested with each fixed positive tolerance, by a diagonal choice of tolerances tending to zero.

#labelt[Plan.] Fit a vector field on almost every small disk by a compactness argument for bounded solutions. Compare it with a smoothing at a small *fixed* relative scale. The crossing calculation uses only pairs at a definite angle. Smoothing then allows differentiation along the line segments exactly, with no derivatives of unknown functions required before smoothing. Sections 13–19 give the details.

#pagebreak()
= 13. A local fit with bounded coefficients

First work in the stationary law. There is a deterministic $B$ such that any solution of supremum norm at most one is $w_i^top b$ with $abs(b)<=B$, almost surely. Indeed the full Gram matrix $G_*=integral w w^top dif nu$ is positive definite, and (2) implies $b^top G_* b<=nu("all")$ on each realization with that convergence. We may rescale the input of Theorem 3 by a fixed constant so that $abs(v_(i) (t))<=1$ on $D$.

Fix an integer $k$ and $0<epsilon<1$. On lines hitting $D_L$ consider every assignment of scalars in $[-1,1]$ with interpolation error at most $1/L$ at all sites of $D_L$. Include all lines of each such site. Ask that each assignment admit some column $b$ of norm at most $B$ with
$ abs(v_i-w_i^top b)<=epsilon $
on lines hitting $D_k$, where $v_i$ now denotes the assigned scalar.

The probability of success tends to one as $L$ tends to infinity. In fact if failure persists on a realization, a diagonal limit on its countable set of lines gives an exact bounded solution, by convergence of every fixed triple equation. Its representation from Section 8 fits the finite list at radius $k$ with error eventually smaller than $epsilon$, a contradiction.

These are measurable tests of the finite data of the two disks. One can use the minimum over a compact ball and the maximum over a compact polytope, separating strict failure by rational margins. We need the spatial theorem only for integer radii, integer bounds $B$ and rational tolerances, so the exceptional set is independent of the functions to be fitted.

#labelt[Purpose of the full bounded basis.] Taking all bounded solutions in Section 8 allows this argument for each fixed realization. There is no need to take a stationary limit of the extra coefficients $a_i,b_i$.

#pagebreak()
= 14. Choosing the small radius

Work in any fixed subdisk of $D$, allowing a slightly larger compact subdisk for translations. For fixed $k,L$ and a center $R t$ freeze each function at $t$. At a site of the radius-$L$ disk this changes its value by $O(L/R)$. Interpolation uses bounded coefficients since the three slopes are bounded and separated. Hence for sufficiently large $R$ the local error is at most $1/L$ provided the exceptional lines do not participate.

The problematic centers have vanishing area after rescaling. Indeed, each exceptional line excludes area $O(L/R)$ in rescaled coordinates and there are $o(R)$ such lines. This includes the missing lines in (1). For fixed $L$ every line hitting the observing disk at an interior center is in $J_R$ for large $R$.

We may therefore take an integer $k=k(R)$ tending to infinity so slowly that $k/R$ tends to zero and there are measurable vector fields $F_R$ of norm at most $B+1$ satisfying
$ max_(i in Gamma_R, abs(R n_(s_i)^top t-d_i)<=k)
  abs(v_(i) (t)-w_i^top F_(R) (t)) "  →  " 0 #eqn(7) $
in measure on the chosen subdisk. Use zero for an empty maximum. To select a field take the first point in a fixed countable dense subset of the larger ball giving twice the allowed fitting tolerance, using zero if none works.

#labelt[Diagonal order.] At stage $j'$ choose $k$ large enough for the line-count tests below, then choose $L$ for the local fit with tolerance $1/j'$. Increase the lower bound on $R$ before entering the stage so the spatial averages, missing-line bound and interpolation tolerance all hold to the required accuracy. All other uses of slowness below are finite lists of ordinary spatial tests at each stage. The radius and the measurable field can depend on the input sequence.

#pagebreak()
= 15. Strip statistics

For a fixed bounded continuous scalar or vector function $g(s,w)$ set
$ chi_(i) (t) = (2k)^(-1) bold(1)_(abs(R n_(s_i)^top t-d_i)<=k), $
$ U_(g) (t)=sum_(i in Gamma_R) chi_(i) (t) g(s_i,w_i) v_(i) (t), quad
  M_g=integral g(s,w) w^top dif nu. $
We also allow a fixed slope interval with null endpoints as a factor in $g$. For a finite list of tests we have
$ U_g-M_g F_R "  →  " 0 quad "in" L^1_("loc")(D). #eqn(8) $

Here is the count justification. In the stationary law the complete sum over lines at the origin with weight $1/(2k)$, omitting $v_i$, tends almost surely to $integral g dif nu$ by (2). For $g=1$ its expectation equals $nu("all")$ at each $k$. Indeed the mean measure in signed normal distance and the invariant parameters is Lebesgue measure times $nu$. Translation invariance gives the Lebesgue factor by disintegration, or one can use vertical translation in the intercept coordinate. Integrating arclength against the mean measure identifies the normalization.

Nonnegativity and equality of the limiting mean imply $L^1$ convergence of the normalized counts. Bounded $g$ then follows by domination and almost sure convergence. Apply spatial averaging to the corresponding absolute errors at each fixed $k$ in the diagonal selection. Omitting lines of $J_R without Gamma_R$ costs $o(1)$ in $L^1$ since a single normalized strip has integral $O(1/R)$ on a bounded subdisk.

Use this with $g w^top$ in place of $g$. Equation (7) now gives (8) by uniform integrability of the counts, which follows from their $L^1$ convergence. The estimates hold on any fixed interior region as specified in Section 14. We can extend fields by zero when a convolution is evaluated, always keeping its support inside that region.

#pagebreak()
= 16. The transverse product calculation

Take two different intervals $I,J$ of Section 9. Use $g_I=w bold(1)_(s in I)$ and write $U_I$ for its statistic and $G_I=M_(g_I)$. Also denote by $N_I$ the unweighted strip count for the interval. Fix a nonnegative Lipschitz cutoff $psi$ supported in the interior region.

For $i$ in $I$ and $l$ in $J$ let $t_*$ be the intersection of their rescaled lines. For a uniformly bounded family of Lipschitz tests $P$ of bounded Lipschitz constant there is the estimate
$ integral P(t) chi_(i)(t) chi_(l)(t) dif t
  = (P(t_*)+O(k/R))/(R^2 abs(det(n_(s_i),n_(s_l)))) . #eqn(9) $
Use the two signed distances as coordinates. The intersection of the strips is a parallelogram of diameter $O(k/R)$ by transversality. We use tests supported on a fixed compact subset of $D$.

#fig(122pt,{
  patch(8pt,171pt,20pt,87pt,35pt,102pt,fill:pale)
  patch(8pt,171pt,90pt,15pt,105pt,30pt,fill:accent.transparentize(73%))
  seg(8pt,27.5pt,171pt,94.5pt,c:blue,th:1.15pt)
  seg(8pt,97.5pt,171pt,22.5pt,c:accent,th:1.15pt)
  spot(88.35pt,60.55pt,[$t_*$],c:col,dx:1pt,dy:-24pt)
},[Transversality bounds the size of the intersection of two strips. Translating one or both strips by small vectors shifts the whole parallelogram by a comparable distance, keeping its area unchanged.])

Apply (9) with $P=psi$ and sum over all such pairs. By (2) and (1) the main term tends to
$ nu(I) nu(J) integral psi(t) dif t . $
Indeed take the product of the two empirical measures. For fixed slopes, change variables from the two rescaled offsets to $t_*$. The Jacobian cancels the determinant, and the support of $psi$ keeps both offsets strictly inside $(-1,1)$. The interval boundaries are null. Thus $psi N_I N_J$ converges in $L^1$, since it is nonnegative, converges in measure and has converging integrals. This rules out concentration of transverse products.

#pagebreak()
= 17. Smoothing without loss of mass

Let $phi_eta$ be a nonnegative smooth kernel supported in a disk of radius $eta$ with integral one. For a quantity $F$ write $F^eta=phi_eta ast F$. Take $eta$ sufficiently small relative to the margin of the test region.

In the integrated outer product $integral psi U_I U_J^top$, replacing either or both factors by their smoothings changes each entry by $O(eta)$. In fact first translate the two factors by arbitrary vectors $a,b$ of norm at most $eta$. For a given pair of lines there is a vector $c$ with
$ n_(s_i)^top c=n_(s_i)^top a, quad n_(s_l)^top c=n_(s_l)^top b, quad abs(c)<=C eta $
by the angle bound. Translate the integration variable by $c$. The two strip indicators return to their original positions. The cutoff and the affine factors have changed by at most $O(eta)$ there. The integral of the product of the normalized strip weights is $O(R^(-2))$ by the area computation of Section 16. There are $O(R^2)$ pairs. Integrate in $a,b$ against the kernels to obtain the assertion.

We can replace $U_I$ by $G_I F_R$ in these integrated comparisons with an additional $o_(eta) (1)$ error as $R$ increases at fixed $eta$. For unsmoothed products, (8) gives convergence of the error in measure and the preceding transverse count gives uniform integrability. When either factor is smoothed, (8) after convolution gives uniform convergence of the error for that factor since the kernel is fixed and bounded. The other factor has bounded $L^1$ norm on the test region.

Set $E=F_R-F_R^eta$. Subtracting the four comparisons now gives
$ integral psi G_I E E^top G_J dif t = O(eta)+o_(eta) (1), quad I != J . #eqn(10) $

The constants in the first term are independent of $eta$ and of the input coefficients after the initial uniform bound. No second-moment bound for counts of nearly parallel pairs has been used.

#pagebreak()
= 18. Controlling all vector components

Put $G=sum_I G_I$, over the separated slope intervals chosen in Section 9. Both $G$ and $G-G_I$ for every $I$ are positive definite. The pointwise identity
$ E^top G E
  = sum_I sum_(J != I) E^top G_I (G-G_I)^(-1) G_J E $
follows by summing first over $J$. Taking traces against constant matrices in (10), and using both orders of each pair, gives
$ integral psi abs(E)^2 dif t <= C eta + o_(eta) (1). #eqn(11) $
This argument only uses small-radius statistics of the actual configuration and a fixed kernel.

#labelt[Differentiation after smoothing.] For $j$ as in Section 12, let $q(s,w)$ run over the finite list of functions $s^l w_b$ for $0<=l<=j$ and all coordinate indices $b$. We claim that
$ integral q(s,w) w^top D_s^j F_R^eta (t) dif nu(s,w) "  →  " 0 #eqn(12) $
uniformly on a smaller compact subdisk, also after one additional spatial derivative.

Expand $D_s^j$ by the binomial theorem. In each term use (8) for the corresponding weight $g=q s^a$, convolved with the corresponding derivative of $phi_eta$. At fixed $eta$ this gives uniform error tending to zero. Recombining reduces the expression to a sum over $i$ of constant multiples of
$ integral D_(s_i)^j phi_(eta) (t-z) chi_(i) (z) v_(i) (z) dif z . $
Each integral vanishes exactly. Along direction $(1,s_i)$ the strip indicator is constant and $v_i$ is a polynomial of degree less than $j$. Integrate by parts on that line with compact support. The same calculation works after a further derivative of the kernel.

The function of $(s,w)$ paired in (12) lies in the span of the tests $q$. Hence its $L^(2) (nu)$ norm tends uniformly to zero by finite dimensionality, and the same holds for its first spatial derivatives.

#pagebreak()
= 19. From a field to coefficients on chords

Fix $rho<rho'<rho''<1$ and perform the preceding construction with room beyond $D_(rho'')$. Take $psi>=1$ on $D_(rho')$. For fixed $eta$, (12) and Section 11 give an approximation of $F_R^eta$ on this disk by a field of $cal(P)_j$ with uniform error tending to zero. By (11) the squared $L^2$ distance from $F_R$ to $cal(P)_j$ there has limit superior at most $C eta$. Take $eta$ to zero.

Choose a best approximating $P_R$ in this finite-dimensional space. Its coefficients are uniformly bounded by norm equivalence since $F_R$ is bounded. From (7), the count integrability of Section 15 and the vanishing $L^2$ distance,
$ integral_(D_(rho')) sum_(i in Gamma_R) chi_(i)(t)
  abs(v_(i) (t)-w_i^top P_(R) (t)) dif t =o(1). #eqn(13) $
Indeed the errors are uniformly bounded and the error of the approximating vector tends to zero in measure. First cut off the normalized counts at a large level and then remove the cutoff by uniform integrability.

Each line with $abs(d_i)<=rho R$ has a segment of uniformly positive rescaled length in the disk of radius $(rho+rho')/2$. Integrate in the normal coordinate over the strip about this segment. Bounded first derivatives change the integrand in absolute value by $O(k/R)$. Since each normalized strip gives normal integral $1/R$, (13) bounds the sum of the line integrals of the errors on these segments by $o(R)$.

In the $x$ coordinate the segment lengths have a uniform positive lower bound by bounded slopes. The restriction of $w_i^top P_R$ to a chord has degree less than $j$, by (6). The integral of the absolute value on any such interval controls the norm of the coefficients uniformly, by compactness of the intervals and norm equivalence. This proves Theorem 3. #ending

#pagebreak()
= 20. The lifted points and their motions

Return to $w_i$ and put $q_i=(w_i,u_i)^top$, using this notation for a column with final coordinate $u_i$. Its first coordinate is one. These points span $RR^(m+1)$ since the $w_i$ span, are bounded, and $u_i$ is unbounded by (2). The projection onto $(1,s_i,u_i)$ distinguishes them.

At each triple with interpolation parameter $lambda$,
$ q_l=(1-lambda) q_i+lambda q_j. $
Normalize an infinitesimal motion $h_i$ by first coordinate zero. Its condition is
$ h_l-(1-lambda) h_i-lambda h_j in op("span")(q_j-q_i). #eqn(14) $
Indeed the motion of the interpolation parameter is free. Every constant matrix $M$ induces a motion
$ h_i = M q_i - (M q_i)_0 q_i #eqn(15) $
by differentiating the projective action in this affine chart.

Suppose a motion satisfying (14) has no such matrix. This is witnessed on a fixed finite set of lines. The equations for $M$ are affine linear in a fixed finite-dimensional space, and an inconsistent family of such equations has an inconsistent finite subfamily.

For large $R$ this witness is inside $Gamma_R$. Scale the last coordinates of the points and motions by $1/R$, writing $q_i^R=(w_i,beta_i)^top$, $beta_i=u_i/R$. This change preserves (14) and conjugates the projective action. In the space of motions on the finite set $Gamma_R$, subtract a best approximation of the form (15) in the supremum norm, and divide by the strictly positive distance to that subspace.

The resulting motions have supremum norm one and distance one to the projective motions on $Gamma_R$. We use (14) wherever all three lines belong to this set. Write the new motion as $(Z_i,Y_i)^top$ and set $X_i=(Z_i)_1$, the slope coordinate.

#pagebreak()
= 21. Recovering two rows and the normalizing row

At a rescaled site $(x,y)$ the three values $beta_i+x s_i$ equal $y$. Thus the linear functional that adds the last coordinate to $x$ times the slope coordinate annihilates the right side of (14). It follows that
$ v_(i) (x,y)=Y_i+x X_i $
obeys the scalar interpolation rule there.

Apply Theorem 3 with $j=2$ and the $rho$ from Section 7. On $y=s_i x+beta_i$ the restriction of the second field of (6), evaluated by $w_i$, has coefficients
$ Y_i^* = w_i^top A+beta_i w_i^top C+b beta_i^2, $
$ X_i^* = w_i^top B+s_i w_i^top C+a beta_i+b beta_i s_i . $
These are precisely the last and slope coordinates in (15) with rows
$ M_0=(-C^top,-b),quad M_1=(B^top,a),quad M_m=(A^top,0) $
and all other rows zero. These matrices may depend on $R$ but stay bounded. Subtract the corresponding projective motions from the normalized motions. On $Gamma_R ∩ J_(rho R)$ the residual $X_i,Y_i$ are $o(1)$ off $o(R)$ exceptions.

#labelt[Extension to every target.] Take any line in $Gamma_R$. At least $kappa R-o(R)$ sites in its central segment have both partners in the inner set with small residuals. Indeed each missing or exceptional partner costs at most one site, as in Section 7. At all such sites the target’s $Y_i+x X_i$ is $o(1)$ by interpolation with bounded coefficients. Here $x$ stays bounded even if the site is just outside the unit disk.

By separation and bounded slopes, the extreme rescaled abscissae of these sites differ by at least a constant independent of the target and $R$. Subtraction gives
$ max_(i in Gamma_R)(abs(X_i)+abs(Y_i))=o(1). #eqn(16) $

#pagebreak()
= 22. Finishing rigidity

The coefficient multiplying $q_j^R-q_i^R$ in (14) is obtained from the slope coordinate by dividing the corresponding residual defect by $s_j-s_i$. The denominator stays away from zero. By (16) that coefficient is $o(1)$ uniformly, for all triples of $Gamma_R$. On the participating lines $w_i$ is bounded, so the scalar interpolation defect of each remaining coordinate of $Z_i$ is $o(1)$.

Use Theorem 3 with $j=1$ separately for each such coordinate. The fitting field $A+(y e_0-x e_1)c$ evaluates on line $i$ to
$ w_i^top A+c beta_i. $
For the corresponding row of (15) take $(A^top,c)$, with the first, slope and last rows now zero. This removes every remaining coordinate to accuracy $o(1)$ on $Gamma_R ∩ J_(rho R)$ off $o(R)$ lines.

Subtracting these rows has not changed the slope and intercept residuals. Hence the defect estimate remains valid at every triple in $Gamma_R$. Each target has at least one central site with two unexceptional partners, by the counting argument of Section 21. Using the scalar interpolation with error $o(1)$ at such a site controls all remaining coordinates of the target.

Thus the normalized motion is within $o(1)$ in supremum norm of the space (15), contradicting its distance one. This proves infinitesimal rigidity.

#boxnote[
  #labelt[What was needed from the differential step.] The slope defect controls all the errors in the vector equation only after the first projective subtraction. The rational recovery in Section 3 allowed that subtraction using the scalar fit alone. A first-order fit then handled all the other rows.
]

The next two sections explain the algebraic consequence in the precise form needed for changes of frame.

#pagebreak()
= 23. Algebraic coordinates from rigidity

Let $E$ be the subfield generated over $QQ$ by all entries of the columns $q_i$. A derivation $partial$ of $E$ over $QQ$, applied entry by entry, gives a motion satisfying (14) since the slopes and the interpolation parameters belong to $E$. Hence for some matrix $M$ it satisfies (15).

Choose a basis $v_1,dots,v_(m+1)$ among the columns. For $q_i=sum_j c_(i j) v_j$, differentiation and cancellation of the $M$ terms give
$ (partial c_(i j))/c_(i j) = (M v_j)_0-(M q_i)_0 quad (c_(i j)!=0). $
Form a directed graph on basis indices with an edge $j arrow.r k$ of weight $c_(i j)/c_(i k)$ whenever both entries are nonzero. Keep every such edge with its reverse. The logarithmic derivative of its weight is the difference of two quantities attached only to the vertices. Therefore every product around a finite closed walk is killed by every derivation.

Each such product is algebraic over $QQ$. In characteristic zero a transcendental element extends to a transcendence basis, and the formal partial derivative in that variable extends to the entire algebraic extension of the rational function field. This follows by implicit differentiation of separable minimal polynomials, with uniqueness making the extensions consistent on finite subextensions.

Scale the basis on a spanning forest so that every chosen edge has weight one. Explicitly one needs scales $d_j/d_k=c_(i j)/c_(i k)$ on the forest edges and can take one root scale per tree to be one. Every remaining edge weight is a closed-walk product. Normalize each column at its first nonzero coordinate. All its entries are now real algebraic.

The basis choice, spanning forest and normalizations can be made measurably using the line enumeration. Entries vanish or remain nonzero by exact comparisons. This is the derivation argument of #web(nt+"#page=39")[Thrubwell, §9.4].

#pagebreak()
= 24. A fixed number field

In the algebraic coordinates choose a finite initial list as in Section 7. Its coordinates generate a number field $K$ inside $RR$. We claim that every point of the system has coordinates in $K$ up to projective scale.

In the growing disks, a target in $Gamma_R$ has two different central sites at which both partners are known from the preceding step. The two joins of those partner points contain the target. They are distinct projective lines. To see this undo the algebraic change of basis and project to the three coordinates $(1,s,u)$. The two projected lines have respective equations $u=y-s x$ for the two distinct sites $(x,y)$, and each projected join contains two points with distinct slopes.

Two distinct projective lines over $K$ meeting in one point over $RR$ have that point over $K$, by solving linear equations. Thus the same induction over radii gives the claim.

Finally, a fixed number field works almost surely. For any one $K$, existence of a projective change over the reals putting all the points over $K$ is equivalent to membership in $K$ of the entries produced by the measurable normalization of Section 23. Indeed the graph weights around closed walks are unchanged under a common change of basis and separate column scalings. They would belong to $K$ in any realization over $K$. The forest construction proves the reverse implication.

This measurable property is invariant under translation by the shear of Section 1. There are only countably many number fields inside the reals and the law is ergodic. One of them therefore works almost surely. This completes Theorem 1. #ending

#labelt[Limit of the result.] The change of frame need not be stationary with values in a compact set of matrices. Converting these algebraic coordinates into uniformly controlled coefficients of a relation is a further arithmetic step.

#pagebreak()
= 25. Sources and verification

#labelt[Geometric argument.] N. Thrubwell, #web(nt)[_Collinear triples, cubic curves and visibility Ramsey_], Hexagon 2612.01655v1. The proof here follows the passage from stationary lines to algebraic coordinates in #web(nt+"#page=29")[§§7–9], including the central segments, the comparison of transverse strips, fitting motions after scaling the intercept, and the final argument with derivations. The preprint in turn credits the #web("https://github.com/epoch-research/LeanOpenProblems-results/tree/main/runs/bloom68-gpt62astra-long-trajectory/b68p-seq-e101-0jjt5flxutgujf23/Erdos101.erdos_101")[Epoch archive on four-point lines] for the stationary and arithmetic approach.

#labelt[Changes here.] We use arbitrary auxiliary labels on the original finite marks to recover the third point of a chord rationally. This eliminates the auxiliary matrix equation from the differential argument. We also take a stationary basis of all bounded solutions and compare a fitted vector field directly with smoothings using (9)–(11). This permits the use of fixed spatial tests throughout the comparison.

#labelt[Ergodic results.] E. Lindenstrauss, #web(lin)[_Pointwise theorems for amenable groups_], Inventiones Mathematicae 146 (2001), 259–295. G. Greschonig and K. Schmidt, #web(erg)[_Ergodic decomposition of quasi-invariant probability measures_], Theorem 1.4 with the trivial cocycle.

#labelt[Formal verification.] #web(source)[LiftedChords.lean] replays after #web("RankLattice.lean")[RankLattice]. The accompanying #web("chord-audit.log")[29 local axiom checks] cover the following parts.

+ #wiki("13c26e29fd182f3c1229")[Recovery and the finite theorem] in Sections 2–3.
+ #wiki("ca167ca46eebaf1163ec")[The uniform exclusion, the scalar identities and compatibility] in Sections 4, 10 and 11. In the formal statements, recurrence is the existence of arbitrarily large dense realizations of the moving part in finite windows. It is an explicit hypothesis.

The analytic arguments, construction of the stationary basis, use of recurrences and conclusion over a number field in Theorem 1 are mathematical arguments outside the Lean verification. The local Wiki entries have unverified status.
