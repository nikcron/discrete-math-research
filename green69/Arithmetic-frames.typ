#set document(title:"Arithmetic frames for stationary triples",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ARITHMETIC FRAMES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let strips="Strip-averages.pdf"
#let local="Local-witness.pdf"
#let ht="https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Height/NumberField.html"
#let mix="WindowMixing.lean"
#let wt="WeightedRelations.lean"
#format[Arithmetic frames for stationary triples]
#v(6pt)
#text(fill:muted,size:11pt)[A finite normalization argument for Green 69 · 13 December 2026]
#v(10pt)

Consider a stationary arrangement of lines in which a positive density of sites mark a triple concurrence. How can one extract large matchings that are monotone in fixed orders on their two sets of endpoints?

The #web(strips)[companion paper on strip averages] produces projective coordinates over one number field when a particular four-label pattern is absent. This paper completes the stationary step. It develops the arithmetic argument in #web(nt)[Nempnett Thrubwell, _Collinear triples, cubic curves and visibility Ramsey_], §§10–13.

#boxnote[
  #labelt[Two finite arguments.] One window meeting two large subfamilies compares local scales. Four successive comparisons of coefficients then bound the height of a ratio. We need the ratio bound only after passing to a dense subsystem.
]

The geometric estimate underlying both arguments is that each pair of lines at a definite angle is visible together from a set of centers of controlled area. A large mixed population forces many such crossings.

The finite distance and normalization theorems are verified in Lean, including the conclusion for a separate capped realization of the triples. The passage through a stationary process is a written argument. In particular, this note on its own does not verify the full conjecture in Lean.

#pagebreak()
= 1. The stationary alternative

Take a stationary ergodic arrangement as in #web(strips)[Strip averages, §1] before the pattern exclusion. Lines are distinct and have finite mean count on compact disks. The sites have positive intensity and uniform positive separation. Their assigned triples use three families of lines with bounded slopes in disjoint compact intervals. More than three lines can pass through a site.

Call a subsystem of a disk of radius $R$ dense with parameter $C$ if it has at least $R^2/C$ sites and uses at most $C R$ labels. Two kinds of finite incidence pattern will be used.

+ In an #labelt[ordered pattern], choose a pivot role. Put one order on each of the two remaining families so the matching at every pivot is increasing or decreasing. The choice of sign may vary with the pivot.
+ In a #labelt[four-label pattern], give each line numbers $s,b,h,u$ with distinct pairs $(s,u)$. In each triple require three distinct $s$ values. The numbers $b,h,u,2s b+s^2 h$ must interpolate in $s$, and the values of $h$ must vary. These may be auxiliary coordinates.

#theorem(1,"Alternative",[
  Almost surely, for some finite $C$ there are disks of arbitrarily large integer radius admitting a dense subsystem with one of these two patterns.
])

It suffices to rule out almost sure absence of both, since the event is invariant under translation. One can use rational centers and integral parameters after enlarging each disk slightly. All retained subsystems and extensions of an arrangement with both exclusions still have both exclusions.

A finite realization of these incidences by original collinear triples on points with a fixed line cap is the intended application. A dense ordered pattern implies a cubic in that realization by #web(local)[Local witness, Theorem 7]. The corresponding conclusion for a four-label pattern is #web(strips)[Strip averages, §3].

#pagebreak()
= 2. A finite comparison principle

For a finite set $S$ of objects take a family of windows $J_x$, each a set of objects. Their union can include objects outside $S$. We say the windows satisfy the mixing condition for $S,p,l$ if for each $P,Q subset.eq S$ of sizes at least $p$ there is some $x$ with
$ abs(P ∩ J_x)>=l, quad abs(Q ∩ J_x)>=l . $
The two sets need not be disjoint.

Suppose objects carry values in a metric space, with repetitions allowed. Write $d(i,j)$ for the resulting distance. Assume that for each window $J_x$ we have a number $r_x>0$ with the following property. For any two subsets of that window of sizes at least $l$, some pair with one member in each has distance in $[r_x,L r_x]$ for a fixed $L>=1$.

#theorem(2,"One distance interval",[
  If $1<=p<=abs(S)$ and the mixing condition holds, there is $r>0$ such that at most $3 p abs(S)$ ordered pairs of $S$ have distance outside
  $ [r,(4L+2)r]. $
])

Take a ball centered at a member of $S$ of least radius $r$ containing at least $p$ members. This exists by finiteness. Let $P$ be its population in $S$. The window meeting $P$ twice supplies a pair in $P$ with distance at least $r_x>0$, so $r>0$.

Suppose there were $p$ members in the set $Q$ outside the concentric ball of radius $(2L+1) r$. Find a window seeing enough of both sets. Within $P$ it sees a pair giving $r_x<=2r$. Between $P$ and $Q$ all distances exceed $2 L r$. This is incompatible with its upper bound $L r_x$ on at least one of these distances.

#mapref("GreenSpread.least_ball   ·   GreenSpread.outside")

#pagebreak()
= 3. Count and transfer

There are fewer than $p$ members at distance strictly below $r$ from any member of $S$. Also any pair at distance greater than $(4L+2)r$ has at least one endpoint in the exceptional set $Q$ of Section 2. Together these account for at most $3 p abs(S)$ ordered pairs. This proves Theorem 2. #ending

#fig(122pt,{
  place(top+left,dx:27pt,dy:6pt,circle(radius:54pt,fill:pale,stroke:0.6pt+ink))
  place(top+left,dx:62pt,dy:41pt,circle(radius:19pt,fill:soft,stroke:0.8pt+accent))
  for (x,y) in ((80pt,58pt),(90pt,52pt),(78pt,68pt),(73pt,49pt)) {
    place(top+left,dx:x,dy:y,circle(radius:2.4pt,fill:accent))
  }
  for (x,y) in ((149pt,28pt),(142pt,50pt),(152pt,62pt),(155pt,39pt)) {
    place(top+left,dx:x,dy:y,circle(radius:2.4pt,fill:col))
  }
  seg(91pt,54pt,144pt,52pt,c:ink,th:0.9pt,dash:true)
  place(top+left,dx:75pt,dy:23pt,[$P$])
  place(top+left,dx:151pt,dy:8pt,[$Q$])
},[One window compares the two scales. Its pair inside $P$ bounds the local scale above. A pair joining $P$ to $Q$ then rules out a large exterior population. The picture only uses the triangle inequality.])

#labelt[Weighted consequence.] On a measured set of centers $Z$, suppose each $x$ has at least $k_0$ controlled ordered pairs from $S$, with distances in $[r_x,L r_x]$, and any fixed ordered pair is used on mass at most $M$. Then
$ k_0 " mass" setof(x in Z : L r_x<r " or " r_x>(4L+2)r)
    <= 3 p abs(S) M. $
Every controlled pair at one of these centers is exceptional in Theorem 2. Sum the overlap bound on the exceptional pairs.

For the integral version one may first group centers by their set of controlled pairs and the truth value of the two scale inequalities. There are finitely many groups since $S$ is finite. Thus the finite weighted proof applies directly, with no limiting argument.

#mapref("GreenSpread.spread   ·   GreenSpread.usual_scale")

#pagebreak()
= 4. A single color at all scales

Color the objects red or blue in any way. Assume that in every allowed window one color occurs fewer than $l$ times. When the mixing condition holds for $S,p,l$, one color occurs fewer than $p$ times in $S$. Otherwise take the two color classes for $P,Q$.

Consider sets $S_i subset.eq S_(i+1)$ for integers $i>=0$ with thresholds $p_i$ satisfying
$ abs(S_i)>= p_i+p_(i+1). $
If the mixing condition for $S_i,p_i,l$ holds at every step, a color occurring fewer than $p_0$ times in $S_0$ occurs fewer than $p_i$ times in each $S_i$. Indeed, if the rare color changed between steps, the two colors together could not fill the smaller set. The same argument compares two expanding chains with the same thresholds when a set of the first is contained in the next set of the second at some step.

This elementary observation will apply to many different colorings simultaneously. It requires no union bound over the colorings.

#labelt[From a weighted count to mixing.] Suppose each window has size at most $M$, and the centers have finite total mass $b$. For given subsets $P,Q$ it suffices to show
$ integral abs(P ∩ J_x) abs(Q ∩ J_x) dif x > l M b . $
Indeed if either factor stays below $l$ at every center, the integrand is at most $l M$. Only centers where the windows meet both sets matter. The integral can be taken over just the good centers, a convention used in Sections 9–12 below.

#mapref("GreenSpread.enough   ·   GreenSpread.one_color   ·   GreenSpread.consistent")

#pagebreak()
= 5. Choosing the three subspaces

Assume neither pattern of Theorem 1 is possible at unbounded radii with a fixed density parameter. Apply #web(strips)[Strip averages, Theorem 1] to obtain a connected ergodic family of positive intensity with a projective lift
$ q_i=(w_i,u_i)^top, quad w_i=(1,s_i,dots)^top. $
The $w_i$ are bounded, invariant on recentering, and interpolate on marked triples. The lifts admit a measurable frame over one number field $K subset.eq RR$.

If two fixed slopes occur together at a positive intensity of sites, take those sites. Use the other role as pivot and order the two fixed-slope families by intercept. At any pivot, the intersection with its line expresses one intercept as an affine function of the other with nonzero coefficient. The lines are distinct, so there are no ties within either family. Spatial averages give an ordered pattern on quadratically many sites in all sufficiently large disks with line count of order the radius. This contradicts the hypothesis.

By countability of atoms, we can thus keep a positive-intensity subsystem on which two specified roles have diffuse slope measures. Remove all the atoms in those two families.

Choose a subspace $W$ of the normal space of minimum dimension supporting all three $w$ values on a positive intensity of sites. Within that restriction successively for each role $D$ choose a subspace $W_D subset.eq W$ of minimum dimension preserving positive site intensity on requiring the value at that role to belong to it. Keep the final sites and only the lines used there.

Each chosen normal measure gives zero mass to proper subspaces of $W_D$. Indeed any stationary subfamily of the remaining lines of positive length intensity has positive incidence intensity. If its incidence intensity were zero, it would meet no sites of the retained process almost surely. This contradicts the retention rule. A proper subspace of positive mass would therefore contradict the choice made at its step.

#pagebreak()
= 6. Codimension and nonconcentration

At a site the joint intensity measure of the normals of two specified roles is dominated by a constant times the product of their length measures. To see this, integrate any nonnegative continuous test by counting sites in a large disk. Bound the sum by the unrestricted sum over the pairs of lines hitting that disk. They can participate together only once. Divide by the area and use the counting limit #web(strips)[in Section 9 of Strip averages] in each role. Continuous tests suffice by regularity on the bounded parameter space.

Any two of the $W_D$ span $W$. Their sum contains the third normal at each site by interpolation. Moreover each $W_D$ has codimension at most one in $W$. Project the other two roles to $W/W_D$. Their images are proportional. If both vanish with positive intensity then minimality already gives $W=W_D$. Otherwise their shared projective class on a positive intensity of sites must be an atom, by product domination. Its inverse image as a one-dimensional subspace of the quotient contains all three normals on a positive intensity of sites. Minimality gives the codimension bound.

Put
$ V=W ⊕ RR, quad U_D=W_D ⊕ RR. $
Thus every pair of $U_D$ spans $V$ and they have a common nonzero vector. In a given family, almost surely,
$ max_(H ⊊ U_D) quad abs(setof(i in J_R^D : q_i in H))=o(R), #eqn(1) $
where $J_R^D$ denotes the labels in that family meeting the radius-$R$ disk. Here $H$ ranges over proper linear subspaces.

Indeed divide the final coordinate by $R$ before testing. The limiting measure of $(w,u/R)$ on this family gives zero mass to hyperplanes. Those involving the last coordinate are null by conditional continuity of the offset and the others by Section 5. If the bound failed, take a subsequence of unit defining rows converging to a limit. On the compact range of the rescaled points the offending sets lie in shrinking neighborhoods of its hyperplane, contradicting weak convergence.

#pagebreak()
= 7. Frames over the field

The spaces $V,U_D$ are spanned by the corresponding labels by (1). In the projective coordinates supplied by rigidity they are therefore defined over $K$. Rank tests for finite lists agree over $K$, the displayed real embedding and all completions. In particular (1) holds over every completion, even for hyperplanes chosen after viewing the sample.

Frame changes between centers are projectively defined over $K$. Here it helps to retain the entire connected system from the rigidity step until this is established. Take a real lift $G$ of a transition and representatives $a_i,b_i$ over $K$ so $G a_i=lambda_i b_i$. The three representatives at a marked site have a unique relation up to scale, with all coefficients nonzero, over $K$ in each frame. Hence all ratios of the three $lambda_i$ belong to $K$. Connectivity propagates this to all labels. They span the full space, so dividing $G$ by one scalar gives a matrix over $K$. Restrict now to $V$.

For clarity fix the same coordinate model of the three subspaces at every root. This is possible over $K$. For the hyperplane roles choose annihilators. Any pair is independent. A list of three of rank two can be rescaled to $e_1^*,e_2^*, e_1^*+e_2^*$ in dual coordinates. An independent list can be taken to the first coordinate rows. Include the remaining coordinates to make a basis. There is a coordinate vector common to all three subspaces, by their common axis. The dimensions and dependence type are invariant and hence fixed by ergodicity.

All choices in field coordinates can be made measurably by countable search. The change between two such frames preserves the fixed subspaces. The lattice generated by their coordinate bases at any finite place has the expected intersections and sums, by the displayed models. In particular a pair of different hyperplanes generates the whole coordinate lattice.

#pagebreak()
= 8. Which slopes are diffuse

A family with a slope atom $s$ must have $W_D$ in the hyperplane defined by $w_1=s w_0$. This follows from nonconcentration in its own span. The equation defines a proper subspace of $W$ because the three slopes at sites are distinct. Hence $W_D$ is itself a hyperplane of $W$, and all the slopes of this family agree.

After relabelling, write the roles as $A,B,C$. Take the possible atomic family as $A$. If there is none but some span is a hyperplane, take such a family as $A$. Then $B,C$ have diffuse slopes, and either all spans are full or $U_A$ is a hyperplane.

#labelt[Places.] At a finite place use the absolute value given by the prime ideal norm to the negative valuation. At infinite places use the ordinary real or complex modulus. For vectors and matrices use the largest absolute value of an entry. We call a vector primitive at a finite place if its norm is one. A matrix is projectively integral and invertible there if one scalar multiple and its inverse both have integral entries.

We will prove two assertions.
+ On a stationary set of centers of probability close to one, all changes of frame are projectively integral and invertible outside one fixed finite set $S$ of places, containing the infinite places.
+ For each $v in S$, in a large disk we can choose three rows in a reference frame whose norms in local frames, restricted to the respective subspaces, are comparable for most centers. The constants stay bounded as the radius grows.

The first assertion will apply to all the places outside $S$ simultaneously. For the second, it will be important that $S$ has already been fixed.

The next four sections supply the geometric estimates. They concern one diffuse family at a time.

#pagebreak()
= 9. Pairs of strips at one center

Fix a diffuse family of length intensity $m>0$. Write $J_(r) (x)$ for its lines meeting the disk of radius $r$ at $x$ and $N_(r) (x)$ for their number. Let $nu$ be the length measure on directions. The normal-offset limit gives $N_(r) (0)/r -> 2m$ almost surely.

For a fixed lower angle $omega>0$ define
$ T_(k) (x)=1/k^2 sum_(i,j in J_(k) (x)) bold(1)_(angle(i,j)>=omega). $
Here angles are the smaller unoriented angles and pairs are ordered. Almost surely $T_(k) (0)$ tends, as $k$ increases, to
$ tau = 4 integral integral bold(1)_(angle(s,t)>=omega) dif nu(s) dif nu(t). $
The boundary is null by diffuseness, so the count limit applies to the product.

In fact the mean equals $tau$ for every $k$. Average over $x$ in a radius-$R$ disk, keeping $k$ fixed. A counted pair is visible in the intersection of two strips of half-width $k$. This intersection has area $4k^2/sin(angle(i,j))$ and lies within $O_(omega) (k)$ of their crossing. The average is squeezed by the corresponding sums over crossings in the disks of radii $R plus.minus O_(omega) (k)$, with the area factor divided by $pi R^2 k^2$.

In the limit the two empirical offset measures give the same answer for both sums. The Jacobian of the change from the two rescaled offsets to the crossing cancels the sine denominator. The disk boundary has zero area. Thus the spatial average tends to $tau$. Apply the spatial theorem first to truncations to obtain integrability, then without truncation to get equality of the mean. Almost sure convergence at the origin and equality of the means imply $L^1$ convergence.

In particular, for any covariantly specified bad centers whose probability tends to zero as $k$ increases,
$ bb(E) [bold(1)_("bad") T_(k) (0)] -> 0. #eqn(2) $

#pagebreak()
= 10. Large subfamilies meet a common window

Fix $0<rho<m/4$. Choose $omega>0$ so small that every angular interval of radius $2omega$ has $nu$-mass below $rho/8$. Say a disk of radius $R$ is regular if
$ m R <= N_R <=3m R $
and each angular interval of radius $omega$ contains fewer than $rho R/2$ of these lines. All large centered disks are regular almost surely, by the counting limit and a finite covering of directions.

Consider two subsets $P,Q$ of the lines of a regular disk, each of size at least $p_R=ceil(rho R)$. They supply at least $rho^2 R^2/2$ ordered pairs with angle at least $omega$. Each pair crosses within $O_(omega) (R)$ of the center. For $1<=k<=R$, every center within distance $k$ of that crossing sees the pair in its radius-$k$ window.

Choose a fixed enlargement factor $H$ large enough for these centers. Let $D'$ be the radius-$H R$ disk with the given center. The integral of $abs(P ∩ J_(k) (x)) abs(Q ∩ J_(k) (x))$ on the good centers of $D'$ is at least
$ pi k^2 rho^2 R^2/2 - k^2 integral_(D') bold(1)_("bad") T_(k) (x) dif x . #eqn(3) $
Here we first count only the pairs with the required angle and then include other pairs on the good region.

Require all good windows to have at most $3m k$ lines. If the last integral in (3) is at most $pi rho^2 R^2/4$, Section 4 gives mixing with
$ p=p_R, quad l=ceil(delta k) $
for any fixed sufficiently small $delta>0$ depending just on $m,rho,H$, once $k$ is large. For example require $delta<rho$ and $6m H^2 delta < rho^2/4$. The estimate works for every choice of $P,Q$ at once.

#pagebreak()
= 11. Centers good on an expanding chain

Use the notation of Section 10. Let $k$ increase through integers. We allow any stationary additional requirements on good centers that hold with probability tending to one. We need some centers where the mixing estimate holds at all the radii $2^j k$ with $j>=0$.

Call $x$ an anchor if all those disks centered at $x$ are regular and the average of $bold(1)_("bad") T_k$ on each corresponding enlargement by $H$ is at most $rho^2/(4H^2)$. Also require that the center itself is good.

The probability of being an anchor tends to one. The regularity assertion follows from eventual regularity at zero. For the other assertion, the probability that any such average of a stationary nonnegative integrable field exceeds $b>0$ is at most $9$ times its mean divided by $b$.

Here is a proof of this maximal estimate. First use a finite list of radii. In a large observation square, take the centers with a witnessing ball. Select disjoint witnessing balls in order of decreasing radius, maximally at each radius. The triples of the selected balls cover all witnessing centers. Thus their area is at most nine times the integral of the field over the observation square enlarged by the largest radius, divided by $b$. Take expectations and divide by the original area. Let the observation square grow and then increase the finite list. Measurability needs only the given countable radii. The geometric bound is pathwise and does not require measurable choices of balls.

Now use (2). The bound on the anchor averages is exactly what is needed for (3).

For any two anchors the chains satisfy the hypotheses of Section 4 with $p_i=ceil(rho 2^i k)$, since $3rho<m$ and $k$ is large. A disk on one chain is contained in the next disk on the other once the radius exceeds the distance between the centers. Hence a coloring which is almost unanimous on every good window has the same majority at both anchors.

#pagebreak()
= 12. Good windows from a finite list

Apply the anchor construction to both diffuse families $B,C$. First take fixed $rho$ separately for each. Choose a common $delta>0$ small enough for Section 10. At good centers require regularity at radius $k$ and that in each of $B,C$ fewer than $l=ceil(delta k)$ of the lines have projective labels in any proper subspace of the respective span. By (1) these conditions have probability tending to one.

Also require the representatives in the local $K$ frame of all the labels meeting the window to belong to a deterministic finite list. This is possible with probability tending to one. Choose a representative with first nonzero coordinate one for each label. For fixed $k$ there are only finitely many labels almost surely and their possible coordinates are countable. Increase the list as $k$ grows.

The local frame construction is understood at almost every center in a typical sample, by stationarity and Fubini. Exclude undefined centers from the good set. We retain the full system for forming frame changes. Each good window therefore comes with coordinates for every label there, in a frame valid for the whole configuration.

Fix $k$ sufficiently large that the intersection of the anchor sets for $B,C$ has probability greater than $0.99$ and all the preceding estimates apply. This $k$ and the finite list are fixed for the next two sections.

Outside a fixed finite set $S$ of places, containing all infinite ones, every listed vector is primitive and the ranks of every subset of the list are unchanged after reduction to the residue field. To see this exclude the prime divisors of the numerators and denominators of the finitely many nonzero minors in these coordinate bases. A nonzero algebraic number has only finitely many nonunit prime valuations by ideal factorization.

Consequently, in a good window fewer than $l$ of the labels in either diffuse family reduce into any given proper subspace of their reduced span. Otherwise the ranks of the corresponding vectors would have dropped, since any $l$ of them span before reduction.

#pagebreak()
= 13. Integral transitions

Fix a reference anchor, a place $v$ outside $S$, and $D=B$ or $C$. Use primitive reduction of the projective labels in the reference frame. Color each line of $D$ by whether its reduction lies in a fixed proper subspace $P$ of the reduced $U_D$. This color occurs fewer than $l$ times in the reference window.

At each good center $x$, take the transition to the reference frame restricted to $U_D$. Multiply by a scalar so that its largest entry has absolute value one. Write $M$ for the reduction of the resulting matrix. It is nonzero. There are two cases.

+ If $op("im") M subset.eq P$, every label outside $ker M$ has the chosen color. At most $l-1$ labels are in the kernel.
+ Otherwise $M^(-1)(P)$ is a proper subspace containing the kernel. Every label with the chosen color must reduce into that subspace at $x$, so at most $l-1$ have this color.

For labels outside the kernel, reduction commutes with the transition since the product of the scaled matrix with a primitive representative is again primitive. The possible exception at the kernel was included in both counts.

If another anchor had singular reduced transition, choose $P$ to be its reduced image. This gives opposite majorities at two anchors. Section 11 rules it out. Thus the transition on each of $U_B,U_C$ is projectively integral and invertible. No exclusion depends on the choice of subspace or place.

#labelt[Combining the restrictions.] Take a single matrix lift of the full transition. The two normalizing scalars for its restrictions must have equal absolute values because both send the image of their common coordinate vector to a primitive vector. Use either scalar on the full transition. The two coordinate lattices together generate the entire lattice, so this matrix and its inverse are integral.

This proves the first assertion of Section 8, simultaneously for every place outside $S$. Call the common set of anchors used here $E$.

#pagebreak()
= 14. A scale on most centers of a disk

For the second assertion of Section 8, return to a single diffuse family. The reference frame may be any one of the frames just obtained, on a fixed typical realization. We give a geometric criterion for a positive scale $u_x$ at good centers to be comparable with a single number throughout most of the disk of radius $R$.

Fix an allowed area loss $epsilon>0$. Choose a lower angle $omega_0$ so that every interval of radius $2omega_0$ has direction mass below $m/8$. Thus for a large fixed $k$ we can require every good window to have at least $m k$ lines with fewer than $m k/2$ in any interval of radius $omega_0$. This angle will stay fixed as other precision parameters are chosen.

For the comparison use $S_R=J_(2R)(0)$, so $abs(S_R)<=6m R$ eventually. Now choose $rho>0$ sufficiently small in terms of $m,omega_0,epsilon$, then choose the angle $omega$ and the constants $H,delta$ of Section 10. We may further decrease $delta$. Use $l=ceil(delta k)$.

Take new good windows, with probability tending to one as $k$ increases, including the preceding count tests and any finite-list and small-subspace tests needed below. For sufficiently large fixed $k$, Section 10 gives mixing for $S_R,ceil(2rho R),l$ in all sufficiently large $R$. Indeed the large disk is regular and the spatial average on its enlargement tends to the expectation in (2), which can be made strictly smaller than $rho^2/(4H^2)$.

Suppose that, for a system of values $t_i$ assigned to the whole family in some metric space, at each good center all but fewer than $l$ lines $i$ in the window have the following property. For all but fewer than $l$ partners $j$ in that window,
$ u_x <= d(t_i,t_j) <= L u_x #eqn(4) $
with $L>=1$ independent of $R$. This implies the local hypothesis of Theorem 2. In choosing $rho$ we do not need to know $L$.

#pagebreak()
= 15. Transferring the global distance scale

Apply Theorem 2. It gives $r>0$ with at most
$ 3 ceil(2 rho R) abs(S_R) <= 54 m rho R^2 $
exceptional ordered pairs, for sufficiently large $R$.

Take a good center $x$ inside the central disk of radius $R$. All lines meeting its window belong to $S_R$. At least $m^2 k^2/8$ ordered pairs satisfy (4) and make angle at least $omega_0$. Indeed discard the fewer than $l$ exceptional first lines. For each of the others exclude at most $m k/2$ partners by angle and fewer than $l$ by (4). Take $delta$ small and $k$ large.

Each such pair can be used on area at most $4k^2/sin omega_0$ from the intersection of its two strips. Section 3 with ordinary area as mass shows that except for a set of area at most
$ (1728 rho)/(m sin omega_0) R^2, $
all good central centers satisfy
$ r/L <= u_x <= (4L+2)r . #eqn(5) $
Our choice of $rho$ makes this exceptional area less than $epsilon pi R^2$. The bad centers also cost less than that area, by taking $k$ sufficiently large and using spatial averaging.

#labelt[Uniformity.] The geometric requirements were chosen before any metric or frame. Only the constants in the final scale interval depend on the comparison factor $L$. Therefore for each prescribed precision one may take a fixed large $k$ and then use the comparison for all sufficiently large $R$. In particular the argument does not require a subsequential limit of the values $t_i$.

#labelt[Next application.] We will use the projective ratio of two linear forms as the metric value. Its distance is the modulus of the difference at a chosen place. Formula (4) will follow from finite-dimensional linear algebra on a finite list of coordinates.

#mapref("GreenSpread.local_of_selection   ·   GreenSpread.usual_scale")

#pagebreak()
= 16. The three row norms

Fix a reference anchor and write $G_x$ for a matrix taking local coordinates at $x$ to this reference. Choose a measurable lift over $K$ by normalizing the first nonzero entry. At a fixed place $v in S$ all entries are viewed in $K_v$. We seek nonzero rows $P_D$ on the reference subspaces $U_D$, allowed to depend on $R$, such that the three quantities
$ norm(P_D G_x |_(U_D))_v quad (D=A,B,C) #eqn(6) $
have ratios bounded above and below by positive constants, outside an arbitrarily small area fraction of the radius-$R$ disk. Bounds can depend on that fraction and the place. We take entry norms in the fixed bases of Section 7.

If all three spaces are full, use the same arbitrary nonzero row. Otherwise write $H=U_A$ and let $L$ be the coordinate row with kernel $H$. Our coordinate model gives
$ L G_x=lambda_x L $
for some nonzero scalar. On $B$ and $C$ use the restrictions of $L$, of norms comparable to one in the fixed bases since these subspaces span $V$ together with $H$. Thus the corresponding norms in (6) are comparable to $abs(lambda_x)_v$.

We will choose a row $T$ nonzero on $H$ and a positive real number $b_R$ in the value group so that
$ (norm(T G_x |_(H))_v)/(abs(lambda_x)_v) asymp b_R #eqn(7) $
on most centers. Divide $T|_H$ by a scalar of absolute value $b_R$ to obtain $P_A$. It is enough to get comparison with any positive real scale, since an attained value of the ratio in (7) can then serve as $b_R$.

All constants implicit in the comparison symbol are independent of $R$ and of the center after the stated small exceptional sets are removed.

#pagebreak()
= 17. A diffuse family of full span

Suppose first $D=B$ or $C$ has $U_D=V$. Choose any row $T$ independent of $L$. Assign to its lines the reference values
$ t_i=T(Q_i)/L(Q_i), $
where $Q_i$ is any representative in the reference frame. Use an arbitrary value when the denominator vanishes. The distance is $abs(t_i-t_j)_v$.

Use Sections 14–15 with this family. In the good local windows require a fixed finite list of representatives and that fewer than $l/3$ labels lie on any hyperplane, possible by (1). Discard the labels with zero $L$ value. For each of the others form a local representative $p_i$ with $L(p_i)=1$. They still belong to a fixed finite list. We have
$ t_i-t_j = (T G_x (p_i-p_j))/lambda_x, quad p_i-p_j in H . $

Put $U=T G_x|_H$. All these differences of vectors have bounded norm. For each fixed $i$, all but fewer than $l/3$ of the remaining partners satisfy
$ abs(U(p_i-p_j))_v >= c norm(U)_v $
for one uniform $c>0$. Indeed, if a set of partners has differences spanning $H$, take a basis among them. Solving for $U$ in terms of its values on the basis shows that at least one value attains the claimed bound. There are finitely many possible bases, so the same $c$ works for all. If the differences do not span, those partners lie in a translate inside $L=1$ of a proper subspace of $H$, hence in a proper linear subspace of $V$.

Thus (4) holds with local scale $c norm(U)_v / abs(lambda_x)_v$ and a fixed comparison factor. Formula (5) gives (7). This proof uses neither a topology of limiting ratio distributions nor any control on the sizes of the reference representatives.

#pagebreak()
= 18. Three hyperplanes

Suppose $U_B,U_C$ are both hyperplanes as well. Choose $T$ with kernel $U_B$. Thus
$ T G_x=mu_x T $
for some nonzero $mu_x$. The left side of (7) is a fixed positive multiple of $abs(mu_x/lambda_x)_v$.

If the restrictions of $T,L$ to $U_C$ are dependent, they are proportional by a nonzero factor. Composing with $G_x$, which maps $U_C$ onto itself, shows $mu_x=lambda_x$. Then (7) holds immediately.

Otherwise use the diffuse family $C$ and the same ratio $t_i=T(Q_i)/L(Q_i)$. For the local representatives $p_i$ with $L(p_i)=1$,
$ abs(t_i-t_j)_v=abs(mu_x/lambda_x)_v abs(T(p_i)-T(p_j))_v . $
Again at most $l/3$ of the local representatives have vanishing denominator. For fixed $i$ the equality $T(p_j)=T(p_i)$ puts $p_j$ in the kernel of $T-T(p_i)L$, a proper subspace on $U_C$. Thus fewer than $l/3$ of the remaining labels have this value. All nonzero local differences belong to a fixed finite list. This gives (4), and again (5) proves (7).

#labelt[Combining places.] For every place in the already fixed finite set $S$, choose an allowed failure fraction sufficiently small that in total these fractions sum to less than $0.05$. The good window sizes used in the comparisons need not be the same as those used in constructing the anchors. The comparisons hold for all large $R$ in a typical realization. Constants are fixed after this choice.

We now have (6) simultaneously on at least $95%$ of the radius-$R$ disk. This conclusion applies also at the original real embedding. The remaining arguments will use every place on the same footing.

#pagebreak()
= 19. Comparing representatives at a site

For a vector in the reference frame belonging to role $D$ define
$ h_(v) (Q)=cases(abs(P_(D) (Q))_v & quad v in S, norm(Q)_v & quad v in.not S). $
These functions are homogeneous under scalar multiplication. We only require positivity on the retained labels. The rows for places in $S$ can depend on $R$.

Choose another sufficiently large fixed integer $k$. With probability at least $0.9$, the radius-$k$ disk has the following properties in the retained system, where we have taken $c>0$ small and $C$ large fixed.

+ It contains at least $c k^2$ sites and meets at most $C k$ lines.
+ For each role, fewer than $delta k$ labels lie in any proper subspace of its span.
+ All local representatives meeting the disk lie in a fixed finite list.

Here $delta>0$ is chosen after $c,C,S$ so that $3 abs(S) C delta<c/2$. These assertions follow respectively by spatial averaging, (1) and countability. By spatial averaging a positive fraction of centers of the radius-$R$ disk have all these properties, belong to the anchor set $E$ and satisfy (6).

At such a center, for each place of $S$ and each role divide the restricted row in (6) by one of its entries of largest absolute value. The resulting row has norm one in the fixed basis. Its value on the listed local representatives is bounded above. Outside a proper subspace it is bounded away from zero uniformly on this finite list. As in Section 17, any spanning selection contains a basis, and the finitely many basis inverses give a common lower bound for the largest value.

The exceptional lines cost fewer than $3 abs(S) delta k$ lines and at most $C k$ sites per line by pair uniqueness. There remain at least $c k^2/2$ sites where, writing $p_i,p_j,p_l$ for their listed local representatives, the values
$ h_(v) (G_x p_i), quad h_(v) (G_x p_j), quad h_(v) (G_x p_l) #eqn(8) $
are positive and uniformly comparable for all $v in S$.

#pagebreak()
= 20. The weights on a fixed set of labels

At a place outside $S$, (8) holds up to factors given by the list of local representatives alone. Indeed a scalar multiple of $G_x$ and its inverse are integral there, so that scalar multiple preserves the maximum norm exactly. All ratios of norms in the finite list are bounded above and below place by place. They equal one outside an additional fixed finite set.

Integrate the site count from Section 19 over the acceptable centers. Since each site contributes on area at most $pi k^2$, at least $c' R^2$ distinct sites are obtained in the disk of radius $R+k$ for some $c'>0$. These use $O(R)$ labels. Choose one witnessing center for each.

For each used label choose a nonzero vector $Q_i$ over $K$ in the reference frame, once for all its occurrences. Write the incidence equations in the form
$ Q_i=beta_t Q_j+gamma_t Q_l, quad t=(i,j,l). #eqn(9) $
Both coefficients are nonzero and belong to $K$. Write $W_(v,i)=h_(v) (Q_i)>0$.

The local representatives of the three labels in a witnessing window satisfy the same kind of relation with coefficients drawn from a fixed finite list in $K^times$. Indeed the relation is unique and the three vectors come from a fixed finite list. Write $G_x p_i=a_i Q_i$ and likewise for $j,l$. The first coefficient in (9) is the corresponding local coefficient times $a_j/a_i$. By homogeneity, (8) therefore says that
$ W_(v,i), quad abs(beta_t)_v W_(v,j), quad abs(gamma_t)_v W_(v,l) #eqn(10) $
are comparable with factors $B_v>=1$ independent of $R$ and equal to one away from a fixed finite set of places. More precisely compare each of the last two to the first in both directions. The factors include the finite list of local relation coefficients and their inverses.

All weights can depend on $R$. The bound on their comparisons is uniform. The next step uses only the finite hypothesis (10).

#pagebreak()
= 21. A common neighbor and four comparisons

#theorem(3,"Finite normalization",[
  Let $T$ be a system of at least $n^2/C$ triples, with at most $n$ labels, and each first and last pair used at most once. Assume (9) and (10) in any vector space over $K$. After individual nonzero scalings of the labels in each role, at least $c n^2$ of these triples have the same two coefficients. Here $c>0$ depends just on $C,K$ and the comparison bounds.
])

For a fixed last label $l_0$, take all triples whose first label $i$ is paired with $l_0$ somewhere. Summing these counts over $l_0$ gives the sum of squares of the first-label degrees, by pair uniqueness. Hence some $l_0$ retains at least $n^2/C^2$ triples by Cauchy–Schwarz.

For each retained first label use the incident triple $t_0$ with last label $l_0$ and take $a_i=1/gamma_(t_0)$. At every place $v$, the weight $abs(a_i)_v W_(v,i)$ is within a factor $B_v$ of $W_(v,l_0)$.

For each second label $j$ choose one retained occurrence $t=(i,j,l)$ and take $a_j=a_i beta_t$. For each last label $l$ choose a retained occurrence and take $a_l=a_i gamma_t$. These are choices by role. For unused labels take one. For each second label,
$ abs(a_j)_v W_(v,j) $
is within a factor $B_v^2$ of the original reference weight at $l_0$. The same holds for last labels. The identical bound holds if the defining occurrence is replaced by any other retained triple with that label.

Consequently, for *every* retained triple,
$ abs((a_i beta_t)/a_j)_v <= B_v^4, quad abs((a_i gamma_t)/a_l)_v <= B_v^4. #eqn(11) $

#mapref("GreenScale.first_layer   ·   GreenScale.second_layer   ·   GreenScale.four_steps")

#pagebreak()
= 22. A finite list from height

Apply #web(ht)[Northcott finiteness over a fixed number field] to either ratio in (11). The height used in the verification is the product of $max(1,abs(x)_v)$ over the finite places and of $max(1,abs(x)_v)^(n_v)$ over the infinite ones, with $n_v=2$ at complex places and $1$ at real places. The bound is
$ product_(v " finite") B_v^4 dot product_(v " infinite") B_v^(4 n_v). $
This is a fixed finite number, since almost all $B_v$ are one. Thus both ratios run through a common finite list of size $M$. On a subsystem of size at least $n^2/(C^2 M^2)$ their values are constant. They are the coefficients in the rescaled relation, proving Theorem 3. #ending

#labelt[Ordered pattern.] Return to the $Omega(R^2)$ sites of Section 20. Theorem 3 applies with $n$ an integer of order $R$, using pair uniqueness at crossings. We have distinct projective points, so within each role the rescaled vectors remain distinct. Choose a real linear functional taking distinct values on them, by avoiding finitely many proper hyperplanes in the dual. This is possible in the given real embedding. Write the resulting values as $x_i,y_j,z_l$ in the three roles. They satisfy
$ x_i=beta y_j+gamma z_l $
with fixed nonzero $beta,gamma$ at all the retained sites. At fixed $i$ the last value is an affine function of the middle one with nonzero slope. Ordering these values provides an ordered pattern.

For arbitrarily large $R$ this gives quadratically many sites in a disk of radius $R+k$ on $O(R)$ labels, with constants independent of $R$. Rounding the radius up and increasing the density parameter gives the contradiction to the assumed exclusion. This completes Theorem 1. #ending

#mapref("GreenScale.height_le   ·   GreenScale.in_menu   ·   GreenScale.uniform")

#pagebreak()
= 23. A consequence for two realizations

The arithmetic argument has a finite use outside the stationary setting. Suppose a collection of at least $n^2/C$ ordered triples of $n$ real points has the following properties.

+ In the real plane all triples are collinear with distinct points and at most $k$ of the $n$ points lie on any line.
+ The records form a partial Latin table. In particular every first and last pair determines a unique record.
+ Independently assign distinct projective labels in a vector space over a fixed number field. On the marked triples assume (9) with weights as in (10). The comparison constants are fixed outside the choice of finite example.

Then, for sufficiently large $n$, at least $c n^2$ of the original complete triples lie on a single irreducible cubic in the *real plane*. This conclusion does not need a real embedding of the number field.

Indeed after Theorem 3 the rescaled vector relation can be written
$ F(i)+H(l)=G(j), $
where $F$ is injective on the original marks by projective distinctness. Apply the earlier #web("GroupLabels.lean")[group-label theorem] with the additive group of the vector space. Each first fiber has at most one element, so its crossing bound is one.

In a finite drawing surviving #web(local)[erasure], this gives a uniform exclusion of such models on dense local subsystems. For fixed $C$, every sufficiently large window of lattice radius $m$ has fewer than $m^2/C$ records on any subset of at most $C m$ participating labels admitting such a model. Otherwise the number of labels would be at least $m/C$ by pair uniqueness, so the preceding result would give a single cubic with order $m^2$ complete records in one window.

#mapref("GreenScale.additive_labels   ·   GreenScale.weighted_capture   ·   GreenScale.clear_few")

#pagebreak()
= 24. Sources and verification

#labelt[Geometric and arithmetic strategy.] N. Thrubwell, #web(nt)[_Collinear triples, cubic curves and visibility Ramsey_], Hexagon 2612.01655v1. The proof here follows the subspace choice and majority argument in #web(nt+"#page=40")[§§10–11]. The normalization questions arise in #web(nt+"#page=43")[§§12–13]. We use a single finite ball and a common window for the scale comparison, adapted hyperplane coordinates and four comparisons with a fixed neighbor. This yields a bounded list of coefficients from height.

#labelt[Prior steps.] The theorem on stationary rigidity, the length measure, the offset count and the ergodic conventions are in #web(strips)[Strip averages]. The ranked drawing, erasure and one-order criterion are in #web(local)[Local witness]. The original auxiliary group argument appears in #web("An-extra-equation.pdf")[An extra equation].

#labelt[Formal checks.] The files below follow #web("LiftedChords.lean")[LiftedChords] in the dependency order of the accompanying #web("README.md")[index].

+ #web(wt)[WeightedRelations.lean] contains Theorem 3 and the conclusions of Section 23. The #web("weights-audit.log")[19 local checks] use Mathlib’s #web(ht)[height theory] and Northcott theorem. See also the local height comparison in #web(repo+"blob/4de0f196667d15271dfa32a2fed3e2dd1e876837/proofs/mo-151684.lean#L1662-L1702")[the earlier Matveev formalization]. #wiki("727939482626d7b16659")[Wiki source].
+ #web(mix)[WindowMixing.lean] contains Theorem 2, its weighted form and the finite majority argument. See the #web("mixing-audit.log")[15 local checks] and #wiki("a42134fba3523efa1407")[Wiki source].

The local checks use only the standard axioms of Lean with Mathlib. The Wiki entries are labelled unverified. The stationary part of this argument, including the reduction of matrices at finite places and the construction of the three weights from the line process, is a written proof.
