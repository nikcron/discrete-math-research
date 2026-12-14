#set document(title:"From rankings to separated triples in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[PLANE DRAWINGS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let strips="Strip-averages.pdf"
#let local="Local-witness.pdf"
#let weights="Arithmetic-frames.pdf"
#format[From rankings to separated triples in Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[A proof via local erasure and stationary lines · 13 December 2026]
#v(8pt)

This is the geometric part of a proposed proof of #web(green)[Ben Green’s Problem 69]. It uses the strategy of #web(nt)[Nempnett Thrubwell, _Collinear triples, cubic curves and visibility Ramsey_], a concurrent preprint claiming this result. The argument here incorporates new finite estimates and a different proof of the stationary comparison.

#boxnote[
  #labelt[Claim.] Fix a line cap $k$ and $delta>0$. For a sufficiently large set $A$ of $n$ real planar points with at most $k$ on a line, select at least $delta n^2$ ordered collinear triples of distinct points. Then one irreducible real cubic contains all three marks of at least $c n^2$ of the selected triples, with $c=c(k,delta)>0$.
]

The proof uses three companion notes.

+ #web(local)[One local witness] gives a maximal estimate that permits deletion of every local cubic witness above a fixed cutoff.
+ #web(strips)[Quadratic identities and strip averages] uses four auxiliary labels and derives a number field realization from a stationary obstruction.
+ #web(weights)[Arithmetic frames] obtains the alternative for stationary arrangements used in the last step here.

Together the notes give a written argument. They include extensive locally checked Lean results, with the precise scope recorded at the end. The passage through geometry and stationary processes has not been kernel verified. The unrestricted claim needs independent scrutiny.

#pagebreak()
= 1. Strategy and the finite input

Work by contradiction. There are examples with $n$ tending to infinity in which each irreducible cubic of degree three carries $o(n^2)$ whole selected triples, uniformly. A _label_ means one of the original points, and a _record_ is a selected triple. Its three labels stay fixed even as we change the picture in which we draw the records.

Choose a simple table and three bands as in #web(local)[Local witness, §§1–2]. This preserves order $n^2$ records. The three roles are disjoint, every two positions determine the third, and different records have different supporting lines. The labels are dualized to straight lines and each record gives a site, a concurrence of three assigned lines. Work with the three bands as families and use one line in each family per site. Other lines at a site are allowed.

There is an injective placement of the records on the integer lattice in a square of radius $4n$. Each label has an integer clock of range $[0,6n]$ on its occurrences. The distance between two such occurrences is bounded by the difference in clock values in absolute value. Unless indicated otherwise, lattice distances use the maximum norm, and Euclidean disks use the Euclidean norm.

#labelt[Erasure.] By #web(local)[Theorem 4 of Local witness], after discarding some records we still have order $n^2$ records and a fixed integer $r_0$ with the following property. For every integer $s>=r_0$, every remaining record and every true cubic through its three labels, fewer than $s^2$ labels of that cubic occur in records within lattice distance $s^3$ of the given record. Here a true cubic is an irreducible real polynomial of total degree three, considered through its zero set.

Keep the full bands, including the lines whose records have all been discarded, when computing the placement. In particular it has not changed. The clocks and the drawings of the surviving records still apply.

#mapref("GreenLattice.lattice_part   ·   GreenLattice.erase_or_capture")

#pagebreak()
= 2. Two consequences of erasure

Use the following two facts about any erased system at cutoff $r_0$. They apply in arbitrary integer drawings admitting the erasure estimate.

#lemma(1,"Uniform cubic sparsity",[
Inside a lattice square of radius $R$, no true cubic carries more than $O(R^(4/3))$ complete records there for all sufficiently large $R$.
])

If at least one such record exists, use it as center and take $s=ceil((2R)^(1/3))$. All the labels of its cubic used in the square are seen within $s^3$. Thus there are fewer than $s^2$ such labels and pair uniqueness bounds the complete count by $s^4$. #ending

#lemma(2,"Local exclusions",[
For every fixed $C$, all sufficiently large lattice squares of radius $m$ exclude the following. A subsystem of at least $m^2/C$ records on at most $C m$ labels has either an ordered pattern at one pivot role or the four-label pattern of #web(weights)[Arithmetic frames, §1].
])

In the ordered case, use the pivot as first label. In the other two roles the two orders give monotone matchings, with either sign at each pivot. Apply #web(local)[Theorem 7 of Local witness]. In the four-label case use #web(strips)[Strip averages, §3]. In both cases the number of participating labels is between $m/C$ and $C m$ by pair uniqueness. The stated theorems therefore produce order $m^2$ complete records on one cubic in the original coordinates, contradicting Lemma 1. #ending

These patterns are combinatorial properties of a finite list of marked incidences. In particular an auxiliary drawing is free to use different lines or coordinates. A permutation of the roles preserves the conclusion about whole records. If a mixture of role assignments occurs, one can retain a largest class among the six permutations and adjust $C$ by a constant.

#mapref("GreenLattice.clear_no_order   ·   GreenChords.clear_no_drawing")

#pagebreak()
= 3. The geometric objective

#theorem(3,"Straight lines with separated sites",[
From the surviving sequence in Section 1 we can select, for a sequence $R -> infinity$, systems of $O(R)$ straight lines with $Omega(R^2)$ marked sites in a Euclidean disk of radius $O(R)$. They have fixed positive minimum site separation and fixed positive minimum angle between the three lines at each marked site.

Each system retains its original realization by $O(R)$ point labels with line cap $k$, and in that realization the maximum number of selected records carried by a true cubic is $O(R^(4/3))$.
])

We will prove this using a lattice limit and control of the inverse of the rank drawing. The proof follows #web(nt+"#page=15")[Thrubwell, §4] with several modifications.

+ An unbounded perturbation of the count gives a chart on the *whole plane*. Each track is a graph in a specified direction there.
+ One pair of atomic families suffices for the ordering test. A sign comparison on graphs gives their orders.
+ A finite grid with a longest image edge rules out degenerating cross ratios.
+ We select separated sites first. A strip count gives angular separation without controlling the inverse image of a prescribed physical radius along each of the incident rays.

Once Theorem 3 holds, we can erase a second time in a lattice drawing obtained by rounding the separated physical sites. A Euclidean stationary limit will then inherit both exclusions of Lemma 2. The #web(weights)[stationary alternative] contradicts this. The second erasure is possible because the earlier one guarantees the last assertion of Theorem 3 uniformly over all squares used in the first selection.

#pagebreak()
= 4. A chart on the whole plane

Use physical coordinates $(x,y)$ in the dual picture. Reverse the first coordinate in #web(local)[Local witness, §2], so the lines are $y=h_i x+b_i$ with slopes in increasing order across the three bands $A,B,C$. The slope labels are all distinct. Orient by increasing $x$. To each physical point assign integer counts $U,V,W$, summing over the three bands with contribution
$ beta(y-h_i x-b_i), quad beta(t)=cases(0 & quad t<0,1 & quad t=0,2 & quad t>0). $
The lattice location is $e=(U-W,-V-W)$, injective on the marked sites. For a continuous chart replace $beta(t)$ by
$ F_epsilon (t)=1+t/sqrt(t^2+epsilon^2)+epsilon t . $
Write $E$ for the resulting map. Choose $epsilon>0$ separately for each finite arrangement, so small that at every marked site the sum of absolute errors of *all* line contributions is below $1/100$.

The derivative of the scalar replacement is strictly positive. Write
$ g_A=(1,0), quad g_B=(0,-1), quad g_C=(-1,-1). $
The Jacobian of $E$ is a sum of the matrices $g_D (-h_i,1)$, reading $g_D$ as a column, with positive coefficients. Expanding its determinant in pairs, all within-band contributions vanish. For ordered lines from different bands the determinant of their two rows is positive and the determinant of their two columns is negative. Hence the Jacobian has strictly negative determinant everywhere. The same holds for any choice of strictly positive weights.

In particular $E$ is injective. For two inputs subtract their images and use a positive secant slope for each scalar term, the derivative in case of equality. The resulting difference matrix is invertible. Also $E$ differs by a bounded amount from an invertible linear map, using the terms $epsilon t$. Its image is therefore closed as well as open. This proves it is a global smooth diffeomorphism.

#pagebreak()
= 5. Tracks and their budgets

Call the image under $E$ of an oriented line its track, writing $z=(z_1,z_2)$ in the rank plane. Each track in the indicated band is a graph over the full real range of the following increasing coordinate,
$ l_A=z_2, quad l_B=z_1, quad l_C=z_1-z_2 . $
Indeed for the coordinate in question the terms of its own band disappear. The two other bands have strictly increasing contributions after applying the indicated signs. The linear tails give unbounded range at both ends.

At the integer locations $e$ of the successive surviving sites on the line, the same functional takes strictly increasing integer values. This uses a line of another band incident at one of the endpoints, whose discrete contribution changes strictly in the required direction.

For each consecutive pair of such sites, let $d$ be one plus the sum of absolute changes of all the discrete individual contributions. Every contribution is monotone along a physical line, as a function of its abscissa. The sum of $d$ over all consecutive pairs of all lines is $O(n^2)$. In fact there are $O(n^2)$ incidences and each line accounts for at most $2n$ total variation of the contributions.

The displacement between the two lattice locations has maximum norm at most $d$. Every point of the continuous track between them has distance at most $2d$ from the initial lattice location. To check this, each smoothed contribution is also monotone on that line. Its variation between the endpoints is bounded by the discrete variation plus the two endpoint errors. Sum and use the choice of $epsilon$.

These facts hold even if a large number of crossings with unmarked lines take place between the two sites. They control the intervening pieces without having to record a combinatorial description of each crossing.

#pagebreak()
= 6. The lattice limit

Translate the lattice configuration by putting a uniformly random lattice point of the square of radius $5n$ at the origin. At every vertex record, for each band, the integer displacement to its next and previous vertex along the same label, using an end symbol when necessary. Also record the outgoing budget $d$. At all other places record absence.

Pass to a subsequential limit of these laws. Each countable discrete alphabet can be made compact by adjoining one point. Use the resulting compact metrizable countable product. Invariance under fixed integer translations holds in the limit since the relative symmetric differences of the sampling squares vanish.

The probability of a vertex at zero is bounded below. The end symbols disappear since there were at most $2n$ ends in each band. The uniform mean bound for the sum of outgoing budgets at the origin, applied also to truncations, shows the limiting budgets are finite and integrable. The displacement bound and the same count for incoming displacements exclude infinite symbols as well. All these assertions hold simultaneously at every lattice position by countability.

Almost surely the symbols are finite and satisfy the consistency conditions. In particular every recorded successor has the corresponding predecessor, the increasing coordinates increase by at least one, and the paths in each band through the vertices are infinite in both directions. Almost surely each finite list of recorded entries of a sample can be realized exactly in an original translated configuration with arbitrarily large index. For finite symbols the corresponding cylinder sets are open and closed. There are only countably many such tests.

Take an ergodic component with positive vertex probability and finite expected sum of budgets in which these assertions hold. The decomposition and pointwise ergodic results used here are those recorded in #web(strips)[Strip averages, §5], now for lattice translations. An almost sure assertion about finite realizability passes to almost every component even if the component itself is not a subsequential limit.

#pagebreak()
= 7. A straight line on large scales

Condition on having a vertex at zero. In each band, moving the root to the next vertex on its path preserves the conditional probability law. Partition according to the successor displacement and translate each piece by that displacement. The pieces become the partition according to the negative predecessor displacement. This also proves invertibility.

Apply the pointwise ergodic theorem to the displacement under this map and its inverse. On the indexed path through $z=z_0$ there is almost surely a vector $v$ such that
$ z_j=z+j v+o(abs(j)), quad l_(D) (v)>=1, quad d_j=o(abs(j)) . #eqn(1) $
The last statement follows from integrability of the budget and the first Borel–Cantelli lemma in both directions. The vector, called the velocity, is unchanged on moving along the path. By countability this holds at every vertex.

For fixed $L$ and $tau>0$ call the path at $z$ accurate at radius $r$ when
$ max_(abs(j)<=L r) (norm(z_j-z-j v)+2d_j) <=tau r . #eqn(2) $
Use any fixed compatible Euclidean units, increasing the coefficient of $d_j$ by a fixed factor if the lattice coordinates have been changed. By (1) every such path is accurate for all sufficiently large $r$.

On transferring the finite data of these steps back to an arrangement, the continuous track between the $j$th and next site lies within $tau r$ of $z+j v$, by Section 5 with the corresponding norm constant. Its increasing coordinate covers all the values in any prescribed concentric box of size $O(r)$ for $L$ sufficiently large. Thus the relevant part of the track lies in a thin tube about the predicted line. No other piece can return to this box from beyond the tested range.

The velocities used for comparison are annotations from the limit. The assertions transferred to the original configuration involve only a finite number of lattice entries.

#pagebreak()
= 8. How often the tests can be made

We record three consequences used repeatedly. All fixed sizes and tolerances are chosen before sending the outer scale $R$ to infinity.

#labelt[Density.] A stationary event of positive probability on this ergodic component occurs with its limiting density in any box or disk obtained by dilating a fixed box or disk, almost surely. We use countably many such tests. A finite net gives simultaneous positive lower bounds of order $r^2$ in *every* disk of radius $gamma r$ whose center is in a fixed enlargement of a box of radius $r$. Use disks of half that radius on the net. This holds for all sufficiently large dyadic $r$ at a typical center.

#labelt[Accuracy.] Any fixed positive-frequency class of vertices can be restricted to a positive-frequency subclass with bounded speeds and accuracy at every radius above a fixed threshold, for fixed $L,tau$. Increase the bound and the threshold using (1). In an outer box of size $O(R)$ the count of vertices failing accuracy at scale $R$ is also $o(R^2)$ in probability, even with a tolerance going to zero sufficiently slowly. This follows by stationarity and the first moment of the indicator of failure.

#labelt[Counting labels.] In a box of radius $r$ take vertices with bounded speeds and accurate paths to at least $r$ steps in all three families. Each incident line contributes at least $floor(r)$ distinct vertices in a fixed enlargement. There are $O(r^2)$ lattice positions there and at most three slots per position. Hence the selected vertices use $O(r)$ labels in any transferred realization.

Two selected vertices on the same physical line in the box are at most $O(r)$ steps apart, by the strictly increasing integer coordinate of its band. We always take $L$ large enough to resolve this identity from the steps. Conversely a transferred chain of steps uses one label. Thus whenever a single line is selected several times in the box, its predicted velocity from the limit is consistent.

#pagebreak()
= 9. Two atoms yield an ordered patch

A path direction is its velocity up to scale, considered projectively. Assume first there are two bands with fixed respective directions occurring together with positive frequency at marked vertices. We use the third band for pivots. There is no assumption of distinctness of the two fixed directions.

Restrict to such vertices with all speeds bounded by a fixed constant, retaining positive frequency. Fix a large integer $M$. Require accuracy also at scale $M$ in all three bands with a fixed small tolerance and sufficiently many steps for the tests below. The frequency is bounded below independently of $M$ once $M$ is sufficiently large.

In a much larger box of side $R$, require also accuracy at scale $R$ with tolerance tending slowly to zero. The resulting vertices still have positive density bounded below. Transfer the needed data to one finite arrangement. There are $O(R)$ selected tracks. In either fixed-direction family only $o(R^2)$ crossings of selected tracks of that same family can occur in an enlargement of the working box by a fixed factor.

Indeed, for each first track, any partner meeting it there has its predicted straight line in a strip of width $o(R)$ about the first prediction, by their common direction and accuracy. The partner contributes at least $floor(R)$ distinct vertices in this strip with the width increased by another $o(R)$, inside a larger fixed box. Such a strip contains $o(R^2)$ lattice points, by covering them with unit squares. Thus only $o(R)$ partners are possible for each track. Pairs cross at most once.

Tile the working box by squares of side $M$ ignoring a negligible boundary. A positive fraction of the squares contain at least $c M^2$ retained vertices by the density bound and lattice packing. For $M$ fixed and $R$ large, some such square has no crossing of selected tracks within either of the two fixed-direction families in a prescribed constant enlargement. Each crossing spoils only boundedly many enlarged squares.

#pagebreak()
= 10. Ordering by graph height

The chosen square has $O(M)$ labels by Section 8. In one of the two fixed-direction families use positively oriented orthogonal coordinates whose first coordinate is proportional to the increasing functional of the family. Order its tracks by their graph heights at the abscissa of the center.

The order remains the same throughout the range of abscissae of the selected sites in this square. Indeed the graph pieces over that range lie in a fixed enlargement of the square by accuracy at scale $M$ and the speed bound. To check this, start from a selected site of each track. The desired range is reached in $O(M)$ steps in either direction by the increasing coordinate. The positions of all the intervening pieces are within $O(M)$ by (2). Take the enlargement in Section 9 this large. A change of order would force a crossing.

On a fixed oriented pivot track the crossings with these graphs all have the same sign. The physical slope bands are disjoint and ordered, and the smooth chart has constant orientation. More explicitly, on the pivot track subtract the graph height from its second coordinate at the same abscissa. This continuous function has a unique simple zero at its crossing with the graph, and its sign change there is the same for all graphs of that family. The sign of this change is the determinant sign of the graph and pivot tangents since the graph’s first component increases.

Thus the crossings used in the square occur along that pivot in graph order or its reverse. One sees this by comparing the signs for two graphs at the first of their crossing times with the pivot. Use the same argument for the other fixed-direction family. At each marked vertex the two crossings coincide on the pivot. This yields monotone matchings for the dense subsystem, in violation of Lemma 2 for sufficiently large $M$.

It follows that at least one family has a path direction law with a nonatomic part. Indeed if two families were supported on their countable sets of atoms, one pair of directions would have occurred with positive frequency.

#pagebreak()
= 11. Directions for testing displacements

Fix one family with a nonatomic part in its direction measure. In the rank plane use positively oriented orthogonal coordinates whose first coordinate is proportional to this family’s increasing functional. All its oriented predictions are in one open semicircle. Work inside a small subarc with positive nonatomic mass and a positive lower bound for the first component of a unit direction.

Choose six disjoint narrow closed intervals of directions in this arc, in increasing order and with interiors of positive frequency. These will specify six cut directions. In each gap choose two additional such intervals for witnesses. For the cyclic last gap take both witness intervals just past the last cut interval, still inside the small arc. This is possible by selecting sufficiently many distinct support points of the nonatomic part first. In the open gap between the two witnesses of each pair choose a closed angular wedge of positive width with strict clearance from them. Use its negative too.

#fig(139pt,{
  for i in range(6){
    let a=-49deg + i*17deg
    seg(26pt,74pt,26pt+94pt*calc.cos(a),74pt+75pt*calc.sin(a),c:blue,th:0.9pt)
    let b=a+6deg
    let d=a+11deg
    seg(26pt,74pt,26pt+104pt*calc.cos(b),74pt+75pt*calc.sin(b),c:accent,th:0.6pt)
    seg(26pt,74pt,26pt+104pt*calc.cos(d),74pt+75pt*calc.sin(d),c:accent,th:0.6pt)
  }
  spot(26pt,74pt,[],c:ink)
},[Cut intervals are shown by the blue rays. The green pairs specify smaller sectors in which a displacement can be tested. The last sector also lies in the same oriented semicircle.])

Call the inverse of the continuous chart $T$, composing with a reflection in the physical plane so that $T$ preserves orientation. Further affine normalizations on the physical side are allowed. The prediction tests use just this family of graphs.

For a large rank box of scale $R$, choose a track based near the center with prediction in each cut interval. Require the cuts to be accurate on a suitable fixed enlargement at scale $R$. Fix their physical directions throughout the argument inside this box.

#pagebreak()
= 12. Comparing the physical directions

All witness tracks below are required to be accurate at scale $R$, as well as at the smaller scale at which they are used. Their base vertices are in a fixed enlargement of the outer box. These tests are available from the sets of vertices accurate at every sufficiently large radius in Section 8.

The order of the physical directions of tracks from different chosen intervals is exactly the order of the intervals, with the specified orientation convention. To prove this, take two vertical rank sections at abscissae $-L' R$ and $L' R$, relative to the center of the outer box. For $L'$ sufficiently large, two predicted lines in different intervals appear in opposite orders on the two sections, with height gaps bounded below by a positive constant times $R$.

The assertion persists for the two actual graphs. The first coordinates of the predicted unit vectors are bounded away from zero. A point on a track over the prescribed abscissa differs in height from the corresponding straight prediction by at most a constant times the tube bound in Section 7. Take the step range large enough to reach both sections, then accuracy sufficiently good.

The graphs cross exactly once. Their order on the two sections gives the determinant sign of their oriented tangents at the crossing. Applying $T$ gives the determinant sign of the physical directions. All physical tracks were initially oriented by increasing physical abscissa and hence have directions in a common open semicircle, also after a linear normalization. The determinant signs therefore specify the asserted order.

#labelt[Using both scales.] A witness in a smaller square only has to be compared with the six fixed cuts in the outer box. The order just proved is independent of where the smaller square lies. In particular we need no consistency of predicted angles chosen in different limiting configurations. All tests for a given finite selection come from the same limit window.

The constants depend only on the chosen intervals and on fixed enlargement factors. The rank scale $R$ is taken large after these choices.

#pagebreak()
= 13. Testing a wedge

At a rank scale $r<=R$, consider points $p,q$ in a prescribed enlarged box of size $O(r)$, with $abs(q-p)>=c r$ for a fixed $c>0$. Suppose $q-p$ lies in one of the tested wedges. For each of its two bounding witness intervals use a track with base vertex within $tau' r$ of the midpoint of the two points and with accuracy at scale $r$ in addition to the outer test.

The corresponding two predicted lines separate $p,q$ with fixed opposite determinant signs for the two lines. Indeed lines of those directions through the midpoint leave each endpoint at a distance bounded below by a constant times $c r$, by the angular clearance. Make $tau'$ small enough to preserve these inequalities. By the graph height estimate and (2) they hold for the two graphs with the same signs.

On applying $T$, each physical line therefore separates the two images on the indicated sides. This follows directly by following the vertical segment from the graph point to the test point. It has no other crossing and its initial side is preserved by the orientation. Thus $T(q)-T(p)$ lies between the two physical witness rays. By Section 12 it lies in the corresponding sector between consecutive physical cuts.

For the cyclic gap from the last cut to the first, the far boundary of that physical sector is the *negative* of the first cut. Opposite wedges give opposite displacement sectors. In particular the unoriented statement is projective, preserved under every invertible linear change in the physical plane.

#labelt[Finite tests.] This criterion holds simultaneously for the continuum of pairs under consideration. It suffices to find one accurate witness of each indicated type in every disk of a fine finite net covering the potential midpoints, using half the allowed radius. Section 8 gives this property at every large dyadic scale around a typical center.

In what follows, any finite list of fixed lower distance fractions and enlarged boxes is allowed. The list is fixed before choosing the common tolerances, speed bounds and accuracy threshold for the witnesses.

#pagebreak()
= 14. A longest edge prevents collapse

#lemma(4,"Cut directions",[
Normalize any three physical cut directions to fixed distinct projective directions by a linear map. Then the six directions have a uniform positive lower angular separation.
])

Otherwise, after a subsequence some pair would coalesce. At least three distinct limiting directions exist from the normalization. Add two cuts with limits distinct from the coalescing pair and from each other. In cyclic order, the resulting four directions can be written after a temporary linear change as slopes
$ 0, quad s, quad 1, quad infinity, quad s -> 0^+ . $
Indeed take the coalescing pair first and normalize the first, third and fourth. These three have distinct limits, so the change can be chosen to converge to an invertible linear change. Now multiply the slope by $1/sqrt(s)$. The sector in the gap between the first two cuts shrinks to the horizontal and that in the gap between the last two shrinks to the vertical. This describes the two projective gaps in cyclic order.

Choose rank vectors $h,v$ interior to tested wedges in the respective gaps. Choose a fixed integer $N$ so large that $plus.minus N v-h$ lies in the wedge for $v$ up to sign, and $plus.minus N h-v$ lies in that for $h$ up to sign. Use a square array of $2N$ steps each way in the basis $h,v$, scaled to fit in the outer box. All the indicated test lengths are fixed fractions of $R$.

Let $M>0$ be the longest physical length of any mesh edge after the temporary changes. Suppose the corresponding rank edge goes from $p$ to $p+h$, with the common scale implicit. From $p$ take $N$ steps in one of $plus.minus v$ staying in the mesh, ending at $q$. Both image vectors from the edge endpoints to $T(q)$ have length at most $(N+1)M$ and direction tending to the vertical. Their difference has horizontal component $o(M)$. Yet it is the image edge of length $M$ with direction tending to the horizontal. This is impossible. Interchanging the roles covers a longest edge along $v$. #ending

#pagebreak()
= 15. A finite diagram of the comparison

#fig(160pt,{
  for i in range(7){
    seg(14pt,13pt+i*22pt,146pt,13pt+i*22pt,c:slate,th:0.6pt)
    seg(14pt+i*22pt,13pt,14pt+i*22pt,145pt,c:slate,th:0.6pt)
  }
  seg(58pt,123pt,80pt,123pt,c:col,th:2.5pt)
  seg(58pt,123pt,58pt,57pt,c:blue,th:1.55pt)
  seg(80pt,123pt,58pt,57pt,c:blue,th:1.55pt,dash:true)
  spot(58pt,57pt,[$q$],c:blue,dx:-10pt,dy:-16pt)
  spot(58pt,123pt,[$p$],c:col,dx:-9pt,dy:3pt)
  spot(80pt,123pt,[$p+h$],c:col,dx:8pt,dy:2pt)
},[The array is shown in its own rank basis. Both long legs belong to the same vertical test wedge up to sign. The relevant triangle can be chosen *after* examining all the physical edge lengths.])

The estimate in the preceding lemma uses only a finite number of inequalities. For example, suppose in temporary coordinates the absolute horizontal component of every vertical test vector is at most $epsilon$ times its length and the corresponding statement holds for horizontal tests. A longest horizontal image edge has absolute horizontal component at least $M/2$ if $epsilon<1/2$. The two legs bound this component by
$ 2(N+1)epsilon M . $
Taking $epsilon<1/(4(N+1))$ is already impossible.

This explains the uniformity of the argument. There are finitely many cyclic quadruples and for each we may fix tested wedges within the two gaps and an integer $N$ before observing any of the physical directions. Extra cuts lying in one of the gaps only subdivide its sector. The test for a single adjacent pair within that gap still implies the required sector bound.

We return to the normalization by three fixed cut directions. The three sectors between cuts $1,2$ and $3,4$ and $5,6$ now have pairwise positive projective separation, uniformly in the chosen arrangement.

#pagebreak()
= 16. Comparing distances at one scale

Make a fixed invertible linear change on the rank side so that the three selected wedge interiors contain the unoriented directions
$ H=(1,0), quad V=(0,1), quad D=(1,1). $
A projective change on directions is induced by a linear map. The lattice now has a fixed covolume and all norm comparisons cost fixed factors. The rank tests can be translated back to the original units by changing the constants.

#lemma(5,"Distance comparison",[
Fix $0<c<C$. With a suitable finite list of witness tests near $z$ at scale $r$, the lengths
$ abs(T(q)-T(p)), quad p,q in B(z,C r), quad abs(q-p)>=c r $
are mutually comparable by fixed factors.
])

Use a square mesh of step $epsilon r$ triangulated along $D$ covering a sufficiently large fixed enlargement. The length here means the distance of the two images, whether or not the intervening segment maps to a segment. In every mesh triangle the three physical sides have directions in pairwise separated sectors. By the sine rule its lengths are comparable. Through adjacent triangles all mesh lengths are comparable, since the mesh has a bounded number of steps. All required tests apply to the individual edges.

Longer mesh legs along one of the three directions have physical length comparable to a mesh edge too. The upper bound follows by addition of edge lengths. For the lower bound project the displacements onto the bisector of their common oriented physical sector. This projection has one sign and is at least a fixed multiple of the length in absolute value, since that sector has width bounded away from $pi$. The orientations in Section 13 ensure no reversal.

The enlargement and mesh size are fixed in terms of the rank geometry and the two constants of the lemma. The next section gives the choices needed to include endpoints which are not mesh points.

#pagebreak()
= 17. Rounding the auxiliary triangle

Suppose first $q-p=t H$ where $abs(t)$ is between fixed positive multiples of $r$. Round $p$ and $t$ to a mesh point $p'$ and an integer multiple $t'$ of the mesh step. Set
$ u=p'+t' D, quad v=p'+t' V . $
The segment $u-v=t' H$ is a mesh leg. Choose $epsilon$ so small relative to the minimum $abs(t)/r$ and the wedge interiors that the sides of $p,u,v$ are in the three test wedges up to signs, with lengths bounded below by a fixed fraction of $r$. Their physical lengths are comparable. The triangle $p,q,u$ has the same properties. Hence the desired image length is comparable to a mesh edge.

For the other two directions use the same construction. More precisely write the desired direction vector as $A-B$, using the other two up to sign. This is possible by $H=D-V$, $V=D-H$ and $D=H-(-V)$. Use $u=p'+t' A$ and $v=p'+t' B$.

For an arbitrary displacement $q-p$ choose as basis the two directions other than the one nearest to it projectively. Both coordinates have magnitudes between fixed positive multiples of $r$. The lower bound follows because the projective distances to the two chosen directions are bounded below. The upper bound follows from boundedness of the three possible inverse basis matrices. Use the resulting two legs. Their physical images cannot substantially cancel by projective separation, so their sum has comparable length as well. This proves Lemma 5. #ending

#labelt[Order of choices.] First bound the legs in the last paragraph and the size of the auxiliary triangles. Fix a mesh small enough for their wedge tests. Only then specify the minimum relative length and the enlargement required of Section 13, including the mesh edges themselves. The number of comparisons may be large but is independent of every scale.

#pagebreak()
= 18. Size and area of an image

For a square $Q$ of side $r$ within distance $5r$ of a tested center, let $d_Q$ be the diameter of $T(Q)$. Apply Lemma 5 to compare distances from the square center to its boundary. The largest of those image distances bounds the distance from the image center to any point of $T(Q)$, since an interior point cannot maximize distance. The smallest is a radius of an inscribed disk about the image center. Both are comparable to $d_Q$.

In particular
$ d_Q^2 <= C_0 " area"(T(Q)). #eqn(3) $
By the same comparison, the image of any point of the middle half of $Q$ is at distance at least $c_0 d_Q$ from the image of its boundary. Here and below a central fraction denotes a concentric square with that fraction of the side.

Take the outer working square $Q_0$ of side $R$, centered at zero in the new rank units. Use the outer-scale tests also on a fixed enlargement. Translate and dilate in the physical plane so that $T(0)=0$ and $abs(T(R H))=R$. Then the image of $Q_0$ lies inside a disk of radius $C_1 R$. Any horizontal segment across $Q_0$ has endpoints with image distance at least $c_1 R$. These constants are fixed by the macroscopic distance comparisons.

#labelt[Uniform test list.] Use (3) and the related interior statement with the same constants for all the squares near any tested center at scale $r$. This requires just one pair of fixed constants for Lemma 5. The outer tests use only finitely many additional constants. All estimates continue to hold for squares at the smallest scale chosen later.

Our next objective is a large number of bounded-size squares whose images retain a positive fraction of the square side in these normalized physical units.

#pagebreak()
= 19. Selecting good centers at all scales

Use the positive-frequency set of eligible vertices obtained by imposing an upper speed bound on the three paths. Its density can be fixed in advance. If necessary increase the bound so the individual witness classes also have positive frequency after their own speed and accuracy tests.

Fix all tests of Sections 11–18. Use witnesses accurate at every sufficiently large radius for the necessary tolerances, so that even a witness used at a small radius is comparable at the outer scale with the cut tracks. Such witnesses have positive frequencies by (1).

Given $eta>0$, choose a fixed large dyadic $K$ so that a typical lattice center is good with probability at least $1-eta$. Here good means that at all dyadic scales $r>=K$ the necessary witnesses at that scale are available, and every disk of radius $r/32$ within a fixed large enlargement has at least $c_2 r^2$ eligible vertices. This follows from the net argument of Section 8. The constant $c_2>0$ is fixed independently of $eta,K$. One can equivalently use finitely many slightly smaller test disks at each scale. In particular every square considered in Section 18 has this lower count in its central quarter.

As $R$ runs through large dyadic multiples of $K$, we may choose a limiting picture with the following simultaneous properties.
+ At most a $2 eta$ fraction of the lattice centers in the working square are bad.
+ All the outer tests hold, including the fixed cuts and any enlarged regions.
+ All but $o(R^2)$ eligible vertices in the working square have accurate paths at scale $R$ in all three families.

The first two properties hold with probability tending to one by the spatial theorem, the last by Section 8. A fixed sufficiently small tolerance suffices for the last property. Transfer the needed data at scales $K$ through $R$ to an original arrangement. Although goodness was defined through infinitely many tests, only finitely many witness vertices and path steps are needed for this transfer. Mark each selected good center as such for this finite construction.

#pagebreak()
= 20. Stopping squares

Subdivide $Q_0$ into four equal squares repeatedly. Stop at side $K$, or earlier if the square contains no good center. A terminal square of side $r_Q$ either contains a good center or has a parent containing one. Thus in either case its distance from such a center is at most $5 r_Q$. All the estimates from Section 18 apply.

The interiors of the physical images of the terminal squares are disjoint. The boundaries have area zero because $T$ is smooth. By (3) and the bound on $T(Q_0)$,
$ sum_Q d_Q^2 <= C_3 R^2. #eqn(4) $
On each horizontal segment across the working square the distance of the endpoint images is at least $c_1 R$. Bound it by the sum of the diameters of the squares traversed, using the images of their shared boundary points. Integrate over the vertical coordinate to obtain
$ sum_Q r_Q d_Q >= c_1 R^2. #eqn(5) $

The squares with no good center have total area $O(eta R^2)$. Indeed a square of side at least $K$ contains at least a fixed constant times its area in interior lattice points once $K$ exceeds a fixed lattice constant. All those points are bad and their sets are disjoint. By (4) and Cauchy–Schwarz, such squares account for at most $O(sqrt(eta) R^2)$ in (5).

Choose $eta$ sufficiently small and only then take $K$ as above. The other squares all have side $K$. Those with $d_Q<c_3 K$ contribute at most $c_3 R^2$ to (5). Taking $c_3$ sufficiently small and using Cauchy–Schwarz again yields
$ abs(setof(Q : Q " contains a good center and " d_Q>= c_3 K)) >= c_4 R^2/K^2 . #eqn(6) $
Every constant needed before the choice of $eta$ was fixed by the direction and distance tests.

#pagebreak()
= 21. Choosing separated sites

Each of the squares in (6) has at least $c_2 K^2$ eligible vertices in its central quarter. The exceptional $o(R^2)$ vertices in the last test of Section 19 can exhaust this supply in only $o(R^2/K^2)$ squares. Choose a remaining vertex from each of the other squares.

Its smooth chart location is in the middle half, since its error from the integer location is bounded and $K$ can be taken large even after the fixed change in rank units. Its physical position is therefore at distance at least $c_0 c_3 K$ from the boundary of the corresponding image square. As the interiors of the images are disjoint, the chosen physical sites are separated by a fixed positive distance. They lie in a disk of radius $O(R)$ by Section 18.

There are $Omega(R^2)$ chosen sites because $K$ is fixed. Their labels number $O(R)$ by the outer accuracy test and the counting argument of Section 8. They are still assigned to the original real straight lines up to one common invertible affine change.

#labelt[Retaining the cubic bound.] Before this affine change we were working in a rank square of side $R$, in a fixed linear change of lattice units. The corresponding lattice locations all belong to a square of radius $O(R)$ in the original lattice. Lemma 1 gives the bound $O(R^(4/3))$ for every true cubic in the original point plane.

The next section derives the angle estimate directly from the selected physical sites. It is not necessary to control the angles of the original lines at every lattice position.

#pagebreak()
= 22. Separation of directions

#lemma(6,"A strip bound",[
Suppose $N>=a R^2$ marked triples of at most $b R$ lines are assigned distinct sites in a disk of radius $b R$. The sites are separated by distance at least $d>0$. For fixed $a,b,d$ and all sufficiently large $R$, at least $a R^2/2$ of the sites have a fixed positive lower bound on all three angles.
])

Here incidence counts only the three assigned lines at each mark. Ignore sites using any line assigned to fewer than $a R/(4b)$ of the original marks. This loses at most $a R^2/4$ sites. Call the other lines rich. If two rich lines meet at a mark with angle at most $epsilon$, all the original marks of the second lie within distance $2 b epsilon R$ of the first.

The strip in the disk contains $O_(b,d)(epsilon R^2+R)$ marks. For example, put disjoint disks of radius $d/3$ at their centers and bound the area of their union by the area of the enlarged strip in a slightly larger disk. Each mark is assigned to just three lines. Hence there are $O_(a,b,d)(epsilon R+1)$ possible rich partners per first line. Each pair crosses at most once. Summing gives $O_(a,b,d)(epsilon R^2+R)$ sites with such a small angle between rich lines. Take $epsilon$ small before taking $R$ large. #ending

Apply Lemma 6 to Section 21. This proves Theorem 3. #ending

#labelt[Fixing the slope chart.] Partition the unoriented direction circle into finitely many short arcs of width less than one tenth of the angle bound. Keep a positive fraction of sites using the same ordered triple of arcs, in their original roles. The closures of these arcs are disjoint. A fixed rotation puts them in a bounded slope chart. If necessary take a subsequence so that the same choice works for the whole sequence. Each label is still associated with just one role.

#pagebreak()
= 23. Erasing in the straight-line drawing

Scale the physical positions by a fixed factor so distinct sites have maximum-norm separation at least four. Place them on the integer lattice by rounding both coordinates. This is injective. For each line list its occurrences in order along the line and use as clock readings the successive partial sums of maximum-norm lattice distances between consecutive rounded occurrences, starting at zero.

The clock range is $O(R)$ uniformly. The sum of unrounded Euclidean distances along each line inside the physical disk is $O(R)$, and each rounding error costs a bounded amount per site. The number of sites on the line is also $O(R)$ by separation.

The selected labels are at most $n'=ceil(B R)$ in number for some fixed $B$. The same records form a simple table in their original capped realization. They have density bounded below relative to $(n')^2$ and clocks of range at most $D n'$ for some fixed $D$. No true cubic in the *original* realization contains more than $O(R^(4/3))$ of these whole records.

Apply erasure once again, now to these integer placements with size parameter $n'$. The alternative of a global cubic carrying order $(n')^2$ records is impossible for all sufficiently large $R$. We obtain a surviving positive density with a fixed new cutoff. Keep also the unrounded physical sites. They remain separated and the angles remain bounded below.

#labelt[Consequences.] Every physical disk of radius $r>=1$ has its surviving sites represented inside a lattice square of radius at most $r+2$, using a rounded center. Hence both local pattern exclusions of Lemma 2 hold in these physical disks for all sufficiently large integer radii, for every fixed density parameter. The constants are uniform throughout the sequence. No relation between physical closeness and closeness in the first rank chart is needed.

#pagebreak()
= 24. A stationary line process

Put a uniformly random origin in a square of side $H R$ containing the physical disk with a margin of order $R$, for fixed sufficiently large $H$. Keep only lines used at surviving sites. Give them independent tags uniform on $[0,1]$. Record a counting measure on the line parameters, role and tag. Record another on the sites, each carrying the ordered triple of tags of its incident labels.

For fixed $r>=1$ the mean number of lines hitting $D_r$ about the new origin is $O(r)$, since each of the $O(R)$ lines contributes the relative area of a strip of width $2r$. The site process has uniformly bounded counts on each compact set by separation. The expected number of sites in the unit disk stays bounded below by the margin and the density of sites.

Take a subsequential limit in distribution for vague convergence of the two counting measures. For clarity, the parameter spaces are locally compact separable metric spaces, with bounded closed slope charts and compact tag spaces. Local count bounds in probability imply tightness. Choose increasing compact windows covering the spaces by their interiors, require sufficiently large bounds with summable small failure probabilities, and use diagonal compactness of bounded point lists on compact sets. Taking the closure gives a compact set of counting measures in the vague topology. This proves tightness for each prescribed error. Use the usual weak compactness theorem for probability laws on Polish spaces.

Translation by a fixed vector changes the sampling law in total variation by $o(1)$ and acts continuously on the counting measures. The limit law is stationary. Compactly supported continuous tests and truncation give the finite mean local line counts. Testing the sites with a continuous function supported in the unit disk of positive integral gives positive intensity since the local counts are uniformly bounded. The site separation and the separated slope ranges persist by closedness.

Labels with the same limiting slope and intercept are treated separately until Section 26.

#pagebreak()
= 25. Identifying the incidences

Almost surely no two lines of the limiting counting measure have the same tag. Indeed, on a fixed enlarged compact window first discard the event of more than $N$ lines there at a probability cost $O(1/N)$, with the window fixed. In the finite pictures, the probability of some pair of tags at separation below $epsilon$ on the remaining event is at most $2 N^2 epsilon$ by independence. The event that two such lines occur in an open window with tag distance strictly below $epsilon$ is open, including multiplicities. Apply the open-set inequality for weak convergence, send $epsilon$ to zero and then let $N$ increase. Take countably many windows.

For almost every limiting picture, every finite collection of its marked incidences in a disk of radius $r$ can be realized with the very same incidence names in a finite picture in a disk of radius $r+1$. Here is the precise meaning of that assertion.

Take a typical picture in the topological support of the limiting law. There is a sequence of the translated finite pictures converging vaguely to it. Indeed every basic open neighborhood has positive limiting probability, hence is attained for sufficiently large indices. In a slightly enlarged window with no boundary atoms the finite points of each counting measure match the limits with multiplicities. All lines incident to sites in the radius-$r$ disk have parameters in a fixed compact subset of line space, by the slope bound. Thus the three limiting tags at a site belong to lines meeting that site, by compactness and closedness of the concurrence equation.

The finitely many lines relevant in this larger disk have distinct tags in the limit. In the approximating pictures each has an isolating tag neighborhood *in that window*. Each subsequent occurrence of the tag at the finitely many sites therefore matches the very same line. Distinct relevant lines are matched to distinct lines. This proves the incidence assertion. It includes any pair of distinct labels whose underlying lines coincide in the limit.

Neither the positions in the original point realization nor any auxiliary real numbers used to certify a pattern have to converge.

#pagebreak()
= 26. The contradiction

Give each label an additional independent continuous random tag and retain the least such tag in every class of geometrically coincident lines. This is a stationary operation. One can enumerate locally finite line sets measurably and use the product law of tags, which does not depend on the enumeration. Drop sites using discarded labels.

Each class is finite by local finiteness. The three lines at a site have different directions. Thus conditional on the original picture its survival probability is the reciprocal of the product of three finite positive multiplicities. The expected surviving site count in a unit square is positive. We now have a stationary process of distinct lines with the same separation bounds. Each remaining finite incidence pattern still transfers as in Section 25.

Take an ergodic component with positive intensity and finite local first moments, using the decomposition described in #web(strips)[Strip averages, §5]. For almost every such component the following two exclusions hold for all fixed integral parameters $C$, since they held on a set of full measure before decomposition.

Indeed any dense subsystem in a disk of sufficiently large integer radius admitting one of the patterns of Lemma 2 transfers to the finite pictures by Section 25. The order or the four auxiliary labels on the finite list transfer without change. Increasing the radius by one and then rounding the sites costs only fixed factors in the scale, so the uniform exclusions from Section 23 apply. Consequently neither kind of pattern can occur at arbitrarily large radii with a fixed positive density.

This contradicts #web(weights)[Arithmetic frames, Theorem 1]. It proves the selected-triple claim on the first page, subject to the geometric and stationary arguments in this note and its companions. #ending

#pagebreak()
= 27. Returning to Green’s question

Given at least $delta n^2$ ordered pairs with a third collinear point in a set satisfying the cap, select a single such point per pair. This gives at least $delta n^2$ distinct ordered triples of distinct points. Choosing one per supporting line loses at most a factor $k(k-1)$ for $k>=3$. For the general selected-triple formulation on the front page the analogous factor is at most $k(k-1)(k-2)$. The coloring and band choices have the further constant costs recorded in #web(local)[Local witness, §§1–2].

The contradiction proves that for all large sizes a true cubic carries at least $c n^2$ whole selected records in the simple table, for some $c>0$ depending only on the initial parameters. If no such constants existed we could choose an unbounded sequence with maximum proportion tending to zero, exactly as in Section 1. By pair uniqueness at least $sqrt(c) n$ points of the original set lie on that cubic.

For bounded positive sizes one point lies on a nonzero polynomial of degree one, so decreasing the constant to at most the reciprocal of the size threshold covers all of them. The empty set is covered by the constant polynomial one. For a cap below three the positive-density hypothesis is impossible at positive size. This is the statement of #web(green)[Problem 69], including the small cases and with the ordered-pair convention.

#labelt[Uniformity.] The argument gives no effective size threshold or explicit density constant for the unrestricted question. The constants for both erasures are uniform along the sequences on which they are used. The order and label patterns extracted in the stationary step can be different at different radii. All that matters is a bounded inverse density along an unbounded sequence of radii on a single realization. This is precisely what the simultaneous exclusions forbid.

#pagebreak()
= 28. Dependency guide

The following lists the steps in the order in which a possible gap can be checked.

+ #web(local)[Local witness, §§4–8] proves the square growth estimate and erasure. The rank coordinates, injectivity and discrete clock and the reduction to simple tables are also checked in the local Lean files.
+ #web(local)[Local witness, §§11–13] and #web(strips)[Strip averages, §§2–4] turn either finite incidence pattern into whole records on a cubic in the original capped configuration. The transfer uses the original labels even when the subsequent limit is geometrically degenerate.
+ Sections 4–22 of this note use the geometry of the rank drawing to extract separated sites. The finite limit tests in Sections 6–8 are about paths, lattice counts and their budgets. The simultaneous deletion estimate gives the cubic bound throughout the working square without retaining curves in the limit.
+ Sections 23–26 turn that bound into a stationary system excluding both patterns. This use of separation requires the second erasure.
+ #web(strips)[Strip averages, §§5–24] uses the four-label exclusion to obtain a rigid projective lift of a connected subsystem. The key estimates are the scalar classification in §10 and the transverse strip identity in §§16–18.
+ #web(weights)[Arithmetic frames, §§5–20] produces uniformly comparable local weights over a number field. Its §§2–4 give the metric comparison and §§21–22 convert the weights into a dense ordered subsystem. This closes the contradiction.

The mathematical inputs in the earlier Lean modules include the table theorem of #web(webbase)[CongressionalInsights] and the extraction arguments credited in #web("Layers.lean")[Layers.lean]. The complete local dependency chain and the verification commands are recorded in the accompanying #web("README.md")[index].

#pagebreak()
= 29. Provenance and scope

#labelt[Primary source.] N. Thrubwell, #web(nt)[_Collinear triples, cubic curves and visibility Ramsey_], Hexagon 2612.01655v1. The preprint was encountered during this work and is the source of the overall strategy for the unrestricted claim. The author in turn acknowledges a stationary arithmetic approach developed for the #web("https://github.com/epoch-research/LeanOpenProblems-results/tree/main/runs/bloom68-gpt62astra-long-trajectory/b68p-seq-e101-0jjt5flxutgujf23/Erdos101.erdos_101")[Epoch solution on four-point lines].

The argument in this note follows #web(nt+"#page=15")[Thrubwell, §4] for normalization by direction tests, the triangular mesh and the stopping squares. The compactness argument of Sections 24–26 here follows #web(nt+"#page=27")[§6 of that manuscript]. The variations in the present proof are listed in Section 3 and in the other three notes. No priority claim is intended.

#labelt[Standard results.] We use Birkhoff’s theorem for the successor map, the pointwise ergodic theorem of #web(lin)[Lindenstrauss] for spatial averages, ergodic decomposition as in #web(erg)[Greschonig and Schmidt] and the usual compactness and open-set theorems for weak convergence of probability measures.

#labelt[Status.] The written argument here combines these inputs with the finite results developed in this project. The following Lean files are particularly relevant.

+ #web("LocalWindows.lean")[LocalWindows] and #web("RankLattice.lean")[RankLattice] give the maximal bound, the ranked reduction and one local order test.
+ #web("LiftedChords.lean")[LiftedChords] gives the four-label recovery and compatibility of the scalar identities under explicit recurrence assumptions.
+ #web("WeightedRelations.lean")[WeightedRelations] and #web("WindowMixing.lean")[WindowMixing] give the finite scale comparison and height arguments.

The local computations certify these declarations. They do not certify every passage of this written proof. In particular there is no claim of a complete Lean verification of Green 69.
