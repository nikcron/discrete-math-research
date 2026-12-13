#set document(title:"One algebraic mark in a collinear triple",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ONE ALGEBRAIC MARK]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let two=[_Two algebraic ends and an arbitrary pivot_]
#let one=[_One endpoint in the inverse orchard problem_]
#let wide=[$(2 k d)^B n^(2-c)$]
#format[One algebraic mark \ in a collinear triple]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Let $n$ points in the real plane have at most $k$ points on a line. Count collinear triples *having at least one mark* on the zero set of a nonzero polynomial of degree $d$. Apart from at most #wide exceptions, all three marks of each such triple lie together on one irreducible cubic factor of that same polynomial. Both $B$ and $c>0$ are absolute.
]
#fig(133pt,{
  for i in range(-9,10){
    let x(i)=81pt+0.23pt*i*i
    let y(i)=68pt+6pt*i
    seg(x(i),y(i),x(i+1),y(i+1),th:1.75pt)
  }
  for i in (-6,-4,-1,2,4,7){
    let x=81pt+0.23pt*i*i
    let y=68pt+6pt*i
    let b=if calc.even(i){0.025*i - 0.06}else{0.024*i+0.07}
    let u=21pt+4pt*calc.rem(i+10,4)
    let v=143pt+5pt*calc.rem(i+10,5)
    seg(u,y+b*(u - x),v,y+b*(v - x),c:slate,th:1.15pt)
    spot(x,y,[],c:accent)
    spot(u,y+b*(u - x),[],c:blue)
    spot(v,y+b*(v - x),[],c:col)
  }
},[#labelt[Only the pivot is prescribed.] On each record choose one mark on the curve as the pivot. The two other marks are initially free. We recover a second curve by keeping a small family of pivots fixed and testing grids of an absolute size.])
== The gain
One may take the degree as large as a small absolute power of $n$. In particular, if at least $delta n^2$ selected triples touch this curve, one of its cubic factors contains all three marks of at least $delta^2 n^2/(4k)$ of those triples for sufficiently large $n$.

This is a quantitative refinement of the fixed-degree removal statement in _Cubic pieces_. It uses the two-end bound in the accompanying #two and an estimate for weighted pairs on a cone.
#v(1fr)
#tag[WRITTEN PROOF  ·  GREEN 69  ·  REAL PLANE]
#pagebreak()
= 1. The exceptional records
Let $A subset.eq RR^2$ have $n>=1$ elements and at most $k>=1$ on a line. A *record* is an ordered triple of distinct collinear elements of $A$.

#theorem(1,[One mark])[
Let $J$ be a nonzero real polynomial of degree at most $d>=1$. The number of records touching $J=0$ and failing to lie entirely on a single irreducible cubic factor of $J$ is at most
$ (2 k d)^B n^(2-c). #eqn(1) $
The constants $B>=1,c>0$ are absolute.
]

#theorem(2,[One factor])[
There is an absolute $epsilon>0$ such that the following holds for each fixed $k,delta>0$ and every sufficiently large $n$. Suppose a supplied table has at least $delta n^2$ records each touching the zero set of one nonzero polynomial of degree at most $n^epsilon$. Then one irreducible cubic factor contains all three marks of at least
$ (delta^2)/(4k) n^2 #eqn(2) $
of the supplied records.
]

In particular, $delta n^2$ rich ordered pairs with at least one endpoint on the given curve suffice. Pick just one third mark for each such pair. The conclusion even allows the mark on the curve to be the *third* mark instead.

== Relation to Green 69
If one can place a small positive fraction of the participating marks on a curve of degree at most $n^epsilon$ after trimming to positive linear degree, the two theorems apply. No restriction is needed on their fields of definition, coordinate projections, or angular orders. The existence of such a curve for arbitrary input is unresolved.
#pagebreak()
= 2. Two inputs
We give their exact forms to separate the new quantitative step from the earlier work.

#lemma(3,[Two algebraic marks])[
For a nonzero polynomial $R$ of degree at most $D>=1$, the number of records with two or more marks on $R=0$, but without all three on one irreducible cubic factor of $R$, is at most
$ (2 k D)^b n^(2-1/14) #eqn(3) $
with $b$ absolute.
]
This is Theorem 1 of #two. Its proof uses the rank of the constraints from two records sharing an end. The power saving and polynomial dependence on $D$ are both important.

#lemma(4,[A balanced rectangle])[
There is an absolute integer $h>=2$ with the following property. At the rows and columns of an $h times h$ grid put points $Y_i,Z_j$ and invertible real two by two matrices $M_i,N_j$, respectively. Suppose $Y_i!=Z_j$ and
$ r_(i j) N_j=lambda_(i j) r_(i j) M_i #eqn(4) $
at every position, where $r_(i j)$ is a nonzero row perpendicular to $Z_j-Y_i$. Some two distinct row indices and two distinct column indices give
$ lambda_(i j) lambda_(i'j')=lambda_(i j') lambda_(i'j). #eqn(5) $
]
This is Theorem 3 of #one. The result is checked in Lean as #lean("GreenPivot.grid_bound"). The number $h$ is independent even of the line cap. Repetitions within either list are allowed.

We also use the elementary fixed-dimensional polynomial counting facts in §§3–4 of #two, in particular the polynomial bound on isolated points. The inverse function theorem and plane Bézout will be used in their usual forms.
#pagebreak()
= 3. Weighted pairs on a cone
We write $U≲_d V$ to mean $U<= (2 d)^b V$ for an absolute $b$. The exponent may vary from line to line. Write $≲$ for an absolute constant factor. Constants depending on the fixed $h$ of Lemma 4 are absolute.

A *simple table* of records $(Y,P,Z)$ has at most one record on any given carrier line. Call $P$ its pivot. We shall study the case $P in F$, for a fixed absolutely irreducible plane curve $F$ of degree $2<=e<=d$.

#lemma(5,[Weighted pairs])[
Suppose the first and last roles each have at most $M>=1$ available marks. For arbitrary nonzero real weights $s_Y,t_Z$ the number of records of a simple table with $P in F$ and
$ s_(Y) (Y-P)=t_(Z) (Z-P) #eqn(6) $
is $≲_d M^(5/3)$. The pivot set may have any size.
]

#labelt[Proof.] Let $H$ be the homogeneous equation of the cone over $F$ in three variables. Lift the two lists of ends to
$ U_Y=s_(Y) (Y,1), quad V_Z=t_(Z) (Z,1). $
Each list still has distinct points. On any counted record $s_Y!=t_Z$, since $Y!=Z$. Equation (6) gives
$ U_Y-V_Z=(s_Y-t_Z)(P,1), quad H(U_Y-V_Z)=0. #eqn(7) $

For fixed $Y$, different neighbors $Z$ give different pivots, by simplicity. We will count the equations on $U_Y$ from three neighbors at a time. Their gradients are governed by the polar curves of $H$.
#pagebreak()
= 4. Three independent gradients
For any nonzero vector $w in RR^3$ the homogeneous polynomial $w dot nabla H$ is nonzero. Otherwise an invertible linear change makes $H$ independent of one variable. A binary form of degree at least two splits over $CC$, contradicting absolute irreducibility. Homogenization preserves irreducibility here because the homogenizing variable does not divide the degree-$e$ form.

It follows from Bézout that at most $e(e-1)$ pivots satisfy
$ H(P,1)=0, quad w dot nabla H(P,1)=0. $
This includes all singular points. By (7), the gradient rows $nabla H(U_Y-V_Z)$ for a fixed $Y$ thus have at most $e(e-1)$ occurrences in any proper linear subspace.

If $Y$ has $L>=2 e^2$ counted neighbors, choose successively three with independent gradient rows. At each step at least $L/2$ choices remain. Each ordered triple of chosen $Z$ values allows $≲_d 1$ choices of $Y$. Indeed $U=U_Y$ is an isolated solution of
$ H(U-V_(Z_1))=H(U-V_(Z_2))=H(U-V_(Z_3))=0 $
by the inverse function theorem. Use the fixed-dimensional isolated-point bound from §2. Distinct choices of $Y$ give distinct solutions $U$.

Consequently $sum_(Y:L_Y>=2e^2) L_Y^3 ≲_d M^3$. By Hölder the corresponding sum of degrees is $≲_d M^(2/3) M$. The smaller degrees add at most $2e^2 M$. This proves Lemma 5. #ending

#boxnote[
Neither the spread of the weights nor their signs enter the estimate. It is the distinctness of the observed directions $(P,1)$ at a fixed lifted end which controls rank loss.
]
#pagebreak()
= 5. Holding a small set of pivots fixed
Let $B$ be any set of at most $m>=1$ prescribed pivots. A complete grid in a simple table is a list of first ends $Y_i$ and last ends $Z_j$, for $1<=i,j<=h$, with records $(Y_i,P_(i j),Z_j)$ at every position and $P_(i j) in B$. Write
$ Z_j-P_(i j)=lambda_(i j)(Y_i-P_(i j)). #eqn(8) $
These ratios are well defined and avoid zero and one.

#lemma(6,[Uniform exception])[
For each $B$ there is a nonzero polynomial $W_B$ of degree $≲ m^(h^2)$ such that every complete grid whose ends all avoid $W_B=0$ has a balanced rectangle as in (5).
]

#labelt[Proof.] First fix the assignment of the $h^2$ pivots to positions. Regard the $2h$ end marks as variables, allowing coincidences in the auxiliary system
$ [Y_i-P_(i j), Z_j-P_(i j)] =0. #eqn(9) $
Brackets denote determinants. A motion assigns a vector to each variable satisfying the linearization of (9), holding the pivots fixed.

Call a position in the end lists blocked if the possible velocities there do not fill $RR^2$. For any one position, the set of its values in realizations blocking it has a fixed-dimensional real formula with an absolute bound on degrees and length. For example, quantify the other coordinates, a forbidden velocity and the possible motions.

This set has empty interior. Otherwise on an open box in the two coordinates of that position one could choose the remaining coordinates analytically, giving blocked realizations throughout. This selection follows by the cylindrical argument of Lemma 8 of #two, choosing root sections or points inside intervals successively. Differentiating the selected realization in both coordinate directions realizes both unit velocities, a contradiction.
#pagebreak()
= 6. Combining motions in one grid
The empty-interior bound in Lemma 3 of #two gives a nonzero polynomial of absolutely bounded degree vanishing on the blocked values of the specified position. Multiply these polynomials over the $2h$ positions and at most $m^(h^2)$ assignments of pivot marks. Use $1$ for an empty product. The resulting $W_B$ has the asserted degree bound.

When every end avoids $W_B=0$, velocity evaluation at every position is onto. Take two motions whose velocity vectors are independent at every position simultaneously. For one position the failure of independence is the zero set of a nonzero polynomial on the product of two copies of the motion space. A finite union of these failures cannot cover that space.

Use the two velocity vectors as columns of the matrices $M_i,N_j$. The linearization of (9) reads, for each motion,
$ [Y_i-P_(i j),dot(Z)_j]=[Z_j-P_(i j),dot(Y)_i]. $
Using (8), this gives precisely (4) with a normal to the carrier. Lemma 4 applies, proving Lemma 6. #ending

#fig(123pt,{
  for i in range(5){
    seg(25pt,17pt+21pt*i,145pt,17pt+21pt*i,c:slate)
    seg(25pt+30pt*i,17pt,25pt+30pt*i,101pt,c:slate)
  }
  for x in (55pt,145pt){
    seg(x,17pt,x,80pt,c:blue,th:1.55pt)
  }
  for y in (17pt,80pt){
    seg(55pt,y,145pt,y,c:blue,th:1.55pt)
  }
  for x in (55pt,145pt){
    for y in (17pt,80pt){spot(x,y,[],c:col)}
  }
},[#labelt[Why the size of the test matters.] Each complete grid needs its own two motions. The resulting rectangle identity uses just the four original ratios and can therefore be counted across grids with different motions.])

Testing only grids of this absolute size bounds the degree of the exceptional curve by a fixed power of $m$ times a constant. This is what permits $m$ to grow with the degree of $F$ and with the reciprocal density.
#pagebreak()
= 7. A local power saving
#lemma(7,[Avoiding the exceptional curve])[
In a simple table let the pivot set be contained in $B subset.eq F$ with $abs(B)<=m$. Suppose each of the two end lists has size at most $M$, and all the ends avoid $W_B=0$. Then the number of records is at most
$ ≲_d M^(2-sigma), quad sigma=1/(3h^2). #eqn(10) $
]

#labelt[Proof.] Pad the two lists to length $M$ by unused dummy vertices. Regard the table as a bipartite graph between the lists, with edge density $eta$. Each edge has one ratio $lambda_(i j)$ by (8). We may suppose $eta>0$.

Draw $h$ rows and $h$ columns independently and uniformly with replacement. The probability of a complete grid is at least $eta^(h^2)$. In fact, for the sampled rows the fraction $a$ of common neighbors satisfies
$ bb(E) a = bb(E)_j (deg(j)/M)^h >= eta^h, $
and the probability of success is $bb(E) a^h >= (bb(E) a)^h$.

Every successful grid has a balanced rectangle by Lemma 6, including repetitions. Thus some fixed two row and two column positions give a complete balanced rectangle with probability at least $eta^(h^2)/h^4$. The corresponding entries use independent sampled indices before testing the four edges.

Fixing the first corner $(i_0,j_0)$ suitably, there are at least $M^2 eta^(h^2)/h^4$ opposite edges $(i,j)$ with
$ lambda_(i j)=lambda_(i j_0) lambda_(i_0 j)/lambda_(i_0 j_0). $
The right side factors as $s_i/t_j$ for nonzero weights on the two lists. Extend undefined weights by one. Equations (8) and (6) agree for all these edges. Apply Lemma 5 to get
$ M^2 eta^(h^2) ≲_d M^(5/3). $
Rearranging gives (10). #ending
#pagebreak()
= 8. Blocks on an algebraic curve
We next localize many records in a common list of small windows. Fix $F$ as in §3. Suppose there are $R=rho n^2>0$ records of a simple table with pivots on $F$. Thus $rho<=1$. Fix $1<=m<=n$.

#lemma(8,[Angular localization])[
We may retain at least $R/2$ records, grouping their pivots into $≲_d n/m$ blocks $B$ of size at most $m$. In each block there is an ordering of all $n$ marks in which the ends of every retained record at that block have rank difference at most
$ L=ceil((2d)^a m/rho) #eqn(11) $
for one absolute integer $a$.
]

#labelt[Proof.] By the cylindrical decomposition of the companion note, the real curve splits into at most $d^(O(1))$ points and continuous arcs which are graphs over intervals of the first coordinate. Fibers of that coordinate are finite since $F$ is nonlinear and irreducible. Partition the marked pivots along each arc into groups of $m$ consecutive pivots, allowing a last smaller group. Leave the isolated positions in singleton groups.

For each arc group take a closed subinterval of its arc containing the pivots, with a little room on each end, keeping the subintervals for a given arc disjoint. Pick an anchor in it off every line through two marks, off every vertical through a mark, and different from all marks. This is possible by Bézout. For a singleton coming from a point cell take an arbitrary generic anchor in the plane.

Call a block crossed by a line if its subinterval meets the line. Count every point-cell block as crossed by every line. The crossing count for any given line is at most $J=(2d)^b$ for an absolute $b$, by Bézout, disjointness and the number of point cells. This convention handles the singularities without any regularity assumption on the actual records.
#pagebreak()
= 9. Controlling angular displacement
For each block $B$ and mark $Y$, count the other marks $U$ such that at least one of the verticals at $Y,U$ and the joining line $Y U$ crosses $B$. Write $N_(B) (Y)$ for this set. Then
$ sum_(B,Y) abs(N_(B) (Y)) <= 3 J n^2. $
Call the pair $(B,Y)$ crowded if the count is greater than $12J m/rho$. There are at most $rho n^2/(4m)$ crowded pairs. At each, $Y$ occurs as first end at most $m$ times and as last end at most $m$ times, since $Y$ and the pivot determine the record. Discard these records. At least $R/2$ remain.

Order all marks in a block by the real slopes from its anchor. These slopes are distinct. For each surviving record $(Y,P,Z)$, any mark $U$ strictly between its ends in that order belongs to $N_(B) (Y) union N_(B) (Z)$.

Indeed, suppose the opposite. Move the anchor continuously along its arc to $P$. The three slopes stay finite and each comparison with $U$ stays strict, because the two joining lines and all three verticals avoid the arc segment. Yet the slopes of $Y,Z$ become equal at $P$, an impossibility. For a point-cell block all marks other than the mark itself are counted in $N_B$ by convention.

Thus the rank distance is at most $1+24 J m/rho$. Take $a$ in (11) sufficiently large. This proves Lemma 8. #ending

#boxnote[
The rank estimate is summed over all blocks before a particular block is chosen. A single block need not have a small number of crossings with the lines of the configuration.
]
#pagebreak()
= 10. Recovering a second curve
#lemma(9,[A productive block])[
There is an absolute integer $A_0$ such that, if
$ m=ceil((2 d/rho)^(A_0)) <= n, $
then for some block $B$ the curve $W_B=0$ contains at least $rho n/(2d)^b$ marks appearing as ends in the table. Here $b$ is absolute, and $deg W_B ≲ m^(h^2)$.
]

#labelt[Proof.] Retain the records of Lemma 8 and choose a block carrying at least $rho n m/(2d)^b$ of them. In its ordering split the list into consecutive groups of size $L$, with a possible short last group. If $L<=n$, use windows each formed by a group and its successor, allowing just the last group at the end. Any two positions at distance at most $L$ occur together in some window.

Each window of at most $2L$ marks has at most $(2d)^u L^(2-sigma)$ records avoiding $W_B$ at both ends, by Lemma 7. Summing over the windows gives at most
$ (2d)^v n L^(1-sigma) #eqn(12) $
such records. If $L>n$ use one window of size $n$. The same bound follows from $n^(2-sigma)<=n L^(1-sigma)$.

Since $L<=2(2d)^a m/rho$, the ratio of (12) to the lower bound on records in the chosen block is at most
$ (2d)^w rho^(-2) m^(-sigma) $
for an absolute $w$ independent of $A_0$. Taking $A_0 sigma>w+3$ makes it at most one half.

Each mark occurs as an end in the block at most $2m$ times. Dividing by $2m$ gives the assertion after increasing $b$. #ending
#pagebreak()
= 11. Counting failures at a fixed factor
Return to the simple table on the pivot curve $F$. Keep only *failures*, meaning that $F$ is not a cubic or some mark of the record lies off $F$. We will bound their number by
$ (2 k d)^b n^(2-c) #eqn(13) $
for absolute constants.

Suppose there are $eta n^2>0$ failures. For each mark count its occurrences as either end of a failure. Discard all failures with an end of count less than $eta n/4$. The cost is at most $eta n^2/4$ since there are only $n$ marks. Write $rho n^2$ for the remaining size, so $eta/2<=rho<=eta$.

Take $m$ as in Lemma 9. If $m>n$, then $n<(2d/rho)^(A_0)$ and hence $eta<4d n^(-1/A_0)$, as required. Otherwise the lemma gives a polynomial $W=W_B$ covering at least $rho n/(2d)^b$ end marks in the trimmed table. Importantly, these marks had large degree *before* localization.

In the original failure table at least
$ (eta^2 n^2)/(2d)^u #eqn(14) $
records therefore have one end on $W$. Indeed count the original incidences of the end marks just found and divide by two. All these records have at least two marks on the product $F W$. Its degree is at most
$ D=(2d/eta)^v #eqn(15) $
for an absolute $v$ by the choice of $m$ and the fixed size $h$.

#boxnote[
Just one block of $m$ pivots was used to discover $W$. The lower bound (14) uses records at all pivots. This distinction keeps the scale of the final count quadratic.
]
#pagebreak()
= 12. The polynomial cost closes the estimate
Apply Lemma 3 to $F W$. The bound (3) deals with every record counted in (14) except those lying entirely on an irreducible cubic factor $C$ of the product. If $C=F$, such a record would contradict our definition of failure. In every remaining case $C$ meets $F$ at at most $3d$ points by Bézout. Hence for each such $C$ there are at most $3d$ possible pivots and at most $3 d n$ records. The number of factors is at most $D$.

Combining the two bounds gives
$ (eta^2 n^2)/(2d)^u <= (2 k D)^b n^(2-1/14) + 3 d n D. $
Substitute (15). With a sufficiently large absolute integer $w$ this implies
$ eta^(w+2) <= (2 k d)^w n^(-1/14). $
Together with the case $m>n$ this proves (13). One may take
$ c=min(1/A_0,1/(14(w+2))). $

== Returning to arbitrary polynomials
For each failing record in Theorem 1 choose a mark on $J$ as pivot and assign an irreducible real factor vanishing at that pivot. Keep one failing record on each carrier line, and order the remaining two positions in their original order. There are at most $d$ pivot factors to consider.

A linear factor has at most $k$ possible pivots. An irreducible real factor splitting over $CC$ has at most $d^2$ real zeros by Bézout applied to distinct conjugate factors. These cases each cost at most $(k+d^2)n$. For every other factor use (13).

To restore the ordered records multiply by at most $k^3$, since each carrier contains at most $k$ marks. Increase the absolute exponent $B$ as necessary. Theorem 1 follows. #ending
#pagebreak()
= 13. One cubic at growing degree
Take $epsilon=min(c/(2B),1/4)$. Suppose $d<=n^epsilon$ and at least $delta n^2$ selected records touch $J$. By Theorem 1 the failures number at most $(2k)^B n^(2-c/2)$. For all sufficiently large $n$ at least $delta n^2/2$ of the records lie entirely on irreducible cubic factors of $J$.

For an exact constant in (2), we account for intersections before summing the sizes of the individual components. In fact for all sufficiently large $n$ at least $3 delta n^2/4$ records lie on these factors. Assign each of these records to one factor containing it. For each factor $j$ let $T_j$ count its assigned records and let $m_j$ count *all* marks of $A$ on it.

Any two distinct irreducible cubic factors have at most nine common points. Counting first occurrences and then repeated membership gives
$ sum_j m_j <= n+9 binom(d,2) <= 3n/2 $
for large $n$ since $d<=n^(1/4)$. Also $T_j<=k m_j^2$ by choosing the first two marks and using the line cap. Hence, with $T_*=max_j T_j$,
$ (3 delta n^2)/4 <= sum_j T_j <= sqrt(k T_*) sum_j m_j <= 3n/2 sqrt(k T_*). $
It follows that $T_* >= delta^2 n^2/(4k)$, proving Theorem 2. #ending

#boxnote[
The same cubic contains at least $delta n/(2k)$ marks. This conclusion uses the original table even if it is an arbitrary selection of the collinear triples.
]
#pagebreak()
= 14. Consequences and sources
== A restriction on any counterexample
Fix $k,delta$ and take tables of at least $delta n^2$ records for which no cubic contains a positive fraction of the $n$ marks, as $n$ tends to infinity. By Theorem 2 any polynomial of degree at most $n^epsilon$ touches only $o(n^2)$ records, uniformly over polynomials.

Thus in a part of the table where every mark occurs in at least $gamma n$ records for a fixed $gamma>0$, any such polynomial contains $o(n)$ marks. Indeed if it contains $m$ marks there, at least $m gamma n/3$ records touch it. One obtains a nonempty part of this kind by repeatedly removing a mark with fewer than $delta n/2$ remaining records. In total this deletes at most $delta n^2/2$ records.

== Sources and dependencies
+ B. Green, #web(green)[_100 open problems_], Problem 69.
+ #two, Theorem 1 and §§3–4, for (3) and fixed-dimensional real algebraic estimates.
+ #one, Theorem 3 and §§6–9, for the balanced rectangle, blocking and angular comparison. The rectangle theorem in #lean("OnePivot.lean") is available on the Left To Solve Wiki in #wiki("5b4c72bc697d8c448a2f")[the algebraic preliminaries] and #wiki("eaf7b04dcc8cc29c50d9")[the grid proof]. The local verification uses the earlier Green 69 work of #web(webbase+"#L3971-L4212")[CongressionalInsights].
+ _Cubic pieces_, for the preceding qualitative removal result and its Lean verification in #lean("CubicPieces.lean").

The cone estimate and the power saving in this note are written proofs. No estimate on the absolute grid size $h$ is needed. The resulting exponent is positive but may be very small.
