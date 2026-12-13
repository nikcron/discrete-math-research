#set document(title:"Fixed pivots in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("165950")
#let accent2=rgb("a13b27")
#let soft=rgb("edf5f1")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:13pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.80em,spacing:1.04em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[FIXED PIVOTS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let dot(x,y,s,c:accent,dx:0pt,dy:-19pt)={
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
#tag[RESEARCH NOTE  ·  INCIDENCE GEOMETRY]
#v(11pt)
#text(size:29.3pt,weight:"bold",font:"Libertinus Serif")[Fixed pivots in the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Fix the middle marks of a large family of collinear triples. We prove that, up to a small fraction of the triples, the other marks have only finitely many possible positions unless all three marks are on one of a bounded list of irreducible cubics. One finite set of positions and one list of cubics work across all possible realizations.
]
#fig(133pt,{
  for i in range(7) {
    let a=15pt+16pt*i
    let b=129pt - a
    let c=if i in (0,3,6) {accent} else {slate}
    seg(22pt,a,160pt,b,c:c)
    dot(22pt,a,[],c:c)
    dot(160pt,b,[],c:c)
  }
  seg(22pt,4pt,22pt,126pt,c:accent,dash:true)
  seg(160pt,4pt,160pt,126pt,c:accent,dash:true)
  dot(91pt,64.5pt,[$y$],c:col,dx:1pt,dy:-26pt)
  dot(22pt,15pt,[$x_0$],dx:-16pt,dy:-8pt)
  dot(160pt,114pt,[$z_0$],dx:11pt,dy:-7pt)
},[#labelt[The straight paths case.] In seven drawings of the same record, the carriers rotate about $y$. Even if the two ends move along straight lines, the three highlighted positions put strong restrictions on the ratios in a dense table.])
== The mechanism
Seven simultaneous changes of the two ends, with the pivot fixed and the carriers distinct at every record, force a single cubic carrying a positive fraction of the original triples. A matching argument then gives uniform finite control. No single line cap is needed across different drawings.

The proof combines a reciprocal ratio identity with an adaptation of the array theorem of CongressionalInsights and our earlier rectangle and complete-triple results. The main statements are checked in Lean. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].

== Consequence for moving configurations
Suppose each first endpoint depends continuously on a parameter and no such path is locally constant. The pivots stay fixed. For sufficiently large dense tables, one cubic from a fixed short list must carry a positive fraction of the records throughout some parameter interval. Section 10 gives a precise version and a related infinitesimal test.
#pagebreak()
= 1. What the middle marks determine
Let $k,C$ be positive integers. A *table* on a finite planar set $A$ consists of ordered triples $(x,y,z)$ of collinear points, drawn from three pairwise disjoint parts of $A$, one for each role. Any two entries determine the third. We call $y$ the *pivot*, irrespective of the order along the line. The line itself is the *carrier*. Each line meets $A$ in at most $k$ points. We can retain any subset of the records of a table.

#theorem(1,[Uniform finite control])[
There are $K,N$ depending only on $k,C$ with the following property. Take $m>=N$ and *any* set $B$ of at most $m$ prescribed pivots. There are a finite set $E$ in the plane and a list $cal(H)$ of irreducible real plane cubics such that
$ abs(E) <= (7 m^2 2^(m^3))^2, quad abs(cal(H))<=2K . $
Every listed cubic contains at least $m/K$ points of $B$. In every table on at most $m$ marks, fewer than $m^2/C$ records with pivot in $B$ fail both of the following tests.
+ Both endpoints belong to $E$.
+ A single member of $cal(H)$ contains all three marks of the record.
]
The bound on $E$ is deliberately crude. Its independence of the table is useful even for a fixed, very large constant $m$. Neither the support of the table nor its incidence pattern need be specified when choosing $E$. The prescribed set $B$ itself need not satisfy the line cap.

#mapref("GreenChanges.finite_control  ·  small_catalogue  ·  pointBound")
== An intermediate statement
One may omit the list of cubics and ask what happens to *any* selected family of at least $m^2/C$ records with pivot in $B$ and at least one endpoint outside $E$ in each record. A single irreducible cubic then contains all three marks of at least $m^2/K$ records of that selected family. The constant $K$ can be the same as above.
#mapref("GreenChanges.finite_barrier")

== Why cubics are allowed
For an example, take points on $v=u^3$ with parameters $i$ and $2m+j$ for $1<=i,j<=m$, together with the parameters $-2m-i-j$. Use the sums with a minus sign as pivots. A triple is collinear because the three parameters sum to zero. For $abs(t)<1/2$, translating all the first parameters by $t$ and all the second by $-t$ preserves this property, with the pivots fixed and the two ends ranging over infinite sets. This table uses fewer than $4m$ marks and has $m^2$ records. The line cap is three.
#pagebreak()
= 2. Seven drawings
Label the first endpoints by $i$, the pivots by $j$ and the last endpoints by $l$, with labels drawn from $[m]$ in each role. A *pattern* is a set $M$ of triples of labels. A drawing assigns planar marks to the labels, injectively within each active endpoint role, so that the records are distinct and form a table. Only labels used in $M$ matter. Different pivot labels may have the same location provided all the table conditions still hold.

#theorem(2,[Seven drawings])[
Fix $k,C$. For all sufficiently large $m$, suppose $abs(M)>=m^2/C$ and there are seven drawings, numbered $0,dots,6$, with the following properties.
+ Each drawing uses at most $m$ marks and has line cap $k$.
+ Each pivot label has the same location in all drawings.
+ For each record separately, its seven carriers are distinct.

Some irreducible cubic contains all three marks of $Omega_(k,C)(m^2)$ records in the first drawing.
]
One can specify any one of the seven drawings as the first. The conclusion concerns that actual drawing. We impose no regularity or continuity on the way the endpoints change. The same point may be used for different purposes in different drawings.

#mapref("GreenChanges.Copy  ·  copy_tables  ·  seven_cubic")

== Proof plan
For one record abbreviate its two lists of endpoints by $X=(x_i)$ and $Z=(z_i)$, now using subscripts for drawing numbers. Put
$ z_i-y=lambda_i (x_i-y), quad lambda_i != 0,1 . $
First we show that only $o(m^2)$ records can have three common positions where both lists are separately collinear. This requires a two-dimensional calculation in the space of line equations. We next use the array theorem on the remaining records. The last step recovers whole triples on one cubic from a bounded-degree condition on a single role.

#boxnote[
Throughout, the *union* of the seven supports has at most $7m$ points and line cap $7k$. The calculations about ratios only need a fixed cap on this union. Later we use the smaller support of the first drawing to reach the conclusion there.
]

All little-oh bounds here are uniform with $k$ fixed. Equivalently, for every positive fraction the claimed upper bound holds above a threshold depending only on that fraction and the displayed parameters.
#pagebreak()
= 3. Two inputs about ratios
Write $[v,w]=v_1 w_2-v_2 w_1$. Let $A$ be a planar set of at most $n$ marks with any fixed line cap. Suppose a bipartite graph $G subset.eq A times A$ with no loops has a choice of $y in A$ on each edge $(x,z)$, where $z-y=lambda_(x z)(x-y)$ and $lambda_(x z)!=0,1$.

== Sparse agreements
For any two systems of nonzero real weights $s,t$ on $A$,
$ \#setof((x,z) in G : lambda_(x z)=s(x)/t(z))=o(n^2) . $
Indeed this would give $s(x)(x-y)=t(z)(z-y)$. The bound for such pairs is #web(webbase+"#L3846-L3868")[the agreement theorem of CongressionalInsights]. The uniformity over the weights is essential.

#mapref("OrchardRoots.Spatial.agreement_sparse")

== Balanced rectangles
Give each first vertex $x$ a point $p_x$ and an invertible matrix $M_x$ with two columns. Give each last vertex $z$ a point $q_z$ and an invertible matrix $N_z$. The points $p_x,q_z$ need have no relation to the original vertices. Assume $p_x!=q_z$ on edges, and
$ r_(x z) N_z=mu_(x z) r_(x z) M_x , quad
  r_(x z) v=[q_z-p_x,v] . #h(9pt) "(3.1)" $
The result in §2–6 of _One endpoint in the inverse orchard problem_ gives the following. If $abs(G)>=eta n^2$, some corner $(a,b) in G$ has $Omega_(eta) (n^2)$ opposite edges $(x,z)$ for which all four edges are present and
$ mu_(a b) mu_(x z)=mu_(x b) mu_(a z) . $
The input is a theorem for a complete grid of fixed absolute size. To pass to a dense graph, choose the rows and columns independently with replacement. Jensen’s inequality twice gives positive probability of a complete grid. Some fixed four index positions then have positive probability of being balanced. Fixing the first corner gives the claim.

#mapref("GreenPivot.grid_bound  ·  many_corners")

#fig(118pt,{
  for i in range(0,5) {
    seg(26pt,12pt+18pt*i,152pt,12pt+18pt*i,c:slate)
    seg(26pt+31.5pt*i,12pt,26pt+31.5pt*i,84pt,c:slate)
  }
  for x in (57.5pt,152pt) {
    seg(x,30pt,x,66pt,c:accent,th:1.55pt)
  }
  for y in (30pt,66pt) {
    seg(57.5pt,y,152pt,y,c:accent,th:1.55pt)
  }
  for (x,y) in ((57.5pt,30pt),(152pt,30pt),(57.5pt,66pt),(152pt,66pt)) {
    dot(x,y,[],c:col)
  }
  place(top+left,dx:11pt,dy:24pt,text(size:12pt)[$a$])
  place(top+left,dx:11pt,dy:60pt,text(size:12pt)[$x$])
  place(top+left,dx:54pt,dy:90pt,text(size:12pt)[$b$])
  place(top+left,dx:149pt,dy:90pt,text(size:12pt)[$z$])
},[#labelt[Fixing one corner.] For an $h times h$ grid the probability of completeness is at least $eta^(h^2)$. There are at most $h^4$ ordered choices of the rectangle. Repetitions among sampled rows or columns do not affect the identity.])
#pagebreak()
= 4. Inverting the multiplier
#lemma(3,[Reciprocal ratios])[
In §3, suppose (3.1) holds with $mu_(x z)=lambda_(x z)^(-1)$ for every edge. Then $abs(G)=o(n^2)$.
]
If the graph were dense, we could choose the corner $(a,b)$ above. Invert the rectangle identity, using nonvanishing throughout. On a dense set of opposite edges we obtain
$ lambda_(x z)=lambda_(x b) lambda_(a z)/lambda_(a b) . $
Choose $s(x)=lambda_(x b)$ and $t(z)=lambda_(a b)/lambda_(a z)$ when defined. Use $1$ elsewhere. The sparse agreement theorem gives a contradiction. #ending

#mapref("GreenChanges.dual_dense  ·  sparse_dual")

== Why use the inverse?
Fix three drawing numbers and call them $0,1,2$ for the next two sections. Assume that for each record under consideration the three first positions are collinear and the same holds for the three last positions. The three carriers through $y$ are distinct. Hence the positions in either list are pairwise distinct. Write
$ x_2=(1-a)x_0+a x_1, quad z_2=(1-b)z_0+b z_1 . $
Here $a,b!=0,1$. The ratio in (3.1) will arise from two line equations attached separately to the two lists. The coefficients $a,b$ supply the second independent column for each matrix.

#fig(117pt,{
  seg(31pt,6pt,31pt,112pt,c:accent)
  seg(150pt,6pt,150pt,112pt,c:blue)
  for (a,b,i) in ((18pt,100pt,0),(95pt,23pt,1),(70pt,48pt,2)){
    seg(31pt,a,150pt,b,c:slate)
    dot(31pt,a,[$x_#i$],dx:-18pt,dy:-7pt)
    dot(150pt,b,[$z_#i$],dx:11pt,dy:-7pt,c:blue)
  }
  dot(90.5pt,59pt,[$y$],c:col,dx:1pt,dy:-26pt)
},[#labelt[Independent data.] The first three locations are determined by the first label, so $a$ is available at the first vertex. In the same way $b$ is available at the last. The lines traced by the two lists may have arbitrary relative direction.])

Each point used for the matrices will belong to the plane of normalized line equations. We choose coordinates so that none of the finitely many lines through the endpoints in one list passes through the origin. One translation suffices for all records.

The original weight equations relate points along the carriers. Passing to the two line equations reverses the ratio. This is the reason for the reciprocal version of the rectangle argument.
#pagebreak()
= 5. The reciprocal frame identity
Let $D=[x_0-y,x_1-y]$. This is nonzero since the first two carriers are different. Comparing coefficients in the expressions for $z_2-y$ gives
$ lambda_2 (1-a)=(1-b) lambda_0, quad lambda_2 a=b lambda_1 . $
With $w(t)=(1-t)/t$, division yields
$ lambda_0 w(b)=lambda_1 w(a) . #h(19pt) "(5.1)" $
Set $delta_X=[x_0,x_1]$ and $delta_Z=[z_0,z_1]$. Both are nonzero by the choice of origin. Define the line coordinates and their difference by
$ p_X=(x_0-x_1)/delta_X, quad p_Z=(z_0-z_1)/delta_Z, quad h=p_Z-p_X . $
Thus $[p_X,x_i]=[p_Z,z_i]=1$ for each of the three positions. Write $L=delta_X delta_Z$. We have two identities
$ L [h,z_1/delta_Z] &= delta_X - [x_0-x_1,z_1] \
  &= (1-lambda_1)D, \
  L [h,x_1/delta_X] &= [z_0-z_1,x_1]-delta_Z \
  &= lambda_(0) (1-lambda_1)D . $
For the first, use $[x_0-x_1,x_1-z_1]$ and substitute for $z_1$. For the second, use $[z_0-z_1,x_1-z_1]$ and substitute for both $z_0,z_1$. In particular $h!=0$. Interchanging positions $0,1$ leaves $p_X,p_Z$ unchanged and negates both denominators. Thus
$ [h,z_1/delta_Z] &=lambda_0^(-1) [h,x_1/delta_X], \
  [h,z_0/delta_Z] &=lambda_1^(-1) [h,x_0/delta_X] . $
Multiply the second equality by $-w(b)$ and apply (5.1). The multiplier on the right, with the factor $-w(a)$ absorbed in the column, becomes $lambda_0^(-1)$ again. Consequently the two invertible matrices
$ M_X=1/delta_X (x_1, -w(a) x_0), quad
  N_Z=1/delta_Z (z_1, -w(b) z_0) $
obey (3.1) with points $p_X,p_Z$ and multiplier $lambda_0^(-1)$.

#mapref("GreenChanges.carrier_weights  ·  left_cross  ·  right_cross  ·  dual_frame")
#pagebreak()
= 6. Excluding two straight paths
#lemma(4,[Three common positions])[
Fix any three positions in Theorem 2. At most $o(m^2)$ records can have collinear first positions and collinear last positions at those same three indices.
]
Take the graph of first and last endpoints at the first chosen index, restricting to the records in question. Edges are in bijection with these records since the drawing is a table. An endpoint determines its active label and thus all its positions. The linear data $p_X,M_X$ and $p_Z,N_Z$ in §5 are consequently well defined at the vertices of this graph.

The original carrier equation at the chosen index has a witness in the corresponding drawing. We may therefore apply Lemma 3 with $n=m$ to that drawing. Points and matrices attached to its vertices in §5 are unrestricted auxiliary data. This proves the claimed bound. #ending

#mapref("GreenChanges.axis_coupled  ·  tab_maps  ·  axis_sparse")

== Why seven positions suffice
Say a list has *room* if for any two positions, at least three positions are off the line through them. All positions within one list are different, since a repeated endpoint would repeat a carrier through the pivot.

If a list of length seven lacks room, at least five positions lie on one line. If both lists lack room, the two sets of five positions have at least three indices in common. There are only $binom(7,3)=35$ possible triples of indices. Lemma 4 thus excludes all but $o(m^2)$ records of this kind.

#boxnote[
A fixed number of drawings is essential here. Starting with the cap on their union and asking for three more positions than this cap would give the impossible requirement $7>=7k+3$. The separate analysis of straight paths removes this dependence.
]

After discarding the exceptional records, one of the two ends has room on a positive fraction of the records. The remaining argument is symmetric in the two ends.

#mapref("GreenChanges.five  ·  common_three  ·  bad_sparse")
#pagebreak()
= 7. A curve on one role
We detail the change needed in the array theorem of #web(repo+"pull/262804")[CongressionalInsights]. Let all points in all arrays lie in one set of size $<=n$ and fixed line cap $k'$. Write $y=s_i x_i+(1-s_i)z_i$ at every position. Each first position determines the whole first list $X$, and each last position determines $Z$. Any two among $X,Z,y$ determine the record.

#lemma(5,[An array with room])[
Assume $Omega(n^2)$ records, with seven distinct carriers in each record. If $X$ always has room, some bounded-degree nonzero polynomial vanishes at $x_0$ in $Omega(n^2)$ records or at $y$ in $Omega(n^2)$ records.
]
Here are the details of the reduction to the earlier lemmas. Suppose that along a sequence the concentration in the conclusion tends to zero at every fixed degree. One may use such a sequence if the uniform assertion fails, by increasing the test degree and decreasing the target fraction.

First discard pivots of total frequency below $epsilon n$, at a cost of at most $epsilon n^2$. Choose $epsilon$ so small that positive density remains. For every fixed degree, each nonzero polynomial now vanishes at only $o(n)$ remaining pivots, by our assumption applied to their original frequencies. This estimate holds uniformly over the polynomial.

+ Use #web(webbase+"#L4532-L4540")[the preparation lemma] to retain a positive fraction using a bounded list of anchor columns. For each retained record, its first list is in perspective with every anchor. Every infinitesimal motion of that list compatible with all the anchors is compatible with the record’s last list.
+ The exceptional-curve lemma puts all rows stuck at slot zero on one bounded-degree equation in $x_0$. Here stuck means that compatibility with the anchors prevents some prescribed velocity at that slot. Removing these rows costs $o(n^2)$ records.
+ Take a new constant $epsilon'>0$ smaller than half the density left at this stage. There are at most $n$ rows. Discard rows of size less than $epsilon' n$. In each remaining row the pivots are distinct. They determine polynomials of degree at most six by the first discard.
+ #web(webbase+"#L5298-L5319")[The row theorem] now gives two positions $i!=j$ and a nonzero $f(X)$ for each row, with $s_i=f(X)s_j$ except on a nonzero equation of degree at most two in the pivot. Its exceptions cost $o(n)$ per row. The original size requirement on the array was used in #web(webbase+"#L8540-L8547")[obtaining room here]. We have it directly.

#mapref("GreenChanges.room_row  ·  room_rows  ·  room_ratio")
#pagebreak()
== Passing to separated weights
Pigeonhole the ordered pair $i,j$ to retain a dense family. The #web(webbase+"#L5533-L5559")[paired-ratios lemma] then gives on a dense subfamily
$ 1-s_i=g(Z)(1-s_j) . $
This step uses the line cap of the ambient set. It holds for arbitrary fixed $k'$ once $n$ is large. We have
$ s_j (f(X) tilde(x)_i-tilde(x)_j)
   =(1-s_j)(tilde(z)_j-g(Z) tilde(z)_i) , $
where $tilde(v)=(1,v_1,v_2)$. The vector in parentheses on the left is nonzero because the positions are different. Choose one coordinate nonzero there in at least a third of the remaining records. The ratios $-s_j/(1-s_j)=lambda_j$ now factor into nonzero weights on the two ends of position $j$, because that position recovers its own list. Sparse agreements give a contradiction. This is #web(webbase+"#L5659-L5680")[the separation step]. #ending

#mapref("GreenChanges.room_sparse  ·  room_endpoint  ·  seven")

#boxnote[
The same nonzero coordinate works on the chosen subfamily on both sides of the equation. It gives weights determined separately by $X$ and $Z$, even though the two labels $s_i,s_j$ could originally depend on the whole record.
]

== Proof of Theorem 2
Apply §6 to the pattern and pass to a positive fraction on which the same side has room. Set $n=7m$ and $k'=7k$. The union of the seven drawings has these bounds. At each position, the active first and last labels are recovered from their respective marks. The first drawing is a table. Hence the required pairwise determinations hold.

Apply Lemma 5 with the chosen side first. Its conclusion gives a nonzero polynomial of bounded degree meeting $Omega(m^2)$ records *in drawing zero*, since its pivot is common to all drawings. The support size $w$ in drawing zero satisfies $m^2/C<=w^2<=m^2$.

We now use the complete-triple theorem in _Complete triples in the inverse orchard problem_. In a capped set on $w$ marks, all but $o(w^2)$ records incident to such a polynomial are carried by its irreducible cubic factors. One factor therefore contains all three marks of $Omega(m^2)$ of the selected records. This proves Theorem 2. #ending

#mapref("GreenChanges.held_contact  ·  contact  ·  seven_cubic")
#pagebreak()
= 8. A single finite obstruction
Fix $k,C$ and invoke Theorem 2 with $2C$. Write $m^2/K$ for the guaranteed number of records on one cubic. We increase the size threshold as needed. Fix $B$ and a list of $m$ locations containing it, padding arbitrarily. For each of the at most $2^(m^3)$ patterns consider the following class of drawings.
+ The pivot labels use their specified locations.
+ The drawing has at least $m^2/(2C)$ records on at most $m$ marks.
+ No irreducible cubic carries $m^2/K$ of these records.

Associate to each drawing its set of carriers, of size at most $m^2$. Seven such sets cannot be pairwise disjoint, by Theorem 2. Choose a maximal disjoint family, of size at most six. Its union meets the carrier set of *every* drawing of this class. This construction needs only finitely many choices, even if the class is infinite.

Take the union $Q$ of all the resulting sets of lines over all patterns. We have
$ abs(Q)<=7m^2 2^(m^3) . $
Let $E$ contain exactly the intersection points of distinct nonparallel lines in $Q$. This gives the size bound in Theorem 1.

#mapref("GreenChanges.matching  ·  line_list  ·  named_copy  ·  universal_lines")

== Trimming the carriers
Consider any selected family of $m^2/C$ or more records with pivots in $B$ and at least one endpoint off $E$. Each such endpoint outside $E$ lies on at most one line of $Q$. Along this line it has at most $k$ records in the given role, since the pivot determines the record once the endpoint is fixed. At most $2k m$ of the selected records therefore have carriers in $Q$.

Remove these records. For $m>=4C k$ at least $m^2/(2C)$ remain. Label the endpoints and apply the construction to the pattern of just the remaining records. Their carriers avoid $Q$, so a single irreducible cubic must carry at least $m^2/K$ of them. This proves the intermediate statement of §1. #ending

#mapref("GreenChanges.crossing_bound  ·  universal_points  ·  finite_barrier")
#pagebreak()
= 9. Bounding the list of cubics
A cubic carrying $m^2/K$ records contains at least $m/K$ distinct pivots. Indeed each pivot is used at most $m$ times. We include all irreducible cubics with at least $m/K$ points of $B$, taking just one polynomial for each zero set.

Two different irreducible cubics have at most nine common points by Bézout. We use $m>=18K^2$, so a trace of size at least $m/K$ specifies the cubic uniquely up to a nonzero constant. There are finitely many traces on $B$.

#lemma(6,[Large traces])[
A family of distinct traces of these cubics has total size at most $2m$ and cardinality at most $2K$.
]
Write $q$ for the number of traces, $D$ for their total size and $r_y$ for the number of traces containing $y$. Then
$ D^2 <= m sum_(y in B) r_y^2 <= m D + 9 m q^2 . $
Indeed the off-diagonal terms in the square sum count intersections of ordered pairs of traces. Since $q m<=K D$, we get
$ 9 m q^2 <= (9K^2)/m D^2 <= D^2/2 . $
Rearranging gives $D<=2m$, then $q<=2K$. #ending

#mapref("GreenGrowth.trace_sum  ·  GreenChanges.ten  ·  small_catalogue")

== Proof of Theorem 1
If at least $m^2/C$ records fail both tests, apply §8 to exactly these records. The resulting cubic contains at least $m/K$ distinct pivots. By construction a representative of that cubic is on the list, contradicting failure of the second test. #ending

#boxnote[
Allowing the selected family in §8 to be arbitrary is useful twice. We first remove all records covered by the list of cubics. We then discard those carried by the finite set of exceptional lines, before matching the remaining pattern to the construction.
]

#mapref("GreenChanges.many_pivots  ·  barrier.controls  ·  finite_control")
#pagebreak()
= 10. Continuous families
Here are two written consequences. Take a fixed pattern with $abs(M)>=m^2/C$ and fixed pivot locations. We work on a nonempty open parameter interval $I$. Suppose the endpoint locations vary continuously and give a drawing at each time with at most $m$ marks and line cap $k$. All size thresholds are uniform in the family.

#thm[
#labelt[Corollary 7.] Suppose each active first label has a path that is constant on no nonempty open subinterval of $I$. For sufficiently large $m$, one fixed irreducible cubic contains all three marks of a fixed set of $Omega_(k,C)(m^2)$ records throughout some nonempty open subinterval.
]

Apply Theorem 1 with $2C$. For any first label the preimage of any point of $E$ is closed relative to $I$ and contains no interval. The union of these finitely many sets over all first labels and all points of $E$ is again closed with empty interior. On some open interval all first endpoints avoid $E$.

At each time in this interval at least $m^2/(2C)$ records are on the list of cubics. One cubic carries at least $m^2/(4C K)$ records. For each fixed listed cubic and fixed set of that many records, rounded up, the times at which it carries those records form a closed set by continuity. Finitely many such closed sets cover an interval, so one contains an open interval. #ending

== A differential version at a prescribed time
Suppose at time zero every first endpoint has a nonzero derivative. For each first endpoint, at most $k$ of its records have carrier parallel to that derivative. Remove these $<=k m$ records. The carrier of each remaining record has nonzero angular derivative at zero, since the pivot is fixed. It assumes infinitely many values arbitrarily close to zero. In fact one can pick six further times so that at every retained record the seven carriers are distinct. After each choice, a sufficiently small punctured neighborhood of zero avoids all previously chosen directions for that record. Intersect over the finitely many records.

Theorem 2 gives a cubic on $Omega_(k,C)(m^2)$ complete records at time zero itself. This argument requires a family of drawings. A single solution of the linearized constraints need not integrate to such a family.
#pagebreak()
= 11. Arithmetic rigidity
Here is a further written consequence. For a subfield $K$ of the reals and a point $u$ put
$ d_(K) (u)=[K(u_1,u_2):K], $
with value infinity if either coordinate is transcendental. The next bound is independent of $k$ and the density, even when the allowed number of exceptional records is very small.

#theorem(8,[Degree over the pivot field])[
Suppose the pivots of a table on at most $m$ marks have coordinates in $K$. If at least $m^2/C$ records have an endpoint $u$ with $d_(K) (u)>4$, then for sufficiently large $m$ one irreducible real cubic contains all three marks of $Omega_(k,C)(m^2)$ of these same records.
]

In particular one may take $K$ to be the field generated by the pivot coordinates. It suffices to prove the assertion for this countable subfield, since enlarging the base cannot increase a finite degree. We take $K$ countable below. We give details of the extension to conjugate drawings, as a statement about *real* conjugates alone would be insufficient.

== Field automorphisms
Regard the plane as contained in $CC^2$. Use the group of automorphisms of $CC$ fixing $K$. A point has as many conjugates as its joint field degree when finite, and infinitely many otherwise. Indeed in characteristic zero the embeddings of a finite extension into an algebraic closure count its degree. Embeddings extend to automorphisms of $CC$ by taking transcendence bases and extending to algebraic closures. A transcendental coordinate can be moved to infinitely many distinct values by this same construction.

Use the slope of a carrier through a fixed pivot as its parameter, with one extra symbol for the vertical line. Its degree means the size of its orbit. For any endpoint $u$ and pivot $y$, this parameter is defined over $K(u_1,u_2)$.

#boxnote[
Choosing an automorphism for an entire drawing is crucial. A carrier in the drawing uses the same pivot as before, and the ratio at every record undergoes the same field automorphism. This will allow us to use the real agreement theorem without any complex incidence estimate.
]
#pagebreak()
= 12. Drawings over the complex numbers
We need the following variant of Theorem 2. Keep the first drawing real. Produce each further drawing by one automorphism fixing the pivot coordinates. For $s=5,6,7$ drawings assume the carriers at each record are distinct, and for each record either one list has room or there are three common positions as in Lemma 4. A dense family of such records forces a cubic carrying a positive fraction of those records in drawing zero.

== Why the ratio arguments still work
All collinearities, distinctness conditions and line caps are preserved within each drawing. The normalized line coordinates in §5 and the identity there use only field operations. The balanced rectangle theorem holds over $CC$. Indeed #lean("GreenPivot.infinite_rectangle") works over an arbitrary algebraically closed field of characteristic zero. In the compactness step for #lean("grid_bound"), take the ultraproduct over $CC$ and then its algebraic closure in place of the corresponding fields over $RR$. The counting argument is unchanged.

The conclusion to be excluded in §4 is that the ratios of one particular drawing factor on a dense graph. Apply the inverse automorphism to this factorization. The original real ratios now factor with nonzero complex weights. These weights can be made real. On each connected component, multiply both systems by the inverse of one vertex weight. Every weight is then real by propagation along edges, since the quotient across each edge is nonzero and real. This contradicts real sparse agreements.

== The row argument
The #web(webbase+"#L3873-L4213")[exceptional-curve proof] uses generic points, extension of derivations and polynomial identities. It works over $CC$ by exactly the same field argument. In more detail, the finite product of nonzero tests picks a generic point over the field of coefficient sequences. Its two coordinates are algebraically independent there. The extension to dual numbers with either coordinate velocity prescribed uses formal smoothness of field extensions in characteristic zero. Applying the resulting maps to the join determinants leaves the fixed columns constant. Passing finitely many equations back through the ultrafilter gives the admissible velocities on actual rows.

#pagebreak()
== Completing the change of fields
The #web(webbase+"#L4216-L4557")[preparation] uses finite generation of a space of polynomial tests and counting. The #web(webbase+"#L4558-L5322")[row identities through the row theorem] use determinants, factorization of polynomials and a degree-six interpolation test. These steps require no ordering. In particular, the calculation forcing a second mark to be stationary in #web(webbase+"#L4889-L4919")[the vanishing determinant argument] is just comparison of the linear and quadratic coefficients. The #web(webbase+"#L5533-L5586")[paired ratio calculation] uses the cap only to bound points on a specified line. Thus the same proof reaches the separated weights of §7, dealt with as above. Every polynomial used for concentration is evaluated on the *real* pivot or the specified real endpoint in drawing zero. Take a nonzero real or imaginary part of its coefficients, then use the real complete-triple theorem. This proves the variant.

= 13. Separating conjugates
For $q>=1$ fix an endpoint with more than $q$ conjugates. Choose $q+1$ of them. At any incident record whose carrier has at most $q$ conjugates, two of those endpoint images must have the same carrier through the pivot. This determines one of at most $binom(q+1,2)$ complex lines through pairs of the chosen images. Each contains at most $k$ real pivots of the given table, since two real points already determine a real line. Each pivot contributes at most one record at our fixed endpoint in the given role. Hence at most $k binom(q+1,2)$ such records use that endpoint.

Start with the selected records of Theorem 8. Applying this bound for $q=4,5,6$ costs $O_(k) (m)$ records. We can retain a dense family of one of three types.

+ The carrier has at least seven conjugates.
+ The carrier has degree six, and both endpoints have degree six.
+ The carrier has degree five, and both endpoints have degree five.

Indeed each endpoint has at least as many conjugates as the line through it and the pivot. The discard with $q=4$ leaves at least five conjugates of the line. The discards with $q=5,6$ then ensure equality when the line has five or six conjugates.
#pagebreak()
== Simultaneous choices
Set $s$ equal to seven, six or five in the three cases. Use the identity and $s-1$ further automorphisms. Here is a distribution of choices under which each retained line gets $s$ distinct images with probability at least $(s-1)!/s^(s-1)$.

Take the extension $L$ of $K$ generated by the finitely many coordinates. Fix a transcendence basis of $L/K$, of size $r$. For the new drawings send it to $s-1$ lists of $r$ elements algebraically independent all together over $L$. Such lists exist in $CC$ since $L$ is countable. For $r=0$ each list is empty.

For each list choose independently and uniformly among the extensions to $L$ of the specified embedding of the purely transcendental field. There are finitely many, since the remaining extension is finite separable. Extend these maps to automorphisms of the ambient algebraically closed field.

A line parameter algebraic of degree $d$ over $K$ has $d$ equiprobable images under each choice. Its degree stays $d$ after adjoining the independent parameters, and each embedding of its simple extension has the same number of extensions to $L$. The probability of distinctness including the identity is
$ product_(i=1)^(s-1) (1-i/d) >= (s-1)!/s^(s-1) . $
A transcendental line parameter has distinct images with certainty. An image belongs to the algebraic closure of the field generated by its list over $K$. Two such closures intersect only in the algebraic closure of $K$, by independence, and likewise for the original list. Indeed a shared transcendental element would lower the joint transcendence degree of the two lists to at most $1+2(r-1)$.

By averaging, there is a single choice of the drawings that gives distinct carriers at a positive fraction of the records. Restrict to these records.
#pagebreak()
== The small orbits
For seven positions §6 already supplies the required alternatives. For five or six, the $s$ positions of each endpoint are distinct because the carriers at its record are distinct. These positions exhaust its orbit. In particular the automorphism group acts transitively on that set of positions.

#lemma(9,[Transitive position sets])[
A transitive orbit of five or six distinct points under field automorphisms is either collinear or has room.
]
For six points, failure of room gives a line containing at least four positions. Each translate of this line contains at least four of the same six, hence has at least two positions in common with the original line. The line is invariant, so transitivity puts all positions on it. The same argument applies to four out of five.

For five points it remains to consider a line containing exactly three positions. Let $t$ be the number of its distinct translates. Each contains three of the five points. Every point belongs to the same number of translates, so $5$ divides $3t$. Distinct lines use disjoint sets of pairs, giving $3t<=binom(5,2)=10$. These two conditions are incompatible for positive $t$. #ending

If both endpoint lists lack room, they are therefore collinear separately and any three indices are common positions. Otherwise we have room on some side. Applying the variant of Theorem 2 from §12 to the dense family completes the proof of Theorem 8. #ending

#boxnote[
The cutoff four concerns the degree of the *pair* of point coordinates jointly over the field of all pivots. It says nothing about the degree of the pivot field over the rationals. A table with rational coordinates can therefore still fall entirely outside the scope of this argument.
]

The degree bound and the finite set of Theorem 1 give different information. The former is a uniform arithmetic bound even as $m$ grows. The latter is a common finite list for all realizations at the chosen size.
#pagebreak()
= 14. Sources and verification
== Earlier results used here
The question is #web(green)[Problem 69 in Green’s open problems]. The agreement theorem and the prepared row and ratio lemmas are due to #web(repo+"pull/262804")[CongressionalInsights, PR 262804]. Their source together with the original credits is included in #lean("Layers.lean"). See the links in §§3 and 7 for the exact locations used in the adaptation. The case of straight paths in §§4–6 is what permits a fixed number of drawings regardless of the cap.

For the balanced rectangle theorem see §§2–6 of _One endpoint in the inverse orchard problem_ and #lean("OnePivot.lean"). For the complete-triple theorem see _Complete triples in the inverse orchard problem_ and #lean("CubicPieces.lean"). The large-trace estimate in §9 is also used in _A square-root test for the inverse orchard problem_ and #lean("SquareRoot.lean").

== Lean 4.33.1
The file #lean("FixedPivots.lean") extends those files in namespace #lean("GreenChanges"). Run the following in the directory containing the files, with the path to the built Formal Conjectures checkout at the pinned revision.
#block(fill:soft,inset:9pt,width:100%)[#lean("python3 -I verify-changes.py /path/to/formal-conjectures")]
This checks source digests, combines the dependencies and checks 55 declarations for their axioms. The local replay in #lean("changes-audit.log") uses only propositional extensionality, classical choice and quotient soundness. The statements of Green’s open question are absent from those dependencies. Sections 10–13 give written consequences outside the replay, including the argument with complex conjugate drawings and the degree-four bound.

== Project Wiki
The four pieces of the extension in proof order are
+ #wiki("fa626f8362b71e469e9e")[Reciprocal frames on straight paths]
+ #wiki("1e5f6a5c2a5f5fc6626c")[Seven simultaneous changes of endpoints]
+ #wiki("f888483fa4fe617b8d53")[Drawings and a matching argument]
+ #wiki("a7e4f3d00ba291607cfc")[Uniform finite control with fixed pivots]

The project marks these contributions unverified on upload. The local proofs concern partial results toward Green 69.
