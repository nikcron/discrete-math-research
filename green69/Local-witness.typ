#set document(title:"One local witness for the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[LOCAL WITNESSES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let w1="LocalWindows.lean"
#let w2="RankLattice.lean"
#format[One local witness for the inverse orchard problem]
#v(6pt)
#text(fill:muted,size:11pt)[A simultaneous bound over all radii · 13 December 2026]
#v(8pt)

Ben Green’s #web(green)[Problem 69] asks whether a positive proportion of ordered pairs admitting a third collinear point forces a positive proportion of the points onto a cubic. The points are real, and the number on one line has a fixed upper bound.

Here is a local form of that question. A _record_ is a selected triple of collinear points. Draw the records on an integer lattice by the rule in Section 2. A label in a square is any of the original points used in a record drawn there.

#boxnote[
  #labelt[One witness.] Fix a lower cutoff $r$. Can we find one record and an integer $s>=r$ such that a cubic containing its three points also contains at least $s^2$ labels within distance $s^3$ of the record?

  The cubic must be irreducible of degree three. Its extra labels can occur separately, on completely different records.
]

In large dense systems this question is *equivalent* to Green’s. We also show that a single square supporting many monotone matchings at one position would suffice. The orders can be chosen after finding the square.

The rank drawing comes from #web(nt)[Nempnett Thrubwell’s concurrent proposed solution], §4.1. This note gives a new route through the finite part of the argument using a maximal estimate for cubic traces. It draws on our earlier #web("Square-root.pdf")[square-root bound] and #web("One-equation.pdf")[one-sided block theorem]. The existence of a witness remains to be established in the Lean argument.

#mapref("GreenLattice.window_equivalent   ·   GreenLattice.green_of_ordered_patch")

#pagebreak()
= 1. Which records to use

Let $A$ be a set of $n$ points of the real plane with at most $k$ on a line. Write $T$ for a set of ordered triples $(a,b,c)$ of distinct points of $A$ lying on a line. Use the maximum norm for distances on the lattice. A _simple table_ will mean the following.

+ There are three pairwise disjoint sets of labels, one for each position.
+ Two positions determine the third. The supporting lines of different records are distinct.

The first condition can always be imposed at constant cost by coloring the labels independently in three colors. Any one selected triple falls in its assigned classes with probability $1/27$. Choosing one record per supporting line enforces the second condition. For the rich pairs in Green’s problem choose one third point per pair. A line costs at most $k(k-1)$ pairs. The resulting density is bounded below in terms of the starting proportion and $k$.

We use the integer convention $n^2 <= C abs(T)$ with inverse density $C>=1$. The Lean proofs allow an ambient simple table and any subset of its records at the stated density. They can therefore discard records freely.

#labelt[Two counts on a cubic.] Call an irreducible real polynomial of total degree three a true cubic. For a finite label set $W$ let $W_F$ denote its zeros in $W$. Write $T_F$ for the records of $T$ with all three labels on $F$. Thus
$ abs(T_F) <= abs(A_F)^2 . $
Indeed the ordered pair in the first and last positions determines its record. This inequality converts a lower bound for complete records to a point count. Its converse can fail for a chosen family.

For the converse direction in our equivalence we use the earlier result that Green’s assertion, if true, implies $abs(T_F) >= c n^2$ for some true cubic, for every dense selected family of sufficiently large size. The constants depend only on $k$ and $C$.

#mapref("GreenBlocks.obtain_table   ·   GreenRecords.full_from_green")

#pagebreak()
= 2. Three bands and a rank drawing

Choose a real $theta$ for which $h(a)=a_1+theta a_2$ separates all labels. In the dual plane attach to $a$ the line
$ y=a_2 - x h(a). $
A record gives a common point of its three lines. Distinct supporting lines give distinct points because $(x,y)$ specifies the original equation $a_2-x h(a)=y$.

Take three bands $X,Y,Z subset.eq A$, separated in increasing $h$ order. Require every record to use a member of every band. The roles of the three bands can vary. At $p=(x,y)$ let
$ d_(a) (p) = y+x h(a)-a_2, quad
  beta(t)=cases(0 & quad t<0,1 & quad t=0,2 & quad t>0). $
Let $U,V,W$ denote the sums of $beta(d_(a) (p))$ over the three bands, respectively. Following #web(nt+"#page=15")[Thrubwell, §4.1] use the location
$ f(p)=(U-W,-V-W). $

#fig(122pt,{
  seg(10pt,15pt,163pt,15pt,c:slate)
  seg(10pt,102pt,163pt,102pt,c:slate)
  for i in range(3) {
    seg(14pt,79pt+i*5pt,164pt,19pt+i*5pt,c:accent)
    seg(14pt,50pt+i*4pt,164pt,50pt+i*4pt,c:blue)
    seg(14pt,13.5pt+i*6pt,164pt,88.5pt+i*6pt,c:col)
  }
  spot(79pt,58pt,[$p$],c:ink,dx:0pt,dy:6pt)
  spot(129pt,40pt,[$q$],c:ink,dx:6pt,dy:-19pt)
  seg(79pt,58pt,129pt,40pt,c:ink,th:1.55pt)
},[Each difference $d_(a) (q)-d_(a) (p)$ increases with $h(a)$ when the first dual coordinate increases. Ties at a marked site count once. Only the ordering of the three directions matters here.])

#labelt[Finding the bands.] For $n>=6C$, cut the $h$ order into consecutive groups of size $m=floor(n/(6C))$ with a possible short final group. There are at most $24 C$ groups. At most $n m$ records have two specified positions in one group. Removing these for the three possible pairs leaves at least $n^2/(2C)$ records. Fixing the three group indices in the roles leaves at least
$ n^2 / (2 C (24 C)^3) $
records. Sort the three indices to obtain the bands.

#mapref("GreenLattice.choose_bands   ·   GreenLattice.lattice_part")

#pagebreak()
= 3. Injectivity and visiting times

Suppose two distinct sites $p,q$ have the same location, with $p_1 <= q_1$. Put $Delta U = U(q)-U(p)$ and use the same convention in the other bands. Then
$ Delta U = Delta W = -Delta V . $
If $Delta U>0$, some label in $X$ has strictly increasing residual $d_a$. That holds for all labels in $Y$ since the change in residual is nondecreasing in $h(a)$. At least one of them has zero residual at $p$, so its code strictly increases. Thus $Delta V>0$, a contradiction.

If $Delta U<=0$, then $Delta W<=0$. Some label in $Z$ has nonincreasing residual, since at least one label in $Z$ has zero residual at $p$. All residuals in $Y$ strictly decrease. This follows by the strict ordering of the bands if $p_1<q_1$. If $p_1=q_1$, the change in residual is the same nonzero number for every label. In either case $Delta V<0$, again impossible.

#labelt[Cost along a label.] For each original mark $a$ define a clock on its dual line by summing over the three bands. Label $b$ contributes
$ cases(beta(d_(b) (p)) & quad h(b)>=h(a),2-beta(d_(b) (p)) & quad h(b)<h(a)). $
On the line of $a$ we have $d_(b) (p)=a_2-b_2+p_(1) (h(b)-h(a))$. Every clock contribution is nondecreasing in $p_1$. Its increment is the absolute change in that label’s code. Consequently the distance between two locations of records using $a$ is at most the difference of the corresponding clock readings in absolute value.

We will use only that the readings are integers between $0$ and $6n$ and that all locations lie in the square of radius $4n$ about zero. This argument works with any subset of the original records and clocks computed on the unchanged bands.

#mapref("Bands.injective   ·   Bands.paths   ·   Bands.bound   in GreenLattice")

#pagebreak()
= 4. A maximal inequality

Now take any table on at most $n$ labels where a pair in the first and last positions determines its record. Assume the records have distinct locations in $ZZ^2$. Suppose there are integer clocks in $[0,D n]$ on the occurrences of each label, with the distance property of Section 3. The locations may be chosen independently of the incidence geometry. Use $B(z,m)$ for the closed lattice square of radius $m$ around $z$, $T(z,m)$ for the records there and $W(z,m)$ for their set of labels.

#theorem(1,"Simultaneous estimate",[
  Suppose $abs(T_F)<=q^2$ for every true cubic $F$. For each positive integer $r$ count the records $t$ satisfying the following condition for *some* integer $s>=r$ and *some* true cubic $F$,
  $ t in T_F, quad abs(W(f(t),s^3)_F)>=s^2 . $
  For $r>=144$ their total number is at most
  $ 2 n q + (127008(D+1)n^2)/r . $
])

The bound has one global term and a second term which decays with the lower cutoff. It permits both the curve and the witnessing scale to vary from record to record. Only the single record being counted needs to be complete on its curve within the window.

#labelt[Comparison.] The local question in #web(nt+"#page=6")[Thrubwell, Corollary 2.3] asks for the frequency of windows with quadratically many complete records on one cubic. Our hypotheses use a lattice embedding and a uniform bound per clock. We prove Theorem 1 by summing incidence bounds on the labels at successive scales. In particular we need neither a choice of one color per patch nor any independence between scales.

The proof occupies Sections 5–8. The window-frequency consequence is given in Section 9.

#mapref("GreenWindows.visits   ·   GreenWindows.visible   ·   GreenWindows.maximal")

#pagebreak()
= 5. Counting the label occurrences

#lemma(2,"Summed width",[
For every finite choice of centers $J subset.eq ZZ^2$ and $1<=m<=n$,
$ sum_(z in J) abs(W(z,2m)) <= 49(D+1)n^2 m. $
])

For a fixed label $a$, separate its incidences into buckets according to the integer part of their clock reading divided by $m$. There are at most $floor((D n)/m)+1$ buckets.

Within each nonempty bucket choose a reference site. All its other sites lie within $m$ of the reference site. Hence every center that sees an occurrence in this bucket within $2m$ lies within $3m$ of that reference site.

#fig(140pt,{
  for (r,co) in ((62pt,pale),(41pt,soft),(21pt,rgb("bde1da"))) {
    place(top+left,dx:85pt-r,dy:69pt-r,rect(width:2*r,height:2*r,stroke:0.65pt+accent,fill:co))
  }
  spot(85pt,69pt,[$p$],c:ink,dx:-11pt,dy:4pt)
  spot(103pt,53pt,[$p'$],c:ink,dx:5pt,dy:-18pt)
  spot(141pt,16pt,[$z$],c:col,dx:10pt,dy:-10pt)
  seg(85pt,69pt,103pt,53pt,c:ink)
  seg(103pt,53pt,141pt,16pt,c:col,dash:true)
},[The clock puts $p'$ within $m$ of the reference site $p$. A center $z$ within $2m$ of $p'$ is in the outer square of radius $3m$ about $p$.])

The number of possible centers per bucket is therefore at most
$ (6m+1)^2<=49m^2. $
Multiply by the number of buckets and sum over at most $n$ labels. Since $(floor((D n)/m)+1)m<=D n+m<=(D+1)n$, the lemma follows. #ending

One square can see many more than $m$ labels. Using the full sum instead of a uniform bound is essential when the records of some labels are far apart along their paths.

#mapref("GreenWindows.bucket_size   ·   GreenWindows.sum_width")

#pagebreak()
= 6. The cost of the large traces

For a label set $W$ of size $w$, a trace is a subset $W_F$ cut out by a true cubic. Distinct traces have intersection of size at most nine. Indeed their defining irreducible polynomials cannot be associates. The Bézout estimate in #web("CubicPieces.lean")[CubicPieces] applies over the reals.

#lemma(3,"Total membership",[
  For any collection of distinct traces of size at least $s$ with $s^2>=18 w$, the sum of their sizes is at most $2 w$.
])

Let $l$ be the number of traces, $I$ the sum of their sizes and $d_a$ the number containing $a in W$. Then
$ I^2 <= w sum_(a in W) d_a^2 <= w (I+9l^2). $
Since $I>=s l$, the last summand $9w l^2$ is at most $I^2/2$. Rearrangement gives the claim, including $I=0$. #ending

#labelt[Two ways to count records.] Let the records under consideration be supported on $W$. Every record supported on a trace $X$ is complete on the corresponding cubic. The number of records supported there is at most $abs(X)^2$ by uniqueness of the pair at the ends.

+ If we consider only traces of sizes from $s$ through $b$, the union of the records supported on these traces has size at most $2 w b$. Use $abs(X)^2<= b abs(X)$.
+ If every true cubic carries at most $q^2$ complete records, all traces of size at least $s$ together support at most $2w q$ records. Indeed
  $ min(abs(X)^2,q^2)<=q abs(X). $

The first estimate will handle a step between consecutive scales, and the second the final step when all labels can be used at once.

#mapref("GreenGrowth.trace_sum   ·   GreenGrowth.charge_traces   ·   GreenWindows.sum_top")

#pagebreak()
= 7. A failed step

Call $t$ active at parameter $r$ if some true cubic through its three points has at least $r^2$ labels within $8r^3$ of $f(t)$. Say $t$ fails at $r$ if it is active at $r$ and inactive at $2r$. Write $m=8r^3$ and suppose $m<=n$.

Fix a center $z$. Every failed record in $B(z,m)$ has a witnessing cubic whose trace on $W(z,2m)$ has size between $r^2$ and $4 r^2$. The lower bound follows because $B(f(t),m) subset.eq B(z,2m)$. For the upper bound use $B(z,2m) subset.eq B(f(t),3m)$ and the new active radius $8m$.

#fig(140pt,{
  place(top+left,dx:19pt,dy:6pt,rect(width:128pt,height:128pt,fill:pale,stroke:0.65pt+ink))
  place(top+left,dx:51pt,dy:38pt,rect(width:64pt,height:64pt,stroke:0.85pt+blue))
  place(top+left,dx:76pt,dy:20pt,rect(width:64pt,height:64pt,fill:accent.transparentize(84%),stroke:1pt+accent))
  spot(83pt,70pt,[$z$],c:blue,dx:-14pt,dy:6pt)
  spot(108pt,52pt,[$f(t)$],c:accent,dx:-9pt,dy:3pt)
},[The two small squares have radius $m$. The common large square of radius $2m$ contains the entire neighborhood of each failed record of the central square.])

Put $w=abs(W(z,2m))$. If $18w <= r^4$, the first estimate in Section 6 bounds the number of failed records here by $8 w r^2$. Otherwise even the trivial lattice bound gives
$ (2m+1)^2 <= (24 r^3)^2 <= 10368 w r^2 . $

Either way sum the latter upper bound over centers using Lemma 2. Each failed record is counted $(2m+1)^2>=m^2$ times. Thus the number of failures at parameter $r$ is at most
$ (10368 r^2 dot 49 (D+1) n^2 m) / m^2 = (63504 (D+1)n^2)/r . $

#mapref("GreenWindows.loss_at   ·   GreenWindows.loss_patch   ·   GreenWindows.sum_losses")

#pagebreak()
= 8. Erasing every bad scale

Work with the parameters $r,2r,4r,dots$ until the first $b$ with $8 b^3>n$. Here $b>=r>=144$, so $b^4>=18 n$. Any active record at this final step belongs to a global trace of size at least $b^2$. The second estimate of Section 6 bounds their number by $2n q$.

If the condition from Theorem 1 holds at some $s$ before the final step, choose the parameter $a$ with $a<=s<2a$. The label count is at least $a^2$ and the distance at most $8a^3$. Thus the record is active at $a$. It either fails at some subsequent step, including $a$ itself, or it is active at $b$. For $s>=b$ the global trace count applies immediately.

Summing the failure bounds gives
$ sum_(j>=0) (63504 (D+1)n^2)/(2^j r) = (127008(D+1)n^2)/r . $
Together with the global term this proves Theorem 1. #ending

#theorem(4,"Erasure",[
  Suppose $n>0$ and $n^2<=C abs(T)$. Set $r=144+4 C dot 127008(D+1)$. Then either some true cubic carries at least $n^2/(256 C^2)$ complete records or one can keep at least $n^2/(2C)$ records avoiding the condition of Theorem 1 at every $s>=r$.
])

To see this take $q$ to be the least nonnegative integer bounding the square root of the largest complete count. If $n<=8 C q$, then $q>=1$ and some true cubic carries at least $q^2/4$ records by minimality and integrality. If $n>8 C q$, delete every record counted by Theorem 1. The bound is at most $n^2/(2C)$. The surviving label sets in the windows have only shrunk, so no new witness appears. #ending

#mapref("GreenLattice.erase_or_capture   ·   GreenLattice.clear_sub")

#pagebreak()
= 9. Two uses of the bound

Suppose a center $z$ sees at least $m^2/K$ complete records on one true cubic in $B(z,m)$ with $K>=1$. The number of its labels there is at least $m/sqrt(K)$. Each of its records sees all those labels within $2m$.

#labelt[Counting successful centers.] For any integer $r>=144$ with
$ K r^4 <= m^2, quad m <=4 r^3, $
each of the records just counted is active at $r$. Theorem 1 and its proof bound the number of records that are active at $r$ by the same upper bound. Each record belongs to just $(2m+1)^2<=9m^2$ squares. Thus any finite set $J$ of successful centers satisfies
$ abs(J) <= 9 K (2 n q + (127008(D+1)n^2)/r). $
For fixed $K$ take $r=floor(sqrt(m/K))$ for all sufficiently large $m$. A positive lower bound on $abs(J)/n^2$ then forces a positive lower bound on the largest complete count divided by $n^2$.

#labelt[Eliminating even one successful center.] In a family surviving erasure with cutoff $r$, let
$ m >= (16K)(16K+r)^2, quad b = floor(sqrt(m/(16K))). $
Then $b>=r$, $K(2b)^4<=m^2$ and
$ m < 16K(b+1)^2 <= 4b^3. $
A successful center would give a record with $(2b)^2$ labels within $(2b)^3$, which is excluded by construction. The radius bound here depends on $K$ and $r$, independently of the size of the original set.

This uniform conclusion lets us retain only local incidence information when we look for witnesses. There is no need to remember which cubic, if any, occurred in a discarded square.

#mapref("GreenWindows.frequent_bound   ·   GreenLattice.clear_no_hits")

#pagebreak()
= 10. Finding dense windows

For the ranked drawing there is a good window at *every* scale $1<=m<=n$. The only inputs are the box of radius $4n$, the path bound $D=6$, injectivity of locations and the density $n^2<=C abs(T)$.

#lemma(5,"A dense window",[
  For $H=1044 C$ and each such $m$, some center $z$ satisfies
  $ m^2<= H abs(T(z,m)), quad abs(W(z,m))<=H m . $
])

Take as centers all lattice points of the square of radius $5n$. There are at most $121n^2$ choices. Each record lies within $m$ of exactly $(2m+1)^2$ of these centers. Thus
$ 116 C sum_z abs(T(z,m)) >= 464m^2 n^2 . $
On the other hand, Lemma 2 gives
$ sum_z (m^2+m abs(W(z,2m))) <= (121+343)m^2 n^2 . $
The right sides agree. Some center satisfies
$ m^2 + m abs(W(z,2m)) <= 116 C abs(T(z,m)). $
The first desired bound follows. For the second use $abs(T(z,m))<=(2m+1)^2<=9m^2$ and inclusion of the inner label set in the outer one. #ending

#labelt[Why the parameter is a length.] The number $w$ of labels in the selected window also satisfies $m^2<=H w^2$ by uniqueness of the ordered end pair. Thus $w$ is comparable with $m$ even if the labels in the window occur very unevenly. An inverse theorem for the ordinary point count can be applied directly to the points indexed by these labels.

#mapref("GreenLattice.boxed_sum   ·   GreenLattice.pick_score   ·   GreenLattice.pick_patch")

#pagebreak()
= 11. One witness is equivalent to Green

#theorem(6,"Local formulation",[
  The following assertion is equivalent to Green 69. For every integer $k,C>=1$ and cutoff $r>=1$, all sufficiently large simple tables with line cap $k$, $n^2<=C abs(T)$ and three bands as in Section 2 have a record $t$ and a true cubic $F$ through it such that
  $ abs(W(f(t),s^3)_F)>=s^2 $
  for some integer $s>=r$.
])

#labelt[From a witness to Green.] Starting with the rich ordered pairs, pass to a simple table and then choose bands. This costs a factor depending only on the line cap and original density. Write $C$ for the resulting inverse density. Apply Theorem 4 with $D=6$ and use the proposed assertion with inverse density $2C$ and the cutoff supplied by Theorem 4. Erasure would leave a large dense diagram with unchanged locations and bands, yet no witness at or above that cutoff. This contradicts the assertion. Consequently one cubic has at least $n^2/(256 C^2)$ complete records and hence at least $n/(16C)$ labels. Bounded sizes are harmless by taking one point or the empty set.

#labelt[From Green to a witness.] Suppose Green holds and apply Lemma 5. The $w$ labels in the resulting window satisfy $m<=H w$ and $w^2<=H^3 abs(T(z,m))$. The full-record implication from Section 1 gives some true cubic with at least $w^2/K$ complete records there once $w$ is sufficiently large, where $K$ depends on $k,H$. This gives at least $m^2/(K H^2)$ such records.

Take $m$ sufficiently large in terms of these constants and $r$, then $n>=m$. The single-center argument of Section 9 gives a witness. In this direction even an upper cutoff on $s$ depending only on the fixed parameters is possible. #ending

#mapref("GreenLattice.clear_uniform   ·   GreenLattice.window_equivalent")

#pagebreak()
= 12. One ordered family of matchings

For each first label $a$, consider the pairs $(b,c)$ in records $(a,b,c)$. Give the labels in the second and third positions fixed, possibly different, total orders. Require each of these matchings to preserve or reverse order, with the choice depending on $a$. No condition is imposed at the other two positions.

#theorem(7,"Ordered records",[
  For every $k,C>=1$, on every sufficiently large set $A$ of $n$ points with line cap $k$, a family $T$ of at least $n^2/C$ collinear records satisfying this order condition has $n^2/K$ or more complete records on one true cubic. Here $K$ depends just on $k,C$.
])

Extend the two orders to all labels and assign ranks starting at zero. Split each into successive blocks of $m$ ranks, with $1<=m<=n$. For a fixed $a$, replace the labels of each pair by the two block indices $i,j$. Write $l=floor(n/m)$. Assign to the occupied cell $(i,j)$ the integer
$ i+j quad "or" quad i + (l-j) $
according to the sign of that matching. Two distinct occupied cells give distinct integers. To check this, choose one pair in each cell and order the representatives by the first rank. Both summands are then nondecreasing and at least one increases.

There are at most $2l+1$ possible integers per first label. Hence the number of different keys $(a,i,j)$ multiplied by $m$ is at most $3n^2$. The number of first-coordinate blocks in the pair of orders is at most $2n/m$.

These are precisely the budgets for #web("SharedPairs.lean")[GreenPrivate.block_capture] with parameter three. Choose one sufficiently large constant $m$ depending on $k,C$ in that earlier theorem and then take $n$ sufficiently large. This proves Theorem 7. #ending

#mapref("GreenWindows.key_count   ·   GreenWindows.ordered_capture")

#pagebreak()
= 13. A purely local order test

#theorem(8,"One patch suffices",[
Suppose for every line cap $k$ and inverse density $C$ there exists $H>=1$ with the following property. For every $M$, every sufficiently large simple ranked diagram of inverse density at most $C$ with those parameters admits some square of radius $m>=M$ containing a subsystem with

+ at least $m^2/H$ records,
+ at most $H m$ labels, and
+ monotone matchings at the first position as in Section 12.

Then Green 69 follows.
])

Suppose Green fails. Theorem 6 gives $k,C,r$ and arbitrarily large simple ranked diagrams with no witness at any parameter $s>=r$. Fix $H$ using the hypothesis. For a patch as in the theorem the number of its labels, say $w$, again satisfies $m <= H w$ and its record count is at least $w^2/H^3$.

Theorem 7 provides a constant $K$, depending on $k,H$ only, and at least $w^2/K>=m^2/(K H^2)$ complete records on a single true cubic, for all sufficiently large $m$. Take $M$ so large that this applies and the single-center argument of Section 9 supplies a witness. Taking a sufficiently large diagram from the sequence now gives a contradiction. #ending

#labelt[Quantifiers.] The orders are sought on just one local subsystem and can depend on that subsystem. There is no prescribed fraction of centers that must succeed. The dependence of $H$ on $M$ would matter because the link theorem requires a minimum size depending on $H$. This is why $H$ must be chosen first.

For arbitrary drawings with a clock bound one also has a direct result for a positive fraction of successful centers, by Sections 9 and 12.

#mapref("GreenLattice.green_of_ordered_patch   ·   GreenWindows.frequent_order")

#pagebreak()
= 14. Scope and verification

#labelt[What the reduction establishes.] The proof checked here connects Green’s question to one occurrence of a local pattern. It also supplies sufficient hypotheses in terms of local orders. The existence of those orders for general dense ranked diagrams is a further problem inside this proof.

#labelt[Source of the question.] N. Thrubwell, #web(nt)[_Collinear triples, cubic curves and visibility Ramsey_], Hexagon 2612.01655v1. The manuscript proposes the unrestricted theorem. Its #web(nt+"#page=5")[covering argument] motivates the local frequency question, its #web(nt+"#page=15")[integer coordinates] give our drawing, and its #web(nt+"#page=7")[ordered subsystem] has monotone links at all three roles. The present verification uses the earlier one-sided block estimate. It does not certify the manuscript’s proof of existence of ordered systems.

#labelt[Lean files.] Start with the replay instructions in the accompanying #web("README.md")[index]. The two files here use the same project pin as the preceding proofs.

+ #web(w1)[LocalWindows.lean] contains Theorem 1 for subsets of a Latin table, Theorem 7 and Lemmas 2 and 3 with the earlier trace lemma, and the frequency argument. The local audit checks 42 declarations. See #wiki("087311b743034659d72a")[Part 1] and #wiki("46c9c12ee215e857a044")[Part 2].
+ #web(w2)[RankLattice.lean] contains the rank coordinates, the finite selection, Theorems 4, 6 and 8 and Lemma 5. The local audit checks 48 declarations. See #wiki("687ebd0a02263efb08ae")[Part 1] and #wiki("9da959c18d6954a7e028")[Part 2].

The full hypothesis of Theorem 1 requires only that the two end positions determine a record. The later proof in #web("MaximalTraces.lean")[MaximalTraces.lean], #lean("maximal_ends"), covers this case with the smaller constant $32498$. See #web("Trace-scales.pdf")[How many labels lie near a record?].

The local checks use only propositional extensionality, classical choice and quotient soundness. A Wiki posting itself has unverified status.

#labelt[Earlier dependencies.] See #web("SquareRoot.lean")[SquareRoot] for the membership estimate, #web("CubicPieces.lean")[CubicPieces] for the full-record implication, and #web("SharedPairs.lean")[SharedPairs] for the block bound. The latter uses, among other inputs, the table theorem by #web(webbase)[CongressionalInsights] with the original credits retained in #web("Layers.lean")[Layers].
