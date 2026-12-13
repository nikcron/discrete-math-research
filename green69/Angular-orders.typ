#set document(title:"Order changes and angular intervals in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ORDER CHANGES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let format(t) = text(size:26.0pt,weight:"bold",font:"Libertinus Serif",t)
#tag[RESEARCH NOTE  ·  INCIDENCE GEOMETRY]
#v(11pt)
#let act = rgb("c57142")
#format[Order changes and angular intervals \ in the inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Give each mark of a planar set a private interval of directions. Suppose the intervals account for a positive density of collinear triples, and there is a uniform bound on the size of a group in which every member covers the direction to every other. Under a fixed line cap, one irreducible cubic contains all three marks of a positive fraction of those very triples.
]
#fig(142pt,{
  let x=82pt
  let y=71pt
  for s in (-1,1) {
    place(top+left,polygon(fill:soft,stroke:none,(x,y),(x+s*73pt,y - s*36pt),(x+s*73pt,y + s*44pt)))
    for l in (-36pt, -15pt, 9pt, 25pt, 44pt){
      seg(x,y,x+s*73pt,y + s*l,c:if l==9pt{col}else{accent},th:if l==9pt{1.6pt}else{0.8pt})
    }
  }
  spot(x,y,[$p$],c:ink,dy:8pt)
  spot(x + 54pt,y + 6.66pt,[],c:col)
  spot(x - 40pt,y - 4.93pt,[],c:col)
},[#labelt[The role of the interval.] At the pivot $p$ we use unoriented lines. Two opposite wedges describe a single interval. Each pivot can choose its own cut, width and central direction.])
== The proof in brief
A slowly changing order of the endpoints gives many four-cycles within one small group of pivots. A geometric sweep constructs such an order when the slopes of the records lie in a band avoided by the pivot secants. Projective coordinates turn the band into a test with two anchors. Double counting then gives a common pair of anchors for many private intervals.

The density can be any positive constant. The final sections show that finding such intervals on sufficiently many records is equivalent to Green’s full question.
#pagebreak()
= 1. Mutually covered directions
Let $A$ be a set of $n$ real planar marks with at most $k$ on a line. Fix a set $T$ of at least $delta n^2$ ordered triples $(x,p,z)$ of distinct collinear marks, where $delta>0$. We call $p$ the pivot. This is a label for its role. It can occupy any position on the line. The line itself is the carrier.

At each pivot choose an interval in the projective line of directions. Write $p arrow.r x$ if the direction of $p x$ belongs to the interval. Use empty intervals for marks which do not occur as pivots. The convention for endpoints is arbitrary, provided the same direction always gets the same answer at that pivot.

#theorem(1,[Private angular intervals])[
Suppose every record in $T$ has $p arrow.r x$. Assume that any set $S subset.eq A$ with $p arrow.r q$ for all distinct $p,q in S$ satisfies $abs(S)<=J$.

Then for $n$ sufficiently large, some irreducible real cubic of degree three carries all three marks of at least $c n^2$ records of $T$, where $c>0$ and the threshold depend only on $k,delta,J$.
]
In particular, $J=1$ suffices when no pair covers its common direction at both ends. Larger $J$ allows even quadratically many such pairs. The theorem concerns a bound on complete groups of mutual pairs.

#mapref("GreenOrders.clique_capture  ·  private_intervals")
== Meaning for Green’s question
One can choose a triple for each of the rich ordered pairs of #web(green)[Problem 69]. Conversely, at most $k$ ordered triples in any one orientation have the same first two marks. Thus a quadratic number of complete records on one cubic implies a linear number of distinct marks there. The hypothesis on the intervals is extra.
#pagebreak()
= 2. A condition on moving ranks
The first result allows arbitrary labels at discrete times. No direction calculations are needed.

Let $E subset.eq A$ contain all the first and last marks of the chosen records. Assign distinct times $a(p) in {0,dots,n-1}$ to the pivots. For each integer time $i$ give each $x in E$ a rank $r_i (x) in {0,dots,n}$. Use at most $J$ marks per rank at any given time.

#theorem(2,[Total rank variation])[
Suppose the ends of every record $(x,p,z)$ satisfy
$ r_(a(p)) (x)=r_(a(p)) (z) . $
If
$ sum_(x in E) sum_(0<=i<2n) abs(r_(i+1) (x)-r_i (x)) <= J n^2 , #eqn(1) $
then the conclusion of Theorem 1 holds with constants depending only on $k,delta,J$.
]
The ranks can be extended constantly from the last pivot time. The length $2n$ simply accommodates a partially used last block. Neither the distribution of rank changes among the marks nor their distribution in time is prescribed.

#mapref("GreenOrders.Tracks, tracks_capture")
== A real-valued version
At each time give the endpoints real labels $F_i (x)$ with at most $J$ equal. Suppose the two ends of a record agree in label at its pivot time. It suffices that the total number of changes in the truth values of
$ F_i (y)<F_i (x) quad (x,y in E) $
over all ordered pairs and successive times is at most $J n^2$. Indeed take $r_i (x)$ to be the number of strictly smaller labels. Any change in this count is bounded in absolute value by the number of changed comparisons for that $x$. Distinct label values on $E$ have distinct ranks.
#mapref("GreenOrders.Displays, cost_swaps, order_capture")
#pagebreak()
= 3. Inputs from earlier work
We recall the results used in proving Theorem 2. All constants here may depend on $k$ and fixed inverse densities.

#labelt[Extraction.] From the selected triples one can retain a partial Latin table with disjoint role sets and still keep a positive fraction on the $n^2$ scale. In such a table two specified entries determine the third. For example, take one representative per carrier and then color the marks randomly with three colors, prescribing one color for each position. The cap bounds the first loss by $k^3$.

#labelt[Core.] For some $D$ we can further restrict to a set $W subset.eq A$ and its internal records $U$ so that
$ n^2 <= D abs(U), quad abs(W)>=n/D, quad
   abs(W) abs(S) <= D abs(I(S)) #eqn(2) $
for all $S subset.eq W$, where $I(S)$ denotes records of $U$ touching $S$. To see this, if the table has at least $2n^2/D$ records, maximize $D$ times the number of internal records minus $n abs(W)$. Comparing first with the entire set and then with $W without S$ gives (2). For the size bound use $abs(U)<=n abs(W)$.

#labelt[Rectangles.] Fix $D'$ and take $m$ sufficiently large in terms of $k,D'$. In a subtable with at most $m$ pivots, let a rectangle be an ordered choice of two first marks and two last marks, repetitions permitted, with all four pairs represented. If there are at least $abs(W) m^3/D'$ rectangles, some nonzero polynomial of degree bounded in terms of $k,D',m$ vanishes at $abs(W)/(4D')$ or more marks of $W$.

#labelt[Factor extraction.] By (2) these zeros touch a positive fraction of $U$. The uniform factor theorem then gives one irreducible cubic carrying $Omega(abs(W)^2)$ whole records of $U$, for sufficiently large $n$. We choose $m$ before the size threshold.

#mapref("GreenRecords.triples.extract, factor_capture  ·  GreenRect.rect_curve")
#pagebreak()
= 4. Finding a block of times
Throughout the proof of Theorem 2 apply (1) with the original ranks, even after passing to the core. Put $q=4D J+1$. Divide the possible pivot times into consecutive blocks of $m$ times, eventually taking $n>=m$. For a block beginning at $j m$ let
$ L_j (x)=sum_(0<=u<m) abs(r_(j m+u+1) (x)-r_(j m+u) (x)) . $
Call an endpoint expensive in this block if $L_j (x)>q m$. The total number of expensive endpoint and block pairs is at most $J n^2/(q m)$ by (1).

At a given endpoint each pivot contributes at most one record per endpoint role, since the table is Latin. Removing all records with an expensive endpoint in their pivot block therefore costs at most
$ 2m (J n^2)/(q m) <= n^2/(2D) . $
By (2) we retain at least $n^2/(2D)$ records. There are at most $2n/m$ blocks, so some block retains a table $V$ of size at least $m n/(4D)$.

#fig(106pt,{
  for i in range(5) {
    seg(17pt+i*37pt,7pt,17pt+i*37pt,94pt,c:slate)
  }
  for (pts,col) in (((18,27,42,37,51),accent), ((76,62,42,58,50),act)) {
    for i in range(4) {
      seg(17pt+i*37pt,pts.at(i)*1pt,54pt+i*37pt,pts.at(i+1)*1pt,c:col,th:1.55pt)
    }
    for i in range(5) {
      spot(17pt+i*37pt,pts.at(i)*1pt,[],c:col)
    }
  }
},[#labelt[Paying for a gap.] The ranks agree at the pivot time. Their difference at the start of the block is at most the sum of the two variations up to that time.])
Let $f$ denote the ranks at the start of this block. For every $(x,p,z) in V$ we have
$ abs(f(x)-f(z))<=2q m . #eqn(3) $
This follows by the triangle inequality and the rank equality at $a(p)$. The number of pivots in $V$ is at most $m$.
#mapref("GreenOrders.far_cost, Tracks.quiet_close, Tracks.pick")
#pagebreak()
= 5. Counting rectangles
Group the records of $V$ by the integer $i=floor(min(f(x),f(z))/m)$. The number of possible keys is at most $2n/m$. For each key both ranks belong to
$ [i m, i m+(2q+1)m) $
by (3). The records of this key therefore use at most $b m$ marks, with $b=1+(2q+1)J$. This includes all the pivots.

Write $e_i$ for the number of records of key $i$ and $Q_i$ for the number of rectangles using only this key. In the bipartite graph of the two ends of those records,
$ e_i^4 <= (b m)^4 Q_i . $
Indeed the sum over ordered pairs of first vertices of the number of common neighbors is at least $e_i^2/(b m)$ by Cauchy–Schwarz on the last degrees. Apply Cauchy–Schwarz again to these common-neighbor counts. The sum of their squares is $Q_i$.

Every rectangle counted in this way belongs to just one key, as an endpoint pair specifies a unique record. Writing $Q$ for the total in $V$ gives
$ (m n/(4D))^4 <= (sum_i e_i)^4 <= (2n/m)^3 (b m)^4 Q . $
Hence $n m^3 <= D' Q$ with $D'=8(4D)^4 b^4$. Take $m$ sufficiently large in terms of $k,D'$. Since $n>=abs(W)$, the last two inputs in §3 now prove Theorem 2. #ending

#mapref("GreenOrders.rectangles_in_bins, Tracks.within, tracks_core")
== Why a bounded block size helps
The polynomial produced by the rectangle theorem may have a degree growing very rapidly with $m$. The cost in (1) fixed $q$ before we chose $m$, so the constant $D'$ is independent of $m$. The factor theorem then needs only one fixed, possibly very large, degree.
#pagebreak()
= 6. A path through the pivots
Take a sequence $p_0,dots,p_(n-1)$ visiting all the pivots, allowing other positions as well, and then keep it stationary. For $x,z$ in the set $E$ of participating endpoints, let $c(x,z)$ count nonconstant steps of the path weakly crossing the line through $x,z$. A weak crossing includes touching the line. In terms of the bracket
$ [x,z,p] := det(x-p,z-p) , $
the test on a nonconstant step is
$ [x,z,p_i] [x,z,p_(i+1)] <= 0 . $
This convention counts every nonconstant step when $x=z$. The total diagonal cost is at most $n^2$.

#theorem(3,[Averaged path crossings])[
The conclusion of Theorem 1 holds if some such path satisfies
$ sum_(x,z in E) c(x,z)<=J n^2 . #eqn(4) $
]
The cost is tested on joining lines of the active endpoints only. No bound on a prescribed line is required.

== A reference for ordering directions
Assume $E$ nonempty. With $M$ the sum in (4), choose $h in E$ minimizing $sum_(x in E) c(x,h)$. Thus this sum is at most $M/abs(E)$. At a position $p$ set $v=h-p$ unless $h=p$, when we set $v=(1,0)$. Let $v^perp=(v_2,-v_1)$. Use the labels
$ F_p (x) = det(x-p,v^perp)/det(x-p,v) , $
assigning zero when the denominator vanishes. The labels of two ends of a record agree at its pivot. Any label has multiplicity at most $2k$, since the marks lie on the pole line or on the line for the given ratio.
#mapref("GreenOrders.view, view_levels, view_tie, choose_ref")
#pagebreak()
= 7. Charging changes to three lines
Whenever the denominators are nonzero and $p!=h$, direct expansion gives
$ F_p (x)-F_p (z) = (norm(v)^2 [x,z,p])/([x,h,p] [z,h,p]) . #eqn(5) $
A change in the comparison between $x,z$ therefore costs a crossing counted in $c(x,z)$, $c(x,h)$ or $c(z,h)$. If $p=h$ or a denominator vanishes, a corresponding pole bracket is zero, so the weak crossing convention still applies. A constant step does not change a comparison.

The total number of changes is consequently bounded by
$ M + 2 abs(E) sum_(x in E) c(x,h) <= 3 M . $
Use the first visit to each pivot as its time. The real-valued version of Theorem 2 gives the result. #ending

#mapref("GreenOrders.no_cut, swap_total, path_capture")
== A concrete sufficient condition
Suppose the ordered pivots, before the final repetitions, are seen from each endpoint $x$ in angular order up to a fixed gap $g$. More precisely, for indices $i,j$ with $i+g<j$, all the brackets $[x,p_i,p_j]$ have the same strict sign, allowed to depend on $x$.

Then for $z!=x$ at most $g+2$ steps can contribute to $c(x,z)$. Indeed suppose steps $i,j$ both contribute, with $i+1+g<j$. All four determinants between the two pairs of rays from $x$ have the same strict sign. By taking convex combinations in each argument, so do the determinants between arbitrary positions on the two segments. Yet each segment has a point on the line $x z$, which would give a zero determinant.

The bound follows by taking the earliest contributing step. Thus Theorem 3 applies even when the allowed bounded errors in local ordering occur at every location.
#mapref("GreenOrders.cut_contra, fanOrder.few, fan_capture")
#pagebreak()
= 8. Active time intervals
We now give the form of the order test that will prove Theorem 1. Suppose real labels are available only at some times for each endpoint, but at each pivot time both ends of all its records have equal active labels.

#lemma(4,[Partial information])[
Suppose the multiplicity among active labels is bounded by $J$. Suppose also that the following sets of times are intervals, possibly empty.
+ For each $x$, the times when $x$ is active.
+ For each ordered pair $x,z$, the times when both are active and $F_i (z)<F_i (x)$.

Then one irreducible cubic of degree three carries $Omega_(k,delta,J) (n^2)$ whole records.
]
Choose a common lower bound for all the active labels over the finite times under consideration. Assign each endpoint a distinct private number below this lower bound, and use that number whenever it is inactive. The multiplicity stays bounded.

For two endpoints the comparison is now determined by the two activity indicators, the third indicator of the comparison while both are active, and their fixed private numbers. Each indicator changes at most twice. Hence the comparison changes at most six times. Apply the real-valued form of Theorem 2. #ending

#fig(98pt,{
  for (j,a,b,s,c) in ((0,10pt,123pt,[$x$],accent),(1,39pt,172pt,[$z$],blue),(2,66pt,123pt,[$z<x$],col)){
    let h=16pt+32pt*j
    seg(8pt,h,176pt,h,c:slate)
    seg(a,h,b,h,c:c,th:2.6pt)
    place(top+left,dx:a+1pt,dy:h - 18pt,text(size:12.5pt,fill:c,s))
  }
},[#labelt[Three intervals.] The last strip denotes the strict comparison while both labels exist. It can start or stop within their shared activity interval.])
#mapref("GreenOrders.interval_swaps, Partial.complete, partial_capture")
#pagebreak()
= 9. A common interval of slopes
#theorem(5,[Avoiding pivot secants])[
Suppose all carriers of the chosen records have slopes in an interval $[l,h]$ and every line joining two distinct pivots avoids these slopes. Then one true cubic carries $Omega_(k,delta) (n^2)$ whole records. The constants are independent of $l,h$.
]
A true cubic means an irreducible real curve of degree three. For every mark $p$ use the dual line
$ H_p (t)=p_2-t p_1 . $
The pivot lines have a fixed strict order throughout $[l,h]$. Number the pivots $p_i$ in that order. An endpoint $x$ is active at $i$ when its dual line meets that of $p_i$ at a unique time $t_i (x) in [l,h]$. Give it that time as label.

All ends are active at their pivot times and have the same label there. A label occurs on at most $k$ marks, as its primal line through the pivot is fixed.

#fig(147pt,{
  let x=20pt
  let z=164pt
  patch(x,z,9pt,9pt,126pt,126pt)
  for i in range(5){
    seg(x,25pt+i*19pt,z,16pt+i*24pt,c:muted)
  }
  seg(x,118pt,z,29pt,c:col,th:1.75pt)
  seg(x,44pt,z,124pt,c:blue,th:1.75pt)
  seg(x,9pt,x,126pt,c:accent)
  seg(z,9pt,z,126pt,c:accent)
  place(top+left,dx:x - 2pt,dy:126pt,[$l$])
  place(top+left,dx:z - 2pt,dy:126pt,[$h$])
},[#labelt[The dual picture.] The pivot lines remain ordered across the strip. Each endpoint line meets consecutive members of this ordered family. The two colored lines can change relative height only once.])
For example, the theorem applies if all pivot secants have absolute slope larger than $H$ and all records have absolute slope at most $H$. This permits pivots on the graph of a function of the vertical coordinate with Lipschitz constant strictly below $1/H$ when $H>0$.
#pagebreak()
= 10. Keeping track of an intersection
We verify the interval conditions of Lemma 4. Suppose $x$ is active at $i,k$ with $i<j<k$. At $t_i (x)$ the line of $x$ is strictly below that of $p_j$, while at $t_k (x)$ it is above. Hence $x$ is active at $j$, with $t_j (x)$ strictly between these two times.

There is also consistent orientation. For two active indices $i<j$, the affine difference at any time $t$ is
$ H_x (t) - H_(p_i) (t) = (t_i (x)-t) (x_1-(p_i)_1) . $
Evaluate this at $t_j (x)$ and evaluate the analogous difference for $j$ at $t_i (x)$. The two differences have opposite signs. Thus $x_1-(p_i)_1$ and $x_1-(p_j)_1$ have the same strict sign.

Now suppose both $x,z$ are active and $t_i (z)<t_i (x)$. This comparison is equivalent to a strict inequality between the heights of $x,z$ at $t_i (x)$, with orientation determined by the sign just proved constant for $z$.

If the same comparison holds at $k>i$, then both are active for all intervening indices $j$. Their height difference is affine and the time $t_j (x)$ is between $t_i (x)$ and $t_k (x)$. The strict height inequality therefore persists and so does the desired order. This proves Theorem 5. #ending

#mapref("GreenOrders.lanes.middle, lanes.ordered, band_capture")
== What is actually required
Only the order data are used from this auxiliary drawing. One may change all the coordinates, even identifying some marks, provided the pivot lines are strictly ordered throughout the strip, all selected triples still have their indicated contacts, each end distinct from its pivot, and each contact time at a pivot has bounded multiplicity among the active marks. The resulting cubic is in the original coordinates.
#mapref("GreenOrders.Drawing, drawing_capture")
#pagebreak()
= 11. Two arbitrary anchors
For points $a!=b$ and nonzero $s$ put
$ Q(x,p)=[x,p,a] s [x,p,b] . $
For positive $s$ this is negative exactly when the line $x p$ strictly separates $a,b$. For negative $s$ the test is reversed.

#theorem(6,[Two anchors])[
Suppose $Q(x,p)<0$ for every record $(x,p,z)$ and $Q(p,q)>0$ for all distinct pivots $p,q$. Then one true cubic carries $Omega_(k,delta) (n^2)$ complete records.
]
Take a partial Latin subtable as in §3. Delete every record meeting the line $a b$. This costs at most $3k n$ records because each mark appears at most $n$ times in each role. We still have positive density for large $n$.

Choose $c$ with $[a,b,c]!=0$. For any remaining mark $x$, let
$ D(x)=[a,b,x], quad U(x)=[a,c,x]/D(x), quad V(x)=[b,c,x]/D(x) . $
Give it the new coordinates $M(x)=(U(x)-s V(x),U(x))$. Its new dual line joins heights $U(x)$ and $s V(x)$ across the interval $[0,1]$.

Expanding determinants gives
$ U(x)-U(p) = -[a,b,c] [x,p,a]/(D(x) D(p)), $
$ V(x)-V(p) = -[a,b,c] [x,p,b]/(D(x) D(p)). $
Consequently the product of the two differences of height at times zero and one is
$ ([a,b,c]^2)/(D(x)^2 D(p)^2) Q(x,p). #eqn(6) $
All pivot lines are strictly ordered throughout the interval. The line of a first endpoint crosses the line of its pivot in the interior.
#mapref("GreenOrders.meeting_bound, crossView, cross_diff")
#pagebreak()
= 12. Transferring the record
At a fixed pivot $p$ and time $t$ in the strip, put
$ v=(1-t)(a-p)+t s (b-p) . $
This vector cannot vanish since $p$ is off $a b$ and $s!=0$. More precisely the difference of heights of the two new dual lines is
$ H_(M(x)) (t)-H_(M(p)) (t)
   = -([a,b,c])/(D(x) D(p)) det(v,x-p) . #eqn(7) $
Thus all endpoints at this time lie on one actual line through $p$ of direction $v$. The multiplicity is bounded by the original cap.

If $(x,p,z)$ is a retained record, $z-p$ is a nonzero scalar multiple of $x-p$. Therefore the height equality for $x$ is exactly the height equality for $z$ as well. Each contact is unique and the two ends are distinct from their pivot in the auxiliary coordinates. Apply the last observation of §10 to the retained family. The cubic obtained carries the original marks of those records. This proves Theorem 6. #ending

#mapref("GreenOrders.beam_ne, cross_few, cross_record, anchor_capture")
== A separation test
Equivalently ask whether a segment can cross many carrier lines in its interior while avoiding the full lines of all pivot secants for those carriers. The opposite alternative, crossing every pivot secant but no carrier, works too.

The formulation with signs is useful because $Q$ is symmetric in its two arguments. Indeed each of the two brackets changes sign when the first two arguments are interchanged. The symmetry lets us test whether two independently chosen intervals contain the common direction of two marks.
#pagebreak()
= 13. Private charts of directions
We turn to Theorem 1. For a pivot $p$, choose a real number $theta_p$ for which the expression
$ D_p (x)=(x_1-p_1)+theta_p (x_2-p_2) $
is nonzero at every mark $x!=p$. We use the angular coordinate
$ f_p (x)=(x_2-p_2)/D_p (x) . $
This is an affine chart on the projective line of directions. Its missing direction can be chosen independently at each pivot.

#thm[
#labelt[Interval convention.] On the finite set of directions represented at the pivot, membership in the assigned interval is consecutive in some such coordinate. In particular membership includes whole ties.
]
Indeed, if not all represented directions are used, choose the cut in a gap outside the selected run and avoid the finitely many forbidden directions. If all or none are selected, any valid cut works. The excluded direction of these charts can be any direction except the horizontal one, which never prevents a choice in an open gap.

Each level of $f_p$ contains at most $k$ marks of $A$ distinct from $p$, since an equation $f_p (x)=r$ has linear form $x_2-p_2=r D_p (x)$.

== The sign test in this chart
For $a,x$ distinct from $p$,
$ [x,p,a]=D_p (x) D_p (a) (f_p (x)-f_p (a)). $
Consequently for any distinct anchors $a,b$ away from $p$, with
$ s D_p (a) D_p (b) > 0 , $
the sign of $Q(x,p)$ is exactly the sign of
$ (f_p (x)-f_p (a))(f_p (x)-f_p (b)) . #eqn(8) $
These formulas hold even if a joining line would have been vertical in a common choice of coordinates.
#mapref("GreenOrders.Intervals, angle_fiber, angular_test")
#pagebreak()
= 14. Choosing the two anchors
Take a Latin subtable as in §3 with at least $n^2/D$ records, for a fixed integer $D$. Put $m=floor(n/(8D))$ and suppose $n>=16 D k$. Then $m>=k$ and $16D m>=n$.

At a pivot $p$ order its records by $f_p (x)$ on the first mark of the record. Distinct records there have distinct first marks. Delete records with fewer than $m$ records strictly below them, or fewer than $m$ strictly above. The first loss is at most $m+k$ by taking the highest position among those removed for that reason and counting its ties. The second loss is bounded identically. Hence the total removed is at most
$ 2n(m+k) <= 4n m <= n^2/(2D). $

Each of the remaining at least $n^2/(2D)$ records has at least $m^2$ ordered pairs of anchors $a,b$ among the first marks of the original subtable at that pivot, with
$ f_p (a)<f_p (x)<f_p (b) . $
In particular the private interval covers both anchor directions. Averaging over all $n^2$ ordered pairs of marks, some fixed pair brackets at least $m^2/(2D)$ records.

For these records choose $s=1$ or $s=-1$ to retain at least half the records with $s D_p (a) D_p (b)>0$. We have retained at least
$ n^2/(4D(16D)^2) $
records. At each retained pivot $p$ we have $Q(x,p)<0$ for the selected records by (8). Further, for any other mark $w$,
$ Q(w,p)<=0 quad ==> quad p arrow.r w . #eqn(9) $
In fact such a direction lies between the two anchor directions, including possible equality, so it belongs to the interval.
#mapref("GreenOrders.central_count, max_pair, bracket_sign, over_pole")
#pagebreak()
= 15. The order on the retained pivots
By symmetry of $Q$, if $p,q$ are distinct retained pivots and $Q(p,q)<=0$, then both $p arrow.r q$ and $q arrow.r p$. For $J=1$ this is impossible, so Theorem 6 already finishes the proof.

For arbitrary $J$, every retained pivot $p$ lies off the line $a b$ since it sees two distinct anchor directions. Use the same functions $U,V$ as in §11. Compare two pivots by
$ p prec q quad "when" quad U(p)<=U(q) quad "and" quad s V(p)>=s V(q), $
with at least one strict inequality. If both scores agree, break the tie by an arbitrary fixed injective key. This gives a strict partial order. By (6), distinct pivots are comparable exactly when $Q(p,q)<=0$, including ties in either coordinate.

Every chain is a group of mutually covered marks. Thus its size is at most $J$. Color a pivot by the length of the longest chain strictly preceding it. If $p prec q$, append $p$ to such a chain for $p$ to see that the color of $q$ is strictly larger. At most $J+1$ colors are needed.

#fig(107pt,{
  seg(12pt,94pt,176pt,94pt,c:muted)
  seg(12pt,94pt,12pt,6pt,c:muted)
  for (x,y,c) in ((25pt,77pt,accent),(53pt,49pt,accent),(84pt,19pt,accent),(79pt,70pt,blue),(111pt,45pt,blue),(153pt,59pt,col)){
    spot(x,y,[],c:c)
  }
  seg(84pt,19pt,111pt,45pt,c:muted,dash:true)
  seg(111pt,45pt,153pt,59pt,c:muted,dash:true)
},[#labelt[Height pairs.] Points in the same color rise together in both coordinates. A descending chain such as the dashed one forces mutual coverage.])
A most frequent color retains at least a $1/(J+1)$ fraction of the records. Within it all pivot secants have $Q>0$, whereas the records have $Q<0$. Theorem 6 proves Theorem 1. #ending

#mapref("GreenOrders.coloring, signed_coloring, keep_color, clique_capture")
#pagebreak()
= 16. The converse problem
So far angular intervals served as witnesses for a cubic. We now recover intervals from a cubic. This leads to two equivalent questions, one allowing far more freedom than the other.

Fix any shear $theta$ for which $H(x)=x_1+theta x_2$ separates all marks in $A$. At every pivot use the common slope coordinate
$ d_p (x)=(x_2-p_2)/(H(x)-H(p)) . $
The geometric middle of three distinct collinear marks is the one with intermediate value of $H$, as $H$ is affine and nonconstant on their line.

#theorem(7,[One cubic supplies intervals])[
Let $T$ be any set of ordered triples of distinct collinear marks and let $G$ be an irreducible real cubic of degree three. Suppose $m$ records of $T$ are carried wholly by $G$. Then one can choose an interval at each mark in the common slope coordinate so that no two marks cover one another and at least $m/21$ distinct records in the union of the three cyclic rotations of $T$ satisfy both conditions below.
+ The pivot is the geometric middle of the three marks.
+ Its interval covers the carrier of the record.
]
No line cap or lower density is needed for this implication.

#fig(109pt,{
  seg(11pt,55pt,174pt,55pt,c:muted)
  for t in range(90){
    let u=(t - 45)/32
    let v=(t - 44)/32
    seg(94pt+52pt*u,55pt - 23.5pt*(u - 1)*u*(u+1),94pt+52pt*v,55pt - 23.5pt*(v - 1)*v*(v+1),c:accent,th:1.55pt)
  }
  for j in (-1,0,1) {
    spot(94pt+j*52pt,55pt,if j==0{[$p$]}else{[]},c:if j==0{col}else{ink},dy:5pt)
  }
},[#labelt[The sign at the middle.] For a cubic with positive leading coefficient and three simple real roots, the derivative is negative at the middle root and positive at the other two. The product test works for either sign of the leading coefficient.])
#mapref("GreenSecants.cubic_intervals")
#pagebreak()
= 17. One direction cannot be chosen twice
Write $G$ also for an irreducible defining polynomial. Given $d$ fix the direction vector $v_d=(1-theta d,d)$, so $H(v_d)=1$. At a mark $p$ of the cubic consider
$ P(t)=G(p+t v_d)=a t+b t^2+c t^3. $
Call $a c$ the score at $p$ in direction $d$. It does not depend in sign on the choice of nonzero real multiple of $G$.

#lemma(8,[A pair of roots])[
If $q=p+r v_d$ is another point of the cubic, the two scores at $p$ and $q$ have sum $(r c)^2$.
]
In coordinates centered at $q$, the polynomial is $P(r+t)$. Its linear coefficient is $a+2b r+3c r^2$ and the cubic coefficient is still $c$. Since $r!=0$ and $P(r)=0$, we have $a+b r+c r^2=0$. Hence
$ a c+(a+2b r+3c r^2)c = r^2 c^2 . $
The identity holds even if the degree drops. #ending

#mapref("GreenSecants.translated, two_scores, opposite")
If the line contains three distinct marks of $G$ with $p$ in the middle, its restriction has three roots $0,r,s$, where $r s<0$. The polynomial is nonzero, since an irreducible cubic cannot contain a whole line. Formally, four distinct common points would contradict the finite Bézout inequality applied to the cubic and the equation of the line.

It follows that $c!=0$ and $P(t)=c t(t-r)(t-s)$. The score at $p$ is $r s c^2<0$. By Lemma 8 neither other mark can have negative score on that line.
#mapref("GreenSecants.line_scores, sorted_roots, active_middle")
#pagebreak()
= 18. Choosing just one interval
Now vary $d$. The score at $p$ is a real polynomial in $d$ of degree at most six. For a direct check, substitute $p+t v_d$ into the monomials of $G$. Each coefficient in $t$ has degree at most three in $d$. The formal proof uses this coarse bound. In fact the degree of the linear coefficient is at most one.

#mapref("GreenSecants.coeff_value, coeff_bound, test_degree")
At each mark on the curve, take only negative scores. Group the corresponding slopes by the number $j$ of distinct real roots of the score polynomial lying weakly to their left. At most seven possible values of $j$ occur. An identically zero score supplies no eligible direction. For a fixed $j$, the negative directions of this index form an interval by the intermediate value theorem. Marks off the cubic receive empty intervals.

For any common choice of $j$, no pair mutually covers its joining line, by Lemma 8. This argument also applies if different marks choose different indices.

== Proof of Theorem 7
Take the union of the three cyclic rotations of $T$. Of its records carried by $G$, at least $m/3$ have the geometric middle in the pivot position. Indeed each original record on the cubic yields such a rotated record with at most three preimages. Every one of these rotated records has a negative score at its pivot. Choosing the most frequent of the seven possible interval indices proves the bound. #ending

#mapref("GreenSecants.consecutive, separated, choose_rotation, patch_count")
The sign condition does not use a group law or a parametrization. The argument includes singular cubics. A direction with three distinct marked intersections automatically has nonvanishing leading coefficient and three simple roots in the chosen coordinate.
#pagebreak()
= 19. Two equivalent questions
Fix $k,delta$ and take $n$ sufficiently large. Constants in the questions below may depend only on $k,delta$.

#boxnote[
#labelt[Question A.] Given any $T$ of at least $delta n^2$ ordered collinear triples as in §1 and any common shear as in §16, can one choose a single interval at each mark in those coordinates, with no mutually covered pair, that accounts for $Omega(n^2)$ whole records of the cyclic rotations of $T$, each with the geometric middle as pivot?
]

#boxnote[
#labelt[Question B.] Suppose $A$ has at least $delta n^2$ rich ordered pairs. Can one choose private cuts and angular intervals with bounded maximum size of a mutually covered set, accounting for $Omega(n^2)$ ordered collinear triples in $A$? The pivot role can be chosen freely.
]

#theorem(9,[Equivalence])[
For all fixed caps and positive densities, each of Questions A and B is equivalent to Green’s Problem 69.
]
Assume Green. By the complete-record result in §20, one irreducible cubic carries $Omega(n^2)$ of the chosen records. Apply Theorem 7 to get A.

For the implication from A to B take all ordered triples. Their number is at least the number of ordered pairs with a third mark. Apply A using any generic shear. No mutual pair gives the bound one on the size of a mutually covered set.

Finally B implies Green by Theorem 1 and the cap. A cubic carrying $m$ complete triples on $u$ marks satisfies $m<=k u^2$. The finitely many smaller sizes are covered by reducing the linear constant and using a single point if the set is nonempty. #ending

#mapref("GreenSecants.angular_equivalent, interval_equivalent")
#pagebreak()
= 20. Why complete records follow
Here is the earlier argument invoked in the first implication of Theorem 9. Taking a linear number of arbitrary marks on a cubic could leave all the chosen records elsewhere. Use the core $W,U$ of §3 to avoid this.

Every pair of first and last marks of a record of $U$ is rich in $W$. As a partial Latin table gives distinct such ordered pairs, there are at least $abs(W)^2/D$ rich ordered pairs in $W$. Apply the assumed answer to Green’s question on $W$. For a nonzero polynomial $F$ of degree at most three its zero set contains a subset $S$ of size at least $c abs(W)$, with $c$ depending only on the cap and inverse density.

By the core property (2),
$ abs(I(S)) >= (c/D) abs(W)^2 . $
Apply the uniform removal theorem of _Complete triples in the inverse orchard problem_. Except for $o_k (abs(W)^2)$ of these records, every one lies entirely on an irreducible cubic factor of $F$. This estimate is uniform in the polynomial. For large $n$ the main contribution is positive, since $abs(W)>=n/D$.

There can be only one such factor up to scaling. This proves the claimed implication including for arbitrary selected records, even if the original set had many triples concentrated away from the core.

#mapref("GreenRecords.full_from_green  ·  GreenSecants.angular_of_green")
== A sharper written count
From the substitution in §18 the degree of the score is at most four. The open negative set of a real polynomial of degree at most four has at most three components. Each gap between two negative components requires two roots counted with multiplicity, even if the gap consists only of one zero. Thus in writing one can replace $21$ by $9$ in Theorem 7, choosing the busiest of three ordered intervals. The formal bound of $21$ is sufficient for the equivalence.
#pagebreak()
= 21. Consequences in the dual plane
Take the line arrangement of §9 after a generic shear. The geometric middle in a triple is exactly the line whose slope lies between the slopes of the other two. Call a crossing marked for this line if the associated triple is in our selected family in some cyclic order.

#thm[
#labelt[Equivalent segment problem.] Given a positive density of records, can one choose a single segment on each line, possibly empty, such that the segments are pairwise disjoint and include on their middle lines a positive fraction on the $n^2$ scale of the selected records?
]
Indeed a direction at a pivot is the time of a crossing on the corresponding line. Take the closed span of the finitely many selected positions at each pivot, or the empty set if there are none. Two nonempty spans could meet only at a crossing that would be covered at both ends. Conversely, disjoint segments give consecutive positions with no mutual pair. Endpoints of the intervals can be adjusted between the finite crossing times. This gives exactly Question A, with at most a factor three from rotations.

If one allows arbitrary pivot roles and private angular cuts as in Question B, the analogous formulation uses arcs on projective lines and bounds the largest pairwise intersecting family. In particular, a bound on the number of segments through one point alone would not meet the requirement.

== A necessary restriction on counterexamples
Suppose each mark is given a private interval containing the carriers of many selected records, with a quadratic total count. If every true cubic contains $o(n)$ marks, then there must be arbitrarily large mutually covered groups, even after restricting to any positive-density subfamily and assigning new intervals. This follows directly by applying Theorem 1 to the subfamily with any fixed bound $J$.

The open issue is to obtain a sufficiently large family of disjoint segments or a bounded-clique family under the wider choices of B. The high-density result of the companion _Stability_ gives the corresponding conclusion on a fixed interval below density one.
#pagebreak()
= References and verification
#labelt[Question.] B. Green, #web(green)[_100 open problems_], Problem 69, and its #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures statement].

#labelt[Earlier inputs.] See the companion papers _One endpoint in the inverse orchard problem_ for the rectangle argument and _Complete triples in the inverse orchard problem_ for factor extraction. These build on #web(webbase)[CongressionalInsights, Green R5.H3], the earlier #web(latinbase)[partial Latin argument] and the #web("https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1.H2.lean#L4-L358")[resultant proof of Bézout]. See the Lean sources for full credits and the proofs used by the assembly.

== Lean source in order
The following extensions append to the earlier files through #lean("HighDensity.lean"). The names in §§2–15 have prefix #lean("GreenOrders"). Those in §§16–19 use #lean("GreenSecants"). The scripts check hashes and run Lean on the full assembly for each extension.

#block(inset:6pt,width:100%,fill:soft)[
#grid(columns:(1.08fr,1fr,0.3fr),row-gutter:6pt,
  ..(("OrderChanges","kinetic","27"),("PivotPaths","routes","24"),("SlopeIntervals","bands","23"),("AnchorPairs","anchors","21"),("PrivateIntervals","aperture","25"),("MutualDirections","mutual","13"),("MiddleSigns","secants","48")).map(t=>(lean(t.at(0)+".lean"),lean("verify-"+t.at(1)+".py"),lean(t.at(2)))).flatten())
]
The counts give the numbers of local axiom checks. All use only the standard axioms of propositional extensionality, classical choice and quotient soundness or subsets of these. In the formal definitions the private cut and interval are expressed by the finite slope coordinates and the betweenness condition in §13. The explicit sharper count of §20 and the geometric interpretation in §21 are written consequences.

== Wiki contributions
The Left To Solve Wiki lists the contributed #wiki("ae12ede0e6dab7c34857")[rank bound], #wiki("266ce9d8f1bad3d1b784")[path criterion], #wiki("3749c1f4bc58bd20beb3")[slope interval], #wiki("fb818eefcf79ea733731")[two-anchor test], #wiki("3cc7d47159275e3efc5b")[private intervals], #wiki("e11b06073fe969fa4232")[clique bound], #wiki("b2336ef079494fd3ac78")[score test] and #wiki("d38578617423ff3d156b")[equivalences] as unverified. Local verification uses the complete assembly.

#tag[LEAN 4.33.1  ·  FORMAL CONJECTURES REVISION]
#v(2pt)
#lean("9097e2f90e66d2f6244209cb1c07f7120d17ec53")
