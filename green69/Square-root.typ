#set document(title:"A square-root test for the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[SQUARE-ROOT TEST]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#text(size:29.3pt,weight:"bold",font:"Libertinus Serif")[A square-root test for the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
To prove Green’s Problem 69, it would suffice to find *one selected triple* on an irreducible cubic using at least $B sqrt(n)$ of the marks, for every fixed $B$ and all sufficiently large $n$. We prove an explicit version in which $B$ depends only on density. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
]
#fig(129pt,{
  patch(24pt,157pt,24pt,13pt,91pt,114pt)
  patch(47pt,107pt,33pt,47pt,78pt,72pt,fill:pale)
  for (a,b) in ((103pt,7pt),(87pt,23pt),(69pt,41pt),(21pt,103pt),(40pt,84pt),(55pt,69pt)){
    seg(3pt,a,179pt,b,c:slate)
  }
  seg(24pt,24pt,157pt,13pt,c:accent,th:1.55pt)
  seg(24pt,91pt,157pt,114pt,c:accent,th:1.55pt)
  seg(24pt,24pt,24pt,91pt,c:accent,dash:true)
  seg(157pt,13pt,157pt,114pt,c:accent,dash:true)
  seg(47pt,33pt,107pt,47pt,c:blue,th:1.4pt)
  seg(47pt,78pt,107pt,72pt,c:blue,th:1.4pt)
  seg(47pt,33pt,47pt,78pt,c:blue,dash:true)
  seg(107pt,47pt,107pt,72pt,c:blue,dash:true)
  dot(91pt,55pt,[],c:col)
  dot(91pt,62pt,[],c:col)
},[#labelt[Two sampling scales.] The lines are dual to the marks. We compare simultaneous encounters in a small cell with those in a larger one. Some small cells split. Bounding how often this happens lets us combine estimates across scales.])

== Three ingredients
+ Any two different irreducible cubics have at most nine common points. This gives a linear bound on the total size of their large traces inside one cell.
+ A small cell split between several larger ones can be charged at a boundary time.
+ From one scale to the next we count triples lost. The error terms form a convergent series, even as the number of scales grows.

The sampling estimates and square-root equivalence are formalized in Lean. Sections 16–18 give a shorter global argument and a written improvement to every exponent above $14/37$.
#pagebreak()
= 1. The setting
Let $A subset.eq RR^2$ have $n$ points, called marks, with at most $k$ on a line. A table $T$ consists of ordered collinear triples $(x,p,z)$ in three disjoint parts of $A$, such that any two coordinates determine the third. We call a triple in $T$ a record.

A table is simple if it has at most one record on each carrier line. A core with parameter $C$ means every subset $S subset.eq A$ touches at least $n abs(S)/C$ records. A record touches $S$ if it has at least one mark there.

In this note a cubic is the zero set of an irreducible real polynomial of total degree exactly three unless otherwise indicated. A record is *on* a cubic if all three marks are on it.

#theorem(1,[One record])[
The following is equivalent to #web(green)[Green’s Problem 69]. Fix $k,C$ and $B>0$. For all sufficiently large $n$, if $T$ is a simple core of parameter $C$ with $n^2<=C abs(T)$, some record is on a cubic containing at least $B sqrt(n)$ points of $A$.
]
Only one of the recorded triples needs to be on the cubic. There is no condition on how many other triples can be made from its marks.

#theorem(2,[Linear count])[
An equivalent assertion under the same hypotheses is that for every fixed $D>0$, some nonzero polynomial of degree at most three contains more than $D n$ complete records.
]
Here one can allow reducible and lower degree polynomials. Since $D$ may be taken arbitrarily large, the elementary bound for such polynomials will exclude them.

#mapref("GreenGrowth.square_equivalent, linear_equivalent")

Both are reductions. The main unconditional result is an estimate on *all* the locally rich cubics at once. The proof does not choose a cubic in advance and does not impose any consistency between cells.

== Relation to the original question
Green asks for a linear number of points on a nonzero polynomial of degree at most three given a quadratic number of ordered pairs with a third mark on their line. It suffices to work with simple tables by choosing one triple per carrier and imposing three roles by a random coloring. The converse in Theorem 1 uses the stronger result of the companion note _Complete triples_.
#pagebreak()
= 2. A finite interval suffices
We give the quantitative contrapositive. Constants are chosen to simplify counting. Write
$ B_C^2=(4096 C)^16 (3072 C), quad C'=49152 C . $
#theorem(3,[Extraction])[
Let $n^2<=C abs(T)$ and suppose every irreducible cubic uses at most $n/(16 C)$ marks of $A$. For *each* integer $m=t^12$ with $t>=1$ and $4k<=m<=n$, there are $W subset.eq A$ and a subtable $V subset.eq T$ on $W$ such that
$ m/(3072 C) <= abs(W) <= 16m, quad abs(W)^2<= C' abs(V). $
The subtable is a core of parameter $C'$. No record of $V$ lies on any cubic containing at least $B_C sqrt(abs(W))$ marks of $W$.
]
The input table here need not be simple or a core. If it is simple, the output is simple as well.

#mapref("GreenGrowth.localize")
== Using the interval
Fix $k,C$. It suffices to exhibit *one* twelfth power $m>=4k$ such that all simple cores of parameter $C'$ on sizes in this interval and of inverse density at most $C'$ have the indicated witness. Indeed Theorem 3 then forces an irreducible cubic through more than $n/(16 C)$ marks whenever $n>=m$ and the table is simple with $n^2<=C abs(T)$.

One may take $m$ arbitrarily large before asking for the finite check. Its size must in particular be compatible with $B_C sqrt(abs(W))<=abs(W)$ for any instance requiring a witness. Although the constants are explicit, this test is too large for naive enumeration.

#mapref("GreenGrowth.intervalCase, interval_equivalent")
#pagebreak()
= 3. The average estimate
Shear the plane so that distinct marks have distinct first coordinates. A mark $(a,b)$ gives a line of height $b-a u$ at time $u$. Each record has a unique event at the time and height of concurrence of its three lines. Other lines may also pass through this event.

Take a uniformly random sample $U$ of $floor(n/m)$ lines. A record is visible if none of the lines through its event are sampled. The visible events split into cells defined in Section 4. A cell’s support is the set of actual marks used by all its records.

#theorem(4,[Average over cells])[
Suppose every irreducible cubic uses at most $b$ marks globally. Fix integers $r>=400$, $t>=1$ and put $m=t^12$. Count all visible records for which
+ the support of their cell has size at most $16m$, and
+ they lie on some cubic containing at least $r^8 sqrt(m)$ marks in that support.

The expected count is at most
$ 2 n b + (376 n^2)/r . $
]
#mapref("GreenGrowth.Layout.square_mean")

A cubic can depend on both the sample and the record. A record meeting the conditions is counted once however many cubics witness it.

== One longer step and one shorter step
We first prove a different estimate at the scales $m=r^12$, allowing width $r m$ and requiring a cubic through $r^10$ local marks. From $r$ we pass to $r floor(sqrt(r))$. This provides a rapidly convergent bound over all larger scales.

To recover the square root, we start from the arbitrary scale $t^12$ and pass once to $(r t)^12$. The ratio of these scales is fixed when $r$ is fixed. A cubic carrying a large constant times $sqrt(m)$ marks is already large enough for the first passage.
#pagebreak()
= 4. Cells and their labels
We recall the ordered sweep from _Local pairs_, where the necessary sampling lemmas are proved. At every time order the lines by height with ties broken by a fixed secondary order. Include permanent bottom and top sentinels. Any pair of lines changes its relative order at most once. The entire argument below uses this property, including at a simultaneous crossing.

For a sampled line $a$, its profile at time $u$ lists the comparisons of $a$ with every other sampled line and the sentinels. The same profile at two times implies the same profile at all intermediate times.

For a visible event, the consecutive sampled lines $a,b$ just below and above its height determine a gap. All lines through the event are strictly inside this gap. Give the event the label consisting of $a,b$ and both their profiles at its time. Two events are in the same cell precisely when their labels agree.

#lemma(5,[Label count])[
If the sample has size $s$, there are at most $2(s+2)(s+3)$ possible labels. At $s=floor(n/m)$ and $1<=m<=n$ this is at most $24 n^2/m^2$.
]
Each line has at most $s+3$ profiles. Of two boundaries choose the one that began its present profile later, breaking ties consistently. Its identity, side and profile determine the gap and both profiles. To see the uniqueness, compare two occurrences of that data. The boundary’s profile is unchanged. The other boundary at the later time has kept its own profile at least as long, so it was already adjacent at the earlier time, with the same profile.

In Lean this choice is expressed by containment between the backward intervals of unchanged profiles. It needs no assumption about whether an interval is open at an endpoint. #ending

#mapref("GreenSweep.codes_bound, GreenGrowth.key_iff")

At every visible event in a cell the two bounding lines are the same. During the time interval between any two such events they stay adjacent. This observation will let us charge a failure of containment between samples.
#pagebreak()
= 5. Conflict lists
Given a gap label, let its interval consist of the times when its two profiles persist. An ordinary line conflicts with the label if it is strictly inside the gap at some time in this interval. Write $H_U (e)$ for the conflict list of the label at event $e$ under sample $U$. It includes the lines of the entire support of the cell. The list depends only on the label.

#lemma(6,[Backward sampling])[
For a uniform sample $V$ of size $v$ from a pool $P$ of lines, the expected number of conflicts from $P$ at a fixed event is at most
$ (4 abs(P))/(v+1) . $
]
The proof in _Local pairs_ uses the following four-deletion bound. In a sample of size $v+1$, at most four lines, when deleted, become conflicts with the gap at the event in the remaining sample. Two choices account for the nearest boundaries at the event. Among other deletions at most one can enter the gap at a later time and at most one at an earlier time, by monotonicity of comparisons with the two boundaries. The same bound handles an event on a boundary.

For each sample of size $v$ and each of its conflicting pool lines, add that line and mark it for deletion. This injects the counted pairs into the permitted deletions. The ratio of the two binomial coefficients gives the estimate. The formal bound on conflicts holds with the lexicographic convention even at events that are invisible. #ending

#mapref("GreenSweep.four_deletions, expected")
== A useful tail estimate
If $abs(P)<=(v+1)m$, the probability of more than $r m$ conflicts from $P$ is at most $4/r$. We may sum this probability over the given table, which has at most $n^2$ records. The expected number of exceptions is at most $4 n^2/r$. Later $P$ will be either the full set of lines or a fixed finer sample.

#mapref("GreenGrowth.Layout.tail_event, excess_mean")
#pagebreak()
= 6. The cost of splitting
Fix nested samples $V subset.eq U$. We call $U$ fine and $V$ coarse. Every event visible in the fine sample is visible in the coarse sample. A fine cell is split if its events do not all have the same coarse label.

#lemma(7,[Two ends of a time interval])[
Fix a coarse cell whose conflict list contains at most $ell$ members of $U$. At most $2(ell+1)$ distinct split fine labels have events in that coarse cell.
]
Take the earliest and latest times $a,b$ of the events of this coarse label. Let a fine label meet the coarse cell at $e$, and have another event $f$ of a different coarse label. During the time interval between $e,f$ the fine boundaries keep their profiles.

If $f$ had time in $[a,b]$, the coarse boundaries at $e$ would still be consecutive with the same profiles at $f$. Moreover, the entire fine gap would still lie between them, since the profiles of both fine boundaries include comparisons with the coarse sample. So $f$ would have the same coarse label, a contradiction.

Thus the fine gap persists at $a$ or at $b$, and there it lies inside the coarse gap.

#fig(115pt,{
  patch(43pt,147pt,19pt,30pt,97pt,88pt)
  patch(7pt,93pt,43pt,50pt,65pt,71pt,fill:pale)
  seg(43pt,19pt,147pt,30pt,c:accent,th:1.55pt)
  seg(43pt,97pt,147pt,88pt,c:accent,th:1.55pt)
  seg(43pt,19pt,43pt,97pt,c:accent,dash:true)
  seg(147pt,30pt,147pt,88pt,c:accent,dash:true)
  seg(7pt,43pt,93pt,50pt,c:blue,th:1.3pt)
  seg(7pt,65pt,93pt,71pt,c:blue,th:1.3pt)
  dot(18pt,52pt,$f$,c:col)
  dot(76pt,60pt,$e$,c:col)
  place(top+left,dx:39pt,dy:1pt,[$a$])
  place(top+left,dx:143pt,dy:9pt,[$b$])
},[#labelt[Paying at the first event.] The blue fine gap contains $e$ and $f$. If $f$ is earlier and has a different coarse label, the fine gap must be present at time $a$. There its lower boundary is one of the eligible starts in Lemma 7.])

At either fixed time the fine gap is determined by its lower boundary. This is either the coarse lower boundary or a line of $U$ then strictly inside the coarse gap, hence one of its conflicts. There are at most $ell+1$ choices per time. #ending

#mapref("GreenGrowth.Layout.straddles, count_boundary, count_split")

#pagebreak()
= 7. A second moment for cubic traces
Let $W$ be any set of $w$ marks. By a trace we mean the intersection of $W$ with an irreducible cubic. Count different subsets just once. They form a finite family even though there may be infinitely many equations.

#lemma(8,[Large traces])[
If $s^2>=18w$, the sum of the sizes of all traces with at least $s$ marks is at most $2w$.
]
Distinct traces have intersection of size at most nine. Indeed their irreducible equations are nonassociate since associated equations have the same zero set. Apply the plane Bézout inequality over the reals.

Let $q$ be the number of large traces and $I$ their total size. At each mark count how many traces contain it, writing this number as $d_x$. Then
$ I=sum_(x in W) d_x, quad
  sum_(x in W) d_x^2 <= I + 9 q^2 . $
The diagonal contributes $I$. By Cauchy–Schwarz and $s q<=I$ we obtain
$ I^2<=w(I+9 q^2)<=w I+I^2/2 . $
This proves the lemma, including $I=0$. #ending

#mapref("GreenGrowth.overlaps, sum_large, nine, trace_sum")
== Cost per cell
Suppose each of a collection of table records on $W$ is on some trace of size between $s$ and $h$, with $s^2>=18 w$. A trace of size $j$ can contain at most $j^2$ records because two coordinates determine the record. Sum over all eligible traces to bound the number of records by
$ sum j^2 <=h sum j <= 2 w h . $
There is no requirement that the selected traces form a partition or that a record have a unique witness.

#mapref("GreenGrowth.charge_traces")
#pagebreak()
= 8. Transfer between two scales
For a sample $U$, let $L(U,w,s)$ count its visible records that use a cell with at most $w$ marks and that lie on a cubic with at least $s$ marks in the support of *that cell*. Write $E(P,V,z)$ for the number of records of $T$ at which the conflict list for sample $V$ contains more than $z$ lines of the pool $P$.

#lemma(9,[Deterministic transfer])[
Suppose $V subset.eq U$ and $18W<=s^2$, where $W$ is the upper bound on the size of a coarse support. With $q$ an upper bound on the number of coarse labels, for all nonnegative integers $h,ell$,
$ L(U,w,s) <= & L(V,W,h) + E(A,V,W) + E(U,V,ell) \
               & + q (2(ell+1)w^2 + 2 W h) . $
]
Here $A$ in the first excess count denotes all the corresponding dual lines.

Take a record counted on the left. If either conflict threshold is exceeded, charge it directly. Otherwise its coarse cell uses at most $W$ marks. If the fine cell splits, Lemma 7 applies to the present coarse label. Each fine cell counted this way costs at most $w^2$ records. The total split charge is therefore at most $2 q(ell+1) w^2$.

If the fine cell does not split, every one of its marks is in the coarse support. In particular its witnessing cubic has at least $s$ marks in that support. If the record is still missing on the right, the same cubic must have fewer than $h$ marks in the coarse support. The bound following Lemma 8 charges at most $2 W h$ such records per coarse label. This proves the inequality. #ending

#mapref("GreenGrowth.Layout.transition")

The last argument also applies with no sample at the top. If $s^2>=18 n$ and the largest cubic uses at most $b$ marks, the records on all such cubics together number at most $2 n b$, regardless of the labels in $U$.

#mapref("GreenGrowth.Layout.top_count")
#pagebreak()
= 9. Uniform averages
Let $U$ be a uniform subset of size $u$ of an $n$-element set and, given $U$, let $V$ be a uniform subset of size $v<=u$ of $U$. Then $V$ is uniform among the $v$-subsets of the whole set. Indeed for any function $f$ of the inner sample,
$ sum_(abs(U)=u) sum_(V subset.eq U, abs(V)=v) f(V)
    = binom(n-v,u-v) sum_(abs(V)=v) f(V) . $
This is all that is needed about the joint distribution. In the formal argument we work with sums and multiply through by the cardinalities. In particular we need no probability model over infinitely many scales.

#mapref("GreenGrowth.sub_averages, Below.nested, Below.exchange")
== Sizes
Choose $m,M$ with $1<=m<=M<=n$ and $M=L m$ for an integer $L$. Use sizes
$ u=floor(n/m), quad v=floor(n/M). $
Then $n<=(v+1) M$ and $u<=(v+1) L$. Lemma 6 bounds the two mean excess counts in Lemma 9 with $W=a M$ and $ell=a L$ by $4 n^2/a$ each. For the second count condition on $U$ and use the pool of $u$ lines.

== Why full labels help
The average over $V$ only depends on the marginal after the split cost is paid. There is no need to choose $U$ so that every one of its cells has an unsplit parent. We charge errors among records on the fine side, and use *all* the records on the coarse side when a count there is needed. This avoids any repeated multiplicative loss of density.

We will use two scale changes. In both of them the cardinality bound $q<=24 n^2/M^2$ comes from Lemma 5. All terms below are uniform over the actual positions of the marks and the table.

#pagebreak()
= 10. The rapidly growing scales
Let $r>=400$ be an integer. Put $m=r^12$, let $U$ be uniform of size $floor(n/m)$, and define
$ A_r = op("mean")_U L(U,r m,r^10). $
Suppose the largest cubic uses at most $b$ marks.

#theorem(10,[Intermediate estimate])[
$ A_r <= 2 n b + (296 n^2)/r . $
]
Choose $t=floor(sqrt(r))$, $R=r t$, and $M=R^12$. Then $t>=20$, $R>=2r$, and
$ 18 R M <= (r^10)^2, quad r^4 <= t^11 . $
Indeed $18t<=r$ and $t^2<=r$, so
$ 18 (r t)^13 = r^13 (18t) (t^2)^6 <= r^20 . $
Also $r<=2t^2$ gives $r^4<=16 t^8<=t^11$.

If $M>n$, the top bound of Section 8 applies immediately and gives $A_r<=2 n b$. Otherwise take the nested sample $V$ of size $floor(n/M)$ and use Lemma 9 with
$ w=r m, quad s=r^10, quad W=R M, quad h=R^10, quad ell=R t^12 . $
This is valid because $s^2>=18 W$.

#mapref("GreenGrowth.rate, Layout.start_estimate")
== Deterministic losses
The split contribution inside the parentheses of Lemma 9 satisfies
$ 2r dot 2(ell+1) w^2 <= 8 r^4 t^13 m^2 <=8 M^2 . $
Here $ell>=1$ and $M=m t^12$. The small-trace term satisfies
$ 2r dot 2 W h = 4 r R^23 <= 4 M^2 . $
Using the bound on $q$ and adding, we have at most $288 n^2$ after multiplication by $2r$.

#mapref("GreenGrowth.next_cost, trace_cost, error_cost")
#pagebreak()
== Adding the averages
The expected two excess terms in Lemma 9 sum to at most $8 n^2/R$ by Section 9. Since $2r<=R$, their contribution after multiplication by $2r$ is at most $8 n^2$. Therefore
$ 2 r A_r <= 2 r A_R + 296 n^2 . $
We may apply the theorem at $R$ by induction on $max(n-r,0)$, since $R>r$ and we are in the case $R<=M<=n$. Thus
$ 2 r A_r <= 2 r (2 n b) + (2 r)/R 296 n^2 + 296 n^2 . $
Dividing by $2r$ proves Theorem 10. #ending

#mapref("GreenGrowth.Layout.lift_estimate, mean_bound")
= 11. The square-root threshold
We prove Theorem 4. We now use $t>=1$ freely, without requiring $t=floor(sqrt(r))$. Choose
$ m=t^12, quad R=r t, quad M=R^12=r^12 m . $
Use the parameters
$ w=16m, quad s=r^8 t^6, quad W=r M, quad h=R^10, quad ell=r dot r^12 . $
They satisfy the required inequality
$ 18 W=18 r^13 m <=r^16 m=s^2 . $
Notice that $s=r^8 sqrt(m)$. For fixed $r$ the constant is independent of the fine scale.

If $M>n$, the top bound applies since $s^2>=18 n$. Otherwise, with samples $U,V$ as before, the coarse count $L(V,W,h)$ is at most the count appearing in $A_R$ because $W=r M<=R M$. Theorem 10 therefore bounds its mean by
$ 2 n b + (296 n^2)/R <= 2 n b + (296 n^2)/r . $

#mapref("GreenGrowth.cutoff_bound, Layout.first_transfer")
#pagebreak()
The deterministic costs are now smaller, since we allow width $16m$ at the first scale and can use a large fixed scale ratio. In fact
$ r dot 2(ell+1) w^2 <= 1024 r^14 m^2 <= M^2 , $
by $1024<=r^10$. Also
$ r dot 2 W h= 2 r^2 M R^10 <= 2 M^2 . $
Multiply by the number of labels to obtain at most $72 n^2$ for the scaled deterministic costs. The two excess counts contribute at most $8 n^2$ in expectation after scaling by $r$. Adding gives
$ op("mean")_U L(U,16m,r^8 sqrt(m))
  <= 2 n b + ((296+72+8)n^2)/r . $
This proves Theorem 4. #ending

#mapref("GreenGrowth.cutoff_cost, Layout.square_mean")
= 12. Finding a dense remainder
We apply Theorem 4 with $n^2<=C abs(T)$ and every cubic using at most $n/(16 C)$ marks. Take $m=t^12$ with $4k<=m<=n$ and set $r=4096 C$.

For any particular record, a sample of $floor(n/m)$ lines hits one of the at most $k$ lines through its event with probability at most $k/m<=1/4$. The probability of a conflict list exceeding $16m$ is at most $1/4$ by Lemma 6. Hence the expected number of visible records in cells with support of size at most $16m$ is at least $abs(T)/2$.

Now delete, in each such cell, *every* record on a cubic using at least $r^8 sqrt(m)$ marks in that cell’s support. These are precisely the records counted by Theorem 4. The expected number deleted is at most
$ n^2/(8 C) + (376 n^2)/(4096 C) <= n^2/(4 C). $
Some sample therefore retains at least $n^2/(4 C)$ records.

#mapref("GreenGrowth.Layout.half_small, scaled_upper, large_remainder")

#pagebreak()
= 13. Passing to a core
There are at most $24 n^2/m^2$ labels. Some cell on a set $Y$ of at most $16m$ marks therefore has a remaining family $G$ of at least $m^2/(96 C)$ records.

For $W subset.eq Y$, let $G[W]$ be the records internal to $W$. Choose $W$ maximizing
$ (3072 C) abs(G[W]) - m abs(W) . $
Write $V=G[W]$. Comparing first with $Y$ gives
$ 3072 C abs(V) >= 3072 C abs(G)-16 m^2 >= 1536 C abs(G) . $
In particular $m^2 <=192 C abs(V)$. Comparing with $W without X$ gives
$ m abs(X) <= 3072 C abs(I_V (X)) $
for every $X subset.eq W$, where $I_V (X)$ denotes the records touching $X$.

#mapref("GreenSweep.pruned_cell, GreenGrowth.Layout.sparse_chart")
== Renormalization
From the Latin property and $abs(W)<=16m$ we have
$ m^2 <=192 C abs(W)^2 <=3072 C m abs(W) . $
Thus $m<=3072 C abs(W)$. Conversely $abs(W)^2<=16^2 m^2<=49152 C abs(V)$. Also
$ abs(W) abs(X)<=16 dot 3072 C abs(I_(V) (X))=49152 C abs(I_(V) (X)), $
which proves the stated core property.

Finally a record lying on a cubic with at least $B_C sqrt(abs(W))$ marks of $W$ would have at least
$ sqrt((4096 C)^16 (3072 C) abs(W)) >=r^8 sqrt(m) $
marks on that cubic in $Y$. It would have been deleted. This proves Theorem 3. #ending

#mapref("GreenGrowth.chart_estimates, sparse_no_witness, localize")
#pagebreak()
= 14. Proof of the equivalences
Assume the assertion in Theorem 1. Given $k,C$ choose $C',B_C$ from Section 2. Take a twelfth power $m>=4k$ so large that $m/(3072 C)$ exceeds the threshold for $k,C',B_C$. If $T$ is simple, the subtable in Theorem 3 is also simple. Its existence would contradict the asserted square-root witness. Thus the original table on $n>=m$ has more than $n/(16 C)$ marks on one cubic.

For rich ordered pairs in Green’s problem, choose one represented triple per distinct carrier and then apply a three-coloring. Each carrier contributes at most $k(k-1)$ ordered pairs, and some coloring keeps at least $1/27$ of the selected triples in three prescribed roles. The resulting table is simple with density bounded below. For bounded $n$ we can decrease the required proportion and take a singleton. This proves Green. The same proof works with only the finite interval assertion in Section 2.

#mapref("GreenGrowth.interval_of_square, green_of_interval")
== Why a linear number of records suffices
Take $D$ larger than both $B^2$ and $9k$. If a polynomial of degree at most three contains more than $D n$ complete records of the table, it is irreducible of degree three by the conic estimate in _Complete triples_, Section 16.

Write $X$ for its zero set on $A$. At most $abs(X)^2$ of the records are on the cubic. Consequently $abs(X)>B sqrt(n)$ and there is at least one such record. This proves that the assertion of Theorem 2 implies that of Theorem 1.

#mapref("GreenGrowth.witness_of_count, square_of_linear")

Although the proof handles arbitrary $B$ and $D$, the values specified by Section 2 for each inverse density would already be enough. They are uniform once the inverse density is fixed.
#pagebreak()
== The converse
Assume Green. By #lean("GreenRecords.full_from_green") of _Complete triples_, for each $k,C$ and all sufficiently large $n$, any family of at least $n^2/C$ selected collinear triples contains at least $n^2/H$ records internal to one irreducible cubic, with $H$ depending only on $k,C$. The proof there applies Green on a dense core and then uses the unconditional theorem for triples meeting one controlled set.

For $n>H D$, this is more than $D n$ complete records. This proves the remaining implication, even before requiring simplicity or the core hypothesis. #ending

#mapref("GreenGrowth.interval_equivalent, square_equivalent, linear_equivalent")
= 15. What the estimate rules out
For a sequence of tables with no linear cubic write $b_n=o(n)$ for their largest cubic size. Fix $r>=400$ before choosing a sample. At every scale $m=t^12$ we have
$ op("mean") L(U,16m,r^8 sqrt(m))/n^2 <= 2 b_n/n + 376/r . $
In particular there is no way for a positive share of the records to hide on locally large cubics, each chosen separately in its own cell, as $r$ grows.

The conclusion still leaves considerable latitude. Many small traces can coexist inside a support. Even on a large trace the table might have no internal record. In proving the estimate we only tracked complete records and never inferred their presence from a point count.

#boxnote[
The unresolved step is to force an actual internal record on a sufficiently large trace, or an arbitrarily large linear number of complete records on one cubic. A bound for points without a corresponding incidence would not by itself establish the criterion.
]

The square-root scale in our argument comes from the inequality $I^2<=w(I+9 q^2)$ in Section 7. A saving below it would require additional information about the traces or their internal records.

#pagebreak()
= 16. A shorter global argument
There is a distinction between the global square-root reduction and the interval test. A simpler proof is available for the global reduction alone.

Suppose Green fails. There are arbitrarily large simple tables of fixed positive density on sets $A$ for which the largest cubic uses $b=o(n)$ marks. This follows by the coloring argument in Section 1. Apply Lemma 8 directly on $A$ and delete *all* records on cubics through at least $sqrt(18n)$ marks. Their number is at most $2 n b=o(n^2)$. The table is still dense.

Maximize the core score from Section 13, with $m=n$ and the coefficient chosen according to the current density, to get an induced subtable on $W$ of size $Omega(n)$ with the core condition and fixed positive density. A cubic carrying a remaining record has fewer than $sqrt(18n)=O(sqrt(abs(W)))$ marks. This contradicts the square-root criterion taken with a sufficiently large constant.

This proof does not provide smaller examples at *every prescribed scale*, which is what Theorem 3 and the finite interval criterion require. In a small cell one must count rich traces against the local size even when $n$ is arbitrarily large in comparison.

== Improving the exponent
The next argument is a written supplement, using an external incidence theorem. It improves both the global criterion and its local version to every fixed exponent
$ alpha>14/37=0.378378 dots . $
It suffices to treat $alpha<1/2$. We establish that records lying on moderately large cubic traces, up to a fixed multiple of the square-root scale, have negligible total count in each cell. The multiscale estimate handles the larger traces as before.
#pagebreak()
= 17. Moderately large traces
#lemma(11,[Below the square root])[
Fix $14/37 < alpha < 1/2$ and $H>=1$. On any set of $w$ real plane points, the sum of the squares of the sizes of all distinct irreducible cubic traces with sizes in
$ [w^alpha,H sqrt(w)] $
is $o(w^2)$ as $w$ tends to infinity, uniformly in the point set.
]
Take one irreducible equation per trace and group the sizes into dyadic intervals $[s,2s)$ starting at $w^alpha$. The chosen equations are pairwise nonassociate. The family of plane cubics lies in a fixed nine-dimensional projective parameter space, since it uses ten coefficients up to a nonzero scalar. The curves share no component. We can apply #web("https://arxiv.org/pdf/1604.07877#page=5")[Sharir and Zahl, Theorem 1.3], with family dimension nine.

If there are $q$ such traces in this interval, their incidences with the $w$ points satisfy, for any sufficiently small $epsilon>0$,
$ s q <= O_epsilon (w^(18/41) q^(39/41+epsilon) + w^(2/3) q^(2/3)+w+q) . $
Since $s$ grows with $w$, absorb the final $q$ term. One of the three remaining terms controls the left side. On solving for $q$ we get
$ q s^2 <= O_epsilon (w^(18/(2-41epsilon)) s^(-(37+82epsilon)/(2-41epsilon)) + w^2/s + w s) . $
For the first term the exponent of $w$ is at most
$ (18-(37+82epsilon)alpha)/(2-41epsilon) . $
This is below two if $epsilon$ is sufficiently small, since $37alpha>14$. The last two terms are at most $w^(2-alpha)$ and $H w^(3/2)$ respectively. We have a uniform power saving. Summing over $O(log w)$ intervals proves the lemma. #ending

The maximum of $j^2$ records for a trace of size $j$ turns this immediately into an estimate for arbitrary tables.
#pagebreak()
= 18. An improved test
#theorem(12,[Written consequence])[
For every fixed $14/37<alpha<1/2$ Green 69 is equivalent to the following assertion. For fixed $k,C$ and all sufficiently large $n$, each simple core of parameter $C$ with $n^2<=C abs(T)$ has a record on an irreducible cubic using at least $n^alpha$ marks of $A$.
]
In fact the forward implication is again immediate from _Complete triples_. For the reverse implication choose $14/37<beta<alpha$. Use Theorem 3 on a sequence of putative counterexamples, taking $m$ arbitrarily large but fixed before passing to the large examples. We obtain a simple dense table $V$ on $W$ of size $w$ comparable with $m$. No record lies on a cubic through $B_C sqrt(w)$ or more of its marks.

Delete all remaining records on cubics through at least $w^beta$ marks. Lemma 11, with $beta$ in place of $alpha$, shows that only $o(w^2)$ records are lost as $m$ grows. Use the core score to restrict to a set $Y$ of size $Omega(w)$, with the density and core parameters depending only on the original density. In particular, for a constant $c>0$ independent of $m$,
$ abs(Y)^alpha >= c^alpha w^alpha >= w^beta $
once $w$ is large. Thus an irreducible cubic using at least $abs(Y)^alpha$ of the marks of $Y$ already had at least $w^beta$ marks in $W$. Every record on that cubic was deleted. This contradicts the assertion. #ending

Since the size of $Y$ lies between fixed positive multiples of $m$, the argument also works if one knows the witness assertion throughout a sufficiently large interval of such sizes. Lemma 11 and Theorem 12 use the published incidence bound and are outside the Lean formalization.

== Comparison of the tests
Theorem 12 decreases the point count asked for in Theorem 1. It also decreases the number of records that would suffice in Theorem 2 if irreducibility is part of the hypothesis. For instance, more than $n^(4/5)$ recorded triples on one irreducible cubic force at least $n^(2/5)$ marks there, and $2/5>14/37$. This observation does not prove that such a cubic exists.
#pagebreak()
= Sources and Lean verification

#labelt[Question.] B. Green, #web(green)[_100 open problems_], Problem 69, and its #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures statement].

#labelt[Sampling.] The companion note _Local pairs in the inverse orchard problem_ proves the ordered-sweep construction, simultaneous tie handling and the four-deletion bound. The general random sampling method is due to #web("https://www.kenclarkson.org/rs2m/p.pdf")[Clarkson and Shor].

#labelt[Cubics.] _Complete triples in the inverse orchard problem_ proves the converse input and includes the #web("https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1.H2.lean#L4-L358")[LTS Bézout proof]. It builds on #web(webbase)[CongressionalInsights, Green R5.H3] and the earlier proofs credited in the Lean files.

#labelt[Incidences.] M. Sharir and J. Zahl, #web("https://arxiv.org/abs/1604.07877")[_Cutting Algebraic Curves into Pseudo-segments and Applications_], Theorem 1.3. We use this theorem only for the written refinement in Sections 17 and 18.

== Lean source
The companion file #lean("SquareRoot.lean") uses namespace #lean("GreenGrowth") and follows the six files below, in order.
#v(4pt)
#lean("Layers.lean   Returns.lean   OnePivot.lean   FourCycles.lean")\
#lean("LocalPairs.lean   CubicPieces.lean")

The script #lean("verify-growth.py") checks hashes, assembles all dependencies and verifies 109 declarations. The resulting #lean("growth-audit.log") lists only the standard axioms of propositional extensionality, classical choice and quotient soundness or subsets of these.

== Left To Solve Wiki
These parts append to the #wiki("960291c70d9f04222ca1")[complete-record proof]. The Wiki stores contributed sections as unverified. Local verification uses the complete assembly.
+ #wiki("567332f6c126d590c864")[Two boundary times per coarse gap]
+ #wiki("7d9b90fb127cf6747a3d")[Propagation of cubic incidence between cells]
+ #wiki("a604615d73e6e5f619ea")[Summable losses over all sampling scales]
+ #wiki("37913fd73a02b5ae5e38")[Starting at a square-root threshold]
+ #wiki("84a706938000126a5404")[Equivalent small tests for Green’s problem]

#tag[LEAN 4.33.1  ·  FORMAL CONJECTURES REVISION]
#v(2pt)
#lean("9097e2f90e66d2f6244209cb1c07f7120d17ec53")
