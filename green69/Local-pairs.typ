#set document(title:"Local pairs and the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("41497d")
#let accent2=rgb("ae4419")
#let soft=rgb("eff1f9")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:13pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.80em,spacing:1.04em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[LOCAL PAIRS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let cs=web("https://www.kenclarkson.org/rs2m/p.pdf")[Clarkson and Shor]
#let dgos=web("https://arxiv.org/abs/1610.08923")[Dvir, Garg, Oliveira and Solymosi]
#let wall=rgb("efdebd")
#let strokeArc(x,y,u,v)=seg(x,y,u,v,c:muted,th:0.7pt)
#v(6pt)
#tag[RESEARCH NOTE  ·  INCIDENCE GEOMETRY]
#v(11pt)
#text(size:29.5pt,weight:"bold",font:"Libertinus Serif")[Local pairs and the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Suppose a set of $n$ points in the real plane has at most $k$ points on a line and $Omega(n^2)$ pairs whose line contains another point. Must $Omega(n)$ points lie on one cubic?

We prove a decomposition at *every scale*. We also show it would suffice to find a single polynomial relation on many pairs in the small pieces. Those pairs need not share a triple. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
]
#fig(122pt,{
  place(top+left,polygon(fill:soft,stroke:none,(43pt,32pt),(130pt,24pt),(130pt,95pt),(43pt,77pt)))
  for (a,b) in ((4pt,111pt),(96pt,19pt),(13pt,102pt),(35pt,65pt),(81pt,45pt),(110pt,72pt)){
    strokeArc(4pt,a,179pt,b)
  }
  seg(10pt,35.04pt,176pt,19.77pt,c:accent,th:1.75pt)
  seg(10pt,70.17pt,176pt,104.52pt,c:accent,th:1.75pt)
  seg(43pt,32pt,43pt,77pt,c:col,dash:true)
  seg(130pt,24pt,130pt,95pt,c:col,dash:true)
  dot(91.5pt,57.5pt,[],c:col)
},[#labelt[Localizing triples.] A point of the original set gives one line in a sweep. A triple produces a simultaneous encounter. We group the encounters by their position between sampled lines.])

== Three steps
+ Keep a fixed fraction of the triples in disjoint groups, called cells. Each cell has many triples on few points.
+ If the same small set of points occurs substantially in many cells, their graphs have many four-cycles with a common set of labels.
+ A polynomial relation holding on enough local pairs produces such a small set. The proof uses the geometry of the cells and interpolation on plane curves.

The exact equivalences to #web(green)[Ben Green’s Problem 69] are stated in Section 2. They use the four-cycle result in the companion note _One endpoint in the inverse orchard problem_. Lean proofs accompany the arguments.
#pagebreak()
= 1. Cells in a table
Throughout, $A subset.eq RR^2$ has size $n$, at most $k$ on a line. A table $T$ consists of collinear triples $(x,p,z)$ in three disjoint parts of $A$, with any two entries determining the third. We call such triples records. Different records may lie on the same line. We assume $n^2<=C abs(T)$ with $k,C$ positive integers.

One can obtain such a table from the rich ordered pairs of Green’s problem. Take one representative triple per rich line, then use a random coloring with three colors to impose the three roles. Each line accounts for at most $k(k-1)$ ordered pairs. The coloring retains at least a $1/27$ fraction in expectation.

== A precise form of locality
We say a line separates $x,z$ if they are in opposite closed halfplanes. A set $W subset.eq A$ has a four-cut envelope of size $b$ if there exist a set $H subset.eq A$, including $W$, of size at most $b$ and at most four lines such that for every $x in W$ and $z in A without H$, one of the lines separates $x,z$. In the formal definition it is enough to require the separation condition, without requiring $W subset.eq H$. Both versions work below and the construction gives the inclusion.

#theorem(1,[Packing])[
Fix an integer $m$ with $4k<=m<=n$. There are disjoint sets $V_i subset.eq T$ of records, each supported on a set $W_i subset.eq A$, such that
$ sum_i abs(V_i) >= abs(T)/8 , quad
   (n^2)/(2048 C m^2) <= "number of cells" <= (24 n^2)/m^2 . $
Moreover each cell satisfies
$ abs(W_i)<=16m, quad abs(V_i)>=m^2/(192C) , $
and every $S subset.eq W_i$ meets at least $m abs(S)/(3072 C)$ records in $V_i$. The set $W_i$ has a four-cut envelope of size $16m$.
]

The sets of marks $W_i$ may overlap. Only the record sets must be disjoint. In particular we count a pair in every cell in which both of its points occur. This multiplicity is central to the questions on the next page.

#mapref("GreenSweep.pack_with_walls, Pack.lower")

== Reading the scale
One may take $m$ to be a large constant while $n$ tends to infinity. In that case the result gives a quadratic number of bounded configurations. Alternatively one can choose $m$ growing with $n$. The constants of Theorem 1 are independent of these choices.

#pagebreak()
= 2. Two equivalent questions
A finite set $X$ has crossing bound $J$ if for each $1<=b<=abs(X)$ it admits a partition into at most $J abs(X)/b$ pieces of size at most $b$, such that each affine line separates two, possibly equal, points in at most $J$ pieces. This includes mere touching. Sets of marks on a nonzero polynomial curve of bounded degree have a bounded crossing number depending only on the degree and $k$, by the companion notes.

Write $P_i (F)$ for the number of ordered pairs in $W_i times W_i$ satisfying $F(x,y)=0$, where $F$ is a real polynomial in the four coordinates of $x,y$. Repetitions within a pair are allowed.

#theorem(2,[Two reductions])[
Each of the following assertions is equivalent to Green’s problem. Fix $k,C$. For arbitrarily large constant integers $m$, for every sufficiently large table as above, one can choose a packing from Theorem 1 satisfying the indicated condition.

#labelt[(a) Controlled sets.] There is a family $cal(X)$ of subsets of $A$ of crossing bound at most $D$, with $sum_(X in cal(X)) abs(X)<=D n$. In at least $n^2/(D m^2)$ cells,
$ abs(W_i inter X)>=m/D quad "for some" X in cal(X) . $
The member $X$ may depend on the cell.

#labelt[(b) Polynomial pairs.] There is a nonzero polynomial $F$ of degree at most $d$ in each pair of input coordinates with
$ sum_i P_i (F) >= n^2 / D . #h(14pt) "(2.1)" $
The same polynomial must serve all the cells.
]

The positive integers $D,d$ depend only on $k,C$. The threshold on $n$ may depend on $m$. In both directions of the equivalence we can also use the more restricted class of tables in Section 3.

#mapref("GreenSweep.clusterCase, pairCase, clusters_equivalent, pairs_equivalent")

We prove (b) implies (a) by extracting one global family of classes. The proof in the reverse direction through Green’s assertion is stronger. In (b) one can then take $F$ to be cubic and to depend on just its first point.
#pagebreak()
= 3. The four-cycle input
Fix the middle point $p$ of a record as the pivot role. A set of labels $B subset.eq A$ determines a bipartite graph $G_B$ consisting of the edges $x z$ with $(x,p,z) in T$ and $p in B$. Every pivot gives a matching. Write $R_T (B)$ for the number of ordered four-cycles in this graph. That is, count ordered pairs of edges $x z$, $x' z'$ such that $x z'$ and $x' z$ are also edges. Repeated vertices are allowed.

We can choose any of the three roles as pivot by cyclically permuting the records. Let $cal(R)_T (B)$ denote the sum of the three counts in these orientations.

== Input from the one-endpoint theorem
By Theorem 12 of _One endpoint in the inverse orchard problem_, to establish Green’s assertion it is enough to prove the following. For arbitrarily large fixed integers $b$ and all sufficiently large $n$, there exists $B$ of size at most $b$ satisfying
$ cal(R)_T (B) >= epsilon n b^3 . #h(12pt) "(3.1)" $
Only dependence on $k,C$ is allowed in $epsilon>0$. Passing from the sum to a single orientation costs a factor of three.

#mapref("GreenRect.four_equivalent, uniform_equivalent")

== Restricted tables
The input even allows the following additional hypotheses.

+ Different records have different carrier lines.
+ Each $S subset.eq A$ meets at least $n abs(S)/C$ records of $T$.
+ For each pivot role, and for every pair of functions $f,g:A arrow.r A$, there are at most $n^2/H$ records $(x,p,z)$ such that $(f(x),p,g(z))$ is a *different* record of the table in that orientation.

The saving $H>=1$ can be chosen after $k,C,b$. The proofs below also work with the assertions of Theorem 2 made only for these tables, with a choice of $H$ after $k,C,m$. The exact Lean equivalences use this restricted formulation.

The bound (3.1) is at the natural scale, since $G_B$ has at most $n b$ edges and each has at most $b^2$ possible opposite edges.

#pagebreak()
= 4. A sweep with simultaneous encounters
First shear the horizontal coordinate by replacing it with $X(x)=x_1+theta x_2$. Choose $theta$ so the numbers $X(x)$ are pairwise distinct on $A$, which excludes only finitely many values. Draw one line for each $x in A$,
$ h_x (t)=x_2-t X(x), quad t in RR. $
Three collinear marks give an event $e$ at a common time $t_e$ and height $y_e$. At most $k$ lines have this height then, since the corresponding marks lie on a line. Several events can have the same time.

#fig(142pt,{
  for (x,y) in ((11pt,107pt),(35pt,83pt),(102pt,16pt)){
    seg(7pt,x,175pt,y,c:muted,th:0.95pt)
  }
  for (x,y) in ((64pt,142pt),(100pt,106pt),(135pt,71pt)){
    seg(7pt,x,175pt,y,c:accent,th:0.95pt)
  }
  seg(91pt,9pt,91pt,136pt,c:col,dash:true,th:0.85pt)
  dot(91pt,59pt,[],c:col)
  dot(91pt,103pt,[],c:col)
  place(top+left,dx:96pt,dy:7pt,text(size:12.3pt,fill:col)[$t_e$])
},[#labelt[No time perturbation.] Unrelated triples may coincide in time. At each event we exclude the sampled lines at its own height. Other simultaneous coincidences can be handled in any fixed order.])

Break height ties by a fixed lexicographic order on the original marks. The resulting total orders have a simple property. If one mark is before another at two times, it is before that mark at every intermediate time. This follows by affinity of the difference of the two heights. Equality at both ends leaves the tie break unchanged. Adjoin a permanent bottom and top element.

#mapref("GreenSweep.general_view, dualSweep, row_small, in_row")

== Profiles and gaps
For a sample $U subset.eq A$, write $S$ for $U$ with both permanent elements adjoined. At time $t$ a gap is an ordered pair $a,b$ of consecutive elements of $S$. The profile of $a$ records its order in comparison with each element of $S$ separately. For any one element $a$, the times with a given profile form an interval.

A gap has the same label at two times if it has the same ends and the profiles of both ends agree at the two times. An event avoiding all sample lines at its own height lies in a unique gap, and all its participating lines at that time are strictly between the two bounds.
#pagebreak()
== Counting gap labels
Let $s=abs(S)$. The number of labels that occur during the whole sweep is at most $2s(s+1)$. Here is an encoding that handles changes occurring at exactly the same time.

For $a in S$ give the current profile a serial number. Count the marks of $S$ whose comparison with $a$ at some earlier time differed from the current comparison. Each comparison can change at most once. The count is nondecreasing, and if the counts at two times are equal the profiles agree.

For a gap at time $t$ choose the end $a$ or $b$ whose current profile started later. Precisely, choose an end so that at every earlier time with that same profile, the other end also has its current profile. Such a choice exists by the nesting of two intervals ending at $t$. Prefer the lower end in a tie.

#boxnote[
The code consists of the chosen side, the mark there, and its serial number. There are at most $2s(s+1)$ codes.
]

If two gap occurrences have the same code, compare them at the earlier time. The chosen end has unchanged profile. By the choice rule at the later time, its neighbor then also has the same profile at both times. These two marks were therefore consecutive in the earlier order and on the recorded sides. Uniqueness of the adjacent mark gives equality of the gaps. Conversely, if the two ends retain their profiles throughout, the most recent change rule is unchanged. For our estimates only the forward implication is needed.

#mapref("GreenSweep.same_of_serial, either_owns, read_code, code_count")

== Conflicts
Fix an event avoiding the sample, with gap $a,b$ at $t_e$. Its conflict set consists of marks $z in A$ lying strictly in that gap at *some* time $u$ at which both end profiles agree with their values at $t_e$. For this test use the total order including the tie break. Such a mark is never sampled. Every mark of any event with the same code belongs to this conflict set. We will make its size at most $16m$ for the events we retain.

#pagebreak()
= 5. Sampling and four critical deletions
The argument is a form of backward analysis in the line arrangement, related to random sampling in the work of #cs. We prove the counting statements needed here directly.

#lemma(3,[Four deletions])[
Fix an event $e$ and a sample $V$. At most four marks $x in V$ have the property that $V without setof(x)$ avoids the event and $x$ belongs to the resulting conflict set.
]

If a sampled line meets the event at its height, only its own deletion could leave the required strict gap. We may assume all sampled marks miss the event at that height. Deleting the nearest below or the nearest above accounts for at most two choices.

For any other successful deletion the gap at the event has unchanged ends $a,b$. There is a time $u$ at which the deleted line $x$ enters the gap while the end profiles, ignoring $x$, are the same as at $t_e$.

#fig(106pt,{
  seg(3pt,26pt,181pt,26pt,c:accent,th:1.75pt)
  seg(3pt,84pt,181pt,84pt,c:accent,th:1.75pt)
  seg(5pt,5pt,176pt,83pt,c:col,th:1.2pt)
  seg(5pt,99pt,176pt,74pt,c:muted,th:1.2pt)
  for (x,l) in ((25pt,[$t_e$]),(91pt,[$u$]),(155pt,[$v$])){
    seg(x,13pt,x,90pt,c:muted,dash:true,th:0.65pt)
    place(top+left,dx:x - 4pt,dy:91pt,text(size:11pt)[#l])
  }
  dot(91pt,44.22pt,[],c:col)
  dot(155pt,77.07pt,[],c:muted)
  place(top+left,dx:10pt,dy:0pt,text(size:12.3pt,fill:col)[$x$])
},[#labelt[Only the first entrant counts.] Deleting the grey line cannot give a conflict at $v$ if the orange line has already entered by $u$. The sampled order relative to one boundary has changed.])

There cannot be two such deletions with witnesses to the right of $t_e$. Otherwise let $x,w$ have witnesses $u,v$ with $t_e<=u<=v$. The profiles after removing $w$ still compare $a,b$ with $x$. Those comparisons agree at $t_e,v$ and hence at $u$. This contradicts that $x$ starts outside and is inside at $u$. The same argument applies to the left. Adding the two possible boundary deletions proves the lemma. #ending

#mapref("GreenSweep.farther, sideCode_inj, four_deletions")
#pagebreak()
== The first moment
Take a uniform sample $U$ of $r=floor(n/m)$ marks. For an event put the conflict count equal to zero if any sample line meets it at the event height. Counting pairs $(U,x)$ where $x$ conflicts and using $V=U union setof(x)$ in Lemma 3 gives expected count at most
$ 4 binom(n,r+1)/binom(n,r)=4 (n-r)/(r+1) <= 4m . $
The probability that the sample contains one of the at most $k$ lines through the event is at most $k r/n<=1/4$. The probability of more than $16m$ conflicts is at most $1/4$ by the first moment bound. Thus a single sample retains at least half the records with neither defect.

There are at most
$ 2(r+2)(r+3) <= 24 r^2 <= 24 (n/m)^2 $
codes, since $r>=1$. Group the retained records by code. Each group uses only marks from the conflict set of any of its members, hence at most $16m$ marks in all roles *together*.

#mapref("GreenSweep.increment_sum, expected, half, retain, dual_cut")

= 6. Four affine cuts suffice
Fix a nonempty group. Let $t,v$ be its earliest and latest event times and let $a,b$ be its common lower and upper bounds. The conflict set $H$ of its first event contains the marks in this group. Every intermediate time preserves the two boundary profiles by Section 4.

Consider $z in A without H$. At $t$ and $v$ the mark $z$ is outside the gap. It is on the same side both times. In fact, a switch of sides would require both $a,b$ to be ordinary marks, since a line cannot cross a permanent extreme. The numerical separation $h_b-h_a$ is strictly positive at the two event times because the sample avoids both events at their respective heights. It is positive throughout by affinity.

If $z$ switched sides, the intermediate value theorem applied to
$ 2 h_z-h_a-h_b $
would give an intermediate time when $z$ is strictly inside the numerical gap. This would put $z$ in $H$. This reasoning also covers a tie in height with one of the boundary lines at an endpoint, since being inside at the intermediate time is strict.

#mapref("GreenSweep.strict_of_gap, crosses_middle, no_switch")
#pagebreak()
== Back to the original plane
Suppose $z$ is below the lower bound at both times. Then that bound is an ordinary mark $a$ and we have
$ h_z (t)<=h_a (t), quad h_z (v)<=h_a (v). $
Every mark $x$ used by a record of the group has $h_x (u)>h_a (u)$ at some intermediate time $u$, possibly an endpoint. By affinity, either $h_x (t)>h_a (t)$ or $h_x (v)>h_a (v)$. Hence one of the two affine tests
$ h_w (t)-h_a (t), quad h_w (v)-h_a (v) #h(12pt) "(6.1)" $
has opposite weak signs at $w=x$ and $w=z$. For a fixed time $s$, the coefficient vector of $w$ in the test is $(-s,1-s theta)$, which cannot vanish. Each test is therefore given by a genuine affine line in the original plane.

#fig(139pt,{
  place(top+left,polygon(fill:soft,stroke:none,(29pt,23pt),(152pt,38pt),(152pt,92pt),(29pt,82pt)))
  seg(29pt,23pt,152pt,38pt,c:accent,th:1.55pt)
  seg(29pt,82pt,152pt,92pt,c:accent,th:1.55pt)
  seg(29pt,16pt,29pt,119pt,c:muted,dash:true,th:0.65pt)
  seg(152pt,16pt,152pt,119pt,c:muted,dash:true,th:0.65pt)
  seg(29pt,105pt,152pt,112pt,c:muted,th:1.3pt)
  seg(29pt,97pt,152pt,47pt,c:col,th:1.55pt)
  dot(101pt,67.73pt,[],c:col)
  place(top+left,dx:8pt,dy:15pt,text(size:12.3pt)[$b$])
  place(top+left,dx:8pt,dy:76pt,text(size:12.3pt)[$a$])
  place(top+left,dx:157pt,dy:43pt,text(size:12.3pt,fill:col)[$x$])
  place(top+left,dx:157pt,dy:107pt,text(size:12.3pt,fill:muted)[$z$])
  place(top+left,dx:26pt,dy:123pt,text(size:12.3pt)[$t$])
  place(top+left,dx:149pt,dy:123pt,text(size:12.3pt)[$v$])
},[#labelt[Endpoint tests.] The line of $x$ enters the gap before its encounter at the orange dot. The line of $z$ stays below. The test at the right boundary of the picture separates $x$ from $z$ in the original plane.])

The case above $b$ gives another two tests. An unused test at a permanent bound can be omitted. This proves the four-cut property, which persists on shrinking the set of used marks while keeping the envelope unchanged.

#mapref("GreenSweep.split_by_walls, guard_cell, surround_cells")

The proof distinguishes the lexicographic comparisons used to sample and label the gaps from the numerical inequalities used for (6.1). Avoidance of *all* sampled lines at an event’s height is what makes that passage legitimate even at simultaneous encounters.
#pagebreak()
= 7. Getting minimum degree
From the code groups with at least half the records, discard groups of size less than $m^2/(96 C)$. The number of discarded records is at most
$ 24 n^2/m^2 times m^2/(96 C) = n^2/(4 C) <= abs(T)/4 . $
At least a quarter of the original records remain.

Consider such a surviving group $G$ on a set $U$ with $abs(U)<=16m$. For a subset $W$ write $G[W]$ for the records of $G$ entirely in $W$. Choose $W subset.eq U$ maximizing
$ 3072 C abs(G[W]) - m abs(W). $
Comparison with $U$ shows that
$ 3072 C abs(G[W]) >= 3072 C abs(G) -16 m^2 >= 1536 C abs(G) . $
Thus the retained family $V=G[W]$ has at least $abs(G)/2>=m^2/(192C)$ records.

For any $S subset.eq W$, compare with $W without S$ to find that the records meeting $S$ in at least one role number at least $m abs(S)/(3072C)$. Taking $S$ a singleton gives the minimum degree conclusion.

We have kept at least $abs(T)/8$ records altogether. Each cell has at most $(16m)^2$ records because any two roles determine a record. Dividing the retained count by this upper bound gives at least $n^2/(2048 C m^2)$ cells. This completes the proof of Theorem 1. #ending

#mapref("GreenSweep.many_cells, pruned_cell, pack_with_walls, Pack.lower")

== What the minimum degree buys
For every $S subset.eq A$, each mark has at most $n$ records in any fixed role. Therefore at most $3n abs(S)$ records meet $S$ in the entire table. Use disjointness of the record cells and apply the minimum degree estimate inside each. This yields
$ m sum_i abs(W_i inter S) <= 9216 C n abs(S) . #h(16pt) "(7.1)" $
A given mark thus occurs in $O_C (n/m)$ cells. This estimate will control the losses when we discard small blocks in Section 10.

#mapref("GreenSweep.Pack.frequency")

#pagebreak()
= 8. The local fourth moment
For a set $B subset.eq A$, put
$ L(B) = sum_i abs(W_i inter B)^4 . $
Recall that $cal(R)_T (B)$ sums the counts of ordered four-cycles with labels from $B$ over all three choices of pivot.

#theorem(4,[Moment bound])[
For every packing of Theorem 1 and every $B subset.eq A$,
$ L(B) <= (3072 C)^4 times 3^4 times 16^4 cal(R)_T (B) . #h(12pt) "(8.1)" $
]

Fix cell $i$. Write $d_i$ for the number of records of $V_i$ meeting $B$. Count records with pivot in $B$ in the three orientations, writing $a_i,b_i,c_i$ for the three counts. A record can contribute in more than one orientation. By minimum degree,
$ m abs(W_i inter B) <= 3072 C d_i <= 3072 C (a_i+b_i+c_i). $
Each of the three graphs has both parts of size at most $16m$. From the common neighbor inequality $e^4<=w^4 R$ for a graph on parts of size at most $w$ with $e$ edges and $R$ ordered four-cycles, we obtain
$ (a_i+b_i+c_i)^4 <= 3^4(a_i^4+b_i^4+c_i^4) <= 3^4(16m)^4 cal(R)_(V_i) (B) . $
Here one may replace $3^4$ by $3^3$. For each orientation the rectangles counted in different cells are distinct, since even the first edge identifies its record and hence the cell. Summing and canceling $m^4$ proves (8.1). #ending

#mapref("GreenSweep.incident_fourth, Chart.moment, Pack.moment")

== The common neighbor inequality
For completeness, write $u(z,z')$ for the number of common neighbors of two vertices in one part. Then $sum_(z,z') u(z,z')$ equals the sum of squared degrees on the other side. By two applications of Cauchy–Schwarz,
$ e^4 <= w^2 (sum_(z,z') u(z,z'))^2 <= w^4 sum_(z,z') u(z,z')^2 = w^4 R . $
Both uses of the partial Latin condition are essential. For a fixed label we need a matching, and we must also know the label from the two ends of an edge.
#pagebreak()
== The shape of a useful overlap
If some $B$ of size at most $m$ contributes at least $eta n m^3$ to $L(B)$, (8.1) gives (3.1) directly. One can use the scale $b=16m$ instead, absorbing the factor $16^3$ into the constant. This is the convention in the Lean argument.

By (7.1) the contribution of any $B$ of size $m$ is $O_C (n m^3)$. To be useful the block needs many different cells with an overlap comparable to $m$.

#fig(140pt,{
  for i in range(0,7) {
    for j in range(0,11) {
      let x=8pt+15pt*j
      let y=13pt+17pt*i
      let f=if (j>=3 and j<=6 and i!=2 and i!=5) or calc.rem(3*i+5*j,9)<=1 {accent} else {slate}
      place(top+left,dx:x,dy:y,rect(width:9pt,height:9pt,fill:f))
    }
  }
  place(top+left,dx:50pt,dy:8pt,rect(width:60pt,height:122pt,stroke:1.1pt+col))
},[#labelt[Repetition in the point sets.] Rows denote cells and columns denote marks. A colored entry means the mark occurs in the cell. The highlighted block has large intersections with several rows.])

= 9. From affine cuts to short lists
Fix one member $X$ of a family as in Theorem 2(a), and discard this member if $m>D abs(X)$ since it cannot witness the required intersection. Choose a partition of $X$ into at most $D abs(X)/m$ blocks of size at most $m$ with crossing bound $D$. If $abs(X)<m$, the single block $X$ suffices.

Choose a large constant $R>=1$ to be specified shortly. Mark as small all blocks of size less than $m/R$. Their union $Z_X$ satisfies
$ R abs(Z_X) <= D abs(X) . $
For a one-block partition at $abs(X)<m$ we may keep the whole block instead, taking $Z_X=emptyset$.

#mapref("GreenSweep.smallZone, trash_cost, choose_groups")
#pagebreak()
== A bounded number of relevant blocks
Let $W_i$ have envelope $H_i$ and four separating lines. If a block of $X$ meets $W_i$ but is not wholly contained in $H_i$, it is crossed by one of the four lines. There are at most $4D$ such blocks. Of those wholly in $H_i$, at most $16R$ have size at least $m/R$, since they are disjoint and $abs(H_i)<=16m$.

Consequently there is a block $B$ in the partition of $X$ satisfying
$ abs(W_i inter X) <= abs(W_i inter Z_X) + (4D+16R+1) abs(W_i inter B) . #h(8pt) "(9.1)" $
Take the block maximizing the last intersection. The extra $1$ permits the one-block case.

#fig(135pt,{
  place(top+left,dx:36pt,dy:26pt,rect(width:101pt,height:79pt,fill:soft))
  for (x,y,u,v) in ((36pt,6pt,36pt,128pt),(137pt,6pt,137pt,128pt),(7pt,26pt,169pt,26pt),(7pt,105pt,169pt,105pt)){
    seg(x,y,u,v,c:muted,dash:true,th:0.65pt)
  }
  for (x,y,u,v,c1) in ((11pt,42pt,62pt,67pt,col),(56pt,38pt,104pt,55pt,accent),(66pt,91pt,128pt,83pt,accent),(92pt,71pt,167pt,37pt,col),(82pt,115pt,158pt,121pt,slate)){
    seg(x,y,u,v,c:c1)
    for i in range(0,5){dot(x+(u - x)*i/4,y+(v - y)*i/4,[],c:c1)}
  }
},[#labelt[Two reasons a block can count.] Orange blocks cross a test line. Blue blocks lie entirely in the envelope and are counted by size. The rectangular picture illustrates the separation property. The actual tests need not bound a rectangle.])

Now take the union $Z$ of the discarded marks over all $X$ and the family $cal(B)$ of all blocks from these partitions. Duplicate marks in $Z$ and duplicate sets in $cal(B)$ need only be included once. The total size assumption gives
$ R abs(Z) <= D^2 n, quad m abs(cal(B)) <= D^2 n . #h(12pt) "(9.2)" $
For each cell selected in Theorem 2(a), use (9.1) with its own witnessing $X$ to choose one block $B_i in cal(B)$. This produces a common list of at most $D^2 n/m$ possible choices across cells even if the family $cal(X)$ has unbounded cardinality.

#mapref("GreenSweep.large_blocks, grouped_regular, Collection.select")

== The role of the ambient set
It is important that the partition of $X$ is charged relative to $abs(X)$, even for a member much smaller than $n$. An upper bound proportional to $n$ on the number of blocks times $m$ for each individual set would lose a factor equal to the number of members of the family. For sets on a curve, apply the crossing theorem to $X$ itself with the inherited cap.

#pagebreak()
= 10. Finding one popular block
Let $J$ be the selected cells from Theorem 2(a), $A_i=abs(W_i inter B_i)$, and $M=4D+16R+1$. The hypothesis and (9.1) give
$ n^2 <= D m^2 abs(J)
   <= D^2 m sum_(i in J) (abs(W_i inter Z)+M A_i) . $
By (7.1) and (9.2), the first term after expanding the last sum is at most
$ 9216 C D^2 n abs(Z) <= (9216 C D^4)/R n^2 . $
Take $R=2 times 9216 C D^4+1$. With $E=2 D^2 M$, we obtain
$ n^2 <= E m sum_(i in J) A_i . $

Now fix $B in cal(B)$ maximizing $L(B)$. Cauchy–Schwarz twice gives
$ n^8 &<= (E m)^4 abs(J)^3 sum_(i in J) A_i^4 \
      &<= (E m)^4 (24 n^2/m^2)^3 abs(cal(B)) L(B) \
      &<= E^4 times 24^3 times D^2 n^7/m^3 L(B) . $
For the middle inequality, group by the block $B_i$. The sum of fourth powers charged to any one block is at most its full fourth moment. It follows that
$ L(B) >= (n m^3)/(E^4 times 24^3 times D^2) . #h(12pt) "(10.1)" $
The case $n=0$ is immaterial here. By (8.1) the sum of the three four-cycle counts for this block is at least a constant times $n m^3$. All constants depend only on $C,D$.

This proves that assertion (a) implies Green 69. To see the quantifiers explicitly, given a requested lower limit on $b$ in (3.1), choose $m$ at least this large from (a), then $b=16m$. Allow the same minimum sample size and return saving, increased to require $n>=b$ if needed. All constant factors in (10.1) are independent of this choice.

#mapref("GreenSweep.popular, discard_small, clustered.popular_block, four_of_clusters")

The proof to this point uses just the four-cut property of each envelope, the size and disjointness of the cells, and the bound on their number. It works for any packing satisfying these conditions.
#pagebreak()
= 11. Polynomial pairs
Fix a nonzero polynomial $F(x,y)$ with $x,y in RR^2$. Its separate degrees are at most $d$. Write $f_x (y)=F(x,y)$ and $g_y (x)=F(x,y)$. For the next assertion both descriptions are used. The formal hypotheses only ask for two families of polynomials of degree at most $d$, agreeing at every pair, with some evaluation nonzero.

#theorem(5,[One family for every sample])[
Fix $k,d,D$. For each sufficiently large $m$, each $A$ of line cap $k$ and each such $F$, there exists a family $cal(X)$ of subsets of $A$ with the following properties. Its crossing bounds and the constant in $sum_(X in cal(X)) abs(X) = O_(k,d,D) (n)$ depend only on $k,d,D$.

Whenever $U subset.eq A$ has at most $16m$ marks and at least $m^2/D$ ordered pairs satisfying $F(x,y)=0$, one member $X in cal(X)$ has $abs(U inter X)>=c m$ with $c=c(k,d,D)>0$.
]

The family is chosen *before* $U$. In particular it works for all the cells simultaneously. A direct attempt to put the row curve of any convenient $x in U$ into the family can lose control of the sum of sizes. Instead we group rows according to the large sets of columns on which they vanish together.

#mapref("GreenSweep.Relation, curve_groups")

== Two examples
If $F(x,y)$ is a polynomial only of $x$, a single zero set suffices. If $F(x,y)=p(x)-p(y)$ for a nonconstant polynomial $p$, the different level sets of $p$ on $A$ are disjoint. A positive density of equal-value pairs forces a large level set. The argument below permits curves which vary with the first mark and can have many incidental intersections.

In the next two sections we establish the uniform bound on the number of relevant classes containing any given mark. The proof uses the dimension of spaces of polynomial evaluations on a curve. It does not require the curve to be smooth or irreducible.

#pagebreak()
= 12. Robust subsets on a curve
Say a set $S$ of marks is isolated in degree $a$ if for each $x in S$ there is a polynomial of total degree at most $a$ nonzero at $x$ and vanishing on all the other marks. Its evaluation map onto functions on $S$ is surjective.

#lemma(6,[Linear growth])[
On the zero set of any nonzero polynomial of degree at most $d$, every finite set $S$ isolated in degree $a$ satisfies $abs(S)<=K(a+1)$ for $K=d(d+4)$.
]

Let $V_l$ be the space of polynomials of degree at most $l$ separately in each of two variables. Its dimension is $(l+1)^2$. If the curve polynomial is $p$, then $p V_a subset.eq V_(a+d)$ has dimension $(a+1)^2$ by injectivity and vanishes on $S$. Since $V_(a+d)$ contains all the isolating polynomials, we get
$ abs(S)<= (a+d+1)^2-(a+1)^2=d(2a+d+2) <= K(a+1) . $
This also covers constant polynomials. #ending

#mapref("GreenBlocks.grid_rank, expansion_growth  ·  GreenSweep.copy_growth")

A set $M$ is called robust for $d,r$ if any polynomial of total degree at most $d$ with $r$ or more zeros on $M$ vanishes on all of $M$.

#lemma(7,[Extraction])[
Let $T$ be a finite set on which every subset isolated in degree $a$ has size at most $K(a+1)$ for every $a$. Put $H=2K+1$. There is an integer $r=r(K,d)$ such that $T$ has a robust subset $M$ for $d,r$ with $abs(M)>=abs(T)/(2H)$.
]

This is the robust subset lemma from the companion notes. In Lean we apply it to the diagonal points $(y,y)$ in four variables. Restricting a polynomial test to that diagonal preserves its degree bound, and every test in two variables occurs this way. We recall the proof for clarity and for the interpolation step that follows.

#mapref("GreenBlocks.robust_core  ·  GreenSweep.doubled_value, fold_value")
#pagebreak()
== Proof of the extraction lemma
Set $q=H d+1$ and define $u_0=q$, $u_(j+1)=q+H u_j$. Take $l=K(d+1)+1$ and $r=2u_l$. If $abs(T)<r$, use $M=T$. Otherwise assume for contradiction that there is no robust subset of the required size.

Start with all of $T$, and repeat the following selection $H$ times. At each step the remaining set $R$ will have size at least $u_l$. We claim there is a subset $M$ of $R$ and $s<=u_l$ such that

+ $abs(M)>=q+H s$ and $M$ is robust for $d,s$,
+ for any $x in R without M$ there is a degree-at-most-$d$ test zero on $M$ but nonzero at $x$.

To see this, start at index $j=l$ with $R$ itself. When the current subset is robust for $d,u_(j-1)$, stop. Otherwise restrict it to the zeros of a test with at least $u_(j-1)$ zeros that is nonzero somewhere on the subset. Decrease $j$ by one. Every mark discarded in this descent has been separated from the final subset by such a test. If the descent runs all the way to zero, select one mark discarded at each step. The tests give a triangular evaluation matrix with nonzero diagonal, isolating $l$ marks in degree $d$, against the choice of $l$.

Remove the resulting $M$ from $R$. By our assumption it has size less than $abs(T)/(2H)$ since robustness persists on increasing the threshold. This leaves enough marks to continue.

At step $i$ there is, for each earlier removed piece, a test of degree at most $d$ vanishing on it and nonzero somewhere on the current $M$. These tests together vanish on fewer than $H s$ marks of $M$ when there is at least one test. Thus choose $q$ marks on which every test is nonzero.

Multiply the product of those tests by polynomials of degree at most $q-1$ isolating the $q$ newly chosen marks from one another. Such polynomials are products of separating affine functions. The new functions vanish on all previously chosen marks. The block triangular evaluation matrix now isolates $H q$ marks in degree at most $H d+q$. But
$ K(H d+q+1) = 2 K q < H q. $
This proves Lemma 7. #ending
#pagebreak()
= 13. Counting the classes through a row
For a fixed relation $F$ let $A_0$ be the rows $x in A$ for which $f_x$ is a nonzero polynomial, and $B_0$ the columns $y in A$ for which $g_y$ is a nonzero polynomial. Put both exceptional sets $A without A_0$ and $A without B_0$ into $cal(X)$. They lie on bounded-degree curves. For example, choose any nonzero $g_(y_0)$ and note that it vanishes on all the exceptional rows. The choice of $y_0$ need not be from $A$.

Use $K,H,q,r$ from Section 12. For a subset $M subset.eq B_0$ robust for $d,r$ with $abs(M)>=q+H r$, define its class by
$ X_M=setof(x in A_0 : f_x (y)=0 " for all " y in M). $
Include every distinct such class, ignoring empty sets. It lies on the curve of any $g_y$ with $y in M$. Each member thus has crossing bound depending only on $k,d$.

#lemma(8,[Bounded multiplicity])[
Each $x in A_0$ belongs to fewer than $H$ distinct classes $X_M$.
]

Otherwise choose $H$ distinct classes $X_1,dots,X_H$ containing $x$, in decreasing order of size with ties broken arbitrarily. Choose one witnessing $M_i$ per class. Every $M_i$ lies on the same curve $f_x=0$.

For each $j<i$, the set $X_j without X_i$ is nonempty. Choose $a_j$ in it. The polynomial $f_(a_j)$ vanishes throughout $M_j$ but is nonzero somewhere on $M_i$. Thus fewer than $r$ marks of $M_i$ are lost to each earlier test. There are $q$ marks left where all the tests are nonzero. Select these at step $i$.

As on the preceding page, multiply the previous tests by isolating functions for the $q$ marks of the current step. This again isolates $H q$ marks in degree at most $H d+q$ on the single nonzero curve $f_x=0$. Lemma 6 gives the same contradiction. #ending

In particular, $sum_(X in cal(X)) abs(X) <= (H+2)n$, including the two exceptional sets.

#mapref("GreenSweep.trace_rank, trace_bound, through_bound, class_cost")

#pagebreak()
= 14. Finding a large class in the cell
Let $U$ be as in Theorem 5. We prove that the family just constructed contains a member meeting $U$ in at least $m/(2E)$ marks, where $E=64D+1$.

If either exceptional set contains at least $m/E$ marks of $U$, we are done. Otherwise delete all pairs using an exceptional row or column. Next discard columns having fewer than $m/E$ partners from the remaining rows. Call the other columns popular.

There is a nonexceptional row $x_0 in U$ with at least $m/E$ popular neighbors. Indeed, if no such row exists, the total number of original pairs is at most
$ 16 m (m/E+m/E+m/E+m/E) =64m^2/E < m^2/D . $
The four terms count exceptional rows, exceptional columns, discarded columns, and the remaining pairs.

#mapref("GreenSweep.drop_exceptions, low_columns, popularity")

Apply Lemmas 6 and 7 to the popular neighbors of $x_0$ on $f_(x_0)=0$. We get a robust subset $M$ of size at least $m/(2 E H)$. Take $m$ large enough, in terms of $d,D$ only, that
$ abs(M) >= q+H r, quad abs(M)>=32 E r, quad abs(M)>0 . $

== Double counting the neighbors of $M$
Every column in $M$ has at least $m/E$ nonexceptional neighbors in $U$. On the other hand, a nonexceptional row outside $X_M$ has fewer than $r$ neighbors in $M$, since otherwise robustness would make it vanish throughout $M$. Consequently
$ m/E abs(M) <= 16 m r + abs(U inter X_M) abs(M). $
The middle error term is at most $m abs(M)/(2E)$. Thus $abs(U inter X_M)>=m/(2E)$, proving Theorem 5. #ending

#mapref("GreenSweep.force_class, rich_class, long_piece, curve_groups")

For the application we can drop any member of size below $m/(2E)$ before making the partitions. All constants in Theorem 5 are uniform in the coefficients of $F$, even when the polynomial is chosen after seeing all the cells.
#pagebreak()
= 15. Closing both equivalences
Assume (b) of Theorem 2 with constant $D$ and degree bound $d$. Put $B=512D+1$. Call a cell good if $B P_i (F)>=m^2$. The total contribution from the other cells is at most
$ 24 n^2/m^2 times m^2/B <= n^2/(2D) . $
Each good cell contributes at most $256m^2$. There are therefore at least $n^2/(512 D m^2)$ good cells.

Apply Theorem 5 with $B$ as the inverse density to obtain a single family of controlled sets with total size $O(n)$ and a large intersection in every good cell. Since we may take $m$ arbitrarily large, its lower threshold in Theorem 5 is harmless. Enlarging the constant in (a) to cover the crossing bound, total size, count of cells and size of intersection proves (a). Sections 8–10 now imply Green 69.

#mapref("GreenSweep.Pack.select_pairs, pairs_force, clusters_of_pairs")

== Conversely, assume Green 69
Take any packing of Theorem 1 at scale $m$. Let $T'$ be the union of its disjoint record sets. Then $n^2<=8 C abs(T')$. As in Section 11 of the one-endpoint note, choose $Y subset.eq A$ to maximize
$ 16 C abs(T'[Y])-n abs(Y) . $
Set $s=abs(Y)$. We have
$ n^2<=16 C abs(T'[Y]) <=16 C s^2 , $
and each $S subset.eq Y$ meets at least $s abs(S)/(16 C)$ records of $T'[Y]$.

Projecting those records to the first two coordinates gives at least $s^2/(16 C)$ distinct rich pairs in $Y$. Green 69 gives a nonzero polynomial $p$ of degree at most three which vanishes on a set $S subset.eq Y$ of size at least $c s$. At least
$ (c s^2)/(16 C) >= (c n^2)/((16 C)^2) $
records of $T'$ therefore have a mark on this cubic.

#mapref("GreenSweep.Pack.aggregate, from_capture")

#pagebreak()
Take $F(x,y)=p(x)$. In each cell, a record meeting $S$ can be sent to a pair with first point on the cubic by choosing the role in $S$ and projecting it together with the cyclically next role. Each of the three projections is injective within that role. The number of such records is thus at most $3P_i (F)$. Summing gives (2.1) with a constant depending on $k,C$ only. This proves Theorem 2. #ending

#mapref("GreenSweep.local_pair_bound, Pack.end_count, from_green, pairs_of_green")

= 16. What a counterexample would require
There is a useful way to state the negation of the polynomial-pair criterion. If Green 69 fails, then for some fixed $k,C$ the following holds.

For every degree bound $d$ and requested saving $D$, all sufficiently large fixed $m$ admit arbitrarily large simple cores with the prescribed saving on returns in Section 3, for which
$ sum_i P_i (F) < n^2 / D $
for *every* packing satisfying the formal cell conditions, and every nonzero $F$ of separate degree at most $d$. For each choice of $m$ the threshold on $n$ and the requested saving on returns can be made arbitrarily large. This follows by negating the restricted form of (b), in order, and using Theorem 1 for the existence of packings.

== A separate rigidity constraint
The projective rigidity method of #dgos places a further restriction on the individual cells of a simple table. For a cell with $w$ marks take one row per triple in the linearized system, with a two-dimensional unknown velocity at each mark. The three nonzero row blocks are scalar multiples of the normal to the carrier. At a given mark any two are nonparallel because carriers are distinct. A pair of columns occurs together in at most one row, by the Latin property and the disjoint roles.

When the minimum degree $s$ is at least two, these are the hypotheses of their block design rank theorem with block size $1 times 2$, row width three, column parameter $s$, and pair overlap one. It bounds the dimension of the space of velocities by
$ (2 w)/(1+s/4) . $
#pagebreak()
Since $w<=16 m$ and $s>=m/(3072 C)$, this is bounded by an absolute multiple of $C$, independent of $m$. In particular this extra condition holds in every cell once $m>=6144 C$.

This last observation uses an external rank theorem. It is not needed in the Lean arguments. It suggests looking for a way to turn the small number of possible infinitesimal motions in each cell into the *same* polynomial constraint in many cells. Controlling separate cells does not by itself give the joint count (2.1).

== The remaining issue
#boxnote[
Many independent restrictions now hold at once. The sample admits a packing at an arbitrary prescribed scale. The record sets in the packing are dense and disjoint. The cells have four affine tests, and their overlap with small sets satisfies the fourth moment inequality. What still needs proof is that the local pairs in some packing cannot evade *all* fixed-degree polynomial relations with the uniform savings just described.
]

= Sources and verification
#labelt[Question.] Ben Green, #web(green)[_100 open problems_], Problem 69. We use the #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures statement]. The Lean equivalences refer to its exact type and do not assume the open proposition.

#labelt[Sampling.] K. L. Clarkson and P. W. Shor, #web("https://www.kenclarkson.org/rs2m/p.pdf")[_Applications of Random Sampling in Computational Geometry, II_] (1989), for the random-sampling method. We proved the specific four-deletion estimate directly in the sweep order and allowed concurrent encounters.

#labelt[Block rank.] Z. Dvir, A. Garg, R. Oliveira and J. Solymosi, #web("https://arxiv.org/abs/1610.08923")[_Rank bounds for design matrices with block entries and geometric applications_], Theorems 1.4 and 4.1. This is the source for the separate observation in Section 16.

#labelt[Inputs in the Lean files.] The companion notes _Two endpoints in the inverse orchard problem_ and _One endpoint in the inverse orchard problem_ contain the earlier results used here, including the four-cycle equivalence. Dependencies on #web(repo+"pull/262804")[CongressionalInsights, Green R5.H3], the sampling in #web(latinbase)[Green R5.H1], and their earlier sources are included with the original credits.

#pagebreak()
= Lean source map
#lean("LocalPairs.lean") contains the new arguments in namespace #lean("GreenSweep"). The order of the files matters. The verification script assembles all of them before running Lean.

#table(
 columns:(1fr,1.8fr),
 align:(left,left),
 stroke:(x,y)=>if y==0{(bottom:1pt+accent)}else{(bottom:0.45pt+slate)},
 inset:(x:6pt,y:7pt),
 table.header([#labelt[File]],[#labelt[Main results used here]]),
 [#lean("Layers.lean")],[Prerequisites, two roles and crossing bounds for convex boundaries],
 [#lean("Returns.lean")],[Curves of bounded degree and the reduction to few returns],
 [#lean("OnePivot.lean")],[One controlled role, fixed pivots and dense cores],
 [#lean("FourCycles.lean")],[The four-cycle inequality and the equivalences in Section 3],
 [#lean("LocalPairs.lean")],[Packing, fourth moments, localization by polynomial relations and Theorem 2]
)

== Linked parts on the Left To Solve Wiki
The seven links below give successive additions to the #wiki("592b558ec1500a17769c")[four-cycle entry]. The Wiki stores contributed sections as unverified. Local verification uses the complete files with their sources.

+ #wiki("7ba9b4d9519f1dab871a")[Four critical deletions and ordered profiles]
+ #wiki("a894d5ea029eedfde75a")[Sampling simultaneous triple encounters]
+ #wiki("7fd0ceec636b7722b215")[Dense cells and the fourth moment]
+ #wiki("5d6a192a45d77a7aaf82")[Four affine cuts and the small envelope]
+ #wiki("f13c0eef30b1492a848a")[Concentration on families of controlled sets]
+ #wiki("1f000173597e67b79362")[Robust traces through one point]
+ #wiki("7874d7fc292e28939d79")[Detecting a polynomial relation on local pairs]

The script #lean("verify-sweep.py") verifies the source hashes and runs Lean on a fresh assembly with the original statement module. The 63 audited declarations in #lean("sweep-audit.log") depend only on propositional extensionality, classical choice and quotient soundness or subsets of these.

#tag[LEAN 4.33.1  ·  FORMAL CONJECTURES REVISION]
#v(2pt)
#lean("9097e2f90e66d2f6244209cb1c07f7120d17ec53")
