#set document(title:"Stability at high density in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[STABILITY AT HIGH DENSITY]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let gt="https://arxiv.org/pdf/1208.4714"
#let gtp(p,body)=web(gt+"#page="+str(p),body)
#format[Stability at high density in \ the inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Fix a bound on the number of marks on a line. If a sufficiently small constant fraction of the pairs of a planar set span ordinary lines, a linear number of marks lie on a single irreducible cubic. In fact the set is close to a finite group coset. The error is at most a constant times one plus the number of ordinary lines divided by the number of marks.
]
#fig(142pt,{
  for i in range(5) {
    seg(12pt,(26+21*i)*1pt,172pt,(26+21*i)*1pt,c:slate)
    seg((12+26*i)*1pt,26pt,(64+26*i)*1pt,110pt,c:slate)
    seg((64+26*i)*1pt,26pt,(12+26*i)*1pt,110pt,c:slate)
  }
  seg(12pt,68pt,172pt,68pt,c:accent,th:1.75pt)
  for i in range(5) {
    spot((38+26*i)*1pt,68pt,[],c:accent)
  }
  spot(90pt,68pt,[$v$],c:col,dx:1pt,dy:-21pt)
},[#labelt[From a row to the whole set.] A short interval around a crossing $v$ can provide evidence for one cubic. The cubic may vary from row to row, even from interval to interval. We count the evidence that survives a random sample.])
== The two main steps
First we prove an angular test at arbitrary positive density. It combines the square-root estimate for sampled cells with a count at the ends of rows. Next we verify the test at high density, once by a short argument using the work of Green and Tao and once by a finite count with an additive grid. Only the latter route to a linear cubic is used for the Lean verification.

The final step to a finite group coset uses two further results of Green and Tao. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
#pagebreak()
= 1. Quantitative statements
Let $A$ be a set of $n$ real planar marks. A line through exactly two of them is _ordinary_. Write $b_2$ for the number of ordinary lines. An ordered pair of distinct marks is _rich_ if there is another mark on its line. Thus the number of rich pairs is
$ P = n(n-1) - 2 b_2 . $
Throughout, $k>=3$ is an upper bound on the number of marks on any line. For smaller caps there are no rich pairs.

#theorem(1,[A linear cubic])[
There are constants $epsilon_k>0$ and $N_k$ such that if $n>=N_k$ and $b_2<=epsilon_k n^2$, at least $n/20$ marks lie on one irreducible real cubic of degree three.
]
Both constants can be chosen independently of $n$. In §6 we give one explicit choice. Thus the conclusion in Problem 69 holds throughout a fixed interval below density one. For the finitely many smaller sizes, use one point on a line and decrease the constant in that conclusion. The empty set causes no difficulty.

#theorem(2,[Stability])[
There is a constant $C_k$ such that for $K>=1$, $b_2<=K n$ and $n>=C_k K$, we have
$ abs(A triangle.stroked.t (H+x)) <= C_k K $
in the real projective plane. Here $H$ is a finite subgroup of the smooth real points of an elliptic or acnodal cubic, $x$ is a smooth real point of the same cubic and $3x in H$. We use an inflection point as origin and the triangle denotes symmetric difference.
]
For example, one can take $K=max(1,b_2/n)$. In the regime $b_2=o(n^2)$ this gives a uniform approximation with $o(n)$ errors, even when $K$ grows as an arbitrary sublinear function.
#pagebreak()
= 2. A local angular test
After an invertible shear suppose the first coordinates are distinct. To each $p=(a,b)$ associate the line of height $b-a u$ at time $u$. Its crossings occur at distinct slopes of the lines through $p$ and another mark, in increasing order. List each crossing just once, whatever its multiplicity. Call this the row of $p$.

Let $T$ consist of all ordered records $(p,q,z)$ of the three marks at a crossing of exactly three lines. We include all six orders. Any two entries in specified roles determine at most one record. Write $B$ for the largest number of marks on an irreducible real cubic of degree three.

#thm[
#labelt[Definition.] For positive integers $s,h$, count a record in $W(s,h)$ if some irreducible cubic of degree three contains its three marks and all marks at each of at least $s$ other triple crossings among the next $h$ positions in the row of $p$. Also count it if this holds looking backwards. A record counts only once.
]
All positions, including double crossings and crossings of multiplicity larger than three, consume space in the interval. No wrapping is needed.

#theorem(3,[Angular test])[
Let $r>=400$, $t>=1$ be integers and $4k<=m=t^12<=n$. With $s=r^8 t^6$ we have, for every $h>=1$,
$ abs(W(s,h))/2 <= 2 n B + 376/r n^2 + (1536h)/m n^2 . #eqn(1) $
]
For any fixed $alpha>0$, take $r$ sufficiently large in terms of $alpha$, and $t$ sufficiently large in terms of $k,r,alpha$. With $h=t^9$ the ratio $s/h$ is arbitrarily small. If $abs(W(s,h))>=alpha n^2$, then $B>=alpha n/8$. The cubic in this consequence need not be prescribed in the test.
#pagebreak()
= 3. Sampled cells
Select a uniform subset $U$ of $floor(n/m)$ lines. Add two permanent sentinels. At a given time sort the sampled lines by height with ties broken by a fixed secondary order. The profile of a sampled line records its comparisons with all sampled lines and sentinels.

A record is _visible_ if no sampled line passes through its crossing. Give a visible record the label of the two consecutive sampled lines bracketing the crossing, together with the profiles of both at that time. The _cell_ of the record consists of all visible records of that label. Its support is the union of their actual marks.

#lemma(4,[Three sampling estimates])[
With the parameters of Theorem 3 the following hold.
+ There are at most $24 n^2/m^2$ labels.
+ Each record is visible with cell support of size at most $16m$ with probability at least $1/2$.
+ Among such records count those whose three marks lie on some irreducible cubic of degree three containing at least $s$ marks in the support of their cell. The expected count is at most $2n B + 376 n^2/r$.
]
These are the estimates in §§3–5 and 11–12 of the companion _A square-root test for the inverse orchard problem_. The second uses a hit probability of at most $k/m$ and an expected conflict list of size at most $4m$. The third is the transfer estimate through coarser random samples, with a square-root threshold at the initial scale. Each cubic can be chosen separately.

The estimates apply to the six orders together. The count inside a set of $u$ marks is at most $u^2$ by the uniqueness given the first two roles. There is no requirement here that different roles use disjoint sets of marks. With simultaneous crossings, the same tie order must be used at every time.

#mapref("GreenSweep.codes_bound, half  ·  GreenGrowth.Layout.square_mean")
#pagebreak()
= 4. Charges at the ends of rows
#lemma(5,[Intervals on a line])[
Suppose two visible crossings in the row of $p$ have the same label. Every triple crossing of this row between them is visible and has this label.
]
The two boundary lines have constant profiles throughout the intervening times because each comparison changes at most once. Thus they remain adjacent. The line of $p$ is strictly between them at the two ends. By linearity it stays strictly between them on the whole interval. No sampled line can be at its height there. This includes the case of ties away from that height. #ending

== Proof of Theorem 3
Fix a sample. Among the records in $W(s,h)$ which are visible with support of size at most $16m$, consider those missed in the third part of Lemma 4. Assign such a record a direction witnessing membership in $W(s,h)$. Charge it to its label, first mark $p$ and direction.

For either direction, at most $h$ distinct crossings can be charged to the same data. Otherwise, order the charged crossings in that direction. There are at least $h$ further positions up to and including the last crossing, starting just after the first. All $s$ witnesses of the first are visible with the same label by Lemma 5. They contribute at least $s$ marks to this cell’s support on the witnessing cubic, since a line other than the line of $p$ meets it at most once. The first record would have been counted.

A label receiving charges uses at most $16m$ possible first marks. At each crossing there are two orders with the given first mark. Accounting for the two directions, the total number missed is at most
$ (24 n^2)/m^2 dot 16 m dot 2 dot 2h = (1536h)/m n^2 . $
Take expectations. By the second part of Lemma 4 the expected number considered before removing the locally rich records is at least $abs(W(s,h))/2$. Its third part bounds what we removed. This proves (1). #ending
#pagebreak()
= 5. Long runs from few ordinary lines
We first use the geometric work of #gtp(34)[Green and Tao, Lemma 5.2]. The construction in its proof supplies an important feature beyond the bare partition of marks.

#lemma(6,[Angular intervals])[
Let $L=k+11$, $D=2^20 L^3$ and $n>4 L k$. The rows can be partitioned into at most $D(b_2+n)$ nonempty intervals in total. Each interval is a single position or consists entirely of triple crossings whose incident marks all lie on a common irreducible real cubic of degree three.
]
There is no cover by $4L$ concurrent lines, since even allowing arbitrary lines gives at most $4L k$ marks. Apply the cited proof with $K=max(1,b_2/n)$. On a projective dual line it cuts out segments of consecutive good edges and leaves singleton vertices. Only the segment assertion is needed here. Each vertex of such a segment has degree six, and the original mark and every mark meeting the segment belong to one cubic, with at least $L$ marks on each component.

A line component is impossible by the cap. A curve of degree at most two with no line component cannot contain three distinct collinear marks. Thus we obtain the stated cubic. Equivalently, a proper real factorization in degree three would require a linear factor. Passing between the affine and projective descriptions preserves irreducibility here.

In the notation of #gtp(35)[Green and Tao, equations (5.1) and (5.2)], the sum of the numbers of segments and residual singleton positions is at most $2^19 L^3 K n$. One may also cut each cyclic order once to obtain the linear order used here, increasing the count by at most $n$. This proves the claimed bound. #ending

Only an absolute multiple depending on $k$ is needed. The short argument below does not depend on the precise exponent of $L$.
#pagebreak()
= 6. Proof of the linear bound
Take $r=2^15$, $t=(k+1) r^3$, $h=t^9$, $s=r^8 t^6$ and $m=t^12$. Then $s<=h$ and $4k<=m$. One choice for Theorem 1 is
$ epsilon_k = 1/(8 D k h), quad N_k = max(m,8 D k h,4 L k+1,4). $
Give each crossing in each row weight equal to its multiplicity minus one. The total is $n(n-1)$ because each other mark is encountered once.

Use the intervals of Lemma 6. Remove the last $h$ positions of each interval, or the whole interval if it is shorter. The weight lost is at most
$ k h D(b_2+n) <= n^2/4 . $
All surviving positions are triple crossings with at least $h$ further consecutive positions on a single cubic in their own row. Their total weight is at least $n^2/2$. Each gives the two records with the row mark first, exactly its weight. Distinct row positions give disjoint records. Consequently
$ abs(W(s,h)) >= n^2/2 . $
By (1),
$ (2 B)/n >= 1/4 - 376/r - 1536/t^3 > 1/10 . $
This proves Theorem 1. #ending

== Why a fixed gap is possible
The order of choices matters. A fixed row length $h$ suffices for the sampling test, however large $n$ becomes. We can therefore choose a single positive deficit $epsilon_k$ that leaves enough intervals of this length. Arguments that first seek a row of length growing with $n$ can require $b_2/n^2$ to tend to zero.
#pagebreak()
= 7. From one cubic to almost all marks
We prove Theorem 2 by contradiction along a sequence. If no such constant exists, take examples with $K>=1$, $b_2<=K n$, $n>=j K$ and symmetric difference greater than $j K$ from every permitted coset, for $j$ tending to infinity. Thus $n$ tends to infinity and $K=o(n)$. We suppress the sequence index.

Use Theorem 1 to choose an irreducible cubic $G$ carrying $u>=n/20$ marks. Put $v=n-u$.

#lemma(7,[Cross pairs])[
For each fixed $k$, uniformly in the choice of $G$,
$ u v <= 2 b_2 + o(n^2). $
]
Count ordered pairs starting on $G$ and ending outside it. A pair without any witness on its line accounts for one of the $2 b_2$ ordered pairs on ordinary lines. For each of the others choose any witness. These are distinct ordered triples, each touching $G$ and each missing at least one mark on $G$.

Apply the uniform removal theorem in the companion _Complete triples in the inverse orchard problem_. For a nonzero polynomial of bounded degree, all but $o(n^2)$ of the selected triples incident to its zero set lie wholly in an irreducible degree-three factor. For the irreducible cubic $G$ itself there is only one possible factor up to scaling, and no selected triple is wholly on it. #ending

#mapref("GreenRecords.selected_removal")
It follows that $v=o(n)$. This use of removal permits a positive fraction in the first step, with no numerical demand that the fraction be close to one. Any fixed positive constant in place of $1/20$ would suffice.
#pagebreak()
= 8. Proof of stability
Take the projective closure of $G$. Its irreducibility follows by homogenization, since there is no factor supported on the line at infinity. A geometrically reducible real cubic would also have a real line component, by conjugation.

Apply #gtp(51)[Green and Tao, Lemma 7.2] with $K'=K+v=o(n)$. Its hypotheses hold for large $n$. The curve is elliptic or acnodal. In its smooth locus there is a coset $S=H+x$, with $3x in H$, satisfying
$ e := abs(A triangle.stroked.t S) = O(K')=o(n). $
This first approximation does not yet have the required accuracy.

For each $p in A$ outside $G$, #gtp(55)[Green and Tao, Lemma 7.7] supplies at least $abs(S)/1000$ lines through $p$ meeting $S$ in exactly one point, since $abs(S)=n+o(n)$. Deleting all missing coset points and inserting the other extra points destroys at most $e$ of these lines as candidates for ordinary lines. Indeed, each changed point other than $p$ is on just one line through $p$. At least $n/2000$ candidates therefore survive for large $n$.

Each survivor contains $p$ and a mark of $A inter S$, so it is counted for only one exterior mark. It follows that
$ v n / 2000 <= b_2 <= K n . $
Now $K'<=2001 K$. Reapplying Lemma 7.2 gives symmetric difference $O(K)$ with an absolute implied constant. This contradicts the choice of sequence and proves Theorem 2. #ending

== Scope
The use of the group law and both cited results here is outside the Lean verification. The remaining sections give the alternative, elementary way to reach a linear cubic in Theorem 1.
#pagebreak()
= 9. An alternative proof with flags
We give a second proof of a linear bound in the setting of Theorem 1. Its constants will be weaker. It uses neither the angular interval decomposition in Lemma 6 nor a theorem forcing a whole triangular grid to lie on a cubic.

At a crossing $v$ of $r_v>=2$ lines put a _flag_ on each incident line pointing in each of the two directions of time. Let $D$ be the set of flags. Each pair of lines crosses once, so
$ abs(D)=sum_v 2r_v, quad sum_v r_(v) (r_v-1)=n(n-1) . $
In particular $n^2<=k abs(D)+n$.

#fig(140pt,{
  let x=88pt
  let y=71pt
  for (dx,dy) in ((65pt,41pt),(76pt,0pt),(65pt,-41pt)){
    seg(x - dx,y - dy,x + dx,y + dy,c:muted)
  }
  seg(x,y,x + 76pt,y,c:col,th:2pt)
  seg(x,y,x + 65pt,y - 41pt,c:accent,th:2pt)
  spot(x,y,[$v$],c:ink,dx:-2pt,dy:6pt)
  spot(x + 76pt,y,[$d$],c:col,dy:5pt)
  spot(x + 65pt,y - 41pt,[$R d$],dx:-10pt,dy:-19pt)
},[#labelt[Turning at a crossing.] Order the slopes from smallest to largest. Rotate a flag to the next slope without changing its direction of time. On wrapping to the first slope, reverse the direction of time.])
Call this rotation $R$. At a triple crossing $R^3$ reverses the flag on its line. For a flag pointing to a next crossing, $T$ moves there and points back along the same edge. If there is no next crossing, $T$ fixes the flag. At most $2n$ flags are unbounded in this sense. Both maps are permutations.

Following a bounded edge and then rotating gives $F=R T$, with the rightmost operation first. The next steps count failures of $F^3 d=d$ using only finite orders.
#mapref("Scene.pair_bound, count_flags, straight, twice")
#pagebreak()
= 10. Finding the first corner
For each flag $d$ at $v$ on a line $p$ let $L(d)$ consist of all lines below $v$, together with certain incident lines. For a flag pointing right include those of smaller slope than $p$. For a flag pointing left include those of slope at least that of $p$. This describes the lines below the region immediately to the right of the directed edge.

#lemma(8,[Invariance])[
If $d$ is bounded, $L(F d)=L(d)$.
]
The open edge has no crossing. A line through one endpoint lies below the open edge exactly when its slope places it below in the inward direction. Thus for any line other than $p$ the classifications for $d$ and $T d$ agree. A rotation changes membership just for the line of the rotated flag, including in the case of wrapping. It thereby restores the status of $p$. #ending

#mapref("Scene.no_between, constant_sign, lower_turn, invariant")
Call a flag a _start_ if it points right and its slope is not the least at its vertex. There are $sum_v (r_v-1)$ starts.

#lemma(9,[Uniqueness])[
Distinct starts have distinct lower sets.
]
At a start $d$ there is an incident line $q$ of smaller slope in $L(d)$, whereas $p$ is excluded. At any vertex of a flag with this same set, $q$ can be no higher than $p$. Their affine height difference forces the time to be at least that of $v$. Two starts with the same set therefore have the same time. Their heights then agree too, being between the equal heights of $p$ and $q$. The line of a start at this vertex is the incident line of least slope outside the lower set. This determines the flag. #ending

#mapref("Scene.starts_first, starts_unique, starts_size")
#pagebreak()
= 11. Counting exceptions
Discard starts for which one of $d,F d,F^2 d$ is unbounded, leaving a set $W$. At most $6n$ were discarded, since $F$ is a permutation. The three sets $W,F W,F^2 W$ are disjoint. Indeed a return to a start would be a return to the same start, by Lemmas 8 and 9. One step changes the line. A return in two steps would require two crossings sharing two distinct lines.

Write $w=abs(W)$ and $a=abs(D)-3w$. If $d in W$ and $F^3 d != d$, then $F^3 d$ lies outside all three sets. Membership in $W$ contradicts uniqueness. Membership in either other set contradicts disjointness by cancellation of $F$. Thus at most $a$ starts in $W$ fail the test. For a successful start all three flags pass, giving at most $4a$ failures overall.

At any vertex of multiplicity $r>=2$ we have
$ 2r + max(0,r-3)=3(r-1)+bold(1)_(r=2) . $
Summing and subtracting $3w$ gives
$ a + sum_v max(0,r_v-3) <= b_2 +18 n . $
Double vertices supply $4 b_2$ flags. For $r>=4$ we have $2r<=8(r-3)$.

#lemma(10,[Defects])[
A flag is defective if unbounded, incident to a vertex of multiplicity different from three, or failing the three-step test. There are at most
$ 12 b_2 + 146 n $
defective flags.
]
Indeed their number is at most $2n+4 b_2+4a+8 sum_v max(0,r_v-3)$, which gives the estimate. #ending

#mapref("Scene.strip_count, shortage, broken_size, reserve, defects")
#pagebreak()
= 12. A clean neighborhood
A flag is clean to radius $m$ if every word of length at most $m$ in $R,T$, applied to it, gives a nondefective flag. The number failing is at most
$ 3^m (12b_2+146n) . $
At each step we take the union of the previous failures and their inverse images under the two permutations.

Fix $h$ and put $m=12h+4$ and $D_h=146k dot 3^m+1$. Let $Q$ consist of the clean flags to this radius. By the lower bound in §9,
$ n^2 <= k abs(Q)+D_h (b_2+n) . $
Thus $n>=4D_h$ and $4D_h b_2<=n^2$ give $n^2<=2k abs(Q)$.

== Three translations
Locally, $R^6=T^2=(R T)^3=1$. Put
$ U=R^3 T, quad V=R T R^2, quad J=R^2 T R . $
These are permutations everywhere. At a flag clean to radius two,
$ U V = V U = J . $
For the first identity use $R T R T R y=T y$, obtained from the face identity at $T y$, with $y=R d$. Apply $R^2$ on the left. For the other order use the same identity with $y=d$. It gives $R^5 T d=T R T R d$ since $R^6$ fixes $T d$. Hence $R T R^5 T d=R^2 T R d$.

The operation $U$ advances along the current line to the next crossing, keeping its direction. In fact $T$ crosses an edge and reverses the direction and $R^3$ reverses it back at a triple crossing. The identities $R^2 V=U R^2$ and $R J=U R$ give the corresponding straight movements for the other two operations.
#mapref("Scene.faults_bound, abundant, AC, CA, A_tick")
#pagebreak()
= 13. Reading three lists of marks
For $d in Q$ put $d_(i j)=U^i V^j d$ for $0<=i<2h$, $0<=j<h$. Write $p(e)$ for the line of flag $e$, identified with its original mark.

Starting at $d_(i j)$ we can increase $i$ by applying $U$, increase $j$ by applying $V$, or increase both by applying $J$, whenever the resulting indices are in range. For the second assertion commute $V$ past each $U$ by §12. Each local identity is applied at the end of a word of length at most $4(i+j)$, with the extra four steps available. The third assertion follows by taking the two steps.

Define the lists
$ X_j=p(d_(0j)), quad Y_l=p(R d_(l 0)), quad Z_i=p(R^2 d_(i 0)). $
For $h <= i < 2h$, $0<=j<h$, straight movement in the three directions gives
$ (p(d_(i j)), p(R d_(i j)), p(R^2 d_(i j))) = (X_j,Y_(i-j),Z_i) . $
In particular the middle entry follows by $j$ diagonal steps from $(i-j,0)$.

Each list separately has distinct marks. Along $j=0$ the first line is fixed and its consecutive crossings have strictly monotone times. No other line can appear twice among their other lines. This proves distinctness for $Y$ and $Z$. Along $i=0$ the third line is fixed and we argue the same way for $X$.

Thus we have $h^2$ distinct ordered triples on at most $5h$ and at least $h$ marks. All are actual records, since each $d_(i j)$ is at a triple crossing. The proof permits coincidences of marks in different roles.
#mapref("Scene.grid_up, grid_diag, grid_entry, valid.count, valid.sites_bounds")
#pagebreak()
= 14. A cubic inside a patch
We apply a theorem from the companion _An extra equation in the inverse orchard problem_. We need only the following special case.

#lemma(11,[Additive labels])[
For each $k$ there are $B_0,N_0>=1$ with the following property. Take $w>=N_0$ marks obeying the line cap and at least $w^2/25$ ordered triples of distinct collinear marks. Suppose that on those records
$ f(x) + h'(z) = g(y) $
for three real-valued functions on the marks, with $f$ injective. Some irreducible real cubic of degree three carries all three marks of at least $w^2/B_0$ of those records.
]
This follows from the scalar label theorem there, since each fiber of an injective first label has size at most one. Neither of the other two labels needs to be injective. This earlier result uses the four-cycle and complete-record arguments. It assumes no positive answer to Problem 69.
#mapref("GreenLabels.scalar_labels  ·  GreenBlocks.bounded_small")

For $h>=N_0$ use the lists of §13 and give them the labels
$ f(X_j)=-j, quad g(Y_l)=l, quad h'(Z_i)=i . $
The labels are well-defined within each role and can differ between roles. Extend $f$ injectively to the other marks by distinct positive numbers. Then the equation holds on the entire rectangle. Lemma 11 supplies one cubic with at least $h^2/B_0$ complete records in it.

The curve may depend on the starting flag. We now show that a large number of crossings have rich traces of this kind along a line. No matching between the curves of different patches will be required.
#mapref("Scene.valid.rule, patch_cubic")
#pagebreak()
= 15. Counting patches with overlap
For a flag at a triple crossing take its ordered record from the flag and its first two rotations. Look at positions on its line at distance at most $h$ in either direction, including the original position. Call the flag _repeated_ if some true cubic through its record contains at least $s$ distinct third marks of complete records in this window. Here and below a true cubic is an irreducible real cubic of degree three. Only records in the direction orders just described are used.

Suppose $h>=N_0$ and $2 B_0 s<=h$. Within one patch take the cubic of §14. In each row with $j$ fixed, all $h$ positions are consecutive along the same line. At these positions the third marks $Z_i$ are distinct. If at least $s$ records in the row are carried by the cubic, all of these are repeated. The loss from the other rows in the patch is at most $h s$. This leaves at least
$ h^2/B_0-h s >= h^2/(2B_0) $
repeated positions in every patch.

Write $E$ for the set of repeated flags in the entire arrangement. For fixed $i,j$ the map $d arrow.r d_(i j)$ is injective, as a composition of permutations. Summing first over clean roots in $Q$ and then over positions yields
$ abs(Q) h^2/(2B_0) <= h^2 abs(E) . $
In particular under the hypotheses of §12,
$ n^2 <= C abs(E), quad C=4k B_0 . $
The independence of $C$ from the chosen patch size is crucial.

#mapref("Scene.valid.misses, double_count, from_patches, near_density")
A repeated flag uses both directions of the same row for its evidence. We give the minor modifications to the angular argument explicitly.
#pagebreak()
= 16. Sampling repeated flags
Use the table of directed records, retaining equal ordered triples only once. The sample estimates still apply. In fact any subset of the six orders works for them. Each record has at most two preimages as a flag, since the first mark and the crossing are specified, with only the direction left open.

For a sample, consider the repeated flags whose records are visible in cells with support of size at most $16m$. Count a flag as missed if its record does not satisfy the final local cubic test in Lemma 4. Group the missed flags by label and first mark.

#lemma(12,[End losses])[
Each such class contains at most $4h$ flags.
]
Take the least and greatest crossing positions of the class. If there is a class member at distance at least $h$ from both ends, its full window fits between them. By Lemma 5 every witnessing record there is visible with the same label. The $s$ distinct third marks are in the cell support and on the witnessing cubic. This contradicts the local test being missed. Thus the class occupies at most $2h$ positions with at most two flags each. #ending

There are at most $24 n^2/m^2$ labels and at most $16m$ first marks per label. This again gives a bound of $1536h n^2/m$ for all missed flags. Taking the mean over samples as in §4 and counting the multiplicity in the contribution of the local test yields
$ abs(E)/2 <= 2(2n B + 376 n^2/r) + (1536 h)/m n^2 . #eqn(2) $
Because the whole record table remains available, its locally rich records may be witnessed by nearby flags outside $E$.
#mapref("Scene.chart_ok, convex_cell, no_middle, per_line")
#pagebreak()
= 17. Closing the estimates
Choose $B_0$ and $N_0$ from Lemma 11, put $C=4k B_0$, and choose
$ r=16384 C, quad m=t^12, quad h=t^9, quad s=r^8 t^6 , $
where $t$ is sufficiently large in terms of these constants that $t>=r$, $h>=N_0$, $m>=4k$ and $2B_0 r^8<=t^3$. Thus $2B_0 s<=h$ and $r h<=m$. Take $n>=max(m,4D_h)$ and $4D_h b_2<=n^2$. All choices preceding $n$ depend only on $k$.

Suppose that every true cubic contains at most $n/(64 C)$ marks. From (2) we get
$ r abs(E)/2 <= 2(r dot 2n dot n/(64C)+376n^2)+1536n^2
  <= 3584 n^2 . $
On the other hand $n^2<=C abs(E)$ gives $r abs(E)/2>=8192 n^2$, a contradiction.

This proves a linear estimate entirely through finite incidence arguments and the earlier square-root and label tests. Although the fraction obtained here can be much smaller than $1/20$, Lemma 7 upgrades it to any fraction less than one at the price of reducing the admissible deficit.

== Uniform upgrade
Indeed suppose $u>=n/M$ and $a>=1$ is fixed. For sufficiently large $n$, at most $n^2/(2 M a)$ rich pairs cross from the cubic to its complement by the same removal argument. If the total deficit $n^2-P$ is at most $n^2/(2 M a)$, then $u(n-u)<=n^2/(M a)$. Hence at most $n/a$ marks lie outside the cubic. This step only requires the uniform removal theorem for degree three.
#pagebreak()
= 18. Verification and precise scope
The formal statement of the near-one result in #lean("HighDensity.lean") is
#boxnote[
#lean("GreenNear.Scene.green_69_near_one")

For each $k$ there are $epsilon in (0,1)$ and $c>0$ such that simultaneously for all $delta>=1-epsilon$ and all finite sets $A$ obeying the line cap, at least $delta n^2$ rich ordered pairs imply there is a subset of size at least $c n$ on a cubic in the sense of the original question.
]
The sharper large-set version #lean("GreenNear.Scene.stability") uses degree exactly three and an irreducible polynomial. Given any positive integer $L$, it gives a fixed $epsilon$ and a threshold $N$ so that for $n>=N$ the number of exceptions is strictly less than $n/L$.

The proof of these results follows §§9–17. The range of densities follows by making the allowed deficit depend on the constants of the proof. Neither the explicit choice in §6 nor the finite coset theorem is part of this verification. Every result used in the formal route, including the square-root cell bound, the scalar label theorem and the removal bound, is included in the hash-checked assembly.

== Four files in order
#lean("ArrangementFaces.lean") gives the defect count for an affine line arrangement, including unbounded flags.\
#lean("TriangularPatches.lean") constructs translation grids and applies the earlier label theorem.\
#lean("RowTraces.lean") counts patches with overlap and proves the row interval property.\
#lean("HighDensity.lean") proves the angular test for flags, the high-density result and the small-loss upgrade.

The finite cap and the interval restriction remain essential hypotheses of the proved statement. This leaves open the case of arbitrary fixed positive $delta$.
#pagebreak()
= References and dependencies
#labelt[Question.] B. Green, #web(green)[_100 open problems_], Problem 69, and its #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures statement].

#labelt[Ordinary lines.] B. Green and T. Tao, #web(gt)[_On sets defining few ordinary lines_]. The short proof uses the #gtp(35)[segments in the proof of Lemma 5.2]. The final passage to a coset uses #gtp(51)[Lemma 7.2] twice and #gtp(55)[Lemma 7.7] once. The geometric ideas of counting bad edges and seeking triangular grids in §§9–14 are closely related to their §§3–5.

#labelt[Sampling and curves.] The companion _A square-root test for the inverse orchard problem_ supplies the estimate on local cubic traces. The sampling construction is proved in _Local pairs in the inverse orchard problem_. See also #web("https://www.kenclarkson.org/rs2m/p.pdf")[Clarkson and Shor] on random sampling.

#labelt[Additive labels and removal.] Use #lean("GreenLabels.scalar_labels") in #lean("GroupLabels.lean") and #lean("GreenRecords.few_exits") in #lean("CubicPieces.lean"). These draw on many earlier contributions, including #web(webbase)[CongressionalInsights, Green R5.H3], the earlier #web(latinbase)[partial Latin argument] and the #web("https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1.H2.lean#L4-L358")[resultant proof of Bézout]. See the individual Lean files for source links and original credits.

== Local audits
After the earlier files through #lean("AlgebraicLabels.lean"), use the four files in §18 in order. The scripts #lean("verify-faces.py"), #lean("verify-patches.py"), #lean("verify-rows.py") and #lean("verify-dense.py") check the file hashes and rebuild the full prerequisite sequence for their respective extensions. The four audits cover 110, 60, 33 and 23 declarations and find only the standard axioms of propositional extensionality, classical choice and quotient soundness or subsets of these.

The Left To Solve Wiki records the #wiki("fc8b9dab41cacc33a695")[face bound], #wiki("834ef63f533f956d62a8")[patch theorem], #wiki("39bbeafe8e6223795199")[row traces], #wiki("7b89718d7783cf432674")[angular test] and #wiki("f580a09babf5bfcd7d71")[high-density result] as unverified contributions. The local Lean replay covers the assembled source.

#tag[LEAN 4.33.1  ·  FORMAL CONJECTURES REVISION]
#v(2pt)
#lean("9097e2f90e66d2f6244209cb1c07f7120d17ec53")
