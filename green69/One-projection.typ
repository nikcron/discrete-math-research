#set document(title:"One arithmetic projection in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ONE ARITHMETIC PROJECTION]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let fei="https://arxiv.org/pdf/2611.38354v1#page=5"
#let arithmetic="https://aixiv.online/abs/2612.02027"
#let pw(s)=text(size:27.3pt,weight:"bold",font:"Libertinus Serif",s)
#pw[One arithmetic projection in \ the inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Suppose $n$ points in the real plane have at most $k$ on a line. Their first coordinates lie in a single arithmetic progression of length $O(n)$. Their second coordinates are arbitrary real numbers.

If there are at least $delta n^2$ ordered collinear triples, then one graph
$ y=a x^3+b x^2+c x+d, quad a!=0, $
contains all three marks of $Omega_(k,delta)(n^2)$ of those triples, for sufficiently large $n$. The triples may be selected in advance.
]
#fig(150pt,{
  for i in range(10){
    let x = 9pt+18pt*i
    seg(x,5pt,x,136pt,c:slate)
    seg(x,136pt,x,141pt,c:muted)
  }
  seg(6pt,136pt,175pt,136pt,c:ink)
  for (j,h) in ((0,42),(1,82),(2,6),(3,122),(4,110),(5,30),(6,108),(7,49),(8,76),(9,59)){
    spot(9pt+18pt*j,h*1pt,[],c:ink)
  }
  seg(27pt,82pt,135pt,49pt,c:accent,th:1.75pt)
  for (j,h) in ((1,82),(7,49)){
    spot(9pt+18pt*j,h*1pt,[],c:accent)
  }
  spot(81pt,65.5pt,[],c:accent)
},[#labelt[Only the columns are prescribed.] Knowing the three column indices makes collinearity a linear equation in the unknown heights. We will replace the heights by short rational numbers while preserving enough of these equations and the eventual cubic conclusion.])

The proof allows the progression length to exceed $n$ by a stretched exponential in $log n$. It combines a short rational realization, a determinant argument inside residue classes and a classification of affine matches between two algebraic curves.
#pagebreak()
= 1. Statement
A mark is a point in the real plane. Throughout, $k>=1$ is fixed, and a set has cap $k$ if each line contains at most $k$ marks. A record is an ordered triple of distinct collinear marks. We count a set of records without repetitions. All logarithms are natural unless a base is displayed.

#theorem(1,[One arithmetic projection])[
There is a constant $a_0=a_0 (k)>0$ with the following property. Let $A$ be a set of $n$ marks with cap $k$ whose first coordinates belong to a real arithmetic progression of length
$ N <= n exp(a_0 (log n)^(1/4)). #eqn(1) $
For every $delta>0$ there exist $c>0$ and $n_0$, depending only on $k,delta$, such that the following holds for $n>=n_0$. If $T$ is any set of at least $delta n^2$ records of $A$, some real polynomial $f$ of degree exactly three has
$ abs(T["graph"(f)]) >= c n^2, #eqn(2) $
where the brackets restrict all three marks to the indicated set.
]
The same result with $1/5$ in (1) follows using only the direct additive-energy argument in our earlier work. The $1/4$ uses #web(fei)[Yumou Fei, Corollary 1.9]. Both variants are written proofs.

== Consequences
The conclusion implies a linear number of marks on the graph, since each ordered pair extends to at most $k$ records. In the converse direction, any rich ordered pair admits a choice of one third mark. Thus (1) suffices for #web(green)[Green’s Problem 69].

One can first make an invertible affine change of coordinates, or a projective change leaving the marks finite. In the latter case the inverse image of the graph is a projective cubic in the original plane. A nonzero homogeneous cubic dehomogenizes to a nonzero polynomial of degree at most three. No bound on heights of the original marks is assumed.
#pagebreak()
= 2. Scope and proof strategy
If the second coordinates are arbitrary, a polynomial interpolating them on distinct columns can have degree nearly $n$. This matters when comparing with the result of #web(arithmetic)[Yi Yu] for polynomial graphs over arithmetic progressions. That work gives an explicit bound in terms of the degree and progression length. Here we retain a fixed line cap and dispense with the degree condition on the input. We use no theorem about the distribution of values of an interpolating polynomial.

== The main steps
+ Keep a dense family using only one mark per column. Prove that $O(log n)$ seed ordinates generate all the others by rational linear relations of small height.
+ Solve the remaining linear system at the seeds and specialize to rationals. A finite list of determinants prevents unwanted cubic graphs from appearing.
+ Clear the primes shared by too many denominators. Rescale each homogeneous lift by the remaining large-prime part of its own denominator. Either the coefficients on a triple become short or some pair is congruent in both coordinates modulo a large integer.
+ A determinant in each residue class shows that nearly every such pair has both ends on a union of curves of total degree $n^(o(1))$. One must allow one end of the pair to belong to a highly populated curve before this argument starts.
+ Through a fixed pivot, eliminate the ordinates of the two ends. A lattice estimate shows that many of the index pairs obey affine equations. Classifying these matches forces cubic graphs.

#boxnote[
The distinction between two marks and three is useful. The congruence argument will supply just two marks of a record on a union of algebraic curves. Its third mark may initially be arbitrary.
]
We use the additive-energy estimate and a lattice curve count from _Arithmetic height in the inverse orchard problem_. The induction on prime factors adapts _Arithmetic height without exponent loss_. We give the modified proof in detail.
#pagebreak()
= 3. Taking a dense core
Normalize the progression by an affine change in the first coordinate, so that the columns are indexed by integers in $[0,N)$. A zero step would put all marks on a single line and is immaterial for $n>k$. The degree of a cubic graph is unchanged when we undo this normalization.

There are at most $k^2 n$ vertical records. Keep one record per remaining carrier line. This loses at most a factor $k^3$, and no two retained records now share a pair of marks. All three columns on a retained record are distinct. Choose one mark independently and uniformly in each nonempty column. Each retained record survives with probability at least $k^(-3)$, so there is a choice retaining at least $delta n^2/(2k^6)$ records for large $n$.

Erase a mark of current degree below $tau n$ and all its incident records, and continue until no such mark remains. Here $tau=delta/(4k^6)$, and the degree counts records containing the mark, irrespective of role. The total loss is at most $tau n^2$. We obtain a set $S$ of size $s<=n$ and a family $E$ of at least $tau n^2$ records such that
#boxnote[
+ Each mark has degree at least $tau n$.
+ Each pair belongs to at most one record.
+ The first coordinates of the marks are distinct integers below $N$ and at least zero.
]
In particular $s>=sqrt(tau) n$. We keep $n$ for the original size, including in all asymptotic estimates. The constants in these estimates may depend on $k$ and $delta$ unless indicated otherwise.

Write the marks as $(x_i,y_i)$ for $i in S$, identifying a mark with its index. An edge will mean the three indices of a record, ignoring the order just for the incidence arguments. We retain the original order when counting records in (2).
#pagebreak()
= 4. Generating the ordinates
Any two ordinates on an edge determine the third. For example
$ (x_i-x_j)y_l=(x_l-x_j)y_i+(x_i-x_l)y_j . #eqn(3) $
All three integer coefficients are nonzero and of magnitude at most $N$.

#lemma(2,[Seed ordinates])[
There is a list of $O_tau (log n)$ indices from which one can express every ordinate by (3). Each expression is a rational linear form with a common denominator for its coefficients. The numerator and denominator bit lengths are $O_tau ((log n)^2)$.
]
The common denominator here is for a *single* expression. Different expressions may use different denominators.

#labelt[Proof.] Let $C$ be the set already generated and $V=S without C$. We allow two operations.
+ Add one new seed $a$ and simultaneously adjoin the third vertex of every edge containing $a$ and a member of $C$.
+ In one round, adjoin every vertex determined by two members of $C$.
We also allow taking just a subset of the new vertices in either operation. The first operation costs one extra factor of at most $2N$ in the maximum of absolute numerators and positive denominators. Indeed, one input of (3) is a new seed, requiring no denominator. The second operation sends that maximum $H$ to at most $2N H^2$ by using the product of the two prior denominators before division.

We will need only a bounded number of operations of the second kind. Using it at every round of a logarithmic construction would not give the asserted bound.

If $0<abs(V)<tau n/2$, every vertex of $V$ is on an edge whose other two vertices are in $C$. At most $abs(V)-1$ of its incident edges can contain another vertex of $V$. Finish with one operation of the second kind.
#pagebreak()
== Adding a positive fraction
It remains to consider $abs(V)>=tau n/2$. At least $tau^2 n^2/6$ edges meet $V$, by the minimum degree. Put $eta=tau^2/18$. At least $eta n^2$ edges have the same number of vertices in $V$, either one, two or three.

*One.* One operation of the second kind adds at least $eta n$ vertices, as a vertex can occur in at most $n$ edges.

*Two.* Some $a in V$ occurs in at least $eta n$ such edges. Add it as a seed. The other vertices in $V$ on those edges are distinct, by pair uniqueness, and are all added.

*Three.* Prune the induced family on $V$ until the remaining nonempty set $W$ has minimum internal degree at least $eta n/2$. The loss is at most $eta n^2/2$. Start a fresh set $B subset.eq W$ with one new seed. While $abs(B)<eta n/4$, every $i in B$ has at least $eta n/4$ internal edges of $W$ whose other vertices are outside $B$. Thus some $a in W without B$ occurs in at least $eta abs(B)/4$ such edges, with distinct third vertices in $W without B$. Add $a$ as a seed and those third vertices to $B$.

The growth factor is at least $1+eta/4$, so this costs $O_tau (log n)$ seeds. These steps use just the first operation. The entire batch belongs to the original $V$, so it adds at least $eta n/4$ previously ungenerated vertices.

Each of the three procedures gains at least $eta n/4$ marks. Hence only $O_tau (1)$ batches are required. Starting at $H=1$, the two bounds in the preceding section now give
$ log (2H) = O_tau (log n dot log(2N)) = O_tau ((log n)^2) . $
This proves Lemma 2. #ending

#pagebreak()
= 5. A small rational drawing
We need the rational system to remember more than the chosen edges.

#lemma(3,[Specialization])[
Keeping the same $x_i$, one can choose rational ordinates $z_i$ of bit length $O_tau ((log n)^3)$ with the following properties.
+ All the selected edges remain collinear. Every originally noncollinear triple remains noncollinear.
+ If any subset lies on a graph of degree at most three in the new drawing, it does so in the original drawing.
]
Here and below the bit length of a rational number bounds the lengths of its reduced numerator and positive denominator.

#labelt[Proof.] Write $r$ for the number of seeds in Lemma 2 and $u$ for the vector of their values. Substitute the resulting linear forms into (3) for every edge, including those not used in generating points. Clear the denominators of just the three forms in each equation. This gives a homogeneous integer system on $r$ variables, of entry bit length $O_tau ((log n)^2)$. The original seed vector is one real solution.

Choose independent rows spanning its row space and the same number of independent columns in those rows. This gives a square nonsingular submatrix. By Cramer’s rule the real kernel has an integer basis over the reals with entry bit length
$ O_tau (r (log n)^2+r log(2r)) = O_tau ((log n)^3) . $
Indeed for each free coordinate take the determinant in that coordinate, zeros in the other free coordinates and the signed replacement determinants in the pivot positions. The empty determinant is one. The factorial bound on a determinant proves the estimate.

As $u$ varies in this solution space, every generated ordinate is a linear form in the new basis parameters. We now specify the conditions to preserve in choosing small integers for those parameters.
#pagebreak()
== Preserving nonvanishing
For each triple that was noncollinear retain the nonzero determinant of its three rows
$ (1,x_i,y_i) . $
For each five marks retain any nonzero determinant of the five rows
$ (1,x_i,x_i^2,x_i^3,y_i) . #eqn(4) $
In both cases the requirement concerns the same determinant with the last column replaced by the generated ordinates. Each such determinant is linear in the basis parameters and nonzero as a form, since the original drawing is a solution.

There are fewer than $2n^5$ forms. On an integer box with $2n^5+1$ choices per coordinate, each nonzero form vanishes on at most the reciprocal of this number as a fraction of the box. Fix all coordinates except one with a nonzero coefficient to see this. Some choice avoids all forbidden zeros. It gives rational ordinates $z_i$ with the asserted size bound, since the seed values are integers of bit length $O_tau ((log n)^3)$.

#boxnote[
If a subset of at least five marks now lies on a polynomial graph of degree at most three, all its determinants (4) vanish in the new drawing. They must have vanished in the original drawing too. Its first four columns have rank four by the distinct abscissae, so the original ordinates are also evaluations of a polynomial of degree at most three.
]
For at most four marks this follows from ordinary interpolation. The preservation of noncollinear triples also preserves the cap for $k>=2$. Smaller caps cannot occur in a nonempty family of records. This proves Lemma 3. #ending

In fact we could require the same determinants for every original collinearity as additional equations in the linear system. The argument needs just the selected edges. Nothing requires the original real ordinates to be algebraic.
#pagebreak()
= 6. Parameters and additive energy
Put $l=log n$. Use either $theta=1/5$ or $theta=1/4$. We will use the additive-energy bound
$ E(P)<=s^3 exp(-c_k (log s)^theta) #eqn(5) $
for any sufficiently large set $P$ of $s$ real planar marks of cap $k$. Here $E(P)$ counts ordered solutions to $a-b=c-d$. See §§5–8 of the companion _Arithmetic height in the inverse orchard problem_. Its direct proof gives $1/5$. Its use of #web(fei)[Fei, Corollary 1.9] gives $1/4$.

Choose $b>0$ depending only on $k,theta$, so small that
$ 6144 b < c_k/8 . $
The parameters throughout the sieve will be
$ J=floor(b l^theta / log 2), quad U=2^J, quad Q=U^2048, $
$ L=ceil(l^20), quad W=(2L)^1024. #eqn(6) $
All estimates are for sufficiently large $n$. Thus $L>=2^1024$, $L<U$, $log U>=b l^theta/2$, and $U^C=n^(o(1))$ for every fixed $C$. Also $n/U^C$ tends to infinity for every fixed $C$.

We may and do take the constant $a_0$ in (1), with $1/4$ replaced by $theta$ as appropriate, so small that
$ N <= n U^gamma, quad gamma = 1/10000 . #eqn(7) $
For example $a_0=gamma b/2$ suffices. The small exponent $gamma$ pays for the length of the interval when we bound divisibility of differences in the first coordinate. Its choice is independent of the selected density $delta$.
#pagebreak()
= 7. Separating denominators
Write $z_i$ for the rational ordinates from Lemma 3. Call a prime $p>W$ frequent if it divides more than $n/l^8$ of their reduced denominators. Each denominator has $O_tau (l^3)$ distinct prime divisors, so there are at most $O_tau (l^11)$ frequent primes.

Multiply every ordinate by the product, over frequent primes, of the largest power of that prime dividing one of the denominators. This is a common vertical scaling. Write the new rational ordinates as
$ w_i=r_i/s_i, quad s_i>0, quad gcd(r_i,s_i)=1. $
The numerator and denominator bit lengths are $O_tau (l^14)$, and each denominator still has only $O_tau (l^3)$ distinct prime divisors. No frequent prime remains in a denominator. The cap, chosen records and conclusion of Lemma 3 are unchanged.

== The scale at each mark
Let $D_i$ be the entire part of $s_i$ supported on primes greater than $W$, including their full multiplicities. Denote the number of these denominators divisible by a particular $p$ by $m_p$. Then
$ sum_(p>W) m_p^2 <= n/l^8 sum_(p>W) m_p
  = O_tau (n^2/l^5). $
This bounds the number of pairs with a common prime in their $D_i$. Each pair belongs to at most one edge. We can discard $o(n^2)$ edges and assume, on each remaining edge, that $D_i,D_j,D_t$ are pairwise coprime.

#boxnote[
Clearing every denominator globally could make the ordinates too large for the determinant estimate. From here on, the remaining prime factors above $W$ will be taken out one mark at a time, by rescaling its homogeneous representative.
]
#pagebreak()
= 8. Divisibility after changing the lifts
Let $X_i=(x_i,w_i,1)$. For an edge with indices $i,j,t$ in cyclic order define
$ A_i=(x_j-x_t)/h, quad
 h=gcd(abs(x_j-x_t),abs(x_t-x_i),abs(x_i-x_j)), $
and similarly for $A_j,A_t$. They are nonzero integers with sum zero, and coprime taken together. In fact any two are coprime. Equation (3) gives
$ A_i X_i+A_j X_j+A_t X_t=0 . $
#lemma(4,[Removing the large denominator factors])[
On each remaining edge $D_i$ divides $A_i$, and similarly for the other marks. Set $B_i=A_i/D_i$. If $p>W$ is prime and $p^e$ divides $B_i$ with $e>=1$, then $p$ divides neither $s_j$ nor $s_t$, and
$ x_j equiv x_t mod p^e, quad w_j equiv w_t mod p^e. #eqn(8) $
For a rational with denominator a unit, its residue has the usual meaning.
]
#labelt[Proof.] At a prime dividing $D_i$, the other two ordinates have denominators prime to $p$. Hence $A_i w_i$ is integral at $p$ by the equation of second coordinates. Thus $D_i divides A_i$.

Now take $p^e divides B_i$. Then $A_j,A_t$ are units since $p divides A_i$. By the first part the same holds for $s_j,s_t$. The term $A_i w_i=B_i (D_i w_i)$ vanishes modulo $p^e$, as does $A_i x_i$. Since $A_j+A_t equiv 0 mod p^e$, reduction of the two equations proves (8). #ending

The factors $D_i$ depend only on a mark, even though its coefficient $A_i$ changes from edge to edge. Thus we can use all equations
$ B_i (D_i X_i)+B_j (D_j X_j)+B_t (D_t X_t)=0 $
on one set of lifts.
#pagebreak()
= 9. Paying for the short equations
Project the finite set of lifts $D_i X_i$ linearly to a single planar set $P$ of size $s$ with cap $k$. To justify this, use
$ (a,b,c) arrow.r (a+u c,b+v c) $
for generic $u,v$. A projected double area on three lifts is affine in $u,v$, and identically zero only when all minors of the two difference vectors vanish. Avoid the finitely many proper zero sets of these affine forms, using all triples of lifts and all pairs together with the origin. Distinct lifts are linearly independent in pairs. Thus the projection is injective, and every projected collinear triple comes from three linearly dependent lifts, hence from three collinear marks. This gives the cap.

For fixed nonzero real $a,b,c$, the number of solutions of
$ a X+b Y+c Z=0, quad X,Y,Z in P, $
is at most $sqrt(s E(P))$. Indeed, let $r(v)$ count ordered differences equal to $v$. Cauchy–Schwarz over $Z$ gives an upper bound on the square of the count of
$ s sum_v r(v) r(-a/b v) <= s E(P). $
The last step is another Cauchy–Schwarz inequality.

#boxnote[
The number of edges on which all three $abs(B_i)$ are at most $Q$ is at most
$ (2Q+1)^3 sqrt(s E(P)) = o(n^2). #eqn(9) $
]
In fact $s>=sqrt(tau)n$ implies $log s>=l/2$ for large $n$. Estimate (5) gives a saving in the exponential of at least $c_k l^theta/4$. The cost from $Q^3$ is at most $6144b l^theta$ in that exponent, by (6). Discard these edges. On each remaining edge choose a mark $i$ with $abs(B_i)>Q$, and call it the pivot. Its two partners will be called the ends.
#pagebreak()
= 10. Large congruence moduli
For distinct ends $j,t$ define the positive integer
$ g(j,t)= product_(p>W) p^(e_p), $
where $e_p$ is the greatest $e>=1$ for which $p$ divides neither denominator and (8) holds. Take $e_p=0$ when there is no such $e$. The product is finite and divides $abs(x_j-x_t)<N$.

#lemma(5,[Large common divisibility])[
Except for $o(n^2)$ further edges, the chosen ends satisfy $g(j,t)>=U^1024$.
]
#labelt[Proof.] The part of $abs(B_i)$ composed of primes greater than $W$ divides $g(j,t)$ by Lemma 4. The complementary part divides the largest $W$-smooth divisor of $abs(x_j-x_t)$, since $D_i B_i=A_i$. Their product exceeds $U^2048$.

For any $d>=1$, at most $2 n N/d$ ordered distinct pairs of abscissae are congruent modulo $d$. No such pair exists for $d>=N$. By the elementary divisor moment, the number of ordered pairs whose difference has a smooth divisor at least $U^1024$ is at most
$ 2 n N exp(8 w e^w-1024 eta log U),
  quad eta=theta/81920, quad w=eta log W. #eqn(10) $
For convenience, multiply the factors $1+(p^eta-1)/(p-p^eta)$ for $p<=W$ to bound the moment of the smooth part divided by $2 n N$. This follows by summing the multiplicative weights $p^(e eta)-p^((e-1)eta)$ over prime powers in the divisor sum. The logarithm of the product is at most $8 w e^w$, since $p^eta<=3p/4$, $p^eta-1<=eta e^w log p$ and $sum_(p<=W) log(p)/p<=2 log W$ by the factorial bound in §8 of _Arithmetic height without exponent loss_.
#pagebreak()
Now $e^w=O(l^(theta/4))$, so $w e^w=o(log U)$. Also $1024 eta=theta/80>gamma$. Consequently (7) makes (10) equal to $o(n^2)$. No pair is used on two edges, which proves the lemma. #ending

== Residue classes
Only moduli $d$ supported on primes greater than $W$ will be used. Declare two different indices equivalent modulo $d$ if $d divides g(j,t)$, and each index equivalent to itself. For $d=1$ all indices agree. For $d>1$ an index whose denominator has a common prime with $d$ is a singleton. All others are grouped by their two residues. This proves transitivity and shows that any class $C$ satisfies
$ abs(C)<=N/d+1. $
If $abs(C)>=2$, then $d<N$, and
$ d abs(C) <= D, quad D=2N. #eqn(11) $
All statements about equivalence also hold in a subset. Each distinct pair belongs to a common class for at most $L$ distinct primes since $g(j,t)<N$ and $L>=log_2 N$ for large $n$.

#boxnote[
A large value of $g$ can come from products of primes well below $U$. The next steps handle all the intermediate factors while allowing one end to be on a curve that already contains many marks. This is the reason for distinguishing the two ends of a pair.
]
#pagebreak()
= 11. Covering the algebraic part
Use the rational drawing $P_i=(x_i,w_i)$. While a nonzero polynomial of total degree at most $U^200$ vanishes on at least $n/U^1500$ of the remaining marks, remove all those zeros and keep the polynomial. Work over the reals. Write $R$ for the final set of indices still present. There are at most $U^1500$ polynomials, whose product $F$ has degree at most $U^1700=n^(o(1))$. An empty product is one.

Thus every point outside $R$ lies on $F=0$. Every nonzero polynomial of degree at most $U^200$ vanishes on fewer than $n/U^1500$ points of $R$. These two properties suffice. We never need a height estimate for $F$.

#theorem(6,[Pairs touching the remainder])[
The number of ordered distinct pairs $(x,y)$ of indices of $S$ with $x in R$ and $g(x,y)>=U^1024$ is $o(n^2)$.
]
The roles can be reversed by symmetry. Thus, by Lemma 5, all but $o(n^2)$ of the edges left after (9) have *both* ends on $F=0$. Their pivots need not be on the curve.

== Notation for the proof
Work in any $B subset.eq S$ and set $s_B=abs(B)$ and $r_B=abs(B inter R)$. For short displays in §§12–15 only, write $s=s_B$ and $r=r_B$. Within any class $C$ under consideration, $s_C$ and $r_C$ have the analogous meanings. We count pairs directed from the $r$ marks to the $s$ marks. The distinction matters when the proportion of marks in $R$ changes from one class to the next.

The first component of a point continues to be written $x_i$, even where $x$ by itself denotes an index.
#pagebreak()
= 12. Sampling with one restricted end
Fix an even integer $v$ with $L<=v<=U$ and suppose
$ r>=D/U^1026. #eqn(12) $
Consider a selection of ordered distinct pairs from $(B inter R) times B$. Give each selected pair a single prime label $p>W$ dividing its content $g$.

#lemma(7,[Small partner lists])[
Suppose for each label $p$ every possible first mark has at most $s/v^200$ partners and every possible second mark has at most $r/v^200$ partners. The number of selected pairs is at most
$ r s/v^16 . #eqn(13) $
]
The statement permits any further restrictions on the selected pairs. Each label only needs to divide the content. We do not require uniform distribution across residue classes.

== A local polynomial with short coefficients
Greedily remove from $B$ zeros of nonzero polynomials of degree at most $2v^20$ whenever they cover at least $s/v^80$ remaining marks. We can take each polynomial integral with coefficient bit length at most $v^63$. Indeed, evaluation on its prescribed marks gives a rational matrix with $O(v^40)$ columns. Clear denominators row by row using $s_i^(2v^20)$, with $s_i$ as in §7. Now each entry has bit length $O_tau (v^20 l^14)$. Since the real matrix has a nonzero kernel, using independent rows and Cramer’s rule as in §5 gives a nonzero integer vector with bit length
$ O_tau (v^40 (v^20 l^14+log v)) <= v^63. $
Replacing a polynomial by this one may remove additional marks. We remove all its current zeros. There are at most $v^80$ steps.

Take $G$ to be the product of these integer polynomials, again allowing one. The degree is at most $2v^100<=v^102$.
#pagebreak()
== Pairs meeting this local polynomial
Every mark in $R$ on $G=0$ belongs to the exceptional set in §11 for a polynomial of degree at most $U^200$. Thus
$ abs(B inter R inter setof(G=0)) < n/U^1500 <= C_tau r/U^474 <= r/v^400 . $
For the middle inequality use (12) and $N>=sqrt(tau)n$. Pairs whose first end is on $G=0$ therefore cost at most $r s/v^400$.

Fix a first mark $P_i$ outside $G=0$. The nonzero integer
$ s_i^(deg G) G(P_i) $
has bit length at most $v^150$. In fact each of the at most $v^80$ factors has evaluation, after clearing denominators with its own degree, of bit length $O_tau (v^63+v^20 l^14+log v)$. The degrees add.

If the partner is on $G=0$, the assigned prime $p$ divides that integer. Both denominators are prime to $p$, and the two pairs of residues agree. Thus this first mark sees at most $v^150$ possible prime labels on these pairs. The partner bound costs at most $v^150 s/v^200$ per first mark, giving a total of at most $r s/v^50$.

#boxnote[
The short polynomial $G$ is chosen *after* restricting to $B$ and choosing $v$. Its complexity is controlled by $v$ alone. The global polynomial $F$ can have degree much larger than any fixed power of $v$ at the first prime intervals.
]

Write $Y$ for the remaining marks outside $G=0$ in $B$, and put $r'=abs(Y inter R)$, $s'=abs(Y)$. We have $r'>=r/2$. If $s'<=s/v^18$, all pairs with both ends in $Y$ cost at most $r s/v^18$. Otherwise use the following determinant.
#pagebreak()
== Independent samples of two kinds
Take $h=v^20$, $m=h^2=v^40$. Draw $m/2$ marks from $Y inter R$ and $m/2$ from $Y$, independently, uniformly and with replacement in each case. Use the square matrix with rows
$ (s_i^h x_i^a w_i^b)_(0<=a,b<h) . $
All entries are integers. The bit lengths are $O_tau (h l^14)$. Thus a nonzero determinant has at most $O_tau (m h l^14)$ distinct prime divisors by the elementary factorial bound. Every prime label seen between the two halves divides the determinant. The corresponding two rows are proportional modulo that prime.

A singular sample has a row in the span of the other rows. Condition on those others. A proper linear hyperplane of rows is given by a nonzero polynomial in the coordinates of degree below $2h$, since the monomials have distinct exponent pairs. For a first-half row the conditional probability of landing in that hyperplane is at most
$ n/(U^1500 r') <= 2 v^(-400) $
for large $n$, by the global property of $R$. For a second-half row it is at most $s/(v^80 s') <= v^(-62)$ by the local stopping rule. After summing over rows, the probability of singularity is at most $3 v^(-22)$.

== Repeated prime labels
Compare two different ordered pairs of positions from first half to second half. Reveal the marks of the first pair and the label, if any. At least one position of the second pair is fresh. Reveal the other mark if needed. If the fresh one is in the first half, the probability of repeating the label is at most $r/(v^200 r')<=2 v^(-200)$. In the second half it is at most $s/(v^200 s')<=v^(-182)$. Summing over at most $m^4$ comparisons costs at most $2 v^(-22)$.
#pagebreak()
If $I$ selected pairs have both ends off $G=0$, the expected number of selected cross pairs of positions is
$ m^2/4 dot I/(r' s'). $
Off the two exceptional events each such position pair gives a distinct prime divisor of the nonzero determinant. On the exceptional events we bound their number by $m^2$. Therefore
$ I/(r' s') lt.double_tau (h l^14)/m + v^(-22)
  lt.double_tau v^(-19), $
since $v>=L>=l^20$. In combination with the pairs meeting $G=0$, this gives (13) for large enough $n$. #ending

#fig(146pt,{
  place(top+left,dx:5pt,dy:8pt,rect(width:174pt,height:126pt,radius:8pt,stroke:0.6pt+muted))
  place(top+left,dx:14pt,dy:24pt,rect(width:65pt,height:96pt,radius:7pt,fill:soft,stroke:0.8pt+accent))
  place(top+left,dx:21pt,dy:29pt,text(fill:accent,size:11pt,[$Y inter R$]))
  place(top+left,dx:142pt,dy:21pt,text(fill:ink,size:11pt,[$Y$]))
  for (x,y) in ((25pt,56pt),(57pt,59pt),(30pt,93pt),(66pt,107pt)){
    spot(x,y,[],c:accent)
  }
  for (x,y) in ((100pt,39pt),(167pt,86pt),(123pt,99pt),(92pt,110pt),(129pt,67pt),(51pt,81pt)){
    spot(x,y,[],c:col)
  }
  seg(30pt,93pt,123pt,99pt,c:blue,th:1.55pt)
  seg(30pt,93pt,129pt,67pt,c:blue,dash:true)
},[#labelt[Two populations.] The first half samples the smaller set. The second may also land in the smaller set. Two different position pairs always leave a fresh position, even though the same mark may be drawn more than once.])

The estimate is proportional to $r s$. Using $s^2$ in its place could lose arbitrarily large factors when passing down a sequence of nested residue classes. The next step uses this proportionality to control the sum of the costs of the refined classes.
#pagebreak()
= 13. Refining a class
Assume (12), and suppose all marks of $B$ agree modulo $d$. Use the intervals
$ v^1024 <= p < (2v)^1024, quad v=2^i, quad 0<=i<J, quad v>=L. #eqn(14) $
Use only primes greater than $W$. Every prime between $W$ and $U^1024$, endpoints excluded, is present. The cutoff at $W$ also ensures that nonintegral marks are handled by the singleton convention of §10.

For each prime of one such interval, take the classes $C$ in $B$ modulo $d p$ with $s_C>=2$ and $r_C>=1$. Write $cal(C)$ for the resulting collection, counting the same class separately if different primes give it.

#lemma(8,[Weighted cost of an interval])[
$ sum_(C in cal(C)) s_C sqrt(r_C) <= 2 v^506 s sqrt(r) . #eqn(15) $
]
#labelt[Proof.] For a fixed prime the classes are disjoint. Since $2^1024<=L<=v$, there are at most $v^1025$ primes in the interval. Consequently
$ sum_C s_C <= v^1025 s . $
A distinct pair can lie in the same class at most $L$ times as the prime varies. Indeed that prime must divide the content. The argument includes primes already dividing $d$. Discarding diagonal pairs within each class loses at most a factor two, so
$ sum_C s_C^2 <= 2 L s^2, quad sum_C s_C r_C <= 2 L s r . #eqn(16) $
For the second bound count the $r_C (s_C-1)$ ordered distinct pairs whose first mark belongs to $R$. These elementary second moments suffice when either population has a large class.
#pagebreak()
== Large classes
Those with $r_C>=r/v^200$ contribute at most
$ v^100/sqrt(r) sum_C s_C r_C <= 2 L v^100 s sqrt(r). $
For the classes with $s_C>=s/v^200$ we have
$ sum s_C <= v^200/s sum_C s_C^2 <= 2 L v^200 s. $
By Cauchy–Schwarz their contribution to (15) is bounded by the square root of
$ (sum s_C) (sum s_C r_C) <= 4 L^2 v^200 s^2 r . $
The two bounds together are at most $v^506 s sqrt(r)$.

== Small classes
For the remaining classes both populations are small. Give each ordered distinct pair from $(B inter R) times B$ in at least one of these classes just one of its possible prime labels. At each prime the partner lists obey Lemma 7, by the two bounds on the class sizes. Thus at most $r s/v^16$ such pairs occur. Counting multiplicity at most $L$ again gives
$ sum_"small" s_C r_C <= 2 L r s/v^16 <= r s/v^14 . $
Cauchy–Schwarz now gives the bound
$ (sum_"small" s_C sqrt(r_C))^2
  <= (v^1025 s) (r s/v^14) <= v^1012 s^2 r . $
This proves (15). #ending

#boxnote[
The estimate treats $r_C$ and $s_C$ differently. A class can contain only one mark from $R$ yet have many partners for it. In this case the two large-class tests and the two sampling distributions cannot simply be interchanged.
]
#pagebreak()
= 14. Induction on the remaining divisor
Write $M_t=2^(1024t)$ for an integer $t>=0$. Call a positive integer admissible if all its primes belong to (14) and exceed $W$. Suppose $B$ is a set agreeing modulo $d$. Let $E(B,d,t)$ be the number of ordered distinct pairs $(x,y)$ from $(B inter R) times B$ such that
$ d f divides g(x,y) quad "for some admissible" f>=M_t. $

#lemma(9,[Weighted descent])[
If $t=0$ or $d M_t <= M_J$, then
$ 2^t E(B,d,t) <= s sqrt(r D/d). #eqn(17) $
]
#labelt[Proof.] If $r=0$ or $s<=1$ there is nothing to prove. When $t=0$, (11) gives $d r<=d s<=D$, so the bound $E(B,d,0)<=r s$ suffices. The same count works for $t>=1$ if $2^(2t) d r<=D$.

Otherwise $t<=J$ and $d<=U^1024$. In particular $r>D/U^1026$, as required in (12).

== A single factor
For any pair counted at $t>0$, take a witnessing integer $f$. Choose any prime $p divides f$ and let $i$ be its index in (14). The pair belongs to one of the classes $C$ in Lemma 8 for that interval. Let
$ t'=max(0,t-i-1). $
Then $f/p$ is admissible and at least $M_(t')$, since $p<M_(i+1)$. The pair is counted in $E(C,d p,t')$. The budget at $t'>0$ satisfies
$ d p M_(t') <= d M_(i+1) M_(t')=d M_t<=M_J. $
For $t'=0$ there is no budget restriction. In either case the induction hypothesis applies with this smaller index.
#pagebreak()
== Adding over all prime choices
Write $v=2^i$. For a class for the prime $p$, induction yields
$ 2^t E(C,d p,t') <= (2v)/v^512 sqrt(D/d) s_C sqrt(r_C), $
since $2^(t-t')<=2v$ and $sqrt(p)>=v^512$. By (15) the whole interval contributes at most
$ 4/v^5 s sqrt(r D/d) <= 2^(-i-1) s sqrt(r D/d). $
Summing over the interval indices costs at most one. Every pair under consideration occurs at least once. This proves Lemma 9. #ending

= 15. End of the sieve
Take $B=S$, $d=1$, $t=J$. For pairs with $g(x,y)>=U^1024$ whose prime factors are all below $U^1024$, use $f=g(x,y)$ in (17). All prime factors exceed $W$ by construction, so $f$ is admissible. Their count is at most
$ s sqrt(r D)/U <= n sqrt(2 n N)/U=o(n^2) $
by (7).

It remains to consider pairs with some prime factor $p>=U^1024$. If $r<=n/U$ then all pairs in question cost at most $n^2/U$. Otherwise (12) holds by (7). Give each such pair one of its large primes as label. At each label every partner list has length at most
$ N/U^1024 +1 <= r/U^200 <= s/U^200 $
for large $n$. We used $U=n^(o(1))$ to absorb the one. Lemma 7 applied at $v=U$ gives $o(n^2)$ here as well. This proves Theorem 6. #ending

We have obtained at least $tau n^2-o(n^2)$ chosen edges whose two ends lie on $F=0$, with $deg F<=U^1700=n^(o(1))$. All the original abscissae are still present and distinct. We now exploit their spacing a second time.
#pagebreak()
= 16. Projecting the ends to a grid
Write $d=max(2,deg F)=n^(o(1))$. Factor $F$ over $CC$. All linear factors together contain at most $k d$ real marks, since a complex line containing two distinct real points is the complexification of their real line. Discard edges meeting these factors, at cost at most $k d n=o(n^2)$. Assign to each remaining end one nonlinear irreducible factor containing it.

Order the two ends of each edge, for example by increasing abscissa. Fix a pivot $P=(a,b)$ in the rational drawing and two possible factors $F_1,F_2$, allowing equality. Denote the two end abscissae by $x,u$. Define
$ A(x,h)=F_1 (x,b+(x-a)h), $
$ C(u,h)=F_2 (u,b+(u-a)h). $
They have positive degree in $h$, because a nonlinear irreducible over $CC$ cannot depend on the first coordinate alone. The projected pair $(x,u)$ lies on
$ R(x,u)="Res"_h (A(x,h),C(u,h))=0. #eqn(18) $
Indeed the slope of the carrier is a common root. Each coefficient of either polynomial in $h$ has degree at most $d$ in its own variable. The Sylvester matrix gives $deg R<=2d^2$.

#lemma(10,[Nonvanishing])[
For every pivot and both factors as above, $R$ is a nonzero polynomial.
]
#labelt[Proof.] Treat $x,u$ as independent variables. If the resultant were zero the two polynomials would have a common root $h$ in an algebraic closure of $CC(x,u)$. It is algebraic over both $CC(x)$ and $CC(u)$. If $h$ were transcendental over $CC$, both $x,u$ would be algebraic over $CC(h)$ by exchange, impossible. Thus $h in CC$, which puts the entire line of slope $h$ through $P$ on $F_1=0$. This contradicts irreducibility. #ending
#pagebreak()
= 17. Many affine matches
Take a nonzero real or imaginary part of $R$ and split it into irreducible real factors. For each nonlinear factor of degree $e$ the integer grid $[0,N)^2$ contains at most $O(e^2 N^(2/3))$ zeros, by the nonlinear case of Lemma 8 of _Arithmetic height in the inverse orchard problem_. This estimate on a nonlinear factor requires no line cap on the grid.

== A reminder of the lattice count
Divide the grid into squares of side $r=ceil(N^(1/3))$. Squares whose boundary meets the real curve cost $O(e(N/r+1))$ by intersecting with the grid lines. Each additional occupied square gives a distinct zero of the polynomial and its vertical derivative, by maximizing the first coordinate of the curve in the closed square. These cost $O(e^2)$ by Bézout. If the vertical derivative is identically zero the nonlinear irreducible has no real zeros.

After one point per square, each additional marked zero gives a nonzero integer difference vector of size at most $r$ in each coordinate. A fixed such difference occurs at most $e^2$ times by Bézout with the translated curve. A common factor would imply translation invariance and hence, through any real zero, a whole line of zeros. The resulting bound is $O(e^2 r^2)$ for the additional points.

== Discarding short lists
For each fixed pivot and factor pair, summing over nonlinear factors costs $n^(2/3+o(1))$ since $N=n^(1+o(1))$. The projected pairs are distinct by the distinct abscissae. There are also at most $2d^2$ linear factors. Discard each with fewer than $n^(3/4)$ of the assigned pairs. Over all pivots and factor pairs these two losses total $O(n^(7/4+o(1)))=o(n^2)$. Wherever factors overlap we may assign each pair to just one factor.
#pagebreak()
== Slopes of the surviving lines
We now have a relation
$ u=alpha x+beta #eqn(19) $
on at least $n^(3/4)$ distinct projected pairs for each surviving list. Vertical and horizontal lines are impossible. Indeed the pairs come from distinct records at one pivot, and each incident pair of marks is used at most once.

The slope $alpha$ is a nonzero rational, say $p/q$ in lowest terms, $q>0$. Distinct lattice points on that line have abscissae differing by a multiple of $q$ and ordinates differing by a multiple of $p$. Consequently
$ max(abs(p),q)<=N/(n^(3/4)-1)=n^(1/4+o(1)). $
Thus across *all* lists the number of possible slopes is at most $n^(1/2+o(1))$. This leaves a power saving for every exceptional case below.

#fig(124pt,{
  for i in range(9){
    for j in range(7){
      place(top+left,dx:22pt+17pt*i,dy:9pt+17pt*j,circle(radius:1.04pt,fill:slate))
    }
  }
  seg(23pt,112pt,159pt,10pt,c:accent)
  for (i,j) in ((0,6),(4,3),(8,0)){
    spot(23pt+i*17pt,10pt+j*17pt,[],c:accent)
  }
  seg(23pt,112pt,91pt,112pt,c:col)
  seg(91pt,112pt,91pt,61pt,c:col)
  place(top+left,dx:51pt,dy:91pt,text(size:12pt,fill:col,[$4$]))
  place(top+left,dx:95pt,dy:78pt,text(size:12pt,fill:col,[$3$]))
},[#labelt[A long line has small step.] The grid here consists of the two first coordinates of an ordered pair. The illustrated step is $(4,3)$. No arithmetic bound has been placed on the original second coordinates.])

Finally, (18) vanishes *identically* on a surviving line. Indeed it vanishes at more than $2d^2$ distinct points of that line for large $n$. This conclusion concerns the whole complex resultant even if we used just one real part in the counting argument.
#pagebreak()
= 18. An identity of algebraic functions
Fix from now on $F_1,F_2$ and $alpha$. There may be many different pivots $P=(a,b)$ and intercepts $beta$ for these choices. Write $u=alpha x+beta$. By nonverticality and the distinct columns,
$ alpha!=0, quad u!=x " as rational functions". $
Both polynomials in $h$ from §16 retain their degrees over $CC(x)$ after this substitution. Their leading coefficients are nonzero since the leading coefficient polynomials of $F_1,F_2$ in the second coordinate remain nonzero under nonconstant affine substitutions.

By (18) they have a common root over an algebraic extension of $CC(x)$. They are irreducible up to scalars over $CC(x)$ by Gauss’s lemma and the invertible changes of variables over this field. Thus the monic versions in $h$ are equal. In particular the degrees in the second coordinate of the two original factors are the same, say $m$.

#boxnote[
If $y$ runs over the $m$ roots of $F_1 (x,Y)$, then the $m$ roots of $F_2 (u,Y)$ are exactly
$ v=b+(u-a)/(x-a) (y-b). #eqn(20) $
This statement is an identity of root multisets over a function field, independent of the selected real branches at the marked points.
]
We will use two counting rules repeatedly. For the fixed factors and $alpha$, one value of $beta$ accounts for at most $n$ edges, since each $x$ then gives a unique $u$ and a pair is used only once. Likewise one value of $a$ accounts for at most $n$ edges, since the mark at that abscissa is unique. We may therefore discard $O(d)$ exceptional values of either kind per choice of the factors and slope.
#pagebreak()
= 19. Two shifts remove branching
#lemma(11,[Rational graphs])[
If (20) holds with two different values of $beta$ for the fixed factors and $alpha$, then $m=1$.
]
#labelt[Proof.] Suppose $m>=2$. In each monic polynomial subtract the mean of the roots from every root. This operation is defined over the rational function field. Write the resulting polynomials as
$ Y^m+sum_(i=2)^m c_i (x) Y^(m-i), quad
  Y^m+sum_(i=2)^m e_i (u) Y^(m-i). $
At least one $e_i$ is nonzero, since the original polynomial is irreducible of degree greater than one in characteristic zero. In (20), centering cancels the translation. Therefore
$ e_j (alpha x+beta)=((alpha x+beta-a)/(x-a))^j c_j (x) #eqn(21) $
for every index $j$.

Take the two shifts and put $Delta=beta_2-beta_1 != 0$. Their pivots may differ. The quotient $e_i (u+Delta)/e_i (u)$ is an $i$-th power in $CC(u)$ by (21). Hence at every finite complex point $z$ the orders of $e_i$ at $z$ and $z+Delta$ are congruent modulo $i$. These orders have finite support and every orbit of the translation is infinite. Thus all orders are divisible by $i$. Factoring the numerator and denominator over $CC$ gives $e_i=h^i$ for a rational function $h$.

For any $j$ the ratio $e_j^i/e_i^j$ is periodic under this same translation, by (21). A rational function with nonzero additive period is constant. Otherwise one finite fiber would be infinite. It follows that $e_j/h^j$ has a constant $i$-th power, so is constant as well. Scaling the centered variable by $h$ now gives a polynomial with constant coefficients, which splits over $CC$. This contradicts irreducibility. #ending
#pagebreak()
= 20. Recovering the pivot
If only one shift occurs, discard it by the first counting rule. Otherwise write the two curves as rational functions $f(x),g(u)$ of degrees at most $d$ in numerator and denominator by Lemma 11. Neither is affine. The identity (20) is
$ (u-a)(f(x)-b)=(x-a)(g(u)-b). #eqn(22) $
Discard the at most $2d$ values of $a$ which are poles of either function.

== When the index map fixes the pivot
If $alpha a+beta=a$, then $u-a=alpha(x-a)$, so
$ g(alpha x+beta)=alpha f(x)+(1-alpha)b. $
Two different shifts of this kind would give a constant first difference $g(u+Delta)-g(u)$ for nonzero $Delta$. Subtracting a suitable linear function from $g$ produces a periodic rational function. Thus $g$ would be affine, impossible. Discard the at most one such shift.

== All other pivots
Suppose $alpha a+beta!=a$. Substitute $x=a$ in (22) provided that $g(alpha a+beta)$ is finite. Similarly substitute $u=a$ provided $f((a-beta)/alpha)$ is finite. There is a pole issue to address before making these substitutions. Even when $a$ is an ordinary point of both functions, one evaluation at the other abscissa might be a pole.

#boxnote[
Outside at most $d^2$ additional values of $beta$, the finite poles of $f(x)$ and those of $g(alpha x+beta)$ are disjoint. Indeed any shared pole $c$ would give $beta=c'-alpha c$ for some pole $c'$ of $g$.
]
We analyze this possibility explicitly before recovering the pivot coordinates. The constants in the final count allow a polynomial in $d$ exceptional shifts.
#pagebreak()
= 21. The finite poles
Assume the two pole sets in §20 are disjoint. At a finite pole $c$ of $f$, the right side of (22) is regular. Hence the pole must be simple, canceled by $u-a$. There is room for at most one such pole and
$ u=alpha(x-c)+a . #eqn(23) $
Likewise, any finite pole $c'$ of $g$ is simple, unique, and must occur at $u=alpha a+beta$.

== Exactly one function has a pole
By interchanging the ends if necessary, suppose $f(x)=F_0 (x)+C/(x-c)$, with $C!=0$ and $F_0,g$ polynomials. Swapping the ends replaces $alpha,beta$ by $1/alpha,-beta/alpha$, so preserves both counting rules.

At $x=a$, (22) gives $b=f(a)$ since $g$ is regular and $u(a)!=a$. At $x=c$, cancel the factor in (23) before evaluating, to obtain
$ g(a)=f(a)-alpha C/(a-c). $
If this holds for more than $d+1$ values of $a$, it is a rational identity after clearing $a-c$. Since $g$ has no finite pole, necessarily $alpha=1$ and $g=F_0$.

Translate both horizontal coordinates by $-c$, writing $F_0$ for the correspondingly translated polynomial and $a$ for the shifted pivot abscissa. We have $a!=0$ and $u=x+a$. Substitution in (22) gives
$ F_0 (x+a)=F_0 (a)+x (F_0 (x)-F_0 (a))/(x-a). $
Let the degree of $F_0$ be $m$ and the leading coefficient $A$. Since $g$ is nonlinear we have $m>=2$. Comparing the coefficients of $x^(m-1)$ gives $m a A=a A$, impossible. This leaves only the bounded number of exceptional pivots.
#pagebreak()
== Both functions have a pole
Here $a=alpha c+beta$ and $c'=alpha a+beta$, hence
$ (1+alpha)a=alpha c+c'. $
This fixes $a$ unless $alpha=-1$ and $c'=c$. In the latter case translate the common pole to zero. This change may be made over $CC$. It preserves all collinearity equations. In the new coordinates $u=a-x$ and we can write
$ f(x)=F_0 (x)+C/x, quad g(u)=G_0 (u)+D_0/u $
with $F_0,G_0$ polynomials. Equation (22) gives
$ x F_0 (x)+C-u G_0 (u)-D_0=(x-u)b. #eqn(24) $
At $x=u=a/2$ this shows that $x(F_0 (x)-G_0 (x))+C-D_0$ vanishes for each such pivot. Either this gives at most $d+1$ values of $a$, or $F_0=G_0$ and $C=D_0$ identically.

In the latter case put $H(x)=x F_0 (x)+C$. Then
$ H(x)-H(a-x)=(2x-a)b. $
If $H$ has odd degree at least three, its leading term makes this impossible. For even degree $m>=4$, write the two leading coefficients as $A,B$. The coefficient of $x^(m-1)$ on the left is $m a A+2B$, so at most one $a$ is possible.

If $H(x)=A x^2+B x+C$, allowing $A=0$, the equation gives $b=A a+B$. This puts all these pivots on a line. After reversing the translation it is a possibly complex line containing real marks and thus accounts for at most $k$ of them.

#boxnote[
Including the shifts discarded because of common poles, all cases with a finite pole cost $O_k (d^2 n)$ edges per pair of factors and slope. This leaves polynomial graphs.
]
#pagebreak()
= 22. Classifying the polynomial graphs
For polynomial $f,g$ and $u(a)!=a$ the substitutions in §20 are now legitimate. At $x=a$ we get $f(a)=b$, and at $u=a$ we get $g(a)=b$. Thus either $f=g$ or at most $d$ values of $a$ are possible. Assume $f=g$, of degree $m>=2$.

#lemma(12,[Reflection])[
Apart from $O(d)$ exceptional pivot abscissae, an identity (22) in this case requires $m=3$, $alpha=-1$ and
$ beta=-a-f_2/f_3, $
where $f_j$ denotes the coefficient of $x^j$. The pivot and both ends lie on this cubic graph.
]
#labelt[Proof.] Define the polynomial
$ h_a (x)=(f(x)-f(a))/(x-a) . $
Equation (22) states $h_a (x)=h_a (alpha x+beta)$. A nonconstant polynomial invariant under a nonidentity real affine map can only admit a reflection. Indeed, comparison of leading terms gives $alpha^(m-1)=1$. A nonzero translation does not preserve a nonconstant polynomial in characteristic zero, by the next coefficient. Consequently $alpha=-1$ and $m-1$ is even.

#fig(111pt,{
  seg(11pt,95pt,176pt,95pt,c:muted)
  seg(94pt,7pt,94pt,98pt,c:slate,dash:true)
  for i in range(40){
    let h(t)=85pt - 0.178pt*(t - 20)*(t - 20)
    seg(14pt+4pt*i,h(i),18pt+4pt*i,h(i+1),c:accent,th:1.55pt)
  }
  seg(38pt,50.112pt,150pt,50.112pt,c:col)
  spot(38pt,50.112pt,[],c:col)
  spot(150pt,50.112pt,[],c:col)
},[#labelt[Equal secant slopes.] The two index values are exchanged by reflection about $beta/2$. When the graph is cubic, the slope from the pivot is quadratic in the other abscissa, as in this sketch.])
#pagebreak()
== A second reflection
Set $c=f_(m-1)/f_m$. The top two coefficients of $h_a$ are $f_m$ and $f_m (a+c)$. Comparing the next-to-leading coefficient under reflection gives
$ beta=-2(a+c)/(m-1). #eqn(25) $
The equality $h_a (x)=h_a (beta-x)$ with (25) is a polynomial identity in $x$ for every surviving $a$. Its coefficients are polynomials in $a$ of degree at most $m-1$, by the divided-difference formula for each monomial. If there are more than $m-1$ such abscissae then the identity holds in both variables.

Now $x,u=beta-x$ can be taken as independent, since (25) is invertible in $a$. The three graph points with abscissae
$ x, quad u, quad a=-(m-1)/2 (x+u)-c $
are collinear identically. Freeze $x$ and regard $u$ as variable. By symmetry of collinearity this gives
$ h_x (u)=h_x (-(m-1)/2 (x+u)-c) . $
One can compare on distinct abscissae and extend by polynomial identity. The same leading-term comparison forces the negative real slope $-(m-1)/2$ to equal $-1$. Thus $m=3$. Formula (25) gives the asserted shift. #ending

== Real coefficients
If the polynomial graph has nonreal coefficients, its imaginary part on real inputs is a nonzero polynomial of degree at most $d$. It accounts for at most $d$ real pivot abscissae and can be discarded. For a real cubic, the graph contains the entire record. In particular its three indices satisfy
$ x+u+a=-f_2/f_3 . $
This is an exact additive relation on the original first coordinates in the normalized chart.
#pagebreak()
= 23. One cubic carries many whole records
There are at most $d^2$ choices for the ordered pair of irreducible factors and $n^(1/2+o(1))$ slopes. Each combination costs $O_k (d^2 n)$ exceptional edges, by §§18–22. This totals $n^(3/2+o(1))=o(n^2)$. Together with the losses from the sieve and the grid count, we have retained at least $tau n^2/2$ records for large $n$. Every one lies entirely on a real cubic graph arising as a factor of $F$.

Distinct such graphs meet in at most three points. There are at most $d$ graphs. Write $n_i$ for the number of marks on graph $i$ and $t_i$ for the number of retained records assigned to it, breaking ties arbitrarily. We have
$ sum_i n_i <= n+3 binom(d,2) <= 2 n , quad t_i<=n_i^2. $
The latter inequality uses the choice of at most one record per pair. Thus
$ tau n^2/2 <= sum_i t_i <= sqrt(max_i t_i) sum_i n_i . $
Some graph contains all three marks of at least $tau^2 n^2/16$ of our records.

== Returning to the original ordinates
Undo the common vertical scaling of §7. By Lemma 3 all marks on this graph lie on one polynomial graph of degree at most three in the original drawing. Its degree cannot be two, since a line meets a genuine quadratic graph in at most two points. Nor can a line contain this many marks under the fixed cap. Thus its degree is exactly three. Undoing the horizontal normalization also preserves this degree.

This proves Theorem 1 with $c=tau^2/16$, where $tau=delta/(4k^6)$. All lower bounds on $n$ are uniform in the locations of the original marks. #ending

#pagebreak()
= 24. Sharpness of the shape
The resulting cubic graphs are natural examples. A line through three distinct points of
$ f(x)=a x^3+b x^2+c x+d, quad a!=0, $
has abscissae with sum $-b/a$. Conversely, for distinct abscissae with this sum, take the line through any two corresponding points. Subtracting its equation from $f$ shows by the sum of roots that the third is on that line.

#fig(172pt,{
  let xx(t)=90pt+39pt*t
  let yy(t)=83pt - 15pt*(t*t*t - t)
  seg(4pt,83pt,179pt,83pt,c:slate)
  seg(90pt,6pt,90pt,160pt,c:slate)
  for i in range(100){
    let t = -1.9+i*0.038
    seg(xx(t),yy(t),xx(t+0.038),yy(t+0.038),c:accent,th:1.55pt)
  }
  seg(xx(-1.5),yy(-1.5),xx(1.25),yy(1.25),c:col,th:1.05pt)
  for t in (-1.5,0.25,1.25){
    spot(xx(t),yy(t),[],c:ink)
  }
},[#labelt[The zero-sum example.] For $f(x)=x^3-x$ three distinct indices are collinear exactly when their sum vanishes. The three abscissae shown are $-3/2,1/4,5/4$.])

For instance, take the integer interval $[-m,m]$ on the graph of $x^3-x$. Every two distinct positive indices at most $m/2$ give a third, negative index in the interval. This gives a positive density of records, and no line contains four marks.

== A decomposition
Given $epsilon>0$, apply Theorem 1 to the remaining records as long as their number is at least $epsilon n^2$, deleting all records internal to the resulting cubic graph each time. This gives a bounded list of graphs covering all but $epsilon n^2$ records, since initially there are at most $k n^2$. Distinct graphs have at most three common marks. Assign these arbitrarily to one graph each. This loses only $O_(k,epsilon)(n)$ more records by the line cap. Starting with $epsilon/2$ gives pairwise disjoint parts with the required error.
#pagebreak()
= 25. A quantitative form at shorter length
The preceding proof optimized the admissible length at each fixed density. By changing the parameters we can make the density decrease with $n$. The proof is shorter because we can dispense with the induction on prime factors.

#theorem(13,[Variable density])[
Take $theta=1/4$, or $theta=1/5$ using the direct energy argument. There is a constant $a>0$, depending on $k,theta$, for which the following holds for all sufficiently large $n$. Put
$ K=exp(a (log n)^(theta/2)) . $
If $N<=K n$ and $abs(T)>=n^2/K$ then one real cubic graph contains all three marks of at least $c_k n^2/K^2$ of the records, with $c_k>0$ depending only on the line cap.
]
#labelt[Proof.] Put $tau=1/(4k^6 K)$. As in §3 we obtain at least $tau n^2$ edges on distinct columns with pair uniqueness. The minimum degree condition will no longer be necessary.

== Controlling the number of seed operations
Generate vertices as in §4 but stop once at least $tau n^2/2$ edges have *two or more* generated vertices. Until then either $tau n^2/4$ edges have exactly one generated vertex, or $tau n^2/4$ have none. In the first case adding a new seed generates at least $tau n/4$ new vertices by averaging. In the second, prune the entirely ungenerated edges to minimum degree $tau n/8$. As in §4, grow a fresh batch of at least $tau n/16$ vertices by adding $O(tau^(-1) log n)$ seeds. The growth factor is at least $1+tau/16$.

There are at most $16/tau$ batches and $O(tau^(-2) log n)$ seeds. After stopping, use the operation with two generated inputs just once. Keep the edges counted at stopping, together with the generated vertices needed to express their ordinates.
#pagebreak()
== Heights and frequent primes
Writing $l=log n$ as before, the resulting linear forms have bit length $O(tau^(-2) l^2)$ including the one final round. After imposing (3) on the retained edges, the Cramer and specialization argument of §5 gives bit length $O(tau^(-4) l^3)<=K^5$ for large $n$. The number of points is still at least $n sqrt(tau/2)$.

Call a prime frequent when it occurs in more than $n/K^8$ denominators. There are at most $K^13$ such primes. Clearing their maximal powers costs at most $K^18$ bits. The new ordinates have bit lengths at most $K^19$ and at most $K^5$ distinct denominator primes each. Pairs with a shared denominator prime number at most $n^2/K^3$.

Take the even integer $v=2 ceil(K^22)$ and put $W=(2v)^1024$. Defining $D_i$ from the remaining denominator primes above $W$ gives Lemma 4 exactly as before. Take $Q=exp(b l^theta)$ with $b$ as small as in §6. Estimate (5) again makes all short equations cost $o(n^2/K)$ since the logarithm of the number of points is at least $l/2$.

== A single prime suffices
If $abs(B_i)>Q$ and no prime greater than $W$ divides it, then $abs(x_j-x_t)$ has a $W$-smooth divisor above $Q$. Use the moment argument of §10 with $eta=1/log W<=1/2$. This gives the bound
$ 2 n N exp(8 e-log Q/log W). $
For sufficiently large $n$, $log W<=24000 log K$. Choosing $a$ so that $b/(24000 a^2)>=6$ gives $log Q/log W>=6 log K$. Thus this contribution is $o(n^2/K)$. On every remaining edge, the ends agree in both coordinates, with unit denominators, at a prime $p>W$.
#pagebreak()
== Just one determinant
We include the direct count. Greedily cover the rational marks by polynomials of degree at most $2v^20$ whenever at least $n/v^80$ remaining marks lie on such a polynomial. Exactly as in §12, take their product $G$ of degree at most $v^102$ and evaluation bit length at most $v^150$ after clearing denominators. Here $K^19<=v$ bounds all individual bit lengths. Denote the residue outside $G=0$ by $Y$.

For pairs with one end in $Y$ and one outside it, the prime label must divide this nonzero evaluation at the end in $Y$. Each such end has at most
$ v^150 (N/W+1) <= n/v^200 $
partners for large $n$. This is $o(n^2/K)$ pairs in total.

For pairs within $Y$ we may suppose $abs(Y)>=n/K^2$, as otherwise their number is already small. Sample $v^40$ marks uniformly from $Y$ and use the square determinant of §12. Its probability of singularity is at most
$ v^40 n/(v^80 abs(Y)) <= K^2/v^40 . $
For a repeated label on two different unordered position pairs, the probability is at most $v^160 (N/W+1)/abs(Y)$. Both probabilities are $O(v^(-30))$. The bit length bound on nonzero determinants is $O(v^40 v^20 K^19)$. Giving the two orientations of a pair the same prime, the expected-count argument of §12 bounds the number of such pairs by $O(n^2/v^19)$. This too is $o(n^2/K)$.

Consequently at least $tau n^2/2-o(n^2/K)$ edges have both ends on $G=0$. Since $deg G=n^(o(1))$, the losses in §§16–22 are bounded by $n^(7/4+o(1))=o(n^2/K)$. Apply §23 to recover a single cubic graph in the original coordinates carrying $Omega(tau^2 n^2)$ whole records. #ending
#pagebreak()
= 26. Sources and verification
This is a written solution of a restricted case of #web(green)[Ben Green’s Problem 69]. The unrestricted problem retains arbitrary first coordinates. In particular a generic real projection need not be contained in a short arithmetic progression. The short realization of §5 uses this arithmetic hypothesis essentially.

== Related result
#web(arithmetic)[Yi Yu, _A Uniform Collinear-Triple Bound for Polynomial Graphs over Arithmetic Progressions_] gives a degree-dependent upper bound for graphs of a polynomial of degree at least four, with abscissae covered by arithmetic progressions. Here we start with a single progression and a line cap. The ordinate assignment is unrestricted. A low-degree curve appears as a consequence of the determinant argument.

== Inputs and companion files
*Additive energy.* See _Arithmetic height in the inverse orchard problem_ (#lean("Lattice-grid.pdf")), §§5–8. The direct bound follows from a sampling and dyadic collision argument. The stronger written version uses #web(fei)[Yumou Fei, _Improved Almost-Periodicity Bounds and the Bogolyubov–Ruzsa Lemma_, Corollary 1.9].

*Determinants and divisors.* See _Arithmetic height without exponent loss_ (#lean("Prime-classes.pdf")), §§4–9, for the case with both coordinates bounded. The proof here needs separate populations in the two sample halves, an additional local low-degree cover and different weights in the induction. In the shorter range §25 avoids that induction.

*Lean scope.* The accompanying sources include checked inputs for energy, the nonlinear lattice count, determinant sampling and the small-prime estimate. The full one-projection theorem in this note has not been verified by the Lean kernel.
#mapref("GreenPeriods.energy_drop  ·  GreenGrid.arc_count  ·  sampling")
#mapref("GreenContent.divisor_tail  ·  Space.medium  ·  GreenHeight.small_mass")
The proof uses only the actual selected triples of the real drawing. Neither the additive-energy input nor the low-degree cover assumes that Green’s question has been settled.
