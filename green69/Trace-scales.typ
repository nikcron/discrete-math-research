#set document(title:"How many labels lie near a record?",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[CUBIC TRACES AT ALL SCALES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let mt="MaximalTraces.lean"
#let sz="https://arxiv.org/pdf/1604.07877#page=5"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#format[How many labels lie near a record?]
#v(6pt)
#text(fill:muted,size:11pt)[A maximal inequality for cubic traces · 14 December 2026]
#v(8pt)

Place a collection of triples, called _records_, at distinct sites of the integer lattice. Each uses three labels, which are points of the real plane. Suppose a path of length $D n$ suffices to visit the sites that use a given label, where $n$ bounds the number of labels. We ask how often a cubic through a record also contains many of the labels seen nearby.

#boxnote[
#labelt[The square-root bound.] Suppose no cubic carries more than $q^2$ complete records. For $K>=9$ and $r>=1$, count records lying on a cubic with at least $K m$ labels within distance $m^2$, for some integer $m>=r$. Their number is at most
$ 2n q + (16200/K^2 + (98K)/r) (D+1)n^2 . $

Here cubics are irreducible of degree three. The required condition on record multiplicities is stated in Section 1. Both the cubic and the scale can be chosen separately for every record.
]

In #web("Local-witness.pdf")[_One local witness_] we worked at threshold $R^(2/3)$ in a window of radius $R$. To reach the square root we have to control windows containing far more than $R$ labels. A direct sum over radii loses a logarithm. A packing of time intervals gives the estimate at all radii at once.

The square-root estimate is formalized in #web(mt)[Lean]. A written extension uses a theorem of #web(sz)[Sharir and Zahl] to replace $K sqrt(R)$ by $R^alpha$ for every $alpha>14/37$ when all sufficiently large radii are considered.

#pagebreak()
= 1. The setup

Let $A subset.eq RR^2$ have at most $n$ elements and let $T subset.eq A^3$ be finite. For $X subset.eq A$ put $T[X]=T ∩ X^3$. Assume
$ abs(T[X]) <= abs(X)^2 quad "for every" X subset.eq A . #eqn(1) $
It suffices that the first and last labels determine each record. The records need no further relation to the geometry of the labels.

Use an injection $f : T arrow.r ZZ^2$ and let $B(z,R)$ be the closed square in the maximum norm with center $z$ and radius $R$. Denote the records drawn inside it by $T(z,R)$ and their set of labels by $W(z,R)$.

For each label $a$ there is an integer clock $h_a$ on the records using $a$, with values in $[0,D n]$. If $u,v$ both use $a$, require
$ norm(f(u)-f(v))_infinity <= abs(h_(a) (u)-h_(a) (v)) . #eqn(2) $
A path visiting the sites in the prescribed length for the maximum norm supplies such a clock by summing the integer distances in visiting order.

A cubic $F$ will always mean an irreducible real polynomial of total degree three, used via its zero set. Write $X_F$ for the labels of $X$ on this set. Suppose $abs(T[A_F])<=q^2$ for all such $F$.

#theorem(1,"Maximal estimate",[
For nonnegative integer parameters with $K>=9$, $r>=1$, the bound on the first page holds. A record $t$ is counted if $t in T[A_F]$ and $abs(W(f(t),m^2)_F)>=K m$ for at least one such $F$ and integer $m>=r$.
])

#mapref("GreenMaximal.squareBound   ·   closeTraces   ·   maximal_square")

#pagebreak()
= 2. A small exceptional set at every radius

We first prove a covering fact. Let a finite family of objects $i$ have positive radii $rho_i$ and nonempty budget sets $J_i subset.eq B$ in a finite set $B$. Suppose that for each $i$, among objects of radius at most $rho_i$, the number with budget sets meeting $J_i$ is at most $L abs(J_i)$. Then the number of objects is at most $L abs(B)$.

Choose a remaining object of largest radius. Delete every remaining object whose budget set meets its own, including itself. The chosen budget sets are disjoint, and the number deleted at each step obeys the required bound. This proves the fact. #ending

#lemma(2,"Crowded squares",[
For any positive integer $K$, the number of records $t$ for which
$ K^2 m < 72 abs(W(f(t),3m)) #eqn(3) $
at some integer $1<=m<=n$ is at most $16200 (D+1)n^2/K^2$.
])

Choose one such $m=m_t$ for each of these records. Use the budget set of all pairs
$ (a,i), quad a in A, quad 0<=i<(D+1)n, quad i in ZZ . $
Let $J_t$ contain a pair when some record $u$ within $3m$ of $f(t)$ uses $a$ with $h_a (u)<=i<h_a (u)+m$. Each local label contributes at least $m$ distinct times, all within the budget. Hence
$ 72 abs(J_t) >=72 m abs(W(f(t),3m))>K^2 m^2 . #eqn(4) $

The reason for using time intervals is that they overlap only where the corresponding windows are nearby. Several occurrences of the same label require no choice of a preferred occurrence.

#mapref("GreenMaximal.packing   ·   times   ·   time_cost")

#pagebreak()
= 3. Paying for all crowded squares

Suppose $J_t$ meets $J_j$ and $l=m_j<=m_t=m$. A common pair $(a,i)$ gives records $u,v$ using the same label, with
$ f(u) in B(f(t),3m), quad f(v) in B(f(j),3l) $
and $abs(h_a (u)-h_a (v))<=m$. By (2), $norm(f(t)-f(j))_infinity<=7m$.

#fig(125pt,{
  place(top+left,dx:6pt,dy:5pt,rect(width:114pt,height:114pt,fill:soft,stroke:0.65pt+ink))
  place(top+left,dx:94pt,dy:31pt,rect(width:79pt,height:79pt,fill:accent.transparentize(88%),stroke:0.95pt+accent))
  seg(63pt,62pt,109pt,29pt,c:ink)
  seg(109pt,29pt,124pt,40pt,c:accent2,th:1.75pt)
  seg(124pt,40pt,133pt,70pt,c:accent)
  spot(63pt,62pt,[$t$],c:ink,dx:-7pt,dy:-19pt)
  spot(109pt,29pt,[$u$],c:ink,dx:-2pt,dy:-20pt)
  spot(124pt,40pt,[$v$],c:accent2,dx:10pt,dy:-9pt)
  spot(133pt,70pt,[$j$],c:accent,dy:6pt)
},[The central segment is controlled by one clock. Its endpoints can be different occurrences of the same label. The other lengths are bounded by the radii of the two squares, in the maximum norm.])

Since sites are distinct, at most $(14m+1)^2<=225m^2$ records $j$ are possible. By (4) this is at most $16200 abs(J_t)/K^2$. The packing estimate gives Lemma 2, since there are at most $(D+1)n^2$ budget pairs. #ending

#boxnote[
The estimate deals with the union of the exceptions. No sum of the numbers of exceptional records at different radii appears. In particular there is no dependence on the number of radii, even if $n$ is arbitrarily large relative to the first radius of interest.
]

#mapref("GreenMaximal.time_iff   ·   crowded   ·   crowded_bound")

#pagebreak()
= 4. Counting cubic traces

For $W subset.eq A$, a trace is a set $W_F$ cut out by a cubic $F$. Equal traces count once, including when represented by different equations.

#lemma(3,"Total size",[
Let $w=abs(W)$ and $18w<=s^2$, with $s>0$. The sum of the sizes of all traces of size at least $s$ is at most $2w$.
])

Let $I$ be the sum and $M$ the number of these traces. Distinct traces have at most nine common points by Bézout. Sum the squares of the point multiplicities and use Cauchy–Schwarz. This gives
$ I^2<=w(I+9M^2)<=w I+9w I^2/s^2<=w I+I^2/2 . $
This proves the lemma, including when $I=0$. #ending

There are two charges. At an intermediate scale, count only traces with $s<=abs(W_F)<=b$. Each accounts for at most $abs(W_F)^2<=b abs(W_F)$ records supported on it. Therefore *all* these traces together account for at most $2w b$ records.

At the final scale use $W=A$ and the global bound on the number of complete records on any cubic. There is no upper cutoff. The corresponding charge for a trace $X$ is at most
$ min(q^2,abs(X)^2)<=q abs(X) . $
Thus the total is at most $2 n q$.

Only (1) is used for the multiplicities. Even a record with its three labels all equal poses no special case. Permission to repeat a label here concerns the maximal estimate. In the application to Green’s question the three points in a record are distinct.

#mapref("GreenGrowth.trace_sum   ·   GreenMaximal.square_charge   ·   sum_top")

#pagebreak()
= 5. The last active scale

Fix $K>=9$. Ignore all crowded records of Lemma 2 as centers of interest, *retaining them in the windows used to count labels*. A record $t$ is active at $b$ if it lies on a cubic with at least $K b$ labels in $B(f(t),4b^2)$. It drops out at $b$ if active there and inactive at $2b$.

Set $m=4 b^2<=n$. Fix a square $B(z,m)$ containing at least one of the remaining records that drop out at $b$. Write $W=W(z,2m)$, $w=abs(W)$. For such a record $t$,
$ B(f(t),m) subset.eq B(z,2m) subset.eq B(f(t),3m) . $
Thus a cubic witnessing activity has at least $K b$ labels of $W$. It has fewer than $2K b$ because $3m<=4(2b)^2$ and $t$ drops out.

Using the right-hand inclusion and the fact that $t$ is not crowded gives
$ 72w <= K^2 m = 4(K b)^2 . $
Hence Lemma 3 applies with $s=K b$. The number of records of interest in this square is bounded by
$ 4 K b w . #eqn(5) $

The square $B(z,2m)$ can be chosen before seeing any of the witnessing curves. This matters when there are many possible choices, since (5) sums over all of them. If no such record exists then (5) holds trivially.

#mapref("GreenMaximal.alert   ·   last   ·   last_patch")

#pagebreak()
= 6. The sum over centers

For every finite set $Z$ of lattice points and $1<=m<=n$ we have
$ sum_(z in Z) abs(W(z,2m)) <=49 (D+1)n^2 m . #eqn(6) $
Indeed divide the times on each label into consecutive blocks of $m$ integers. The sites of any one block are within $m$ of a representative site, so at most $(6m+1)^2<=49m^2$ centers see it. There are at most $floor(D n/m)+1<=(D+1)n/m$ blocks per label.

Let $L_b$ count records dropping out at $b$ outside the crowded exception. Sum (5) over all centers with a record of interest in $B(z,m)$. Each such record contributes to exactly $(2 m+1)^2$ summands. Using (6) and $m=4b^2$ gives
$ m^2 L_b <=4K b dot 49 (D+1)n^2 m, quad
  L_b <= (49 K (D+1)n^2)/b . $

Take $b=r,2r,4r,dots$ until the first $b_*$ with $4b_*^2>n$. A record counted by Theorem 1 with witnessing integer $j<b_*$ is active at the step $b<=j<2b$. It either drops out somewhere before the last step or is active there. If $j>=b_*$ it already lies on a global trace of size at least $K b_*$. So do the active records at $b_*$.

As $K^2>=81$, we have $(K b_*)^2>=18n$. The final charge of Section 4 is at most $2n q$. Add the sum of $L_b$, bounded by $98 K (D+1)n^2/r$, and the exceptional count from Lemma 2. This proves Theorem 1. #ending

#mapref("GreenMaximal.last_bound   ·   passes_bound   ·   maximal_square")

#pagebreak()
= 7. Recovering the earlier theorem

Keep the same diagram. For a positive integer $r$ count records on a cubic with at least $j^2$ of the labels in $B(f(t),j^3)$ for some integer $j>=r$. Write $N_r$ for the answer.

#theorem(4,"A smaller constant",[
For $r>=144$, assuming (1), we have
$ r N_r <= 32498 (D+1) n^2 + 2r n q . $
In #web("Local-witness.pdf#page=5")[_One local witness_, Theorem 1], the coefficient was $127008$.
])

Set $K=floor(sqrt(r))-1$. Thus $K>=11$, $(K+1)^2<=r$ and $r<(K+2)^2<=2K^2$.

For a witnessing $j$ put $d=floor(sqrt(j^3))$ and $m=d+1$. Then
$ r K <= d, quad j^3 < m^2, quad K m <= (K+1) d <= j^2 . $
Indeed $(r K)^2<=j^3$ proves the first inequality and $K<=d$ gives the penultimate comparison. For the last, square both sides and use $(K+1)^2<=j$. Thus the record is counted in Theorem 1 with initial parameter $r K$ and threshold coefficient $K$.

Multiplying the first-page inequality by $r$ gives the coefficient
$ (16200r)/K^2 + (98r K)/(r K) <=32498 . #ending $

The former Lean implementation used a subset of a Latin table. In particular any two positions determined a record. The current specialization uses only determination by the two end positions, as in the earlier paper. The proof of Theorem 1 gives the more general form (1).

#mapref("GreenMaximal.earlier_sub   ·   maximal_ends   ·   square_of_ends")

#pagebreak()
= 8. Sparse squares in a bounded drawing

There is a complementary packing argument. Suppose all the sites lie in $B(z_0,L)$. Use an integer $b>0$. Call $t$ thin if for some integer $1<=m<=n$,
$ b abs(T(f(t),2m)) <= m^2 . $

#lemma(5,"Sparse squares",[
There are at most $(2(L+n)+1)^2/(4b)$ thin records.
])

Choose one such $m=m_t$ at each thin record. Now use $J_t=B(f(t),m)$ and the common budget set $B(z_0,L+n)$. If $J_j$ meets $J_t$ with $m_j<=m_t$, then $f(j) in B(f(t),2m)$. By the definition of thinness there are at most $m^2/b<=abs(J_t)/(4b)$ such $j$. Section 2 gives the result. #ending

#labelt[Three simultaneous conclusions.] Take $L<=4n$, as in the standard drawing. Fix $D$ and $epsilon>0$. Choose $b$ and $K>=9$ so large, and then $r$ large enough, that Lemmas 2 and 5 and the second term of Theorem 1 together cost at most $epsilon n^2$ records. The remaining exception for curves supporting many complete records costs at most $2n q$.

Outside these exceptions every centered square of integer radius $r^2<=R<=n$ satisfies
$ abs(T(f(t),R)) >=R^2/(9b), quad
 R/(3 sqrt(b))<=abs(W(f(t),R))<=K^2 R/72 . $
Use $m=floor(R/2)$ and $r>=2$ for the first bound, (1) for the next and (3) at $m=R$ for the upper bound. And every cubic carrying $t$ has fewer than $2K sqrt(R)$ labels there, by Theorem 1 with $m=ceil(sqrt(R))$.

All counts are in the original drawing. No pruning of the labels in those squares is needed.

#mapref("GreenMaximal.thin_bound   ·   crowded_bound   ·   maximal_square")

#pagebreak()
= 9. Smaller powers with a curve incidence theorem

The next result is a written extension. It uses the geometry of the family of cubics beyond the intersection bound of nine. Put
$ tau(alpha)=min(1-alpha, alpha/2, (37alpha-14)/18) . $

#theorem(6,"Power thresholds",[
Fix $14/37<alpha<1$ and $0<gamma<tau(alpha)$. In the setting of Section 1 let $R_0>=1$ be an integer. Count the records $t$ for which some cubic carrying $t$ has at least $R^alpha$ labels in $B(f(t),R)$ for some real $R>=R_0$. Their number is bounded by
$ 2 n q + O_(alpha,gamma) ((D+1)n^2 R_0^(-gamma)) . $
The estimate is uniform over all the drawings. No bound on their diameter is required.
])

The earlier #web("Square-root.pdf#page=18")[estimate on one label set] gives the starting exponent. Here the charge also has to sum over every position and every scale. The numbers of labels in the squares of a given size can vary without a uniform bound. To deal with a particularly large pool we will use the lesser of the curve estimate and the number of available lattice sites.

#labelt[An example.] At $alpha=2/5$ one can take every $gamma<2/45$. For this exponent of the radius in the witness condition, a cubic carrying one surviving record can have only $O(R^(2/5))$ nearby labels. It can therefore support only $O(R^(4/5))$ complete records there. The scale above which this holds is fixed after specifying the allowable loss of records.

#pagebreak()
= 10. The incidence estimate

Let $w$ be the size of a finite label pool. For $s>=1$ consider all its distinct cubic traces of size in $[s,2s)$. For sufficiently small fixed $eta>0$ put
$ a=18/(2-41eta), quad c=(37+82eta)/(2-41eta) . $

#lemma(7,"Charge in one pool",[
For $s$ larger than a fixed constant depending on $eta$, the sum of the squares of these sizes is
$ O_(eta) (w^a s^(-c)+w^2/s+w s) . #eqn(7) $
])

Take one irreducible equation per trace. The curves are pairwise nonassociate, have no common component in pairs and belong to the family of plane cubics of projective dimension nine. Real irreducibles of odd degree are absolutely irreducible here, since nonreal conjugate components would split off an even-degree real factor.

With $M$ curves, the #web(sz)[incidence theorem of Sharir and Zahl, Theorem 1.3] gives
$ s M <= O_(eta) (w^(18/41) M^(39/41+eta) + w^(2/3) M^(2/3)+w+M) . $
Take $s$ large enough to absorb the last term. If $M>0$ one of the first three terms then controls $s M$. Solving separately for $M$ and multiplying by $4s^2$ gives (7). #ending

We choose $eta$ so small that
$ (2+c alpha)/a-1>gamma . #eqn(8) $
This is possible since the left side tends to $(37alpha-14)/18$ at zero. The initial parameter $R_0$ may be assumed large enough for Lemma 7, by (1) and enlargement of the implicit constant.

#pagebreak()
= 11. Local charges at a fixed radius

Take $b=R_0,2R_0,4R_0,dots$ up to the first $b_*>n$. Call a record active at $b$ when it lies on a cubic with at least $b^alpha$ labels in $B(f(t),2b)$. For $b<b_*$ consider records active at $b$ and inactive at $2b$.

In $B(z,b)$ every such record has a witnessing cubic whose trace on $W(z,3b)$ has size in $[b^alpha,(2b)^alpha)$. Indeed
$ B(f(t),2b) subset.eq B(z,3b) subset.eq B(f(t),4b) . $

With $w=abs(W(z,3b))$ there are at most
$ O_(eta) (min(b^2,w^a b^(-c alpha)+w^2 b^(-alpha)+w b^alpha)) $
such records, using injectivity and then (1) and (7). For each term take its minimum with $b^2$ separately. For the first two use
$ min(U,V) <= U^(1-theta) V^theta quad (0<theta<=1) $
with $theta=1/a$ and $theta=1/2$ respectively. This bounds the number by
$ O_(eta) (w (b^(2-(2+c alpha)/a) + b^(1-alpha/2) + b^alpha)) = O_(eta) (w b^(1-gamma)) . $
Here we used (8) and the other two restrictions on $gamma$.

The proof of (6), replacing $6m+1$ by $8b+1$, bounds the sum of $w$ over all relevant centers by $81(D+1)n^2 b$. Dividing the resulting charge by $(2b+1)^2$ gives $O_(eta) ((D+1)n^2 b^(-gamma))$ at this step. The sum over steps is geometric.

#pagebreak()
= 12. The last scale and scope of verification

A witness at any real radius in $[b,2b)$ produces activity at $b$. Arguing as before, the records left to count lie on global traces of size at least $b_*^alpha$. Those with at least $sqrt(18n)$ labels together account for at most $2 n q$ by Lemma 3.

For the rest apply Lemma 7 on the full label set, for $s=b_*^alpha,2b_*^alpha,dots$ while $s<sqrt(18n)$. There $n s<=18 n^2/s$. Summing (7) gives at most
$ O_(eta) (n^a b_*^(-c alpha) + n^2 b_*^(-alpha)) . $
Since $a>2$, $n<b_*$ and $c alpha+2-a>a gamma$ by (8), this sum is $O_(eta) (n^2 b_*^(-gamma))$. This finishes the proof of Theorem 6. #ending

#labelt[Lean.] The file #web(mt)[MaximalTraces.lean] contains the packing lemma, the exceptional bounds in Lemmas 2 and 5, Theorem 1 and the endpoint version of Theorem 4. It imports #web("LocalWindows.lean")[LocalWindows] and reuses the trace estimate from #web("SquareRoot.lean")[SquareRoot]. The three conclusions in Section 8 are deductions on paper. Theorem 6, including the use of the external incidence bound, is a written argument.

#labelt[Sources.] The local question arose from #web(nt+"#page=5")[N. Thrubwell, _Collinear triples, cubic curves and visibility Ramsey_, §2]. For the parameter-space estimate see #web(sz)[M. Sharir and J. Zahl, _Cutting algebraic curves into pseudo-segments and applications_, Theorem 1.3]. The applications to Green 69 use the drawing in #web("RankLattice.lean")[RankLattice], inspired by §4.1 of Thrubwell’s paper. The proofs above are finite and independent of a solution of Green 69.

See the #web("../verification/README.md")[replay instructions] and #web("README.md")[research guide].
