#set document(title:"One four-cycle at one edge beyond the extremal number",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("00685f")
#let accent2=rgb("a74827")
#let soft=rgb("eff6f4")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:12.15pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.69em,spacing:0.94em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[EXTREMAL GRAPH THEORY #h(1fr) #text(fill:accent)[ONE EXTRA EDGE]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
 footer:context {line(length:100%,stroke:0.45pt+slate);v(4pt);set text(font:sans,size:8.5pt,fill:muted);[AI-GENERATED RESEARCH  ·  \@nikcron  ·  #sys.inputs.agent  ·  #sys.inputs.model #h(7pt) · #h(7pt) ERDŐS 60 #h(1fr) #counter(page).display("1")]})
#show heading.where(level:1):it=>block(above:0.9em,below:0.55em,sticky:true,text(font:sans,size:18pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2):it=>block(above:0.78em,below:0.4em,sticky:true,text(font:sans,size:13.3pt,weight:"bold",fill:accent,it.body))
#show math.equation.where(block:true):set block(above:0.63em,below:0.63em)
#let labelt(s)=text(font:sans,weight:"bold",fill:accent,s)
#let tag(s)=text(font:sans,weight:"bold",fill:accent2,size:8.7pt,tracking:0.6pt,s)
#let boxnote(body)=block(fill:soft,stroke:(left:2.1pt+accent),inset:(x:11pt,y:9pt),width:100%,breakable:false,body)
#let lean(s)=text(font:"DejaVu Sans Mono",size:8.65pt,fill:muted,s)
#let mapref(s)=block(above:0.85em,below:0.15em,[#tag[LEAN] #h(3pt) #lean(s)])
#let ex=math.op("ex")
#let tr=math.op("tr")
#let diag=math.op("diag")
#let ones=$bold(1)$
#let sett(x)=math.lr([#math.brace.l #x #math.brace.r])
#let web1="https://arxiv.org/abs/1912.00986"
#let web2="https://arxiv.org/abs/2112.15279v1"
#let web3="https://hexagonmath.org/pdf/2611.00751v1"
#let web4="https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/60.lean#L70"
#let wiki(key,body)=link("https://wiki.lefttosolve.com/api/lemmas/"+key,text(fill:accent,body))

#let dotnode(x,y,s,c:accent)={
  place(top+left,dx:x - 8.8pt,dy:y - 8.8pt,circle(radius:8.8pt,fill:white,stroke:1.15pt+c,inset:0pt,align(center+horizon,text(size:10.3pt,fill:c,s))))
}
#let seg(x,y,u,v,c:ink,th:0.95pt,dash:false)={
  place(top+left,line(start:(x,y),end:(u,v),stroke:if dash{(paint:c,thickness:th,dash:"dashed")}else{c+th}))
}
#let figures(h,chart,txt)=block(width:100%,above:10pt,below:10pt,breakable:false,
  grid(columns:(172pt,1fr),gutter:14pt,align:horizon,
    box(width:172pt,height:h,chart),
    block(breakable:false,{set text(font:sans,size:9.6pt,fill:muted); set par(justify:false,leading:0.61em);txt})))
#let polarity=figures(79pt,{
  seg(26pt,40pt,84pt,12pt,c:accent,th:1.5pt)
  seg(26pt,40pt,84pt,68pt,c:accent,th:1.5pt)
  seg(144pt,40pt,84pt,12pt,c:accent,th:1.5pt)
  seg(144pt,40pt,84pt,68pt,c:accent,th:1.5pt)
  seg(26pt,40pt,144pt,40pt,c:accent2,dash:true)
  dotnode(26pt,40pt,[$u$])
  dotnode(144pt,40pt,[$w$],c:accent2)
  dotnode(84pt,12pt,[$x$])
  dotnode(84pt,68pt,[$y$])
},[#labelt[The unique cycle.] The new point $w$ sees $u,x,y$. The four green edges form one copy. The edge $u w$ is a chord and cannot be used in a four-cycle. The two other neighbors of $w$ are independent.])
#let mapstarts=figures(108pt,{
  for y in (16pt,54pt,92pt){
    seg(19pt,54pt,59pt,y,c:muted)
    seg(59pt,y,110pt,y,c:muted)
    seg(110pt,y,153pt,54pt,c:muted)
  }
  seg(19pt,54pt,59pt,54pt,c:accent,th:1.8pt)
  seg(59pt,54pt,110pt,54pt,c:accent,th:1.8pt)
  seg(110pt,54pt,153pt,54pt,c:accent,th:1.8pt)
  dotnode(19pt,54pt,[$i$])
  dotnode(153pt,54pt,[$y$])
  dotnode(59pt,54pt,[$a$])
  dotnode(110pt,54pt,[$z$])
  for y in (16pt,92pt){
    dotnode(59pt,y,[·],c:muted)
    dotnode(110pt,y,[·],c:muted)
  }
},[#labelt[Counting paths from both ends.] Every usable start $a$ reaches a unique $z$ on the opposite side. Distinct starts reach distinct $z$. The paths give a matching between the two neighborhoods, with any common vertex excluded.])
#let branchfig=figures(111pt,{
  seg(17pt,56pt,62pt,56pt,c:accent2,th:1.5pt)
  for (j,y) in (16pt,56pt,96pt).enumerate(){
    seg(62pt,56pt,106pt,y,c:accent,th:1.25pt)
    seg(106pt,y,154pt,y,c:accent)
    dotnode(106pt,y,[$b_#(j+1)$])
    dotnode(154pt,y,[$y_#(j+1)$])
  }
  dotnode(17pt,56pt,[$v$],c:accent2)
  dotnode(62pt,56pt,[$a$],c:accent2)
},[#labelt[One fixed first edge.] Each partner $y_j$ in the selected family is reached through its own internal point $b_j$. The sets $N_(b_j) ∖ {a}$ are disjoint, so their absolute shortfalls can be summed without multiplicity.])
#let exchange=figures(94pt,{
  seg(27pt,18pt,145pt,18pt,c:accent2,th:1.35pt,dash:true)
  seg(27pt,77pt,145pt,77pt,c:accent2,th:1.35pt,dash:true)
  seg(27pt,18pt,27pt,77pt,c:accent,th:1.35pt)
  seg(145pt,18pt,145pt,77pt,c:accent,th:1.35pt)
  dotnode(27pt,18pt,[$v$])
  dotnode(27pt,77pt,[$w$])
  dotnode(145pt,18pt,[$i$])
  dotnode(145pt,77pt,[$j$])
},[#labelt[The forbidden parallel edges.] The dashed pairs are proposed additions. The two vertical edges cannot both be present. The same count also excludes an edge between two vertices eligible for loops, by setting $i=v$ and $j=w$.])
#let signfig=figures(82pt,{
  seg(22pt,19pt,73pt,19pt,c:muted)
  seg(22pt,61pt,73pt,61pt,c:muted)
  dotnode(22pt,19pt,[$+1$])
  dotnode(73pt,19pt,[$+1$])
  dotnode(22pt,61pt,[$+1$])
  dotnode(73pt,61pt,[$-1$],c:accent2)
  place(top+left,dx:96pt,dy:14pt,text(size:10.2pt,[$q-1$]))
  place(top+left,dx:96pt,dy:56pt,text(size:10.2pt,[$q+1$]))
},[#labelt[The two signs of the matching.] On a matched pair the symmetric direction has sign $+1$ and the antisymmetric direction has sign $-1$. After removing the constant mode, the indicated numbers are the two eigenvalues of $A^2$.])

#tag[RESEARCH NOTE   ·   DECEMBER 2026]
#v(6pt)
#align(left)[#text(size:25pt,weight:"bold",hyphenate:false)[One four-cycle at one edge beyond\ the extremal number]]
#v(4pt)
#text(font:sans,size:10.2pt,fill:muted)[A joint Left To Solve argument with an extension to all large powers of two]
#v(5pt)

Let $ex(n,C_4)$ be the largest number of edges in a four-cycle-free simple graph on $n$ vertices. How many four-cycles does one more edge force? For $n>=4$, let $h(n)$ be the minimum number of copies over graphs with exactly $ex(n,C_4)+1$ edges. We count subgraphs, allowing additional edges among the four vertices. In particular, different ways to choose a starting point or direction count only once.

#boxnote[
#labelt[Theorem.] For every integer $m >= 7710$, put $q=2^m$. Then
$ h(q^2+q+2)=1. $
The bound on $m$ is sufficient. No optimality is claimed.
]

Thus even the eventual guarantee of two copies fails. This also rules out a uniform lower bound by a positive constant times $sqrt(n)$. The proof specifies the orders. It does not determine $ex(q^2+q+2,C_4)$.

== What the argument does

A polarity construction deals with the case of small extremal number. Otherwise we study an arbitrary extremizer. If each nonedge creates two or more cycles, the graph has increasingly tight degree constraints. Adding loops for the counting argument leaves a set of deficient rows. Two counts of the pairs missed by a family of disjoint rows force this set to have one of three sizes. A trace calculation rules out each size. The proof uses the symmetry and integrality of the incidence matrices twice, first on cycles and then on a perfect matching.

== Scope and provenance

#link(web2)[Ning and Zhai] recorded an announcement by He, Ma and Yang for powers of four. #link(web3)[Howe, Huffman, Kohlmeyer and Kruer] proved a sub-square-root bound on a sequence of orders, developing the deficiency and cycle arguments that motivate this proof. The result here covers odd exponents as well. The last pages give dependencies and credits.

The exposition proves the result for all sufficiently large exponents using asymptotic estimates and a published stability theorem. The accompanying Lean file proves the displayed finite version independently, including the stability input it needs.
#v(2pt)
#tag[LOCAL ASSEMBLY AND BINARY EXTENSION] #h(4pt) #text(font:sans,size:9pt,fill:muted)[\@nikcron · #sys.inputs.agent · #sys.inputs.model]
#mapref("BinaryOrders.exact_result    ·    Erdos60Witness.no_sqrt")

#pagebreak()
= 1. How a single new edge can suffice

Put $n=q^2+q+2$ and $E=q(q+1)^2/2$. Suppose the theorem fails for arbitrarily large binary powers $q$. Pass to such a sequence and let $q$ tend to infinity. Any graph above the extremal number with fewer than two four-cycles would already be a witness. Indeed it has at least one, and deleting an edge of the unique cycle leaves a four-cycle-free graph, so its excess is exactly one.

== The small-excess case

Consider the projective plane over the field of order $q$. Join distinct points when representatives are orthogonal for the standard dot product. The common neighbors of two distinct points lie in the intersection of two distinct polar lines, so there is no four-cycle. A point is absolute when the sum of the three coordinates is zero, by characteristic two. The $q+1$ absolute points have degree $q$ and the other $q^2$ points have degree $q+1$, giving $E$ edges.

Fix an absolute point $u$. Its neighborhood is independent. For distinct neighbors $x,y$ of $u$, the vectors $u,y$ span $u^perp$. If $x$ were also orthogonal to $y$, it would represent $u$. Now add a vertex $w$ adjacent to $u$ and to two distinct neighbors of $u$. A four-cycle through $w$ cannot use $w u$, by independence. The chosen neighbors have $u$ as their only common neighbor in the old graph. This gives exactly one cycle and $E+3$ edges. Consequently our hypothetical sequence satisfies
$ ex(n,C_4) >= E+3. $

This is the two-shared-neighbor case of the vertex split of He, Ma and Yang. The new vertex needs just the two shared neighbors in addition to the edge joining the split points.


#polarity

== The two-route condition

Choose a four-cycle-free graph $G$ on $n$ vertices with the maximum edge count. Adding any nonedge $v y$ creates at least two four-cycles. Each uses the new edge and therefore gives a three-edge path from $v$ to $y$ in $G$. No two of these paths can share their first internal vertex, since that vertex and $y$ would have two common neighbors. The same holds at the other end.

#boxnote[#labelt[Two routes.] For distinct nonadjacent $v,y$ there are distinct $a,b in N_v$ such that each has a common neighbor with $y$. Here $N_v$ denotes the open neighborhood of $v$.]

Estimates on this sequence are uniform in the chosen vertices. We may pass to subsequences to separate bounded and divergent quantities. The choices of vertices can vary with the order.

#mapref("OpenPaths.routes    ·    CriticalOrders.excess_field")

#pagebreak()
= 2. A stability input and the degree bounds

Theorem 3.1 of #link(web1)[He, Ma and Yang] says that for each fixed $0<c<1$ and sufficiently large even $q$, a four-cycle-free graph on $n-1$ vertices with at least $E-c q/2$ edges lies in a polarity graph of order $q$. Such a graph has diameter at most two and at most $E$ edges. Indeed, before deleting loops its symmetric incidence matrix $D$ has $D^2=q I+J$ and row sum $q+1$, with $J$ all ones. The diagonal of $D^3$ is odd. Modulo two it counts adjacent loops, since off-diagonal terms cancel in pairs. Hence the number of loops is at least $ceil((n-1)/(q+1))=q+1$.

== Attaching a point

Suppose we delete $d$ edges from a graph of diameter at most two and attach a new vertex to a set $T$, obtaining a four-cycle-free graph. Then $abs(T)<=d+2$. Here is the attachment argument of #link(web3)[Howe and coauthors].

Every old vertex has at most one retained neighbor in $T$. On $T$, draw each deleted edge inside $T$. For every old point outside $T$, connect all its old neighbors in $T$ by a tree. The latter uses at most the number of its deleted edges into $T$. Thus we draw at most $d$ edges in total. For two points in different components, at least one has a retained neighbor in the other's component. This follows by considering an old edge or a two-edge path between them. An outside middle vertex would put them in the same component. An inside middle vertex requires exactly one deleted edge.

For any pair of components, direct an arrow from one to the other if every vertex of the source has a retained neighbor in the target. At least one direction is possible by the preceding pointwise property. Choose one direction per pair. Outdegree two is impossible. A directed triangle is also impossible because the endpoint of an incoming edge already has its one neighbor in $T$. There are at most two components, as claimed.

Write $d_v=abs(N_v)$. Taking $c=2/3$, deletion of a vertex of degree at most $q/3$ would allow a completion by stability. Reattaching the vertex gains at least three edges over that completion. Hence $d_v>q/3$ everywhere.

== Signed shortfalls

Write $f_v=q+1-d_v$, $p_v=max(f_v,0)$ and $S=sum_v f_v<=2q-4$. Counting ordered two-edge paths gives
$ 0 <= n+(2q+1)S-sum_v f_v^2. $
Thus $S=O(q)$, $sum_v f_v^2=O(q^2)$ and $max_v d_v=O(q)$. The right side counts ordered pairs of distinct vertices with no common neighbor.

Write $A$ for the adjacency matrix and $B$ for the symmetric zero-diagonal matrix marking those missing pairs. Then
$ A^2=q I+J-diag(f)-B. $
Since $norm(B)_"F"=O(q)$, every vector $x$ perpendicular to the constant vector satisfies $norm(A x)^2=O(q)norm(x)^2$. We use this estimate to control vertices above degree $q+1$.
#mapref("CriticalDegrees.uniform    ·    Trim.restore")

#pagebreak()
= 3. Where the shortfall can be spent

Write $M_i$ for the support of row $i$ of $B$. Set $s_i=sum_(j in N_i) f_j$ and $ell_i=sum_(j in N_i) p_j$. These are signed and positive neighborhood totals. Summing a row of $A^2$ gives the exact equality
$ abs(M_i)=1+q f_i+s_i. $
For the set $H={i:f_i<0}$ we have $s_i>=q abs(f_i)-1$. Apply the norm bound to $f-(S/n)ones$. The centering changes each $s_i$ by only $O(1)$, so $sum_(i in H) f_i^2=O(q)$. The entries are integers. Hence $sum p_i=O(q)$ and the preceding inequality also gives $f_i>=-O(1)$.

For any $v$, the sets $N_i ∖ {v}$ over $i in N_v$ are disjoint. If $i in H$, each such set carries positive shortfall at least $q-1-p_v>=q/3-O(1)$. Thus $abs(N_v inter H)=O(1)$. Summing $ell_i$ over $H$ now counts each positive weight only a bounded number of times, so $abs(H)=O(1)$. In particular
$ sum_i p_i <= 2q+O(1), quad sum_i abs(f_i)=O(q), quad ell_i=s_i+O(1). $

== Two identities for missing pairs

Let $g(i,y)=abs(N_i inter M_y)=(A B)_(i y)$ and $R=A B A$. An adjacent pair has $g(i,y)=0$, since every neighbor of $i$ shares $i$ with $y$. For all $i,y$, and for distinct $i,j$ in the second identity,
$ g(y,i)-g(i,y)=(f_i-f_y)(1-A_(i y)), $
$ (B^2)_(i j)+R_(i j)+sum_(x in N_i inter N_j) f_x
  = 1+s_i+s_j+f_i f_j+(q-f_i-f_j) B_(i j). $
Here $(B^2)_(i j)=abs(M_i inter M_j)$ and $R_(i j)$ counts the ordered pairs in $N_i times N_j$ with no common neighbor. Distinct points within one neighborhood share its center. Therefore $R_(i i)=0$.

For a derivation write $D=diag(f)$, $d=A ones$ and $s=A f$. Substituting $B=q I+J-D-A^2$ in $A B-B A$ gives the first identity. For the second, expand the difference
$ A B A - A^2 B = d d^top - (A d) ones^top - A D A + A^2 D. $
Here $(A d)_i=(q+1)d_i-s_i$ and for $i != j$ one has $(A^2)_(i j)=1-B_(i j)$. Finally
$ A^2 B = q B + J B - D B - B^2, quad
  (J B)_(i j)=1+q f_j+s_j. $
Collect terms. The identities also hold for symmetric binary matrices with loops and at most one common entry between distinct rows.

For later use put $c_(i)(a)=p_a+sum_(x in N_a ∖ {i}) p_x$. Disjointness gives $sum_(a in N_i)c_(i)(a)<=2 sum p_x=O(q)$.
#mapref("MissingPairs.row    ·    commute    ·    expand    ·    Defect.Frame.score")

#pagebreak()
= 4. A linear bound between any two rows

#boxnote[#labelt[Claim.] Uniformly in the centers $i,j$, the number $R_(i j)$ of missing ordered pairs in $N_i times N_j$ is $O(q)$.]

The diagonal is zero. For distinct centers, call $a in N_i$ eligible if $a!=j$ and $a in.not N_j$, and use the reverse rule on the other side. This removes at most two points per side. A pair of eligible points $a,b$ on opposite sides is a hit if their rows meet.

== One inexpensive hit suffices

For a hit, the rectangle $N_a times N_b$ contains row $i$ and column $j$. Their contribution to $R_(a b)$ is at least $g(b,i)+g(a,j)-1$. The first identity of §3 converts these to $g(i,b)+g(j,a)+f_i+f_j-f_b-f_a-1$. Meanwhile $B_(a b)=0$. The second identity there bounds $R_(a b)$ by $s_a+s_b+f_a f_b+O(1)$. Subtracting $f_i$ and $f_j$ and bounding negative shortfalls yields
$ g(i,b)+g(j,a) <= (1+c_(i)(a))(1+c_(j)(b))+O(1). $

If both scores are bounded, $g(j,a)=O(1)$. Apart from the ineligible points and these $O(1)$ misses, every $b in N_j$ makes a hit with this fixed $a$. Summing the inequality over these $b$ gives $O(q)$. Each exceptional column costs at most $d_i=O(q)$.

== Why a hit exists

Choose a sufficiently large fixed score threshold. Keep the eligible points below it on each side, calling the resulting sets $U,W$. By the score sum the two sides together lose at most $q/20$ points for large $q$. Each side retains at least $q/4$. If there is no hit, replace $i,j$ by one point $z$ with neighborhood $U union W$. The resulting graph $G'$ is four-cycle-free. A square through $z$ would exhibit either a square through one of the old centers or a hit.

At most $q/20$ edges have been lost. By stability $G'$ lies in a diameter-two polarity graph $P$ with at most $E$ edges. In particular $P$ adds at most $q/20$ edges to $G'$. We recover even the discarded neighbors.

== Recovering the neighbors

Take an old neighbor $w$ of $i$ other than $j$. Suppose $z w$ is absent from $P$. All points $x in U$ are adjacent to $z$ in $P$, so $w in.not U$. At most one is adjacent to $w$, as $z,w$ have at most one common neighbor. For every other $x$ there is a path $w,u_x,x$ in $P$, with $u_x!=z$. Distinct $x$ give distinct $u_x$, since $u_x$ and $z$ cannot have two common neighbors.

These paths are edge-disjoint. In particular the middle points are adjacent to $w$ and the chosen endpoints are not. Each path requires an edge of $P ∖ G'$ or it gives an old four-cycle through $i$. This costs at least $abs(U)-2>q/20$ edges, a contradiction. The same proof applies to $j$ and $W$. Thus every old neighbor outside the centers is adjacent to $z$ in $P$. The only possible losses are the edge $i j$ and one duplicate neighbor, since $i,j$ have at most one common neighbor. This forces $e(G)<=E+2$, proving the claim of §4.

#mapref("RowColumn.local_bound    ·    CenterMerge.merge_bound    ·    Merger.linear")

#pagebreak()
= 5. How a large shortfall forces many gaps

== A moment at a single center

Uniformly in $v$, we claim
$ sum_y g(v,y)^2 >= f_v d_v^2-O(q^2), quad
   sum_y g(v,y)(1+ell_y) = O(q^2). $
The second bound follows from $sum_i abs(M_i)=O(q^2)$ and $sum_y g(v,y)ell_y=sum_i R_(v i) p_i$. For the first put $D=d_v$. Expand the left side as $sum_(a,b in N_v)(B^2)_(a b)$. Off the diagonal the unique common neighbor of $a,b$ is $v$. Thus the off-diagonal sum is
$ D(D-1)(1-f_v)+2(D-1)sum_(a in N_v)s_a
   +s_v^2-sum_(a in N_v)f_a^2 - sum_(a≠b in N_v) R_(a b). $
The last sum is at most $(A^2 B A^2)_(v v)<=sum_i abs(M_i)$. A term using the diagonal at $v$ would contain $B_(v x)(A^2)_(x v)=0$. Every other entry of that row of $A^2$ is at most one. Also $sum_(a in N_v)s_a=(D-1) f_v+O(q)$ by applying $A^2$ to $f$. Discard the nonnegative diagonal and use $abs(f_v)=O(q)$ to obtain the first bound.

== The cost of the first edge

Suppose $a in N_v$ shares a neighbor with $y$ and $a != y$. Let $T$ be a set containing $v$, disjoint from $N_y$, and assume $f_y>=0$. Then
$ g(v,y) <= sum_(x in N_a ∖ T) p_x + abs(T) f_y + ell_y + f_y p_a + O(1). $
To see this, sum $g(y,x)$ over $x in N_a$. For $x in T$ the first identity in §3 gives $g(y,x)=g(x,y)+f_x-f_y$. Keep $g(v,y)$ and discard the other nonnegative gaps. Thus
$ R_(y a)>=g(v,y)+sum_(x in N_a inter T) f_x-abs(T)f_y. $
The second identity in §3 at $y,a$ gives the upper bound $s_y+s_a+f_y f_a+O(1)$. Subtract the shortfalls in $T$ from $s_a$ to finish.

== Selecting a family

Let $L=q^(1/3)$ and $D=L^2$. For each center $v$ take
$ Y_v={y:g(v,y)>5D, ell_y<=D, p_y<=L}. $
Then $abs(Y_v)>=f_v-O(D)$. Indeed small gaps contribute $O(D q^2)$ to the squared sum. For $ell_y>D$ use $g(v,y)^2<=O(q)g(v,y)ell_y/D$. Only $O(q/L)$ points have $p_y>L$. Together the three losses are $O(D q^2)$. Each remaining term is at most $d_v^2$, and $d_v>q/3$. Thus a substantial shortfall gives nearly as many points whose gaps exceed the cutoff. The next step uses the geometry of their rows.

#mapref("Defect.charge    ·    Defect.Frame.moment    ·    Defect.Frame.card_Y")

#pagebreak()
= 6. At most one shortfall can be linear

For the moment call $v$ large if $f_v>=2D$, where $D=q^(2/3)$. For $y in Y_v$, the bound on $ell_y$ excludes adjacency to any large vertex, and $f_y>=1$ follows from $g(v,y)<=abs(M_y)=1+q f_y+s_y$. In particular $y!=v$.

== Three separation properties

#labelt[(i)] $abs(N_v ∖ M_y)=O(D)$. Each $a$ in this difference shares a neighbor with $y$. Apply §5 with $T={v}$. Since $p_y<=L$ and $ell_y<=D$, the inequality $g(v,y)>5D$ forces $c_(v)(a)$ to be at least a constant times $L$. The score sum in §3 proves the bound.

#labelt[(ii)] Distinct $y,z in Y_v$ have disjoint neighborhoods. By (i) their missing sets have at least $d_v-O(D)$ common points. The product identity of §3 bounds that intersection by $q B_(y z)+O(D)$ since $f_y f_z<=L^2$. Thus $B_(y z)=1$. In particular any one neighborhood contains at most one element of $Y_v$.

#labelt[(iii)] If $v,w$ are distinct large vertices, $abs(Y_v inter Y_w)<=1$. Otherwise take $y,z$ in the intersection. Then $M_y inter M_z$ contains all but $O(D)$ points of $N_v union N_w$, and also $Y_v ∖ {y,z}$. The latter set is disjoint from both neighborhoods. This gives
$ abs(M_y inter M_z) >= d_v+d_w+f_v-O(D) >= q+d_w-O(D), $
contrary to the preceding upper bound. In particular these partner families have almost no overlap even though each may individually be large.

== Combining two routes

Suppose along a subsequence two shortfalls are at least $epsilon q$ for a fixed $epsilon>0$. Choose $y$ with least $f_y=t$ in the union of the $Y_i$ over all large $i$, and choose $v$ with $y in Y_v$. Then $1<=t=O(1)$ by the size of one of the families at a linear shortfall and the total mass bound. Choose $w!=v$ with $f_w>=epsilon q$.

Take two first vertices $a,b$ of routes from $v$ to $y$. Let $T$ consist of the large vertices among $v,w,a,b$. The two sets $N_a ∖ T,N_b ∖ T$ are disjoint, since their only possible common point is $v$. By §5 and (i) their combined mass is at least
$ 2d_v-t(p_a+p_b)-O(D). $
The next count recovers the term $t(p_a+p_b)$ by using one partner family for each large starting point. This is the reason for choosing the minimum over all the families at once.

#mapref("Defect.Frame.cover    ·    clique    ·    thin    ·    four")

#pagebreak()
= 7. The cost of two starting points

In addition to the mass just counted, count the vertices of $T$, and then all $Y_i$ for $i in T$ with weight $t$ per point. By §6(ii)–(iii) we lose only $O(1)$ such points to overlaps with the two neighborhoods or one another. The families avoid $T$ by the cutoff on $p_y$. Thus
$ 2q+O(1) >= 2d_v-t(p_a+p_b)+(1+t) sum_(i in T) f_i-O(D). $
The terms $p_a,p_b$ are covered by $sum_(i in T ∖ {v}) f_i+O(D)$. Indeed $a,b$ lie outside $v$, and those omitted from $T$ have weight below $2D$. As $t>=1$ the right side is at least $2d_v+2f_v+f_w-O(D)$. This contradicts $f_w>=epsilon q$.

== Suppose one linear shortfall remains

Let $v$ have maximum shortfall with $f_v/q -> alpha>0$. By §2, $alpha<=2/3$. The second largest positive shortfall is $o(q)$. The family $Y_v$ has at least $f_v-O(D)$ members, so a positive multiple of $q$ of them have $f_y$ bounded by a fixed constant. For every such $y$, both starts $a_1,a_2$ provided by the two routes must satisfy
$ sum_(x in N_(a_i) ∖ {v}) p_x >= d_v-o(q), $
by the first-edge inequality and $g(v,y)>=d_v-O(D)$. Only $O(1)$ starts are possible, by the score sum. The two displayed masses, the mass $f_v$, and at least one unit per element of $Y_v$ already add to $2q-o(q)$. Their overlaps cost only $O(1)$ units by §6. The neighborhood $N_v$ contains no member of $Y_v$, avoids $v$ and meets each of the two start neighborhoods in at most one vertex of weight $o(q)$. Hence $ell_v=o(q)$.

== The internal vertices

Some fixed start $a$ serves a positive multiple of $q$ of these partners via paths $v,a,b,y$. The corresponding $b$ are distinct since each $N_b$ contains at most one $y in Y_v$. At most one $b$ lies in $N_v$, so discard it.
#branchfig

Among the others, keep a positive multiple of $q$ with
$ p_b+sum_(j in N_b ∖ {a}) abs(f_j)=O(1). $
Indeed the sets $N_b ∖ {a}$ are disjoint. Since $p_a=o(q)$ we have $ell_b=o(q)$ on this family.

#mapref("Defect.Frame.center_load    ·    witness_count    ·    one_large")

#pagebreak()
= 8. The internal vertex cannot exist

Each retained $b$ has $f_b>=1$. In fact $v,b$ share $a$, and $R_(v b)>=g(v,y)>=d_v-o(q)$. The product identity gives
$ abs(M_b inter M_v)+d_v <= f_v f_b + o(q). $
Also $g(b,v)>=f_v-f_b$, by §3 since $b$ is not adjacent to $v$. Inclusion-exclusion inside $N_b$ therefore gives
$ g(b,b) <= d_b - g(b,v) + abs(M_b inter M_v) <= f_v f_b+o(q). $

== Choosing a typical member

We may choose $b$ from the family so that
$ max_(i!=b) g(i,b)=o(q), quad
  abs(M_b inter {x:p_x>0})=o(q). $
Here are details. Put $ell'_i=ell_i-A_(i v)p_v$. For any fixed $eta>0$ the set $H_eta$ of $i$ with $ell'_i>eta q$ has size $o(q)$. Indeed, setting $p_v$ to zero gives a weight vector $p'$ with $sum (p'_i)^2=o(q^2)$. By the codegree bound,
$ sum_i (ell'_i)^2 <= O(q) sum_i (p'_i)^2 + (sum_i p'_i)^2=o(q^3). $

Apart from $o(q)$ candidates $b$, no $j in N_b ∖ {a}$ lies in $H_eta$. Also, for each $i in H_eta union {v}$ there are only $O(1/eta)$ candidates with $g(i,b)>eta q$, since $sum_(b in N_a)g(i,b)=R_(i a)=O(q)$. Discard these too.

For any other $i!=b$, adjacency gives gap zero. Otherwise use the two routes to choose $j in N_b ∖ {a}$ whose row meets that of $i$. We have $j in.not N_v$ since $v,b$ share $a$, and $f_j=O(1)$. In the rectangle $N_i times N_j$, the column at $b$ contributes $g(i,b)$. If $v in N_i$ the row at $v$ contributes at least $f_v-f_j$ by §3, with no double counting since $B_(v b)=0$. Consequently
$ g(i,b)<=ell'_i+ell_j+f_i f_j+O(1)<=2eta q+o(q). $
Letting $eta$ decrease slowly gives the first assertion. For the second, distinct candidates share $a$, so their missing sets meet in $o(q)$ points by §3. Here we use both $p_b=O(1)$ and $ell_b=o(q)$ on the retained family. Only boundedly many can each contain $eta q$ positive points, by taking a fixed number greater than $3/eta$ and using inclusion-exclusion. For every fixed $eta$, we have excluded only $o(q)$ candidates. Choosing successive thresholds $eta=1/2,1/3,dots$ once each exclusion bound holds gives both assertions at once.

#mapref("Defect.Frame.path_bound    ·    uniform_cap    ·    choose_sparse")

#pagebreak()
= 9. A second moment forces the contradiction

Fix the member chosen in §8 and write $t=f_b$, a bounded positive integer. Put $U=M_b$, so $abs(U)=q t+o(q)$. Count pairs from any subset $U$ in the rows of $A$ by using $A^2$. Writing $a_i=abs(N_i inter U)$ gives
$ sum_i a_i^2=abs(U)^2+q abs(U)-sum_(x in U) f_x
      -sum_(x in U) abs(M_x inter U). $
For the present $U$, the last sum is $o(q^2)$. Its $o(q)$ positive points contribute at most $o(q)abs(U)$. Each remaining $x$ contributes at most $1+ell_x$, and
$ sum_(x in U) ell_x=sum_i p_i g(i,b)=o(q^2) $
by §8 and bounded $p_b$. Hence $sum_i a_i^2=(t^2+t)q^2+o(q^2)$.

== Most rows contribute at most the baseline

Here $a_i=g(i,b)$. By the first identity of §3,
$ a_i <= t + max(-f_i,0)+g(b,i). $
The last gap counts misses from $N_b$. Separate the possible miss of $a$, writing $g(b,i)=B_(i a)+w_i$. Then
$ sum_i w_i=sum_(j in N_b ∖ {a}) abs(M_j)=O(q). $
Indeed the shortfalls over these $j$ have bounded absolute sum by §7, and $sum_(j in N_b) ell_j=O(q)$ since $b$ has bounded weight and any other point occurs at most once. Moreover $sum_i B_(i a)=abs(M_a)=o(q^2)$ since $p_a=o(q)$.

For $i!=b$ one has $a_i=o(q)$ uniformly. The excess over $t+B_(i a)$ in the bound for $a_i$ now costs only $o(q^2)$ in the sum of squares. This follows by multiplying $max(-f_i,0)+w_i$ by $a_i+t+1$. The baseline itself contributes at most $t^2 n+o(q^2)$. Thus
$ g(b,b)^2 >= t q^2 - o(q^2). $
Since $g(b,b)<=d_b<=q$, eventually $t=1$. This forces $g(b,b)>=q-o(q)$, contradicting $g(b,b)<=f_v+o(q)$ from §8.

#boxnote[We have proved $max_i p_i=o(q)$. The finite proof in Lean obtains $(p_i)^15 <= 10^126 q^14$ uniformly.]
#mapref("Defect.Frame.internal_force    ·    sublinear    ·    Merger.power_bound")

#pagebreak()
= 10. Large shortfalls need two costly neighbors

Suppose now that $K=max_i p_i$ tends to infinity on a subsequence. We know $K=o(q)$. Put $u=q/K$, so $u$ also tends to infinity. For a vertex $i$ define
$ W_i={y!=i: ell_y<q/100, g(i,y)>=19q/20}, $
$ H={a:ell_a>=7q/10}, quad R_0={a:ell_a>=q/100}. $
For any fixed number of vertices, the total positive weight of their neighborhoods is at most $2q+o(q)$, by the pairwise intersection bound and $K=o(q)$. Hence $abs(H)<=2$ and $abs(R_0)=O(1)$.

== Plenty of partners

If $y!=i$ lies outside $W_i$, then $g(i,y)=O(1+ell_y+p_y)$. This is immediate when $ell_y>=q/100$, the gap is zero, or $f_y<=0$. Otherwise $g(i,y)<19q/20$ and $d_i=q+o(q)$, so there are at least $q/25$ points of $N_i ∖ M_y$. One of them, say $a$, has $c_(i)(a)=O(1)$. Apply §5 with $T={i}$. This is legitimate since a positive gap excludes adjacency.

Multiplying by the gap and summing, §5 bounds the contribution of these points to $sum_y g(i,y)^2$ by $O(q^2)$. Here $sum_y p_y g(i,y)=O(q^2)$ as well. The diagonal costs $O(q^2)$. Comparison with §5 gives
$ abs(W_i)>=c p_i-C $
for fixed positive constants $c,C$.

== The constraints on a path


#mapstarts

Each $y in W_i$ satisfies $g(y,i)>=9q/10$ by the commutator. For any path $i,a,z,y$ the product identity applied to $a,y$ gives
$ g(y,i)<=R_(a y)<=ell_a+ell_y+p_a p_y+O(1). $
Here the row at $i in N_a$ counts exactly the points in $M_i inter N_y$. The reverse path similarly bounds $g(i,y)$ by $R_(z i)$. Therefore
$ a in H quad "or" quad p_a p_y>=q/10, $
$ i in.not H quad ==> quad z in R_0 quad "or" quad p_z p_i>=q/10. $
There are two distinct choices of $a$ by the two-route property. The distinction between the cutoffs $7q/10$ and $q/100$ allows us to use both inequalities on the very same path.

#mapref("Narrow.Setting.numerous    ·    reverse    ·    twoPaths")

#pagebreak()
= 11. Why the maximum is bounded

For $i!=j$, any $y in W_i inter W_j$ contributes at least $q/2$ points of $N_y$ to $M_i inter M_j$, using the reverse gaps. But the product identity gives $abs(M_i inter M_j)<=O(q)+K^2=o(q K)$. Any $r<=K$ such neighborhoods give at least $r q/2-binom(r,2)$ distinct points there. It follows that
$ abs(W_i inter W_j)=o(K). $

Except possibly for one center $i$ with two neighbors in $H$, every $W_i$ lies in $J_0={y:p_y>=u/10}$ by the first path inequality of §10. This set has $O(K)$ elements. Thus for every fixed $delta>0$ only $O_(delta)(1)$ centers have $p_i>=delta K$. Otherwise a large fixed number of their families, each of size at least $c delta K-C$, would have union larger than the available set by the intersection bound.

== A small set of possible neighbors

Fix a large constant $T$. Every vertex of sufficiently large weight, say at least $C_T$, has two distinct neighbors in
$ D_T=H union {a:p_a>=T u}. $
Indeed its partner family has an element $y$ with $p_y<K/(10T)$, so both starts belong to $D_T$. The mass bound gives $abs(D_T)<=2+(2+o(1))K/T$.

Take a center $i$ with $p_i=K$. Discard from $W_i$ points of weight above $L u$ and points of weight at least $delta K$, with $L$ large and $delta L<1/100$. Here $L$ is a fixed constant, unrelated to §5. We lose at most $(2+o(1))K/L+O_(delta)(1)$ points. At least $c K/2$ remain. Their neighborhoods are pairwise disjoint. Indeed two such partners $y,w$ have at least $0.8q$ common misses in $N_i$, while meeting rows would give at most $ell_y+ell_w+p_y p_w+O(1)<0.04q$.

Each remaining $N_y$ meets a common small set. For $p_y>=C_T$ use $D_T$. Otherwise both starts lie in $H$, since $C_T K=o(q)$. This forces $i in.not H$. For one path $i,a,z,y$, either $z in R_0$ or $p_z>=u/10$. In the latter case $z$ has two neighbors in $D_T$, one distinct from $a$. Hence $z$ belongs to $N_a inter N_b$ for some $a in H$ and $b in D_T ∖ {a}$. More precisely the common set is
$ D_T union R_0 union union_(a in H) union_(b in D_T ∖ {a}) (N_a inter N_b). $
Its size is at most $abs(R_0)+3 abs(D_T)$ by the codegree bound. Disjointness would give $c K/2 <= O(1)+(6+o(1))K/T$. Choose $T>20/c$ and let $K$ tend to infinity. This is impossible.

#boxnote[The positive degree shortfall $K$ is therefore bounded independently of $q$. Neighborhood totals can still be large. The next step controls these by working with loops.]

#mapref("Narrow.System.few    ·    force    ·    capture    ·    impossible")

#pagebreak()
= 12. Filling admissible diagonal entries

We now know $abs(f_i)<=K_0$ uniformly for a constant $K_0$. We will add some diagonal entries to $A$, keeping it symmetric and binary with off-diagonal entries of its square at most one. A diagonal entry contributes one to its row sum. Recompute $N_i,d_i,f_i,B,M_i,g,s_i,ell_i$ after each change. Section 3 applies throughout.

== A matching exchange

Fix a small $epsilon>0$. In the original graph call $i$ heavy if $ell_i>epsilon q$ and let $H$ be the set of heavy vertices. As in §10, $abs(H)=O_(epsilon)(1)$. Call $i,y$ partners when both directed gaps are at least $5epsilon q$, allowing $i=y$. Each point has $O_(epsilon)(1)$ partners. Indeed $abs(M_i)=O(q)$ and the pair count in §9, or simply the codegree bound, gives
$ sum_y g(y,i)^2 <= abs(M_i)^2+(q+O(1)) abs(M_i)=O(q^2). $

Suppose $i,y$ are light partners, meaning that neither is heavy. If $a in N_i$ is outside $M_y$, then $a!=y$ since a positive gap rules out adjacency. Their rows meet. The rectangle bound $5epsilon q<=g(y,i)<=R_(a y)<=ell_a+ell_y+O(1)$ forces $a$ to be heavy. Thus $g(i,y)>=q-O_(epsilon)(1)$, and likewise in reverse. In particular any three-edge walk from $i$ to $y$ has both internal vertices heavy.

Two light partner pairs $(v,i)$ and $(w,j)$ cannot have the two edges $v w$ and $i j$ with $v!=j$. Indeed in $N_v times N_j$ the row at $w$ and column at $i$ contribute at least $g(j,w)+g(v,i)-1>=2q-O_(epsilon)(1)$. The product identity gives $R_(v j)<=q+2epsilon q+O(1)$.


#exchange

Take a maximal matching of distinct light partner pairs. Delete all edges inside $H$ and add the matching. A new square using one added edge is excluded by the internal-vertex condition. A square using two would violate the preceding prohibition. By extremality the matching size is $O_(epsilon)(1)$, bounded by the deletions. Consequently only $O_(epsilon)(1)$ points are incident to any distinct light partner pair. Each such pair meets the matching and each matched endpoint has boundedly many partners.
#mapref("MissingPairs.central    ·    no_parallel    ·    exchange_bound")

#pagebreak()
= 13. Concentrating the remaining shortfalls

Exclude the heavy vertices, their partners, endpoints of light partner pairs with distinct ends, and common neighbors of two different heavy vertices. This exceptional set has size $O_(epsilon)(1)$. Every other vertex $v$ is light and its only possible partner is itself. This is where maximality of the preceding matching and the bound on the number of partners both enter. If it is its own partner, it has no triangle, since a triangle would supply two heavy neighbors. It also satisfies $f_v>=1$ by the row sum of $B$.

Add a loop at each such self-partner outside the exceptional set. This preserves the codegree bound. A loop at a triangle-free vertex can only increase the codegree with neighbors that had no common neighbor with it. Two new loops cannot be adjacent by §12. Each added loop lowers a positive shortfall by one. The total absolute shortfall is still $O(q)$ and the negative part still has bounded mass.

For a nonexceptional $v$ the updated quantities satisfy
$ ell_v<=epsilon q+O(1), quad max_i g(v,i)<=5epsilon q+O(1). $
Indeed, adding loops can only remove missing pairs and adds at most one member to each row. Originally the directed gaps differed by $O(1)$ by §3. The only possible large pair was the diagonal one, and that gap becomes zero upon adding the loop.

== Counting within one missing row

Let $v$ be nonexceptional with $f_v=t>=1$, and put $U=M_v$, $S_+={i:f_i>0}$. We claim
$ sum_(x in U) abs(M_x inter U) >= t q^2-O(epsilon q^2+q), $
where the implicit constants may depend on $K_0$, independently of $epsilon$. For this estimate first show
$ sum_i g(v,i)^2 = O(epsilon q^2+q). $
Split $N_v$ into $W=N_v inter S_+$ and its complement in $N_v$. For the complement, the sum of its contributions to the gaps is at most $sum_(x in N_v)(1+ell_x)=O(q)$ by bounded weights and the codegree bound. Each contribution is $O(epsilon q+1)$. For $W$, the sum of squares is
$ sum_(x,y in W) abs(M_x inter M_y)=O(abs(W)q), $
since the diagonal terms are $O(q)$ each and distinct $x,y$ share $v$, giving a bound $O(1)+ell_x+ell_y$ by §3. Now $abs(W)<=ell_v$ and $(a+b)^2<=2a^2+2b^2$ prove the estimate.

#mapref("MissingPairs.exceptions    ·    loop_thin    ·    moment")

#pagebreak()
= 14. From typical rows to all rows

To finish the claim of §13 set $a_i=g(i,v)=abs(N_i inter U)$. As in §9,
$ a_i <= t+g(v,i)+max(-f_i,0). $
The gap square sum from §13, the bound on the negative part, and $sum_i g(v,i)=sum_(x in N_v) abs(M_x)=O(epsilon q^2+q)$ give
$ sum_i a_i^2 <= t^2 q^2+O(epsilon q^2+q). $
In particular the square of the constant term contributes $n t^2$. As $abs(U)=q t+O(epsilon q+1)$, the pair identity of §9 gives the claim.

The ordered pairs of misses within $U$ involving a vertex outside $S_+$ number at most $2 sum_(x in U ∖ S_+) (1+ell_x)$. This is $O(epsilon q^2+q)$ because $sum_(x in U)ell_x=sum_i p_i g(i,v)$ and the reverse gaps are also bounded by $5epsilon q+O(1)$. Thus
$ abs(M_v inter S_+)^2 >= t q^2-O(epsilon q^2+q). $

Choose $epsilon$ small enough to ensure $abs(M_v inter S_+)>0.9q$ for all large $q$. Three such positive nonexceptional vertices in the same row are impossible. Their pairwise common misses number at most $2epsilon q+O(1)$ by §3, but $abs(S_+)<=2q+O(1)$. Hence each row has at most two nonexceptional positive points. The bounded exceptional set now gives $ell_i=O(1)$ *everywhere*, fixing $epsilon$ from here on. By the missing row sum this excludes negative shortfalls.

== Saturating the diagonal

Add as many further loops as possible subject to the codegree bound. The positive neighborhood totals remain bounded, since all old weights only decrease and each row gains at most one new point. Thus there are still no negative shortfalls. Every unfilled diagonal is blocked by a three-edge walk from the vertex to itself. Indeed a new loop at $i$ would otherwise cause no repeated common neighbor. Every absent off-diagonal entry is also blocked by a three-edge walk from the original extremizer.

It follows that $g(i,y)=O(1)$ everywhere. When $A_(i y)=1$ it is zero. Otherwise choose a three-edge walk $i,a,b,y$. Then $a!=y$ and $a,y$ share $b$, so $g(y,i)<=R_(a y)=O(1)$ by §3. The gaps differ by $O(1)$, completing the argument.

#boxnote[At this point both the neighborhood shortfalls and all the gaps are uniformly bounded. All further arguments use the saturated rows. The new loops affect the remaining budget one for one.]
#mapref("MissingPairs.lower_cube    ·    two    ·    prepared")

#pagebreak()
= 15. The shape of the deficient rows

Use the saturated matrix from §14. Write $lambda=tr A$ for the number of loops, and $F=sum_i f_i$. Since the off-diagonal edges never changed,
$ F+lambda=(q+1)n-2e(G)<=2q-4. $
For each $v$ with $f_v=t>0$, repeat §§13–14 with the bounds on neighborhood totals and gaps now absolute. The error $O(epsilon q^2+q)$ becomes $O(q)$. Consequently
$ t q^2-O(q) <= sum_(x in M_v) abs(M_x inter M_v)
  <= q sum_(x in M_v) f_x +O(q), $
and $abs(M_v inter S_+)^2>=t q^2-O(q)$. Since the mass is at most $2q-4$, the first inequality gives $t<=2$ by integrality. The two inequalities together show there is at most one vertex of weight two. Indeed if $t=2$, all but $O(1)$ of the positive mass is in $M_v$. A second such vertex would have at least $sqrt(2)q-O(1)$ common misses with $v$, whereas §3 gives at most $q+O(1)$.

Put $S={i:f_i=1}$ and let $d in {0,1}$ count weight-two vertices. We have
$ abs(S)+2d=F, quad abs(M_v inter S) >= q f_v-O(1) quad (f_v>0). $

== One large packing, or two

Call $P subset.eq S$ a packing if the rows $N_i$ for $i in P$ are pairwise disjoint. A packing has at most $q+1$ members, by counting its $q abs(P)$ distinct points.

Suppose two unit rows meet. Their missing sets have only $O(1)$ common points by §3, whence $abs(S)>=2q-O(1)$. Three pairwise meeting unit rows are impossible, since their three missing sets would require $3q-O(1)$ unit points by inclusion-exclusion. Thus all the other unit rows meeting a fixed one form a packing. There are at least $abs(S)-1-(q+O(1))>=q-O(1)$ of them. Extend them to a maximal packing $P$.

Every unit row outside $P$ meets some member of $P$. It misses only $O(1)$ other members, since those misses are shared with the member it meets. Therefore the outside units have $q-O(1)$ misses each in $S ∖ P$, whose size is $q+O(1)$. Two such rows cannot meet. They form a second packing, itself maximal because each member of $P$ has already used up $abs(P)-1$ of its $q+O(1)$ misses within $P$.

#mapref("ResidualPacking.prepare_data    ·    Data.contact_pack    ·    Data.outside_maximal")

#pagebreak()
= 16. Counting the uncovered pairs

Let $P$ be any maximal packing of size $p=q+1-k$ with $k=O(1)$. Write
$ U=V ∖ union_(i in P) N_i, quad abs(U)=k q+2, quad a_v=abs(N_v inter U). $
For $v in P$ we have $a_v=0$. Otherwise, with $rho_v=abs(M_v inter P)$,
$ a_v=k-f_v+rho_v. $
In fact each of the $p-rho_v$ packed rows meeting $N_v$ covers precisely one of its points, and the covered points are distinct.

Each unit row in $P$ misses $q+O(1)$ points, including all $p-1$ other members of $P$. Hence $sum_(v in.not P)rho_v=O(q)$. Among outside units $rho_v=O(1)$ by maximality as in §15. For full rows the same follows from $abs(M_v)=O(1)$. Thus all but $O(q)$ rows have $a_v=k$. Apart from the possible double shortfall, whose contribution is at most $q^2$, even the exceptional rows have $a_v=O(1)$.

== The gap between two counts

Count ordered pairs of distinct points of $U$ occurring in the same row. The count from the rows is at most
$ sum_v a_(v)(a_v-1) <= (k(k-1)+d)q^2+O(q). $
Counting from the pairs themselves gives the exact equality
$ sum_v a_(v)(a_v-1)=abs(U)(abs(U)-1)-sum_(x in U) abs(M_x inter U). $
As $abs(M_x)=q f_x+O(1)$, the last sum is at most $q F+O(q)$. For any fixed nonnegative integer $b$ with $F<=b q+O(1)$, comparison yields $k<=b+d$. To see the rounding explicitly, divide by $q^2$ to obtain $k^2-b<=k(k-1)+d+O(1/q)$. All the main terms are integers, so for large $q$ the error cannot change the conclusion.

If the two packings of §15 exist, apply this with $b=2$ to each. Then
$ F=abs(S)+2d>=2(q-1-d)+2d=2q-2, $
a contradiction. So no two unit rows meet. Thus $S$ itself is a packing. A double shortfall is impossible since it would require at least $2q-O(1)$ members of $S$. We have $F=abs(S)<=q+1$. If $S$ is nonempty then $abs(S)>=q-O(1)$ by §15 and the bound with $b=1$ gives $k<=1$.

#boxnote[The only possible positive shortfalls are single units in a packing of size $q$ or $q+1$. The empty packing remains possible at this stage.]
#mapref("ResidualPacking.Data.gap    ·    one_pack    ·    no_double    ·    positions")

#pagebreak()
= 17. The last point in the packing

Take $P=S$, and first suppose $p=q$. Here $abs(U)=q+2$. We need every point of $P$ to belong to $U$, including points carrying a loop. Write
$ e=abs(P ∖ U), quad abs(U inter P)=q-e, quad abs(U ∖ P)=e+2. $
Since $f$ is the indicator of $P$, $s_i=abs(N_i inter P)<=1$. It is one precisely for $i in.not U$. Each unit row misses exactly $1+q+s_i$ points, $q-1$ of them in $P$. Summing the remainder gives
$ sum_(v in.not P) rho_v = 2q+e. $

== The first bound leaves one possibility

Every full row has at most two misses and $a_v=1+rho_v$. Thus the ordered pair count of §16 is at most $3(2q+e)$. On the other hand, inside $U$ there are at most $(q-e)^2$ ordered misses with both ends in $P$ and at most $4(e+2)$ with at least one full endpoint. Consequently
$ (q+2)(q+1)-(q-e)^2-4(e+2) <= 3(2q+e). $
If $2<=e<=q$, then $e^2<=(q+2)e-2q$. Substitution gives $q(e-1)<=9e+6$, impossible for large $q$. Thus $e<=1$.

== Counting again on a set of size three

Each full row contains at most one element of $P$, hence at least $rho_v$ points of $U ∖ P$. In particular
$ sum_(v in.not P) rho_(v)(rho_v-1) <= (e+2)(e+1). $
The exact expression $a_(v)(a_v-1)=2rho_v+rho_(v)(rho_v-1)$ improves the previous upper bound to $2(2q+e)+(e+2)(e+1)$. At $e=1$ this gives $5q-11<=4q+8$, another contradiction. We conclude that $P subset.eq U$.

== Completing the matrix

For either $p=q$ or $p=q+1$, add one point incident to precisely $P$ among the old points and give it diagonal entry $q+1-p$. The matrix $C$ is symmetric, binary, and regular of row sum $q+1$. Old row pairs gain a common point only inside $P$, where they had none. The new row meets an old row at most once by packing, using $P subset.eq U$ when $p=q$. Its order is $q^2+q+3$ and
$ tr C=lambda+q+1-p<=3q-3-2p<=q-3. $
#mapref("ResidualPacking.Data.uncovered    ·    pad_new    ·    pad_obstruction")

#pagebreak()
= 18. The cycle trace bound

#boxnote[#labelt[Claim.] A symmetric binary matrix $C$ of order $q^2+q+3$ and row sum $q+1$, with distinct rows meeting at most once, has $tr C>=q-1$ if $4 divides q$ and $q>=4$. This contradicts §17.]

Put $Z=q I+J-C^2$. The diagonal vanishes, the off-diagonal entries are binary, and every row sums to two. Thus $Z$ is the adjacency matrix of a disjoint union of cycles. Also $C Z=Z C$. Here we use both the constant and alternating directions in the residual cycles, following the cycle analysis of #link(web3)[Howe and coauthors] and the joint Lean proof.

== Two traces

On the eigenspace of $Z$ with eigenvalue $2$, use one constant indicator per cycle. The trace of the restriction of $C$ is the sum of the row sums $r_s$ of the diagonal blocks on the individual cycles $s$. One eigenvalue is $q+1$ on the all-ones vector. On the orthogonal complement within this space, $C^2=(q-2)I$. Since $q-2$ is two modulo four, it is nonsquare. The eigenvalues $plus.minus sqrt(q-2)$ occur with equal multiplicity, since this space and its operator are rational. Hence $sum_s r_s=q+1$.

For eigenvalue $-2$ of $Z$ use the alternating vector on each even cycle. Let $b_s$ be the alternating sum in row zero of its diagonal block, indexed cyclically from zero. Set $b_s=0$ on odd cycles. The trace in this space is $sum_s b_s=0$, since here $C^2=(q+2)I$ and $q+2$ is also nonsquare. In both calculations the diagonal coefficient on a cycle is read off at its vertex zero. The intervening off-diagonal blocks contribute nothing to the trace.

== How often a cycle edge changes value

For a diagonal block $D$ of length $l$ put $e_i=D_(i,i+1)$, with indices modulo $l$. Commuting with the cycle adjacency matrix implies
$ D_(i j)-D_(i-1,j-1)=D_(i-1,j+1)-D_(i-2,j). $
Thus this difference depends only on $i+j$. If $e_(i-1)=0$ and $e_i=1$, every entry on the antidiagonal of sum $2i+1$ is one. When $l$ is odd these sums are distinct, giving at most $r_s$ upward changes. When $l$ is even they have multiplicity at most two and use only odd columns of row zero, giving at most $2(r_s-b_s)/2$ upward changes. Downward changes are equally numerous. The total number of changes on all cycles is at most $2 sum_(s)(r_s-b_s)=2(q+1)$. Using the alternating trace is important here. The weaker estimate $4(q+1)$ would only force $q-3$ loops, compatible with the endpoint in §17.
#mapref("CycleTrace.transition_bound    ·    row_trace    ·    alternating_trace")

#pagebreak()
= 19. Parity and the remaining perfect matching

For each index $i$ let $i^-,i^+$ denote its two neighbors on its cycle in $Z$. The relation $C^3=q C+(q+1)J-C Z$ gives
$ (C^3)_(i i) = q C_(i i)+(q+1)-C_(i,i^-)-C_(i,i^+). $
Modulo two the left side is $sum_j C_(i j) C_(j j)$ by symmetry and binarity. If the two cycle entries agree, this is odd and $i$ sees at least one loop. Otherwise $i$ accounts for a change counted in §18. Summing yields
$ q^2+q+3 <= (q+1) tr C+2(q+1). $
This implies $tr C>=q-1$, as promised. Both nonempty packings are excluded.

== The empty packing

Return to $A$ of order $n=q^2+q+2$. All shortfalls are zero. Since $abs(M_i)=1$ everywhere, $B$ is a symmetric permutation matrix with $B^2=I$, and
$ A^2=q I+J-B, quad A B=B A. $
On the two eigenspaces of $B$ perpendicular to the constant vector, $A^2$ acts by $q-1$ and $q+1$, respectively. Both are nonsquares when $q=2^m$, $m>=4$. The first is congruent to three modulo four. If $q+1=a^2$ then $a-1,a+1$ would be powers of two differing by two, hence $2,4$, forcing $q=8$.


#signfig

The rational trace argument of §18 now gives $tr A=q+1$, odd. This is impossible. The sum of the entries is $n(q+1)$, even, and its parity is the parity of the trace. This finishes the contradiction for every sufficiently large binary order.

== A denominator-free form

For the Lean proof put $X=n A-(q+1)J$. Then $J X=0$ and $X^3=n^2 X(q I-B)$. For $t in {1,-1}$ put $Y_t=X(I+t B)$. Since $(I+t B)^2=2(I+t B)$,
$ Y_t^3=(2n)^2 (q-t)Y_t. $
The possible nonzero eigenvalues are irrational opposites. Both traces vanish, and $Y_1+Y_(-1)=2X$ gives $tr A=q+1$. This treats both parities of the exponent. The determinant argument modulo three used for $q=4^k$ requires $q$ to be one modulo three.
#mapref("CycleTrace.matrix_trace_bound    ·    BinaryOrders.regular_trace    ·    no_flat")

#pagebreak()
= 20. The explicit threshold in Lean

The file #lean("BinaryOrders.lean") gives a finite proof of the theorem on the first page. It imports the pinned statement module and Mathlib. The pencil completion in #lean("Trim.restore") and the merger argument supply the needed stability internally. The degree lower bound used in the gap argument is $q/9$ and the uniform rectangle bound is $4650q$. These are sufficient for the finite analogues of §§5–11.

== From the power saving to a constant

The auxiliary scale is the least integer $L$ with $q<=L^3$. For $u>=5$ and $(8 dot 10^26 u^5)^3<=q$, the inequalities $8 dot 10^26 u^5<=L$ and $L^3<=8q$ give $10^26 u^5 L^2<=q$. The finite estimate is $p_v u<=1000q$. Taking the first failing value of the cutoff parameter and bounding the next product by $1002q$ gives
$ p_v^15 <= 10^126 q^14. $
For $q>=10^726$ this implies $10^40 p_v<=q$. The finite argument of §§10–11 then gives $p_v<10^40$. The squared signed shortfalls are bounded by $K=10^80$.

== Loop saturation and packing

For readability, rename the constants in the final estimates as
$ L_0 &= 20K^2 (200000K)^2, & D_0 &= (2+5 L_0^3)K, \
  T &= K+2+2(D_0+K), & Q_0 &= 10^5 K(5L_0^3+K). $
It suffices to take $q$ at least
$ Q = 10^726+Q_0+D_0+K+2+10^(4)(100+46K T)^2+10^4 K T. $
The five groups of terms enforce entry into the bounded regime, preparation of the loops, the local shortfall constraint and the two packing estimates. Lean checks $Q<=2^7710$ by kernel computation. The final counting argument then uses only $4 divides q$ and the nonsquareness of $q+1$ to exclude every extremizer with at least $E+3$ edges satisfying two routes.

#boxnote[#labelt[An additional consequence.] For any integer $q>=Q$ divisible by four with $q+1$ nonsquare, either $ex(n,C_4)<=E+2$ or *every* extremizer admits a nonedge creating exactly one four-cycle. This structural conclusion uses no field. The binary field is needed for the small-excess case of §1.]

#mapref("CriticalOrders.cutoff    ·    BinaryOrders.no_two_routes    ·    sufficient")

#pagebreak()
= Sources and verification

#labelt[Formal statement.] The #link(web4)[pinned formal-conjectures statement] asks whether every sufficiently large graph with more edges than the extremal number has at least two four-cycle subgraphs. The proof checks its literal negation. The stronger pointwise theorem with graph witnesses is #lean("BinaryOrders.exact_result").

#labelt[Collaboration.] This is an exposition of a joint Left To Solve argument with an additional result for odd exponents. The team lead \@thehalvo assembled the #link("https://github.com/lefttosolve2/open-math-agents/pull/273446")[powers-of-four proof in PR 273446]. This note and the binary-order file were prepared locally for \@nikcron. The local proof and the team submission have different content. No separate filing of the same target was made.

== Guide to the Lean sources

The following links identify source records. Their Lean declarations have been checked together locally. The source comments preserve earlier references and attributions.

- The #wiki("b6a69f9e8b097871d06f")[orientation and polarity arguments], #wiki("6e7a43bcc4b7fdfe32e5")[critical degrees], #wiki("b39f33cfde49057e7a85")[pencil completion], #wiki("ff40de29a531e4da259a")[center merger] and #wiki("37d1c3f588b5f3209cca")[row and column inequalities] lead to the #wiki("1492c79b538678c1f185")[linear rectangle bound].
- The #wiki("cf62a0aba80fef5fccfa")[defect estimates] of \@bravehon8690 were adapted for the weaker minimum degree in the #wiki("edc8a83188808ad5d60f")[power saving]. The #wiki("79bf4d9e7761fd8c1aba")[uniform bound] and #wiki("e945641ba0538bd11969")[transfer to looped rows] are due to \@thehalvo.
- The #wiki("8438afbdb89600c0027e")[missing-pair counts], #wiki("c3e02d403f04f88dfd98")[matching exchange], #wiki("f04c041cbcaea5b65856")[loop placement] and #wiki("4752506b5080bfdbdd75")[saturation] supply the input to the #wiki("e10d98f6247dda317892")[uncovered-pair count] and #wiki("57924083c1dc4528632c")[packing conclusion]. The #wiki("9537bb49fdd877f8cf35")[cycle trace bound] uses the alternating direction as well as the constant one.
- The #wiki("d576e9002e1a5b950722")[matching argument] by \@thehalvo uses a determinant modulo three. The #wiki("6b2bb2a70e447745b504")[binary extension] uses two traces instead. The #wiki("0ea95009ca7662362fa1")[copy-count comparison] turns the negation into exact witnesses.

== Literature

#link(web1)[J. He, J. Ma and T. Yang, _Some exact results on 4-cycles: stability and supersaturation_], Theorem 3.1. See also #link("https://arxiv.org/abs/1912.00986v1")[the first preprint], §10.

#link(web2)[B. Ning and M. Zhai, _Counting substructures and eigenvalues II: quadrilaterals_], first preprint, introduction. This is the source for the earlier announcement.

#link(web3)[W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer, _Four-cycles one edge above the extremal threshold_], especially §§2, 3 and 9.

#v(3pt)
#text(size:9.2pt,fill:muted,font:sans)[Lean 4.33.1 · The project checker accepted the local binary proof. The axiom audit used only propositional extensionality, classical choice and quotient soundness.]
