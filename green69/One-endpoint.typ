#set document(title:"One endpoint in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ONE FIXED ROLE]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#v(6pt)
#tag[RESEARCH NOTE  ·  INCIDENCE GEOMETRY]
#v(11pt)
#text(size:29.5pt,weight:"bold",font:"Libertinus Serif")[One endpoint in the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Let $A$ be a set of $n$ points in the real plane, at most $k$ on any line. Suppose at least $delta n^2$ ordered pairs determine a line containing a third point of $A$.

If the *first point alone* of every counted pair belongs to a union of $r$ convex boundaries, then at least $c(k,delta,r)n$ points of $A$ lie on a cubic. The same holds for one arbitrary curve of degree at most $r$. There is no restriction on the other point or the witness.
]
#fig(114pt,{
  for i in range(0,40) {
    let a=i/40
    let b=(i+1)/40
    seg((8+35*a*a)*1pt, (98 - 86*a)*1pt, (8+35*b*b)*1pt,(98 - 86*b)*1pt,c:accent,th:1.75pt)
  }
  for (a,y,z) in ((0.09,36pt,0.40),(0.37,90pt,0.72),(0.59,58pt,0.52),(0.71,10pt,0.61),(0.95,96pt,0.35)) {
    let x=(8+35*a*a)*1pt
    let v=(98 - 86*a)*1pt
    let u=(154+19*a)*1pt
    seg(x,v,u,y,c:muted,th:0.68pt)
    dot(x,v,[],c:accent)
    dot(u,y,[],c:col)
    dot(x+(u - x)*z,v+(y - v)*z,[],c:col)
  }
  place(top+left,dx:7pt,dy:6pt,text(size:12.3pt,fill:accent)[$P$])
},[#labelt[One marked role.] The #text(fill:accent)[green point] on each triple is called the pivot. Put restrictions only on these pivots. The #text(fill:col)[two other marks] may appear in any order along the line.])

== The route through small configurations
Freeze a bounded number of pivots. A single algebraic curve meets one of the free ends of *every* sufficiently dense small pattern with those pivots. The curve works even as all the free positions and the pattern itself change. We prove this using two infinitesimal motions and a finite rectangle theorem over fields.

An angular sweep puts many triples into such small patterns with the same pivots. Their common curve now supplies the second role needed for the two-endpoint theorem in the companion note.

== Scope
For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights]. We give equivalent questions about partitions and about four-cycles in a union of matchings. The Lean proofs include their prerequisites.
#pagebreak()
= 1. The conclusion and its hypotheses
For $X,Z subset.eq A$, write $P_A (X,Z)$ for the ordered pairs of distinct points $(x,z) in X times Z$ whose line contains another point of $A$. A cubic means the zero set of a nonzero real polynomial of total degree at most three. We say that $A$ has _linear cubic capture_ if one cubic contains $c n$ or more of its marks for a positive constant depending only on the stated parameters.

== A partition condition
We say $P subset.eq A$ has crossing bound $J$ in $A$ if for each integer $m$ with $1<=m<=n$ there is a partition of $P$ into nonempty blocks such that
$ abs(B) <= m, quad m times ( "number of blocks" ) <= J n, quad
  "each line crosses at most " J " blocks." $
A line crosses $B$ if both of its *closed* halfplanes meet $B$. Even a single mark on the line counts. Blocks need not be consecutive in any common order, and the partitions at different scales need not be nested.

#theorem(1,[One endpoint])[
Fix $k,J$ and $delta>0$. Suppose $P$ has crossing bound $J$ in $A$ and $abs(P_A (P,A))>=delta n^2$. Then $A$ has linear cubic capture, with constant depending only on $k,J,delta$.
]

We use two facts from _Two endpoints in the inverse orchard problem_.

+ Any $P$ covered by $r$ convex boundaries has crossing bound $r(4k+4)$. Here each point on a given boundary need only have a supporting line for the marks on that boundary. In particular flat edges are allowed.
+ If a nonzero polynomial of total degree at most $r$ vanishes on $P$, then $P$ has crossing bound depending only on $k,r$. This includes reducible curves, isolated points and singularities.

These give the two assertions on the first page. There is also no loss in requiring a positive proportion of the rich lines to meet $P$, since each rich line gives at most $k(k-1)$ ordered pairs and any rich line meeting $P$ contributes to $P_A (P,A)$.

#mapref("GreenFreeze.one_crossing, one_cover, one_curve")

== A useful consequence
For instance, consider all the points of $A$ having a rich neighbor set of size at least $epsilon n$. If at least $epsilon n$ of these points lie on the boundary of their own convex hull, take just these as $P$. The theorem applies with $delta=epsilon^2$ even if none of $P$ lies on the outer face of $A$, and even if hardly any rich line contains two points of $P$.

#pagebreak()
= 2. Passing from pairs to a table
A _table_ is a set $T subset.eq X times P times Z$ of triples of distinct collinear points, with $X,P,Z$ pairwise disjoint subsets of $A$. We impose the partial Latin condition that any two coordinates determine the third. We use $(x,p,z)$ for a record, calling $p$ its pivot and $x,z$ its ends. A table is _simple_ if distinct records have distinct carrier lines.

From the pairs of Theorem 1 we obtain a simple table, with a possibly smaller set of pivots, by choosing one triple per represented line and coloring points uniformly and independently with three colors. Some coloring retains at least a $1/27$ fraction in the prescribed roles. The line cap gives
$ abs(T) >= (delta n^2)/(27k(k-1)) . $
The partial Latin condition follows from simplicity. A subset of a set with crossing bound $J$ still has that bound. We can assume $k>=3$ and $n>0$ whenever a pair is required.

#theorem(2,[Table version])[
Fix positive integers $k,C,J$. Let $n^2<=C abs(T)$ and suppose the pivot set $P$ has crossing bound $J$ in $A$. Then $A$ has linear cubic capture, with constant depending only on $k,C,J$.
]

Theorem 2 permits several records on a line. By the preceding paragraph it implies Theorem 1. The proof uses two inputs.

== Input I. Two bounded crossing roles
If $abs(P_A (U,V))>=epsilon n^2$ and both $U,V$ have crossing bounds at most $K$, then $A$ has linear cubic capture with constant depending only on $k,epsilon,K$. This is the two-endpoint theorem of the companion note. Its proof uses concurrent arrays and counts of Reidemeister configurations. It permits arbitrary witnesses in $A$.

In the application $V=P$ and $U$ is cut out by a polynomial obtained from a small subset of $P$. The degree bound may be extremely large. It is essential that it is independent of $n$.

#mapref("GreenBlocks.marked_latin, crossing_cubic, curve_partitions")
#pagebreak()
== Input II. Sparse agreements
Let $B$ be any set of at most $b$ points in the real plane with the same line cap $k$. Give its points two systems of arbitrary nonzero real weights $s,t$. As $b$ tends to infinity, uniformly in $B,s,t$, the number of ordered pairs $x!=z$ in $B$ satisfying
$ s(x)(x-p)=t(z)(z-p) quad "for some" quad p in B #h(12pt) "(2.1)" $
is $o_k (b^2)$. This is #web(webbase+"#L3846-L3868")[the agreement theorem of CongressionalInsights]. Its proof lifts the points to three dimensions using the weights. We include the full Lean source with its earlier credits in #lean("Layers.lean").

#mapref("OrchardRoots.Spatial.agreement_sparse")

== Why the weight condition appears
In the triples we study, $z-p=lambda_(x z) (x-p)$. The number $lambda_(x z)$ may vary with both ends. If it factors as $s(x)/t(z)$ even on a dense set of pairs, (2.1) excludes large examples.

We will see that factoring is unavoidable on a dense subfamily if there are two infinitesimal motions, independent at each end, in which the pivots are fixed. The first step is the following statement for a fixed integer $h$, independent of the line cap.

#theorem(3,[A balanced rectangle])[
Give each row $i$ and column $j$ of an $h times h$ grid a point $x_i$ or $z_j$ and an invertible real two-by-two matrix $M_i$ or $N_j$. Suppose $x_i != z_j$ and write $r_(i j)$ for a nonzero row normal to $z_j-x_i$. Assume that
$ r_(i j) N_j=lambda_(i j) r_(i j) M_i #h(14pt) "for every" i,j . $
For some absolute choice of $h$, there must be $i!=i'$ and $j!=j'$ with
$ lambda_(i j) lambda_(i'j')=lambda_(i j') lambda_(i'j) . #h(10pt) "(2.2)" $
]

Repeated rows and repeated columns are allowed. The four index positions must be distinct. The next three sections prove this assertion.

#mapref("GreenPivot.grid_bound")

#fig(106pt,{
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
  place(top+left,dx:11pt,dy:24pt,text(size:12pt)[$i$])
  place(top+left,dx:11pt,dy:60pt,text(size:12pt)[$i'$])
  place(top+left,dx:54pt,dy:90pt,text(size:12pt)[$j$])
  place(top+left,dx:149pt,dy:90pt,text(size:12pt)[$j'$])
},[#labelt[Fixing a corner.] If the upper left entry stays fixed, (2.2) writes the opposite entry as a row multiplier times a column multiplier. Only four entries of the grid are used afterward.])
#pagebreak()
= 3. Quadratic equations in a fixed space
We need a finiteness statement about elements of a field and their inverses. Work with an algebraically closed field $K$ of characteristic zero and any extension $L slash K$. For a finite dimensional $K$-subspace $V subset.eq L$ containing $1$, say $w$ satisfies the quadratic condition in $V$ if
$ q w in V " for some " q in V without setof(0), quad
 w^2+v=u w " for some " u,v in V . #h(7pt) "(3.1)" $
The first condition puts $w$ in a fraction field. Both conditions will come directly from the matrix equation of Theorem 3.

#lemma(4,[One vector space])[
All elements $w$ satisfying (3.1) lie in a single finite dimensional $K$-subspace $U$ of $L$.
]

Take an indeterminate $t$ and form the graded algebra $R=K[t V] subset.eq L[t]$. A basis of $V$ gives finite generation. In particular $t in R$. The fraction $t w$ is in the fraction field of $R$ since $(t q)(t w)=t(t q w)$. Moreover
$ (t w)^2-(t u)(t w)+t(t v)=0 , $
so it is integral over $R$.

The normalization of an affine domain over a field of characteristic zero is finite as a module. Hence there is a *common* nonzero $b in R$ such that $b t w in R$ for every $w$ in (3.1). Indeed clear the denominators of finitely many module generators. Let $s$ be the degree of $b$ as a polynomial in $t$, and $c$ its leading coefficient. The coefficient of $t^(s+1)$ in $b t w$ is $c w$. In $R$, all coefficients in this degree belong to the span $V^(s+1)$ of products of $s+1$ elements of $V$. Thus we may take
$ U=c^(-1)V^(s+1). #ending $

== The finiteness used here
By Noether normalization $R$ is finite over a polynomial ring $R_0$. Its fraction field is finite separable over that of $R_0$. The integral closure of the normal Noetherian ring $R_0$ in this extension is a finite $R_0$-module. Transitivity of integrality and inclusion of the two rings identify this with the normalization used above.

#mapref("GreenPivot.finite_normalization, quadratic_denominator, bounded_quadratic")

== Why both conditions matter
The monic quadratic condition alone allows all the square roots of $t-a$ as $a$ varies in $K$, in an algebraic closure of $K(t)$ with $V$ spanned by $1,t$. Quotients alone allow all the reciprocals of $t-a$ in the same example. The geometric equations provide both restrictions simultaneously.
#pagebreak()
= 4. Finitely many directions for units
#lemma(5,[Proportionality])[
If $w in L^times$ and both $w$ and $w^(-1)$ satisfy (3.1), then $w$ belongs to one of finitely many one-dimensional $K$-subspaces of $L$, depending only on $V$.
]

By Lemma 4 both elements lie in $U$. Choose a basis $e_1,dots,e_s$ for $U$ and write $w=sum_i a_i e_i$, $w^(-1)=sum_j b_j e_j$. The rank-one matrix $X=(a_i b_j)$ determines the direction of $w$ by any nonzero column. For every $K$-linear map $psi:L arrow.r K$, we have
$ sum_(i,j) X_(i j) psi(e_i e_j) = psi(1) . #h(12pt) "(4.1)" $
We claim that the matrices satisfying (4.1) and the vanishing of every two-by-two minor form a finite set.

== The obstruction at infinity
The corresponding homogeneous equations, with $0$ in place of $psi(1)$ for every $psi$, have only the zero solution over $K$. Indeed, a nonzero matrix of rank at most one factors as $c d^t$ with $c,d$ nonzero. The equations say that every $psi$ kills
$ (sum_i c_i e_i)(sum_j d_j e_j) . $
Linear functionals separate points. Neither factor can vanish, by independence of the basis, and $L$ is a field.

#boxnote[
Geometrically, (4.1) cuts the rank-one cone in an affine set whose projective closure misses the hyperplane at infinity. Such a set is finite. We give the field argument explicitly so that the finite conclusion does not need a projective dimension theorem.
]

Suppose we have an infinite sequence of distinct such matrices over $K$. In an ultrapower $E$ of $K$ along a nonprincipal ultrafilter on $NN$, take the matrix $Y$ of their classes. It satisfies all the same relations. Some entry must be outside $K$ since any finite list of constant classes occurs simultaneously on infinitely many indices.

#mapref("GreenPivot.no_at_infinity, scalar_tensor, constant_products")
#pagebreak()
== Specialization at a pole
Take a valuation ring $R$ of $E$ containing $K$ and excluding that entry. This uses the characterization of integral closure by valuation rings. Every element of $E$ integral over $K$ belongs to $K$ since $K$ is algebraically closed.

Choose a nonzero entry $a$ of maximal multiplicative valuation among the entries of $Y$, with the convention that $R$ consists of elements of valuation at most $1$. Then all entries of $a^(-1)Y$ belong to $R$, and $a^(-1)$ belongs to its maximal ideal. In the finitely generated $K$-algebra
$ S=K[a^(-1), "entries of " a^(-1)Y] subset.eq R $
the element $a^(-1)$ is a nonunit. Take a maximal ideal containing it. The residue field equals $K$ by the weak Nullstellensatz. Thus we have a specialization $S arrow.r K$ sending $a^(-1)$ to zero.

Under this specialization the normalized matrix $a^(-1)Y$ maps to a nonzero matrix, because one entry equals $1$. All its two-by-two minors still vanish. Dividing (4.1) by $a$ before specializing shows that this matrix satisfies the homogeneous equations. This contradicts the preceding page and proves Lemma 5. #ending

#mapref("GreenPivot.pole, residue_map, chart, bounded_units, quadratic_units")

== What the ultrafilter does
For a field $F$, the ultrapower along a nonprincipal ultrafilter $cal(U)$ on $NN$ consists of sequences modulo equality on a set belonging to $cal(U)$. Operations are coordinatewise. Every nonzero class has a representative nonzero on a set in $cal(U)$, where it can be inverted.

Equality of any finite collection of polynomial expressions on classes means that the equalities hold simultaneously on a set in $cal(U)$. This set is infinite. We use this elementary observation twice in the next section. In (4.1), the argument works for each $psi$ separately since the same matrix and the same specialization work for all $psi$.

The proof of Lemma 5 is insensitive to the dimension of $L$ over $K$. Finiteness of the list of products $e_i e_j$ is enough.

#pagebreak()
= 5. Proof of the rectangle theorem
Suppose Theorem 3 fails. For each positive integer $s$ choose a grid of size $s times s$ with no balanced rectangle. Give all variables arbitrary default values outside this grid. Take their classes entry by entry in a nonprincipal ultrapower of $RR$, then pass to its algebraic closure $K$.

We have obtained an infinite grid over $K$ with no balanced rectangle. Indeed the conditions at each fixed entry and the failure of (2.2) for each fixed choice of distinct rows and columns involve only finitely many identities and nonvanishings, all true for sufficiently large $s$. We take
$ r_(i j)=(-(z_j-x_i)_2,(z_j-x_i)_1) , $
so that normality has a fixed polynomial formula which is nonzero for distinct points.

== A generic column
Now pass along the columns of this infinite grid to an ultrapower $L$ of $K$. Write $z,N$ for the column data and $w_i$ for the class of $(lambda_(i j))_j$. The row data $x_i,M_i$ are constants over $K$. For every $i$ we have
$ r_i N = w_i r_i M_i , quad r_i !=0, quad w_i !=0 , $
where $r_i$ is the normal obtained from $z-x_i$.

Let $S$ be the $K$-span of $1$, both coordinates of $z$, all entries of $N$, $det N$ and $(det N)^(-1)$. Put $V=S^3$. This one space works for the entire, possibly infinite, collection of rows.

+ The vectors $r_i N$ and $r_i M_i$ have both coordinates in $S^2 subset.eq V$. The row $r_i M_i$ is nonzero, so a coordinate gives $w_i$ as a quotient as required by (3.1). Reversing the quotient gives the same property for $w_i^(-1)$.
+ As $r_i (N-w_i M_i)=0$, expanding the determinant gives
  $ w_i^2 + (det N)/(det M_i) =
    "tr"(N M_i^(-1)) w_i . $
  Both coefficients belong to $V$. Interchanging $N$ and $M_i$ gives the corresponding monic equation for $w_i^(-1)$. The entries of $N^(-1)$ lie in $S^2$ by the two-by-two inverse formula.

#mapref("GreenPivot.coupled.root, quadratic_of_coupled, bounded_frame")
#pagebreak()
== Two rows and two columns
Lemma 5 gives two distinct rows $i,i'$ and $c in K^times$ with $w_i=c w_(i')$. The equality holds on infinitely many columns of the grid over $K$. Pick any two distinct such columns. Their four entries satisfy (2.2), the required contradiction. #ending

#mapref("GreenPivot.infinite_rectangle, goodGrid, grid_bound")

= 6. From a rectangle to a dense family
#lemma(6,[A fixed corner])[
Let $G subset.eq I times J$ have density at least $eta>0$ in two finite nonempty sets. Give its vertices points and invertible matrices satisfying the hypotheses of Theorem 3 at each edge, with edge labels $lambda_(i j)$. Then some edge $(a,b)$ has at least $c_eta abs(I) abs(J)$ opposite edges $(i,j)$, meaning that all four entries of the rectangle exist and
$ lambda_(a b) lambda_(i j)=lambda_(a j) lambda_(i b) . $
]

Draw $h$ rows and $h$ columns independently and uniformly with replacement. The probability of seeing a complete grid is at least $eta^(h^2)$. In detail, for the sampled rows $i_1,dots,i_h$, let $alpha$ be their common neighbor density. Then
$ bb(E) alpha=bb(E)_j (deg(j)/abs(I))^h >= eta^h, quad
  bb(E) alpha^h >= (bb(E) alpha)^h . $
Apply Theorem 3 to every successful grid. Some fixed two distinct row positions and two distinct column positions give a balanced rectangle with probability at least $eta^(h^2)/h^4$. At those positions we sample independently a uniform first corner and a uniform opposite corner. Conditioning on the first corner proves the lemma with that same lower bound.

The random choices may give a repeated vertex. The identity still holds in this case and can be used without any deletion. #ending

#mapref("GreenPivot.grid_density, sampled_corner, resample, many_corners")

== Factoring on the opposite edges
The labels are nonzero. Put
$ s(i)=lambda_(i b), quad t(j)=lambda_(a b)/lambda_(a j) $
whenever defined, and set undefined weights equal to $1$. Every opposite edge satisfies $lambda_(i j)=s(i)/t(j)$. Thus Lemma 6 gives precisely the separated weights needed in Input II. The Lean proof uses an elementary density cutoff instead of the two convexity bounds, with a different positive constant.
#pagebreak()
= 7. Rigidity with the pivots fixed
For planar vectors put $[v,w]=v_1 w_2-v_2 w_1$. Call an assignment $u$ of velocities to the ends of the table a motion if it satisfies
$ [x-p,u(z)]=[z-p,u(x)] quad "for all" (x,p,z) in T . #h(7pt) "(7.1)" $
This is the linearization of $[x-p,z-p]=0$ with $p$ held fixed. No existence of paths realizing these velocities is required. A record is mobile under two motions $u,v$ if at each of its ends those velocities are linearly independent.

#theorem(7,[Sparse mobile tables])[
Fix $k$ and $H>=1$. For all sufficiently large $b$, a table on at most $b$ points with line cap $k$ that admits two motions making every record mobile has fewer than $b^2/H$ records. The $b$ points include the pivots.
]

Write $M_x$ for the matrix with columns $u(x),v(x)$ and similarly $N_z$ for the second end. Use just the ends that occur. They have invertible matrices by assumption. In each record we have $z-p=lambda(x-p)$ with $lambda !=0,1$. Since $z-x=(lambda-1)(x-p)$, equation (7.1) gives
$ [z-x,u(z)]=lambda[z-x,u(x)] , $
and likewise for $v$. These are exactly the matrix relations of Theorem 3.

Suppose $abs(T)>=b^2/H$. Distinct records give distinct pairs $(x,z)$, so the associated bipartite graph has density at least $1/H$. Its two parts have size product at least $b^2/H$. By Lemma 6 and the factorization above, at least $c_(1/H)b^2/H$ pairs satisfy (2.1) with a pivot from the same sample. Extend the weights to the other points by $1$. For sufficiently large $b$, this contradicts Input II. #ending

#mapref("GreenPivot.fit_dense, sparse_coupled  ·  GreenFreeze.to_frame, mobile_sparse")

The proof also applies to any subtable with its own pair of motions, with the same threshold on $b$. We next give a way to find the required motions whenever the ends avoid a single exceptional curve.
#pagebreak()
= 8. The exceptional curve
Fix a pattern of pairs $E$ on a finite set of named ends, and for each $e=(i,j) in E$ fix a pivot $p_e$ in the plane. The assignments $x=(x_i)$ satisfy
$ [x_i-p_e,x_j-p_e]=0 quad (e in E). #h(12pt) "(8.1)" $
We allow degeneracies in this auxiliary system. Call position $i$ blocked in a realization if its velocity cannot be assigned arbitrarily in a solution to (7.1) for the pattern.

#lemma(8,[A blocked position])[
Fix the pattern $E$ and position $i$. There is an integer $d$ such that for any choice of the pivots, a nonzero polynomial of degree at most $d$ vanishes at $x_i$ in *every* realization in which $i$ is blocked.
]

Here is a compactness argument for the uniformity in the pivot data. If the conclusion fails, for each positive integer $q$ choose pivot data $p^(q)$ such that no nonzero polynomial of degree at most $q$ covers the resulting set $B_q$ of blocked values of $x_i$. Form the ultrapower $K$ of $RR$ along a nonprincipal ultrafilter. The pivots are now constants in $K$.

For each nonzero polynomial $f in K[X,Y]$ fix representative sequences of its coefficients, giving real polynomials $f_q$. On the index set of pairs consisting of an integer $q$ and an $i$-blocked realization for $p^(q)$, impose the following conditions.

+ The projection $q$ belongs to each specified set from the first ultrafilter.
+ For each specified nonzero $f$, the representative $f_q$ does not vanish at $x_i$.

Every finite list of conditions is satisfiable. Indeed take $q$ greater than the sum of the degrees and in the required intersection, with each polynomial still nonzero. Then the product cannot vanish on all of $B_q$. Thus a second ultrafilter can contain all these conditions.

#mapref("GreenFreeze.blocked, frozen_generic, frozen_curve")

== Producing the motion
In the second ultrapower $L$, projection on $q$ embeds $K$. By construction the two coordinates of $x_i$ are algebraically independent over $K$. At each index choose a vector forbidden as the velocity at $i$, and denote its class in $L^2$ by $v$.

There is a $K$-derivation $D:L arrow.r L$ taking the two coordinates of $x_i$ to the corresponding coordinates of $v$. Indeed extend the coordinates to a transcendence basis, assign zero to the remaining basis elements, differentiate rational expressions, and extend over the separable algebraic extension. The derivation kills all pivot coordinates.

#pagebreak()
Differentiating (8.1) shows that the velocities $D x_j$, with $D$ applied coordinatewise, satisfy all equations (7.1) and take value $v$ at $i$. Choose representatives of those velocities. There are finitely many equations, so the representatives satisfy them simultaneously and take the forbidden value at an index in the second ultrafilter. This is impossible. #ending

The construction adapts the #web(webbase+"#L3971-L4212")[generic-point argument for infinitesimal motion] of CongressionalInsights. In the formal version the ultrafilter tests keep track of polynomial families and costs directly.

== Simultaneous independence
If no used end is blocked, there exist two motions independent at all used ends simultaneously. For one motion choose velocities so that it is nonzero at every such end. This is possible because the solution space is a real vector space and each prohibited kernel is a proper subspace. For a second motion avoid the inverse image of the span of the first velocity at each end. These too are finitely many proper subspaces, by surjectivity of the separate evaluations.

#mapref("GreenFreeze.simultaneous, two_motions")

#theorem(9,[Fixed pivots])[
Fix integers $k,H>=1$ and let $b$ be any sufficiently large integer depending on $k,H$. To each set $B$ of at most $b$ fixed pivots there corresponds a nonzero polynomial $F_B$ of degree bounded in terms of $b$ alone with the following property.

For any table on at most $b$ points, with line cap $k$ and pivots from $B$, the records with *both* ends off $F_B=0$ number fewer than $b^2/H$.
]

Take $b$ names for ends and a second list of $b$ names for pivots, repeating or padding as needed. A pattern is a subset of the ordered pairs of end names with an assignment of a pivot name to each pair. The partial Latin condition ensures the assignment is single valued. For each of the finitely many patterns and each end name, take the polynomial of Lemma 8 with the prescribed pivot positions. Their product is $F_B$. Its uniform degree bound follows by summing the bounds for this finite list.

In the subtable with both ends off $F_B=0$, give distinct names to distinct used ends. This subtable itself has a pattern on our list. No used end is blocked for that pattern. Simultaneous independence and Theorem 7 therefore give the required bound. #ending

#mapref("GreenFreeze.uniform_curve, mobile_outside, local_barrier")
#pagebreak()
= 9. An angular sweep
We now prove the geometric concentration statement that connects the small patterns of Theorem 9 to our entire table.

#lemma(10,[Concentration of ends])[
Let $T$ be a table on $A$ with $n^2<=C abs(T)$ and pivot set $P$ of crossing bound $J$, where $C,J>=1$. Suppose $W subset.eq A$ contains both ends of all records. For $n$ sufficiently large, there is a nonzero polynomial of degree at most $d(k,C,J)$ vanishing on at least $n/(8 C J)$ points of $W$.
]

Take
$ q=12 C J+1, quad D=2 C J, quad a=1+2 k (2 q + 1), quad H=4 D a^2. $
Choose a constant integer $m>=1$ large enough to use Theorem 9 with $b=a m$ and these $k,H$. We take $n>=m$. Choose a partition of $P$ at scale $m$ with crossing bound $J$.

== Counting the angular comparisons
For $x,w in A$ mark a block $B$ if it crosses one of the vertical lines through $x$ and $w$, or, for $x!=w$, their joining line. Write $N_B (x)$ for the set of $w$ that mark the block with $x$. Each ordered pair marks at most $3J$ blocks. Hence
$ sum_B sum_(x in A) abs(N_B (x)) <=3 J n^2 . #h(12pt) "(9.1)" $
Call $x$ crowded at $B$ if $abs(N_B (x))> q m$. For each block and each end $x$ in a fixed role there are at most $m$ records, since each pivot determines the other end. Discard all records with a crowded end in their pivot block. By (9.1) the cost is at most
$ 2m (3J n^2)/(q m) <= n^2/(2C) . $
Thus at least $n^2/(2C)$ records remain. There are at most $J n/m$ blocks, so some block $B$ has a set $G$ of surviving records with
$ abs(G) >= m n / D . #h(12pt) "(9.2)" $

#mapref("GreenFreeze.tags_card, crowded_sum, short_mass, focus")
#pagebreak()
== Rank displacement within one block
Fix $p_0 in B$. For each $y in A$, let $sigma_0 (y)$ be the slope from $p_0$ to $y$, assigning $0$ in the vertical case, including $y=p_0$. Let $r(y)$ count the marks with strictly smaller slope.

Suppose $(x,p,z) in G$ and $sigma_0 (w)$ lies in the closed interval between $sigma_0 (x)$ and $sigma_0 (z)$. Then
$ w in N_B (x) union N_B (z) . #h(12pt) "(9.3)" $
If $w=x$ or $z$, the joining line $x z$ contains $p$, so the block is marked. Otherwise suppose (9.3) fails. The three verticals miss the block in the sense of crossings, so the denominators of the three slopes have fixed nonzero signs as the observation point varies in $B$. For distinct $x,w$ and observation point $y$,
$ sigma_y (w)-sigma_y (x)=([x-y,w-y])/((x_1-y_1)(w_1-y_1)) . $
The numerator is an affine function of $y$ vanishing on the line $x w$. If its line does not cross the block, the two slopes retain a fixed strict order. The same holds for $w,z$. At $p_0$ these orders place $w$ strictly between them. At $p$ the slopes of $x,z$ are equal, a contradiction.

#fig(122pt,{
  seg(12pt,88pt,172pt,8pt,c:muted,dash:true)
  seg(44pt,98pt,108pt,40pt,c:accent)
  seg(44pt,98pt,172pt,8pt,c:accent)
  seg(44pt,98pt,135pt,25pt,c:col)
  seg(0pt,100pt,162pt,10pt,c:col,th:0.65pt,dash:true)
  seg(12pt,88pt,44pt,98pt,c:accent,th:2.4pt)
  dot(12pt,88pt,[$p$],dx:-4pt,dy:-17pt)
  dot(44pt,98pt,[$p_0$],dx:8pt,dy:3pt)
  dot(108pt,40pt,[$x$],dx:-4pt)
  dot(135pt,25pt,[$w$],c:col,dx:10pt,dy:7pt)
  dot(172pt,8pt,[$z$],dx:9pt,dy:-4pt)
},[#labelt[A change of order.] The lines of sight from $p_0$ to $x$ and $z$ enclose $w$. Moving the observation point to $p$ forces an equality with one of those two sights, unless a vertical is crossed.])

Both neighbor sets have size at most $q m$. Since the difference of the two ranks counts marks in a half-open interval of slopes, we obtain
$ abs(r(x)-r(z)) <= 2 q m . #h(12pt) "(9.4)" $
Distinct slopes attained on $A$ give distinct ranks. Each rank therefore belongs to at most $2k$ marks, counting the vertical and horizontal lines together at slope zero.

#mapref("GreenFreeze.order_preserved, middle, spread, place_fiber")

#pagebreak()
== The same polynomial in all windows
Assign each record of $G$ to the index
$ j=floor(min(r(x),r(z))/m) . $
Both ranks belong to $[j m,j m+(2q+1)m)$ by (9.4). There are at most $floor(n/m)+1<=2n/m$ indices. Each window of ranks contains at most $2k(2q+1)m$ marks. Even after adjoining the whole pivot block $B$ we use at most $a m=b$ points per window.

#fig(106pt,{
  for i in range(0,22){
    seg(7pt + 8pt*i,43pt,7pt+8pt*i,50pt,c:muted,th:0.65pt)
  }
  for (x,y) in ((7pt,15pt),(39pt,27pt),(71pt,65pt),(103pt,77pt)){
    seg(x,y,x+72pt,y,c:accent,th:1.75pt)
    seg(x,y - 3pt,x,y+3pt,c:accent)
    seg(x+72pt,y - 3pt,x+72pt,y+3pt,c:accent)
  }
  dot(47pt,46pt,[],c:col)
  dot(103pt,46pt,[],c:col)
  seg(47pt,27pt,47pt,46pt,c:col,dash:true)
  seg(103pt,27pt,103pt,46pt,c:col,dash:true)
  place(top+left,dx:71pt,dy:87pt,text(size:12.3pt,fill:muted)[rank])
},[#labelt[Assign each pair once.] Windows overlap. The lower rank chooses the window, and the bound on displacement puts the other rank inside it. The pivot block is common to all these local tables.])

Apply Theorem 9 for this $B$ and $b$. For each index there are fewer than $b^2/H=m^2/(4D)$ assigned records with neither end on $F_B=0$. Hence among all records in $G$ at most
$ (2n)/m times m^2/(4 D) = (m n)/(2D) $
can miss this curve at both ends. By (9.2), at least $m n/(2D)$ records meet the curve at an end. Each point of $W$ can account for at most $m$ such records as the first end, and at most $m$ as the second. Thus the number of distinct points of $W$ on this curve is at least
$ (m n)/(2D) times 1/(2m) = n/(4D)=n/(8 C J) . $
This proves Lemma 10. #ending

#mapref("GreenFreeze.support_window, many_on_test, count_ends, pivot_concentration")

#boxnote[
The order of choices matters. The density threshold $H$ and the window multiplier $a$ are fixed before $m$. The degree of $F_B$ can grow with $m$. It does not depend on the total number of windows or the number $n$ of points.
]
#pagebreak()
= 10. Proof of the one-endpoint theorem
To apply Input I we want many pairs between the concentrated ends and the controlled pivots. A sample of many distinct ends from one block does not by itself give a quadratic count.

== Discarding ends with few partners
Let
$ W = setof(x in A : abs(setof(p in P : (x,p) in P_A (A,P))) >= n/(4C)) . $
The total number of rich pairs with a pivot and an end outside $W$ in this order is at most $n^2/(4C)$. For the first end, each such pair costs at most one record by the Latin property. The same holds for the second end. Keeping only records with both ends in $W$ therefore leaves a table of size at least $n^2/(2C)$.

Apply Lemma 10 with $2C$ to this table, using the original pivot set and crossing partitions. We get a polynomial $F!=0$ of bounded degree with
$ U = W inter setof(F=0), quad abs(U) >= n/(16C J) . $
Every $x in U$ has at least $n/(4C)$ partners in the original sample of rich pairs with $P$. Consequently
$ abs(P_A (U,P)) >= n^2/(64 C^2 J) . $

== Crossing bounds on two roles
By the polynomial partition result of the companion note, $U$ has a crossing bound depending only on $k$ and the degree bound for $F$. The pivot role has its original bound $J$. Apply Input I to $U,P$ to obtain linear cubic capture.

All lower thresholds on $n$ depend only on $k,C,J$. Below a threshold $N$ we may decrease the final constant to at most $1/(N+1)$, since one point always lies on some line, and the empty set satisfies the conclusion as well. This completes the proof of Theorem 2 and hence of Theorem 1. #ending

#mapref("GreenFreeze.high_cost, low_cost, trim_ends, one_role, one_crossing")

== A variant with no crossing partition in the first step
For a constant $a$, Theorem 9 can already be applied if some $m$ pivots account for at least $epsilon m n$ records assignable to at most $a n/m$ sets, each using at most $a m$ marks including the pivots. Indeed take $H>=2a^3/epsilon$, with $m$ sufficiently large. This forces a linear number of active ends on one curve. The next section explains how one such set of ends can suffice on its own.

#pagebreak()
= 11. An equivalent geometric question
A table is a _core_ with parameter $C$ if for each $S subset.eq A$ at least $n abs(S)/C$ records meet $S$ in at least one role. In particular every mark occurs in at least $n/C$ records.

Fix a choice of pivot role. A return under functions $f,g:A arrow.r A$ is a record $(x,p,z)$ such that $(f(x),p,g(z))$ is a *different* record of the same table. We impose no regularity or injectivity on $f,g$. We say a table has few returns with parameter $D$ if, separately for every choice of pivot role and functions, $D$ times the number of returns is at most $n^2$.

#theorem(11,[Reformulation of Green 69])[
The unrestricted problem is equivalent to the following assertion.

For each $k,C>=1$, there exists an integer $D>=1$ such that every simple table of size at least $n^2/C$ on a set $A$ of line cap $k$, forming a core with parameter $C$ and having few returns with parameter $D$, has a subset $S subset.eq A$ of at least $n/D$ points with crossing bound $D$.
]

The demand for large $D$ in the size and crossing conclusions is compatible with the same $D$ in the return hypothesis. Increasing $D$ weakens the assertion.

== Necessity
Suppose Green 69 holds. The table gives at least $n^2/C$ rich ordered pairs by projecting on two coordinates. A cubic captures $c(k,C)n$ marks. Those marks have a crossing bound $J(k,3)$ by the result for bounded-degree curves. Choose $D$ at least both $J(k,3)$ and $1/c(k,C)$.

== Starting the converse
We use the last result of the companion note. To prove Green 69 it suffices, for each $k,C>=1$, to prove cubic capture for simple tables of size at least $n^2/C$ having few returns with a parameter of our choosing. The reason is that successive dense returns into a table furnish distinct partners in a bounded number of steps. Otherwise a dense subtable with few returns can be retained.

#mapref("GreenBlocks.quiet_equivalent  ·  GreenFreeze.crossing_of_green")
#pagebreak()
== Extracting the core
Choose $D$ from the assertion of Theorem 11 for $k,2C$. Require few returns with parameter $2 C D$ in the starting table $T$. For $W subset.eq A$ let $T[W]$ be the records entirely within $W$. Choose $W$ maximizing
$ 2 C abs(T[W])-n abs(W) . $
Comparison with $A$ shows $2 C abs(T[W]) >= n^2$. Writing $s=abs(W)$, we have
$ n^2 <= 2 C abs(T[W]) <= 2 C s^2 . #h(12pt) "(11.1)" $
For $S subset.eq W$, comparison with $W without S$ gives
$ 2 C (abs(T[W])-abs(T[W without S])) >= n abs(S) >= s abs(S) . $
Thus the induced table forms a core of parameter $2C$. Also it has few returns with parameter $D$, since every return in it remains a return in $T$ on extending the functions arbitrarily to $A$, and $n^2/(2 C D)<=s^2/D$.

Apply the asserted geometric property to $T[W]$. Obtain $S subset.eq W$ of size at least $s/D$ with crossing bound $D$ in $W$. It has crossing bound at most $D+1$ in $A$. At scales up to $s$ reuse the partitions, and at larger scales use one block.

== From incidence to rich pairs
Records of $T[W]$ meeting $S$ number at least $s abs(S)/(2C)$. For each of the three roles in which the mark in $S$ can occur, project onto that mark and the next coordinate in cyclic order. Each projection is injective within that role by the partial Latin property and gives a rich pair starting in $S$. Therefore
$ abs(P_A (S,A)) >= (s abs(S))/(6C) >= s^2/(6 C D) >= n^2/(12 C^2 D) . $
Theorem 1 gives the desired cubic. This proves Theorem 11. #ending

#mapref("GreenFreeze.find_core, reduced_core, core_pairs, crossing_equivalent")

If the formal parameter $D$ is zero, it can always be increased to one by the same monotonicity. The assertion in Theorem 11 is the part that remains to be proved.

#pagebreak()
= 12. A graph question at a chosen scale
There is another way to use the exceptional curve. It gives a reformulation whose conclusion refers only to the pattern of triples.

Fix any of the three roles as the pivot, cyclically permuting the table. For a set $B subset.eq A$, let $G_B$ be the bipartite graph on the two remaining roles with an edge $x z$ if some $(x,p,z)$ has $p in B$. Every edge has just one label $p$ and each label is a matching. Let
$ R(B)=sum_(x z in G_B) abs(setof((x',z') : x'z'\, x z'\, x'z in G_B)). $
Thus $R(B)$ counts ordered four-cycles with repeated vertices allowed. Equivalently, if $M_B$ is the zero-one adjacency matrix from the first to the second part, $R(B)="tr"((M_B M_B^t)^2)$.

#fig(113pt,{
  for x in (24pt,156pt) {
    seg(x,18pt,x,97pt,c:muted,dash:true,th:0.65pt)
  }
  for (x,y,z,t,c1) in ((24pt,18pt,156pt,18pt,accent),(24pt,97pt,156pt,97pt,col),(24pt,97pt,156pt,18pt,muted),(24pt,18pt,156pt,97pt,muted)) {
    seg(x,y,z,t,c:c1,th:1.55pt)
  }
  for (x,y,s,d) in ((24pt,18pt,[$x$],-13pt),(24pt,97pt,[$x'$],-13pt),(156pt,18pt,[$z$],13pt),(156pt,97pt,[$z'$],13pt)) {
    dot(x,y,s,dx:d,dy:-5pt)
  }
},[#labelt[Opposite edges.] For a fixed edge $x z$, the choices of $x'$ belong to the neighbors of $z$, and the choices of $z'$ to the neighbors of $x$. These two neighborhoods and the pivot set have total size at most $3 m$.])

#theorem(12,[Equivalent four-cycle assertions])[
Each of the following assertions is equivalent to Green 69. In both, fix $k,C>=1$. Tables have $n^2<=C abs(T)$ on a planar set of $n$ marks with cap $k$. The constant $epsilon>0$ depends only on $k,C$.

*All scales.* For every such table and every $1<=m<=n$, some choice of pivot role and some $B$ of size at most $m$ satisfy
$ R(B) >= epsilon n m^3 . #h(14pt) "(12.1)" $

*Arbitrarily large fixed scales.* For arbitrarily large integers $m$ there exist $N,D$ such that (12.1) holds for some role and $abs(B)<=m$ in every simple core of parameter $C$ with $n>=N$ and few returns of parameter $D$.
]

#mapref("GreenRect.rectangles, fourCase, uniformCase")
#pagebreak()
== The scale of the question
Always $R(B)<=n m^3$ for $abs(B)<=m$. There are at most $n m$ edges and at most $m^2$ ways to complete any edge. Repeated-vertex terms account for at most $2 n m^2$, since for each edge we either fix $x'=x$ and have at most $m$ choices for $z'$, or fix $z'=z$ with the same bound. They are harmless in the second assertion.

The first assertion implies the second by taking $N=m$, $D=1$. The hard direction starts with just one sufficiently large fixed scale. No estimate uniform in $m$ on the threshold $N$ or saving $D$ is needed.

#boxnote[
The distinction between marks and labels is important. We select $m$ labels and retain *every* edge with one of those labels. The resulting graph can use all $n$ marks. Finding many rectangles in the graph of all labels is easy. The crucial point is to retain a fixed fraction of the sharp bound when the number of labels is small.
]

= 13. Why one suitable scale suffices
Set $E>=1/epsilon$, an integer, and take $m$ large enough to use Theorem 9 at $b=3m$ and $H=18 E$. For the chosen $B$ obtain the polynomial $F_B$. Let $Z$ be the marks of $A$ on its zero set.

Fix the first edge $x z$ of a rectangle. Its possible opposite edges are supported by $B$ together with the neighbors of $x$ and $z$. This uses at most $3 m$ marks. The opposite edges with both ends outside $Z$ form a subtable with fewer than
$ (3m)^2/(18 E) = m^2/(2E) $
records by Theorem 9. There are at most $n m$ choices of first edge. At most $n m^3/(2E)$ rectangles thus have opposite edges missing $Z$.

Conversely, at most $2 abs(Z)m$ edges have an end in $Z$. Each has at most $m^2$ possible first edges by symmetry. Thus (12.1) implies
$ (n m^3)/E <= (n m^3)/(2 E) + 2 abs(Z) m^3 , quad abs(Z)>=n/(4 E) . $

#mapref("GreenRect.opposite_cover, clean_cost, dirty_cost, rect_curve")

The set $Z$ has a uniform crossing bound by the degree bound of Theorem 9 and the line cap. This proves the assertion of Theorem 11 for $n>=N$ after increasing its parameter to cover $D$, $4E$ and that crossing bound. For $n<N$, take all points as singletons and include $N$ in the parameter. Theorem 11 now gives Green 69.
#pagebreak()
= 14. Why Green gives all scales
Suppose Green 69 holds. First let $T$ be a core of parameter $C$. Its records give distinct rich pairs by projection. Hence there exists $S subset.eq A$ with $abs(S)>=n/J$ and crossing bound $J$, where $J$ depends only on $k,C$. Indeed take the marks on the resulting cubic and use the bounded-degree result.

At least $n abs(S)/C$ records meet $S$, so we can choose a pivot role in which at least $n^2/(3 C J)$ records have pivot in $S$. Use the angular sweep of Section 9 for just these records with inverse density $3 C J$.

== A partition of many edges
The sweep through (9.4) works at *every* scale $m$, without any lower threshold. Its use of large $m$ in Section 9 was for Theorem 9 only. For some pivot block $B$ of size at most $m$ we have a family of at least $m n / D_0$ edges, divided into $l<=2n/m$ disjoint classes $G_i$, each supported on at most $a m$ marks. Here $D_0=2(3 C J)J$ and $a$ is the constant in Section 9 with the new inverse density.

For any bipartite graph with parts of size at most $w$, $e$ edges and $R$ ordered four-cycles, Cauchy–Schwarz twice gives
$ e^4 <= w^4 R . #h(14pt) "(14.1)" $
Indeed, the sum of the common neighbor counts over ordered pairs in the second part equals the sum of squared degrees in the first part, which is at least $e^2/w$ for $w>0$. The sum of squares of those counts is $R$. The case $w=0$ is immediate.

A rectangle in a class $G_i$ cannot be counted in another class because even its first edge determines the class. By two more applications of Cauchy–Schwarz,
$ (m n / D_0)^4 <= (sum_i abs(G_i))^4 <= l^3 sum_i abs(G_i)^4
  <= (2 n / m)^3 (a m)^4 R(B) . $
Thus $R(B)>= n m^3/(8 D_0^4 a^4)$.

#mapref("GreenRect.local_lower, sum_four, by_windows, good_palette, in_core")
#pagebreak()
== Arbitrary dense tables
Use the same maximizing set $W$ as in Section 11, with $s=abs(W)$. Neither simplicity nor few returns is needed in its construction. The induced table is a core with parameter $2C$, and $n^2<=2 C s^2$, hence $n<=2 C s$ for $C>=1$. Apply the preceding argument within this core at scale $m'=min(m,s)$. For the resulting set $B$ and orientation we have
$ R(B)>=epsilon_0 s (m')^3 >= epsilon_0 (n m^3)/((2 C)^4) , $
since $m<=2 C m'$ and all these rectangles are retained in the original table. This proves the all-scales assertion, completing the proof of Theorem 12. #ending

#mapref("GreenRect.four_equivalent, plentiful_up, uniform_equivalent")

== A model for the bound
Consider triples of points on the cubic $p(t)=(t,t^3)$ with integer parameters $i, j, -i-j$, where $1<=i<=r$ and $r+1<=j<=2r$. The three parameter ranges are disjoint. Collinearity follows since the three roots of $t^3-a t-b$ sum to zero. Take exactly the marks that occur. There are $n=4r-1$ marks and $r^2$ records. The degree bound on lines is three.

Take the middle role as the pivot and $B$ to be $m$ consecutive allowed $j$'s, with $1<=m<=r$. The first-role vertices $i$ and $i'$ then have exactly
$ max(0,m-abs(i-i')) $
common neighbors in the last role. Thus $R(B)$ is the sum of squares of these lengths. The diagonal contributes $r m^2$, and the terms with $1<=abs(i-i')<=m/2$ each contribute at least $m^2/4$. There are at least $r floor(m/2)$ such ordered pairs. In particular $R(B)>=r m^3/12$ for all these scales.

#boxnote[
The unresolved step is now visible in an ordinary finite graph. Can one always find a small family of pivot matchings whose union has a positive fraction of the largest possible number of four-cycles? The role of realizability by real straight lines is crucial to the question.
]

#pagebreak()
= Sources and verification
== Incidence geometry
#labelt[Statement.] Ben Green, #web(green)[_100 open problems_], Problem 69. We follow the #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures statement]. The two equivalences use its exact Lean type. For background on collinear triples on algebraic curves, see Elekes and Szabó, #web(elekes)[_On triple lines and cubic curves — the orchard problem revisited_].

#labelt[The two-role theorem.] The companion note _Two endpoints in the inverse orchard problem_ supplies Input I, the polynomial and convex crossing bounds and the reduction to few returns. Its proofs appear in #lean("Layers.lean") and #lean("Returns.lean"). The sampling step adapts #web(latinbase+"#L93-L160")[the three-color count for Green R5.H1].

#labelt[Agreement and motion.] CongressionalInsights, #web(repo+"pull/262804")[Green 69, R5.H3], in the Left To Solve repository, revision #web(webbase+"#L1-L9402")[4f9d8f3a]. We use the agreement bound in Section 2 and adapt the exceptional-curve argument in Section 8. The companion note also uses the concurrent-array and high-energy results of this work. Earlier sources and exact credits are retained in the Lean files. The dependency proofs were checked locally.

== Lean proofs
#labelt[OnePivot.lean] contains the quadratic unit and grid results, the infinitesimal motion argument, the angular sweep and the one-endpoint theorem through the reformulation of Section 11. See the five successive Wiki entries
#wiki("5b4c72bc697d8c448a2f")[I],
#wiki("eaf7b04dcc8cc29c50d9")[II],
#wiki("527b0ae6cfbdb9bbcf52")[III],
#wiki("99747827a67ee2f7bee7")[IV] and
#wiki("df85f83520ff8cee70fd")[V].

#labelt[FourCycles.lean] adds #wiki("592b558ec1500a17769c")[the graph criterion]. The last example, diagrams and explanatory variants are expository. The scripts #lean("verify-pivot.py") and #lean("verify-four.py") check the source hashes and run Lean on fresh assemblies with the prerequisites. Their respective 53 and 19 dependency checks use only propositional extensionality, classical choice and quotient soundness or subsets of these. The Wiki marks contributed files unverified on upload.

#tag[LEAN 4.33.1  ·  FORMAL CONJECTURES REVISION]
#v(2pt)
#lean("9097e2f90e66d2f6244209cb1c07f7120d17ec53")
