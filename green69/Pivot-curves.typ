#set document(title:"Two algebraic ends and an arbitrary pivot",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[TWO ALGEBRAIC ENDS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let quota=[$(2k d)^B n^(2-1/14)$]
#let detv(a,b)=math.lr([#math.bracket.l #a, #b #math.bracket.r])
#let good=[$Phi$]
#format[Two algebraic ends \ and an arbitrary pivot]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Let $n$ points in the real plane have at most $k$ points on a line. Count collinear triples having at least two points on a polynomial curve of degree $d$. Except for at most #quota triples, all three points lie together on one irreducible cubic factor of that polynomial. Here $B$ is an absolute constant.
]
#fig(129pt,{
  seg(12pt,111.25pt,176pt,8.75pt,th:1.13pt)
  seg(12pt,8.75pt,176pt,111.25pt,c:blue,th:1.13pt)
  for i in range(35){
    let h=i - 17
    seg(22.84pt+0.04pt*h*h,60pt+3.096154pt*h,22.84pt+0.04pt*(h+1)*(h+1),60pt+3.096154pt*(h+1),c:accent,th:0.9pt)
    seg(94pt+0.048pt*h*h,60pt+3pt*h,94pt+0.048pt*(h+1)*(h+1),60pt+3pt*(h+1),c:accent,th:1.8pt)
  }
  spot(29.6pt,19.75pt,[$X'$],c:blue,dx:-10pt,dy:-22pt)
  spot(29.6pt,100.25pt,[$X$],dx:-10pt,dy:9pt)
  spot(94pt,60pt,[$Z$],dx:12pt,dy:-27pt)
  spot(158pt,100pt,[$Q$],c:col,dx:-1pt,dy:6pt)
  spot(158pt,20pt,[$P$],c:col,dx:6pt,dy:-17pt)
},[#labelt[The counted path.] Keep the outside marks $X,X'$ fixed and let the pivots $P,Q$ move. Each line predicts a velocity for the common mark $Z$. Consistency puts strong restrictions on the two motions.])
== The point of the estimate
The third mark, called the pivot, is free to lie anywhere in the plane. There is no assumption on arithmetic projections. The estimate retains a power saving for degrees growing as a small power of $n$.

The proof counts short paths by the rank of their velocity constraints. A rank deficiency over open sets of free pivots is impossible, with a specific exception for a conic. There is a separate argument for that exception. When the pivots are constrained to a curve, a rank deficiency gives an addition law and hence a cubic.

#v(1fr)
#tag[WRITTEN PROOF  ·  GREEN 69  ·  REAL PLANE]
#pagebreak()
= 1. Statement
An ordered triple of distinct collinear marks is a *record*. All bounds below concern actual records, so we may count just the records of any supplied table. A curve is the zero set of a nonzero polynomial. A factor common to several real polynomials is always taken over $RR$ unless specified otherwise.

#theorem(1,[Two ends])[
Let $A subset.eq RR^2$ be a set of $n>=1$ marks, with at most $k>=1$ on any line. Let $J$ be a nonzero polynomial of degree at most $d>=1$. Among the records with at least two marks on $J=0$, at most
$ (2k d)^B n^(2-1/14) #eqn(1) $
fail to have all three marks on a single irreducible degree-three factor of $J$. The constant $B$ is absolute.
]

#theorem(2,[One cubic])[
There is an absolute $epsilon>0$ with the following property. Fix $delta>0$ and $k$. If a table includes at least $delta n^2$ records with at least two marks on a curve of degree at most $n^epsilon$, and $n$ is sufficiently large, one irreducible cubic factor carries all three marks of at least $c(k,delta)n^2$ of these records.
]

In particular the curve in Theorem 2 may be reducible and may have an increasing number of factors. The retained fraction is uniform in their number.

== Relation to the question
#web(green)[Green’s Problem 69] asks for a linear number of marks on a cubic from a quadratic number of rich pairs with a fixed line cap. Theorem 2 supplies the conclusion under a condition on two ends. We still need a mechanism forcing such a curve, or another argument, in a general configuration.
#pagebreak()
= 2. How the ranks enter
Choose roles $(X,P,Z)$ so the two ends $X,Z$ belong to specified irreducible curves $F,G$. We count ordered pairs of records
$ (X,P,Z), quad (X',Q,Z) #eqn(2) $
having a common end $Z$. A path is indexed by the pair of pivots $(P,Q)$ and located at the pair $(X,X')$.

#fig(119pt,{
  for i in range(6){
    seg(21pt+20pt*i,6pt,21pt+20pt*i,106pt,c:slate,th:0.65pt)
    seg(21pt,6pt+20pt*i,121pt,6pt+20pt*i,c:slate,th:0.65pt)
  }
  patch(61pt,81pt,26pt,26pt,46pt,46pt,fill:pale)
  for t in ((30pt,95pt),(43pt,82pt),(58pt,56pt),(64pt,43pt),(70pt,40pt),(73pt,36pt),(79pt,30pt),(101pt,24pt),(116pt,18pt)){
    spot(t.at(0),t.at(1),[],c:blue)
  }
  place(top+left,dx:126pt,dy:95pt,[$X$])
  place(top+left,dx:5pt,dy:1pt,[$X'$])
},[#labelt[Counting in a box.] For one pair of pivots, a path moves on a curve in the grid of possible pairs of ends. When a box contains many paths, a few of them can be used to isolate the pair of pivots.])

Each path gives one linear constraint on pivot velocities. The number $s$ of velocity coordinates is four for free pivots and two if both pivots must lie on a particular curve. A label is exceptional when a nonzero motion is compatible with a whole interval of paths.

For nonexceptional labels, in any sufficiently full box we can extend each path to $s$ paths with independent constraints. This bounds the number of labels for a given tuple of paths by counting isolated solutions. Even the sparse boxes have a useful total bound by monotonicity.

We first do the counting for both values of $s$. We then study the exceptional labels for $s=2$ and $s=4$. The constrained result controls exactly the exceptional pairs left by the free calculation.

#boxnote[
We write $D$ for a common degree bound, at least two. The symbol $≲_D$ throughout means an upper bound with a factor $D^b$ for an absolute $b$. Each use may increase $b$. In particular no exponent in this notation depends on the number of irreducible factors.
]
#pagebreak()
= 3. Fixed-dimensional counting
We record the real algebraic facts we use, including how their costs depend on $D$. In this note a *formula* uses a fixed total number of real variables, counting quantified variables, at most $D^b$ polynomial sign tests and degrees at most $D^b$. Coefficients may be arbitrary real numbers. Here and below $b$ denotes an absolute constant which can vary.

#lemma(3,[Sign decomposition])[
Such a formula defines a union of $D^(O(1))$ cells of a cylindrical decomposition in any prescribed order of the free variables. Its number of isolated points is $D^(O(1))$. If the set has empty interior, it lies on a nonzero polynomial of degree $D^(O(1))$.
]

A cell over a cell of lower dimension in the coordinate tower is either the graph of a continuous ordered real root or an open strip between successive roots. We include the unbounded intervals and the possibility that the whole line is one interval. The root functions are locally analytic in the cell coordinates and algebraic over the earlier coordinates.

== Projection
Here is a short proof with the degree convention we need. For a finite polynomial list in variables $(u,w)$ with $w$ last, put all its coefficients in $w$ on the projection list. Include rank tests for the Sylvester matrices of each pair of polynomials in $w$ and of each polynomial with its derivative. Include every truncation to the actual nonzero degrees which might occur after specialization. Constants and identically zero polynomials require no test.

For rank at least $j$ use *one* polynomial giving the sum of squares of the $j$-rowed minors. Though the number of terms in this sum can be large, the degree stays polynomial in $D$. The number of tests is also polynomial, and there are only a fixed number of projection steps.
#pagebreak()
= 4. Lifting the cells
Start in dimension one with points and open intervals. On each connected base cell with constant signs of the projection list, every specialized polynomial is identically zero or has fixed degree. Sylvester rank deficiency equals the gcd degree. Indeed a relation $U f+V g=0$ within the two Sylvester degree ranges is a multiple of the pair of coprime cofactors with opposite signs, with the multiplier of degree below the gcd degree.

Consequently each polynomial has a fixed number of distinct complex roots. They vary continuously locally, with fixed multiplicities. To check this, at a base point take disjoint discs around the distinct roots. Nearby the number in each disc counted with multiplicity is unchanged by continuity of roots. No root can split, as this would increase the distinct count. Conjugation keeps real roots real. Roots shared by two polynomials stay shared, since the gcd degree is constant and new coincidences cannot occur away from the earlier ones.

Thus the ordered distinct real roots of the combined list, with all incidences, are continuous. They are locally analytic by using the derivative of order one less than the multiplicity to give a simple root. Sections and open strips between them form a connected sign decomposition at the next level. The number of children of each cell is bounded by twice the sum of degrees plus one.

== Quantifiers
Order the bound variables last, eliminating the innermost first. An existential test holds on a base cell if it holds on any child and a universal one if on every child. This proves the claimed cell bound, which bounds isolated points too.

A cell in the free variables with no graph step is open. If the set has empty interior, each retained cell must therefore satisfy at least one nonzero projection polynomial or original sign polynomial at a graph step. Their product, omitting identically zero polynomials, proves the last assertion of Lemma 3. #ending
#pagebreak()
= 5. Conventions on the curves
We use a single generic orthogonal coordinate system. All marked first coordinates are distinct. At every smooth marked point of each of the finitely many curves in use the tangent is nonvertical. Later, when a new curve is introduced for a separate bound, the coordinates may be chosen afresh.

A real irreducible factor of degree $e$ which splits over $CC$ has at most $e^2$ real points. Indeed a real zero belongs to a complex factor and its distinct conjugate, so apply plane Bézout. The singular points of an absolutely irreducible factor number at most $e(e-1)$ by using a nonzero first partial derivative. Lines carry at most $k$ marks.

For now $F,G$ are absolutely irreducible nonlinear curves of degrees at most $D$. When we constrain both pivots we use another such curve $H$. We use letters for both polynomials and curves, identifying polynomials which differ by a nonzero scalar.

== One record per line
A given line determines at most $k^3$ ordered records. We work first with a subset containing at most one record on each line. Thus each pair of marks in any two roles determines at most one record. In particular a mark appears in each role at most $n$ times.

Delete records where any constrained mark is singular on its assigned curve or the carrier is tangent to that curve there. The first cost is $O(D^2 n)$ by the preceding bounds. For the second, each mark in each constrained role specifies just one tangent. This costs $O(n)$ records.

We refer to the remaining records as regular. The unconstrained case requires regularity just at $X,Z$. In the constrained case the pivot $P$ must also be regular on $H$. We impose the same conditions on the second record in (2).
#pagebreak()
= 6. The velocity constraint
Write $Z=Z(z)=(z,g(z))$ on a regular arc of $G$. Use $X(x)$ and, if constrained, $P(p)$ for corresponding local parametrizations. On a regular record there is a unique $t$ with
$ P=X+t(Z-X), quad t!=0,1. #eqn(3) $
Here and below brackets denote the plane determinant of two vectors.

Hold $X$ fixed and give $P$ a velocity $u$. Its line with $X$ meets $G$ transversally at $Z$. Differentiating (3) and eliminating the variation of $t$ gives the velocity of the first coordinate $z$,
$ V(P,X,Z;u) = ([u,Z-X])/(t [Z'(z),Z-X]). #eqn(4) $

In the free case $u$ is any vector. In the constrained case $u=alpha P'(p)$ with scalar $alpha$. Define $v$ analogously at $Q$. For the path (2), a necessary condition on pivot velocities is
$ V(P,X,Z;u) = V(Q,X',Z;v). #eqn(5) $
This is one homogeneous linear equation in $s=4$ or $s=2$ coordinates. We call its coefficient vector a *row*.

#fig(117pt,{
  seg(10pt,100pt,175pt,17.5pt,th:1.15pt)
  seg(61pt,15pt,98pt,101pt,c:blue,th:1.6pt)
  seg(140pt,35pt,157pt,68pt,c:col,th:1.55pt)
  seg(157pt,68pt,149pt,63pt,c:col)
  seg(157pt,68pt,157pt,59pt,c:col)
  spot(31pt,89.5pt,[$X$],dy:-21pt)
  spot(80.4pt,64.8pt,[$Z$],dy:-7pt,dx:-16pt)
  spot(140pt,35pt,[$P$],c:col)
  place(top+left,dx:162pt,dy:49pt,[$u$])
},[#labelt[Removing motion along the carrier.] The determinant in (4) discards the component parallel to $Z-X$. The factor $t$ accounts for the position of $P$ relative to the two ends.])

Both the row and its regularity conditions have polynomial formulas after clearing denominators. In particular the derivative of a branch on a curve $G$ is $-G_x/G_y$. We use no bound on the sizes of these derivatives.
#pagebreak()
= 7. A simultaneous exceptional motion
For a fixed label $(P,Q)$ consider all *real* choices $(X,Z,X')$ forming the two regular records as in (2), allowing the three marks to range freely over their assigned curves. Require the two carrier lines to be distinct. In particular $P!=Q$. No finite sample enters this test.

Call the label *exceptional* if there are pivot velocities, not both zero, such that (5) holds for a set of these choices whose $z$ coordinates contain an open interval. We use $E_4$ and $E_2$ for the sets of exceptional labels in the free and constrained settings. In the constrained setting we will also use their projection to the two first coordinates $(p,q)$.

#lemma(4,[Rows at a fixed label])[
For a nonexceptional label, any proper linear subspace of the row space $RR^s$ contains at most $D^(O(1))$ rows from the finite paths at that label, counting occurrences.
]

#labelt[Proof.] Choose a nonzero vector orthogonal to the subspace. The possible $z$ are described by an existential formula of the type in §3 with this vector as coefficient data. Since there is no interval, Lemma 3 bounds their number. Each $z$ belongs to at most one marked $Z$. The label and $Z$ determine both records. #ending

== Why a whole interval is tested
Membership in the exceptional set is itself described by a formula of the same type. Quantify the velocities and two real numbers $a<b$. For every $a<z<b$ require the existence of $X,X',Z$ satisfying the tests. This order of quantifiers keeps the velocities independent of $z$.

In the constrained case the variables for the pivot points include the tests that they lie on $H$, are smooth and have nonvertical tangent. Their first coordinates are then local parameters. The row coefficients use the tangent vectors with first coordinate one.
#pagebreak()
= 8. Visiting boxes
Split all marks arranged in order of first coordinate into at most $ceil(n/m)$ blocks of at most $m$ consecutive marks, where $1<=m<=n$. The products of two blocks are the boxes for $(X,X')$.

#lemma(5,[Visits])[
For any fixed label, the finite paths (2) visit at most $D^(O(1)) n/m$ boxes.
]

#labelt[Proof.] Apply the cylindrical construction of §§3–4 to the regular path equations, with $P,Q$ fixed and $z$ first. There are finitely many solutions in the remaining coordinates at each $z$. Indeed there are at most $D$ choices for $Z$, then each of $P Z,Q Z$ meets $F$ at most $D$ times. Thus the solutions are a union of $D^(O(1))$ singletons and analytic graphs on intervals of $z$.

On each of these graphs $x$ and $x'$ are strictly monotone. To see it for $x$, differentiate
$ [X(x)-P,Z(z)-P]=0. $
The coefficient $[X'(x),Z-P]$ of $d x$ and the coefficient $[X-P,Z'(z)]$ of $d z$ are both nonzero by regularity. Here $X'(x)$ denotes a derivative, independently of our notation $X'$ for the other end.

Consequently as $z$ increases along the marked points of a graph, each of the two block indices moves in one direction, independently increasing or decreasing. The number of successive changes is at most twice the number of blocks. Summation gives the lemma. #ending

#boxnote[
The common end $Z$ is on a curve, which makes the set of paths at a label one-dimensional. The other ends are on a curve as well, so their locations change monotonically along each of the regular pieces.
]
#pagebreak()
= 9. Isolating the pivots
#lemma(6,[Independent rows])[
Prescribe $s$ locations $(X_i,X'_i)$ of paths. There are at most $D^(O(1))$ labels at which those paths occur with linearly independent rows. Each label then determines the paths uniquely.
]

#labelt[Proof.] The common end $Z_i$ must be the intersection of the lines $P X_i$ and $Q X'_i$, which are distinct. At any solution, keep $X_i,X'_i$ fixed and vary the pivots in their allowed local coordinates. Intersect the first line with $G$ near $Z_i$. This gives a local analytic function of $P$ by transversality. Similarly the second line gives a function of $Q$. Equality of their first coordinates is exactly the local coincidence condition, because $G$ is a graph there.

The derivative of the difference of these two functions is the row (5). The $s$ rows form a nonsingular Jacobian in $s$ variables. The inverse function theorem makes the solution isolated. The points $Z_i$ have unique local branches, so in the full system which includes the $Z_i$ as variables the solution is isolated as well.

This full system uses only a fixed number of real variables and polynomial sign conditions of the kind in §3. Apply Lemma 3 to its isolated points. #ending

== Counting from any prescribed first row
In a box at a nonexceptional label, if the number of paths exceeds the bound of Lemma 4, every one of them can start an ordered independent $s$-tuple. No row is zero. In the constrained case the line is transverse to $H$ at each pivot, so each scalar coefficient is even nonzero. After any fewer than $s$ independent choices, the span is proper and the bound of Lemma 4 allows one more choice.
#pagebreak()
= 10. The count outside the exceptional set
Let $M_s$ be the number of marked paths at nonexceptional labels. Pairs of identical records are excluded. Distinct records with a common end in our table have distinct pivots and distinct carriers. Thus we lose no such path by enforcing these conditions.

#lemma(7,[Path bound])[
$ M_s ≲_D n^(3-1/(2s-1)), quad s in {2,4}. #eqn(6) $
]

#labelt[Proof.] Use the boxes of §8. Call a box sparse at a label if its path count there is at most the uniform bound from Lemma 4. By Lemma 5 the total sparse contribution is $≲_D n^3/m$, since there are at most $n^2$ labels.

For each remaining path pick an ordered independent $s$-tuple in its box at its label starting with the path. Store the label and the tuple of locations. This is injective by uniqueness in Lemma 6. There are at most $m^(2s)$ location tuples per box and each such tuple allows only $D^(O(1))$ labels. The resulting total is
$ M_s ≲_D n^3/m+n^2 m^(2s-2). $
Choose $m=floor(n^(1/(2s-1)))$, giving (6). #ending

== From paths to records
Write $R$ for the size of the regular table, and $M$ for the total path count including the exceptional labels. If $r_Z$ is the number of records at the last mark $Z$, Cauchy–Schwarz gives
$ R^2 <= n sum_Z r_Z^2 = n(M+R). #eqn(7) $
Thus a saving of $1/3$ in the exponent for paths gives $1/6$ for records, and a saving of $1/7$ gives $1/14$. We must still bound the exceptional paths. Their definitions involve continuous motions, for which we next develop a local description.
#pagebreak()
= 11. From an interior to analytic identities
Use $p,q$ to denote full pivot coordinates in the free case. In the constrained case they denote just the first coordinates on $H$. Write $P=P(p),Q=Q(q)$ in either case.

#lemma(8,[Choosing the branches])[
If the set of exceptional parameters $(p,q)$ has interior, there are open boxes $U,W$ of parameters and an open interval $I$ with analytic branches
$ Z(z), quad X(p,z), quad X'(q,z) $
on the indicated factors of $U times W times I$ and nonzero velocities $u(p,q),v(p,q)$ such that (5) holds throughout that product. All paths are regular.
]

#labelt[Proof.] In the cylindrical decomposition for the formula in §7, put the free parameters first. On an open cell choose witnesses for the pivot points if needed, the velocities and the interval endpoints successively. On a section use its defining root, and in an open strip take the midpoint or a value a unit from the finite endpoint on a ray. On the full line use zero. These choices are analytic. Shrink the parameter box so that a fixed nonempty interval lies inside every chosen interval.

On a smaller open product of parameters and $z$, lift to the required incidence solutions. For precision, use the decomposition of the same formula in which $z$ follows the chosen witnesses. We can choose a point strictly between the interval endpoints avoiding the finitely many section values of $z$, then a product in that strip. At least one choice of subsequent cells satisfies the incidence conditions throughout. The finite fibers at fixed $z$ give root sections for the other coordinates.

At the chosen point all branches are regular. By local uniqueness the solution for $Z$ depends only on $z$, the solution for $X$ on $(p,z)$ and that for $X'$ on $(q,z)$. In the same way $P$ and $Q$ each depend just on their own parameters. These facts hold after shrinking once more.
#pagebreak()
== The velocities on each side
For a fixed pivot the map $u mapsto V(P,X(p,dot),Z(dot);u)$ to functions on $I$ is injective. In the constrained case this follows directly from transversality at $P$. In the free case a nonzero vector in the kernel would be parallel to every $Z(z)-P$ since each carrier contains both marks. This is impossible on a nonlinear arc. Therefore neither of the velocities in (5) is zero. This proves Lemma 8. #ending

= 12. Pivots on a curve
We first use the lemma when both pivots are constrained to $H$. For the first side put
$ L(p,z)=V(P,X(p,z),Z(z);P'(p)). $
Define $R(q,z)$ using the other side. Both are everywhere nonzero. Lemma 8 gives an identity
$ alpha(p,q)L(p,z)=beta(p,q)R(q,z) $
with both scalars nonzero. Fix $q=q_0$. We obtain
$ L(p,z)=a(p)b(z) #eqn(8) $
with nonvanishing analytic factors.

== A local addition law
For the first record the equation of collinearity can be solved for $z=h(x,p)$, where $x$ is the first coordinate of the end on $F$. This is the same local family as in Lemma 8 by transversality at $X$ and $Z$. Both partial derivatives of $h$ are nonzero by the three transversality conditions.

Equation (4) with $X$ fixed says $h_p=a(p)b(h)$. Choose $w'=1/b$ and $v'=-a$. Then $w(h)+v(p)$ is independent of $p$ on a small rectangle. Hence the local equation takes the form
$ u(x)+v(p)+w(z)=0 #eqn(9) $
where $u,v,w$ now denote scalar analytic functions of one variable with nonzero derivatives. We use both independent parameters of the family in the next step.
#pagebreak()
= 13. An inverse Abel calculation
We give the local cubic argument directly. Along nearby lines $y=t x+l$ denote the three first coordinates of intersection with the chosen arcs by $x_(i) (t,l)$, for $i=1,2,3$. Choose a starting record with nonvertical carrier, possible on the open family by transversality. The three abscissae are distinct. All three arcs are graphs locally. If their equations are $y=g_(i) (x)$ then
$ partial_l x_i=1/(g_i'(x_i)-t), quad partial_t x_i=x_i partial_l x_i. $
For all nearby lines the three intersections satisfy (9). Write $f_i$ for the three functions there and put
$ H_(j) (t,l)=sum_(i=1)^3 x_i^j f_i'(x_i) partial_l x_i. $
Differentiating (9) in $l,t$ respectively gives $H_0=H_1=0$. Moreover
$ partial_t H_j=partial_l H_(j+1) . #eqn(10) $
Indeed each summand is the $l$ derivative of a primitive of $x^j f_i'(x)$ evaluated at $x_i$. Commute the two derivatives and use the velocity formula for $x_i$.

#boxnote[
$H_2$ is independent of $l$ by (10), and never zero. Otherwise the three weights $f_i'(x_i) partial_l x_i$ would solve a homogeneous Vandermonde system with distinct abscissae. All three weights are nonzero.
]

By induction on $j$, the functions $H_(j+2)$ are polynomials in $l$ of degree at most $j$ with analytic coefficients in $t$. Differentiating in $t$ leaves the degree in $l$ unchanged or lowers it. Integration in $l$ raises the bound by one.

This short calculation implements the local converse to Abel’s theorem for three families of lines. We only need the moments through index five.
#pagebreak()
= 14. A single cubic for the arcs
Let $e_j$ denote the elementary symmetric functions in the three coordinates $x_i$. Multiplying
$ x_i^3=e_1 x_i^2-e_2 x_i+e_3 $
by the successive weights in §13 and summing gives
$ H_3=e_1 H_2, quad H_4=e_1 H_3-e_2 H_2, $
$ H_5=e_1 H_4-e_2 H_3+e_3 H_2. $
Since $H_2$ is independent of $l$ and nonzero, these identities make $e_j$ polynomials of degree at most $j$ in $l$.

Fix $t$ and put $l=Y-t X$. Then
$ X^3-e_(1) (t,l)X^2+e_(2) (t,l)X-e_(3) (t,l) #eqn(11) $
has total degree at most three in $X,Y$. It is nonzero, since in the independent coordinates $X,l$ it is monic in $X$. It vanishes on all three arcs as $l$ varies. Each arc contains infinitely many points since $partial_l x_i!=0$. By Bézout its irreducible equation divides (11).

Two distinct nonlinear factors cannot divide a cubic. Thus all three curves coincide. A line cannot contain three distinct points of an irreducible conic, so the common degree is three.

#lemma(9,[The constrained exception])[
Unless $F=G=H$ is a cubic, the exceptional parameters $(p,q)$ of §11 for constrained pivots are contained in the zero set of a nonzero bivariate polynomial of degree $D^(O(1))$.
]

#labelt[Proof.] Sections 11–14 exclude interior. The projected parameter set is defined by the formula of §7, also allowing the pivot points as quantified variables. Apply Lemma 3. #ending
#pagebreak()
= 15. The three-curve estimate
#theorem(3,[Constrained pivots])[
Suppose the first and last ends lie on $F,G$ and the pivot on $H$, as in §5. Assume at most one record per line. Unless the three curves are one and the same cubic, the number of records is
$ ≲_D n^(2-1/6). #eqn(12) $
]

#labelt[Proof.] For regular records, Lemma 9 restricts exceptional labels to a polynomial in the pivot abscissae. There are at most $D^(O(1)) n$ such pairs of marked pivots. Indeed a nonzero coefficient polynomial in $p$ has at most its degree many roots. For each of the other $p$ the polynomial in $q$ is nonzero, and the abscissae of the marks are distinct.

Each label accounts for at most $n$ paths. Add these exceptional paths to (6) with $s=2$, then apply (7) with $R<=n^2$. Restoring the deleted records contributes $O(D^2 n)$ by §5. #ending

== A useful uniform version
With $F,G$ fixed, count only the *failures* of the following condition,
$ F=G " is a cubic and " P in F. #eqn(13) $
If $F,G$ differ, or either has degree other than three, all records are counted.

For any nonzero polynomial $J_0$ of degree at most $D_0>=2$, the number of failures whose pivot lies on $J_0$ is at most
$ (k D D_0)^b n^(2-1/6) #eqn(14) $
for an absolute $b$. Factor $J_0$. Each line contributes at most $k n$ records, and each factor splitting over $CC$ contributes at most $D_0^2 n$. Use Theorem 3 on each remaining nonlinear factor, unless all three are the same cubic, in which case there are no failures. This uniformity permits us to pick a different $J_0$ for each first pivot.
#pagebreak()
= 16. Two families of velocity spaces
We return to free pivots. Suppose $E_4$ has interior. By Lemma 8 we have a product of open boxes of $P,Q$ and an interval $I$ for $z$. In the real vector space of analytic functions on $I$ put
$ U_P = setof(V(P,X(P,dot),Z(dot);u) : u in RR^2), $
and define $W_Q$ using $Q,X'$. The dimension of each space is two. The conclusion of Lemma 8 gives
$ U_P inter W_Q != {0} quad "for every" P,Q. #eqn(15) $

#lemma(10,[Linear alternatives])[
On some open box one family has finite-dimensional total span or one family has a fixed nonzero function in every member.
]

#labelt[Proof.] If all $U_P$ are equal we are done. Otherwise choose two distinct members $U_1,U_2$ and let $L=U_1+U_2$. If every $W_Q$ is contained in $L$, the total span has dimension at most four.

If some $W_Q$ is not contained in $L$, this property persists on an open neighborhood. Indeed, independence of finitely many functions is detected by a nonsingular matrix of their values at finitely many arguments. Their evaluation vectors span the full coordinate space since any annihilator would be a linear dependence. Apply this to a basis of $L$ and a function of $W_Q$ outside $L$, keeping the velocity vector defining that function fixed as $Q$ varies.

For every such $Q$, the intersection $W_Q inter L$ has dimension at most one. By (15) this intersection meets both $U_1$ and $U_2$ nontrivially. It must equal the fixed one-dimensional space $U_1 inter U_2$. #ending

The roles of the two carriers are interchangeable. In §§17–21 we write $P,X$ for whichever family is chosen.
#pagebreak()
= 17. A common velocity field
Assume a nonzero function $h(z)$ belongs to all $U_P$ on an open box. There is a unique vector $u(P)$ with
$ V(P,X(P,z),Z(z);u(P))=h(z) $
on $I$. Locally $u(P)$ is analytic by solving two equations at fixed values of $z$ with independent rows. These values exist by the injectivity in §12.

The parameters $(X,Z,t)$ of (3) are independent locally. In fact varying $X$ on $F$ and $t$ with $Z$ fixed gives a nonsingular parametrization of $P$ because $t!=1$ and the line is transverse to $F$. Thus (4) gives
$ [u(X+t(Z-X)),Z-X] = t h(z)[Z'(z),Z-X] #eqn(16) $
on an open product in $(x,z,t)$ after shrinking.

#fig(117pt,{
  for i in range(5){
    let h=i - 2
    seg(12pt,103pt+h*6pt,172pt,10pt - h*1pt,c:slate,th:0.88pt)
  }
  seg(12pt,103pt,172pt,10pt,c:accent)
  for i in range(4){
    let x=45pt+30pt*i
    let y=103pt - (x - 12pt)*93/160
    let r=0.11*(x - 12pt)
    seg(x,y,x+r,y+1.6*r,c:col,th:1.55pt)
    spot(x,y,[],c:accent)
  }
  place(top+left,dx:7pt,dy:80pt,[$X$])
  place(top+left,dx:151pt,dy:21pt,[$Z$])
},[#labelt[An affine transverse component.] Along a carrier, the part of $u(P)$ across the line is proportional to the signed parameter $t$. This holds on a whole family of carriers.])

Differentiate twice in $t$. At a fixed $P$ in an open neighborhood the directions $Z-P$ run through an open interval of directions, by transversality at $Z$. The homogeneous cubic identity
$ [D^2 u(P)[v,v],v]=0 #eqn(17) $
therefore holds for every $v in RR^2$.
#pagebreak()
= 18. An infinitesimal projectivity
Write $P=(a,b)$ and $u=(r,s)$. Matching the four coefficients in (17) gives
$ r_(b b)=s_(a a)=0, quad r_(a a)=2s_(a b), quad s_(b b)=2r_(a b). $
All third derivatives vanish. For example $r_(a a b)=2s_(a b b)=4r_(a a b)$, and $r_(a a a)=2s_(a a b)=0$. The other cases follow by symmetry and differentiation of the zero entries.

The quadratic part is thus $(c dot P)P$ for a constant vector $c$. On a smaller open box
$ u(P)=a_0+B P+(c dot P)P #eqn(18) $
for a vector $a_0$ and a constant two by two matrix $B$. We extend this polynomial formula to the whole plane.

For each of our nearby $X,Z$, (16) now holds identically as a polynomial in $t$. Evaluating at zero makes $u(X)$ parallel to $Z-X$. A varying $Z$ on a nonlinear arc gives two different directions at $X$. Hence $u(X)=0$ on an entire arc of $F$.

To check the consequence, observe that every such homogeneous vector $(X,1)$ is an eigenvector of
$ mat(B,a_0; -c^top,0). $
The real eigenvectors of a nonscalar three by three matrix lie in a finite union of proper linear subspaces. No such union contains the lifts of a nonlinear irreducible arc, by Bézout. The matrix must be scalar, so (18) vanishes everywhere. This contradicts $h!=0$.

#boxnote[
The common-function alternative is impossible for every pair of nonlinear irreducible curves, including a common conic.
]
#pagebreak()
= 19. What finite span would imply
Suppose the total span of $U_P$ on an open box is finite-dimensional. Fix the velocity $u=(0,1)$ and write
$ V(P,X(P,z),Z(z);u)= sum_(i=1)^r a_(i) (P)b_(i) (z). #eqn(19) $
As a basis take functions $b_i$ obtained at fixed pivot points and fixed velocity vectors. They are algebraic functions of $z$. Indeed $Z$ is on $G$, and the corresponding $X$ is cut out on $F$ by the line through $P,Z$. The formula (4) uses only rational operations, including the implicit derivative on $G$.

The $a_i$ are algebraic functions of $P$. To see this choose $r$ arguments $z_j$ giving an invertible evaluation matrix, as in §16. At each fixed $z_j$, the left side is algebraic in $P$ by the same intersection argument. Solve the resulting constant linear system.

== Separating the denominators
For a function $a_i$ clear denominators in a polynomial relation and invert its nonzero leading coefficient. Taking the product $A(P)$ of these coefficients gives one common denominator to invert, so every $a_i$ satisfies a monic equation over $RR[P,1/A(P)]$. Analogously take $B(z)$ for the $b_i$.

On a smaller product where both are nonzero, the expression (19) therefore satisfies a monic equation over
$ RR[P,z,1/A(P),1/B(z)]. $
For instance the products of powers of the $a_i,b_i$ with exponents below their respective monic degrees include 1 and span a module stable under multiplication by (19). Express multiplication on these generators by a square matrix. Its characteristic polynomial annihilates (19) by the adjugate identity.

After clearing denominators we have a polynomial identity for $V$ whose leading coefficient is
$ A(P)^r' B(z)^s' != 0 #eqn(20) $
on this open product, with nonnegative integer exponents.
#pagebreak()
= 20. Extending the identity
The key feature of (20) is its separated form. The actual denominator of (4) vanishes along a family of tangents which cannot be removed by those two factors.

Use independent points $X in F,Z in G$ and a free scalar $t$. Write $P=X+t(Z-X)$, and denote the first coordinate of $Z$ by $z$. For the chosen vertical velocity, (4) is the quotient $N/D_*$ with
$ N=G_(y) (Z)[(0,1),Z-X], quad
  D_*=t [(G_(y) (Z),-G_(x) (Z)),Z-X]. #eqn(21) $
Insert this quotient in the identity from §19 and multiply by the corresponding power of $D_*$. We obtain a polynomial in $X,Z,t$ of the form
$ A(P)^r' B(z)^s' N^h + D_* J(X,Z,t)=0, #eqn(22) $
where $h>=1$.

== Why every complex tangent is available
For nearby real $X,Z,t$ varying independently on the two arcs and an interval, the chosen branch $X(P,z)$ is precisely $X$. This is the local parametrization used in §17. Thus (22) holds on a product of two real arcs and an interval of $t$.

Fix the last two variables and vary $X$. The polynomial vanishes on an arc of $F$, so it vanishes on the whole complex curve by irreducibility and Bézout. Next fix any such complex $X$ and vary $Z$ on its real arc. The same argument extends to all complex $Z$ on $G$. Finally a polynomial in $t$ vanishing on an interval vanishes everywhere.

In particular (22) holds at complex choices where the original rational formula is undefined. We have only extended a polynomial identity. We do not assume analytic continuation of any one chosen root function to a tangency.
#pagebreak()
= 21. A moving tangency
Take a smooth complex affine point $Z$ of $G$ with nonvertical tangent $ell_Z$. We can arrange all the following at once.
+ $B(z)!=0$ and $ell_Z$ is not contained in $A(P)=0$.
+ $ell_Z$ meets $G$ at $Z$ with multiplicity exactly two.
+ The point of $ell_Z$ at infinity belongs to neither of the projective closures of $F,G$.
+ If $F!=G$ then $Z$ is off $F$.

Indeed one may vary $Z$ on our real arc. Its slope is nonconstant because the arc is nonlinear. On an open subarc its second derivative is nonzero, giving ordinary contact of order two. Avoid the finitely many slopes of the linear factors of $A$ and the finitely many directions at infinity of the two curves. Avoid also the finitely many excluded abscissae and intersections.

Unless $F=G$ is a conic, the tangent $ell_Z$ meets $F$ in some affine complex point $X!=Z$. For different curves this follows by intersecting with the line. For one common curve of degree at least three, the contact at $Z$ accounts for just two roots of the line restriction, counted with multiplicity. There is at least one other root.

Choose $t$ so $A(X+t(Z-X))!=0$. In (21) the denominator vanishes while the numerator is nonzero, since $G_(y) (Z)!=0$ and the tangent is nonvertical. This contradicts (22).

#lemma(11,[The free exception])[
Unless $F=G$ is a conic, $E_4$ lies on a nonzero polynomial in the four pivot coordinates of degree $D^(O(1))$.
]

#labelt[Proof.] Sections 16–21 exclude both alternatives of Lemma 10, so Lemma 8 excludes interior. Apply Lemma 3. #ending
#pagebreak()
= 22. A common conic
When $F=G$ is a conic, a tangent through $Z$ gives no second contact point $X$. Instead we count compositions of two involutions.

If there is any record, the conic has a real point and is projectively equivalent over $RR$ to the conic parametrized by $[1:w:w^2]$, with its point at infinity. Indeed a nonsingular real ternary quadratic form with a zero has mixed signature. Diagonalizing it and making a difference of two squares into a product gives this form. We use projective coordinates only during this calculation. A projective line still contains at most $k$ of the marks since its inverse image is a line.

A pivot $P=[a:b:c]$ is off the conic. The chord between parameters $w,u$ passes through $P$ precisely when
$ a w u-b(w+u)+c=0. $
In homogeneous parameter coordinates $[w:1]$, the involution sending one parameter to the other is represented by
$ J_P=mat(b,-c;a,-b), quad det J_P=a c-b^2!=0. $
The criterion holds for infinite parameters too by homogenization. The matrix is traceless and its square is scalar.

#fig(122pt,{
  place(top+left,dx:23pt,dy:11pt,circle(radius:50pt,stroke:1.2pt+accent))
  seg(23pt,61pt,123pt,61pt)
  seg(23pt,61pt,103pt,21pt,c:blue)
  spot(23pt,61pt,[$Z$],dx:-10pt,dy:-7pt)
  spot(123pt,61pt,[$X$],dx:13pt,dy:-6pt)
  spot(103pt,21pt,[$X'$],dx:12pt,dy:-16pt)
  spot(82pt,61pt,[$P$],c:col,dy:7pt)
  spot(62pt,41.5pt,[$Q$],c:col,dy:-20pt)
},[#labelt[An involution for each pivot.] The map $J_P$ takes $X$ to $Z$ and $J_Q$ then takes $Z$ to $X'$. Each of these maps depends linearly on the homogeneous coordinates of its pivot.])

A path thus takes the parameter of $X$ to that of $X'$ by the projective matrix $M=J_Q J_P$. It cannot be scalar, for then $J_Q$ and $J_P$ would be proportional and $Q=P$.
#pagebreak()
= 23. Few labels per conic map
Fix $M$. The relation $J_Q prop M J_P$ implies
$ "tr"(M J_P)=0. #eqn(23) $
Here $prop$ denotes proportionality. This is a linear equation in $a,b,c$. It is nontrivial since otherwise the diagonal entries of $M$ are equal and both off-diagonal entries vanish. Thus $P$ belongs to a single projective line. For each of its at most $k$ possibilities, $Q$ is determined uniquely by $M J_P$.

Consider the boxes of §8 in the original coordinates. At any label a box with at least three paths gives three distinct sources $X$ and three distinct targets $X'$. Indeed the first pivot and $X$ determine the first record and hence $Z$, then the second pivot determines the second record. The reverse determination is identical. A projective map of a line is determined by the images of three distinct points, since one fixing three distinct points is scalar.

Start an ordered triple of paths with each path in such a box. The three locations therefore allow at most $k$ labels, each determining the whole triple. As in §10 the remaining boxes cost $O(n^3/m)$. Hence
$ M_"total" ≲_D n^3/m+k n^2 m^4. $
Take $m=floor(n^(1/5))$ and use (7). Including the deletions of §5, the number of records on a common conic with arbitrary pivot is at most
$ O(k n^(2-1/10)). #eqn(24) $

#boxnote[
The cap on the number of marks on a line matters even for the common conic case. The line in (23) is the family of possible first pivots for one prescribed composition.
]
#pagebreak()
= 24. Returning to free pivots
#theorem(4,[Two factors])[
For $F,G$ as in §5 and arbitrary pivots, take at most one record per line. The number of records $(X,P,Z)$ with $X in F,Z in G$ failing (13) is at most
$ (k D)^b n^(2-1/14) #eqn(25) $
for an absolute $b$.
]

#labelt[Proof.] The common conic case follows from (24). Otherwise keep just the failures of (13), remove the irregular records and apply (6) with $s=4$. The nonexceptional labels contribute $≲_D n^(3-1/7)$ paths.

For the exceptional labels let $J(P,Q)$ be the nonzero polynomial from Lemma 11. Expand in the two coordinates of $Q$ and fix a nonzero coefficient polynomial $A(P)$.

First count the paths with $A(P)=0$. By (14) there are at most $(k D)^b n^(2-1/6)$ first records of this kind. Each has at most $n$ choices of the second, for a total of at most $(k D)^b n^(3-1/6)$.

For each of the at most $n$ remaining first pivots $P$, the polynomial $J(P,dot)$ is nonzero. Apply (14) to the second records with $J(P,Q)=0$. Each such second record has at most *one* possible first record for the given $P$, since the two records share $Z$. This gives the same total bound.

The polynomial factors in these estimates remain polynomial in $k,D$ since the degrees from Lemma 11 are polynomial in $D$. Combining the path counts with (7) gives (25), including the deletion cost of §5. #ending

The use of (14) is uniform. There is no need to identify a single component containing all exceptional pivots, and no loss from using a different polynomial at each of the first pivots.
#pagebreak()
= 25. Reducible polynomials
Let $J!=0$ have degree at most $d$. Assign to each marked zero one irreducible real factor vanishing at that mark. Choose the assignment once for the entire table, including marks at intersections of factors. For each of the specified records in Theorem 1 choose two of its marked zeros as the ends, keeping them in the order of their original positions.

Call a record successful if both ends have the same assigned factor, this factor is cubic and the pivot lies on it. We bound all other records, even if they happen to lie on a cubic in a different way.

Select one unsuccessful record per carrier that supports any. Restoring multiplicities will cost a factor at most $k^3$. For the selected records there are at most $d^2$ choices of the two assigned factors. In each class either
+ some factor is a line or splits over $CC$, giving at most $(k+d^2)n$ records since that end has few possibilities, or
+ both factors are absolutely irreducible and nonlinear, and (25) applies with $D=max(2,d)$ since every record in this class fails (13).

Thus an absolute $B$ makes (1) a bound on all unsuccessful records. A nonzero constant polynomial has no records of the specified kind. This proves Theorem 1. #ending

#boxnote[
The estimate depends polynomially on both $d$ and $k$. For example, with $k$ fixed and $d=n^(o(1))$, the number of unsuccessful records is at most $n^(2-1/14+o(1))$.

The proof bounds the number of records themselves. There is no need to divide the main term by the number of possible factors.
]
#pagebreak()
= 26. Concentration on one factor
Take $epsilon=1/(28 B)$, increasing $B$ to at least one as needed. For $d<=n^epsilon$ the error in Theorem 1 is at most $(2k)^B n^(2-1/28)$. For all sufficiently large $n$ at least $delta n^2/2$ of the records under consideration are therefore successful in the sense of §25.

For each cubic factor $j$ write $m_j$ for the number of marks assigned to it and $T_j$ for the number of successful records assigned to it. Then
$ sum_j m_j <= n, quad T_j <= 3 k m_j^2. $
The latter inequality uses three choices for the positions of the two ends in the original ordered triple. Those two distinct marks determine a line, hence at most $k$ choices of pivot.

Put $T_*=max_j T_j$. We have
$ delta n^2/2 <= sum_j T_j <= sqrt(3 k T_*) sum_j m_j <= n sqrt(3 k T_*). $
In particular $T_* >= delta^2 n^2/(12 k)$. This proves Theorem 2 with an explicit fraction. Each of these records lies entirely on the one selected irreducible cubic. #ending

== A consequence for point counts
As there are at most $k m^2$ ordered collinear triples on $m$ marks, the selected cubic contains at least $delta n/(sqrt(12) k)$ marks. Even the number *assigned* to it is at least $delta n/(6k)$.

The assignment convention is useful for degenerate inputs. If a point happens to be on many factors it still contributes only one unit to $sum_j m_j$. No bound on how many marked singularities the entire polynomial has is needed in this final step.
#pagebreak()
= 27. Sources and scope
#labelt[Question.] B. Green, #web(green)[_100 open problems_], Problem 69. We count arbitrary chosen ordered triples on the real plane. A witness for each rich ordered pair in the question gives such a table.

#labelt[Curves and addition.] G. Elekes and E. Szabó, #web("https://arxiv.org/pdf/1302.5777#page=13")[_On Triple Lines and Cubic Curves_], Theorem 4.1. O. E. Raz, M. Sharir and F. de Zeeuw, #web("https://arxiv.org/pdf/1504.05012#page=27")[_Polynomials vanishing on Cartesian products_], Theorem 6.1, give the $11/6$ exponent for three fixed curves, including a complex and unbalanced version. Their work motivates the study of paths and local addition laws here. Sections 12–15 give a derivation for the real, constrained case with polynomial degree dependence. We included the local inverse Abel calculation. See also the #web(webbase+"#L6331-L6365")[inverse Abel argument in the Green 69 project] by CongressionalInsights.

#labelt[Uniformity.] For cylindrical decomposition see S. Basu, R. Pollack and M.-F. Roy, #web("https://www.cs.umd.edu/~gasarch/COURSES/752/S26/slides/AlgorithmsInRealAlgGeom.pdf#page=169")[_Algorithms in Real Algebraic Geometry_], Theorem 5.6. Sections 3–4 include the elementary degree bookkeeping we use.

#labelt[Two ends.] The step allowing free pivots is in §§16–24. The finite-span argument uses an actual denominator zero obtained by letting the chord become a tangent at the shared end. Only a polynomial identity is evaluated at that position.

#boxnote[
Theorems 1–4 are written proofs. The previous #wiki("b29ab1b8a398349a5fae")[checked geometric estimate] treats distinct first coordinates with small doubling and gives a polynomial graph. The present argument makes no projection assumption and allows arbitrary irreducible cubics. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
]
