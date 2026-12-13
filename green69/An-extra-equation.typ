#set document(title:"An extra equation in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("165950")
#let accent2=rgb("a13b27")
#let soft=rgb("edf5f1")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:13.45pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.85em,spacing:1.10em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[AN EXTRA EQUATION]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let BPR="https://www.cs.umd.edu/~gasarch/COURSES/752/S25/slides/AlgorithmsInRealAlgGeom.pdf"
#let KMS="https://arxiv.org/pdf/1102.5391"
#let eqn(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#let obl=[#text(font:sans,size:9pt,fill:accent,weight:"bold")[WRITTEN ARGUMENT]]
#tag[RESEARCH NOTE  ·  INCIDENCE GEOMETRY]
#v(11pt)
#text(size:29.3pt,weight:"bold",font:"Libertinus Serif")[An extra equation in the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Suppose a real planar set of $n$ points, with at most $k$ points per line, determines $delta n^2$ collinear triples satisfying one further polynomial equation of bounded degree. We prove that a single irreducible cubic contains all three marks of a positive fraction of those triples. The extra equation can depend on the set. It must impose a genuine condition beyond collinearity.
]
#fig(140pt,{
  for (x,y,u,v) in ((90pt,11pt,140pt,28pt),(140pt,28pt,164pt,70pt),(164pt,70pt,140pt,112pt),(140pt,112pt,90pt,129pt),(90pt,129pt,40pt,112pt),(40pt,112pt,16pt,70pt),(16pt,70pt,40pt,28pt),(40pt,28pt,90pt,11pt)){
    seg(x,y,u,v,c:slate,th:1.55pt)
    spot((x+u)/2,(y+v)/2,[],c:col)
  }
  for (x,y) in ((90pt,11pt),(164pt,70pt),(90pt,129pt),(16pt,70pt)){spot(x,y,[],c:accent)}
  for (x,y) in ((40pt,28pt),(140pt,28pt),(140pt,112pt),(40pt,112pt)){spot(x,y,[],c:blue)}
  place(top+left,dx:63pt,dy:61pt,text(font:sans,size:9pt,fill:muted)[8 outputs])
},[#labelt[The cycle test.] The green and blue vertices are the two end roles. Each edge has a red output, the middle mark. If the outputs could vary independently on this cycle, polynomial partitioning would give too many paths for the available outputs. The drawing shows the incidence pattern.])
#tag[ANOTHER THEOREM] #h(4pt) A separate argument works for arbitrary group labels. If each record satisfies $f(x)h(z)=g(y)$, only the fibers of $f$ need a geometric restriction. Even wildly varying multiplicities are allowed.

== Two consequences of dependence
The differential of the eight outputs must be singular. This either lets us move both ends of a dense table while fixing its middle marks, or gives an additive equation with controlled level sets. Both alternatives force a cubic.

#tag[PROOF STATUS] #h(4pt) The group-label theorem and fixed-pivot inputs are checked in Lean. The analytic passage from an extra equation to those inputs is a written proof. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
#pagebreak()
= 1. The extra equation
We work with ordered triples $(x,y,z)$ of distinct collinear points, called *records*. Our use of $y$ as a middle mark or pivot refers only to the order in the triple. It need not lie between $x$ and $z$. A real polynomial $P$ in the six coordinates is *additional* if the five-variable polynomial
$ Q(x,z,t)=P(x,x+t(z-x),z) $
is nonzero. This test is invariant under permuting the three roles, since the parametrization covers all records and vanishing on that open parameter range is a polynomial identity.

#theorem(1,[An extra equation])[
Fix positive integers $k,d$ and $delta>0$. There exist $c>0$ and $N$ depending only on those parameters with the following property.

Let $A subset RR^2$ have size $n>=N$ and at most $k$ points on each line. Let $T$ be any set of at least $delta n^2$ records from $A$. If $P$ is additional, of degree at most $d$, and
$ P(x,y,z)=0 quad "for all" (x,y,z) in T, $
then one irreducible real plane cubic of degree exactly three contains all three marks of at least $c n^2$ records of $T$.
]

The implication applies to every subset selected by an additional equation. For example, it applies when the parameter $t$ is constrained by a nonzero polynomial in $x,z,t$ of bounded degree. Indeed on a nonvertical line we can substitute $t=(y_1-x_1)/(z_1-x_1)$ and clear denominators. Vertical carriers account for only $O_(k) (n)$ records. The same proof below also works directly with the parameter equation.

== Relation to Green 69
#web(green)[Green’s problem] asks for a linear number of marks on a cubic when a positive fraction of ordered pairs have a third mark on their line. A positive fraction of selected records as in Theorem 1 is more than enough for that conclusion. In §20 we spell out the resulting equivalence and the remaining obstruction.

#boxnote[
The distinction between two different equations is important. A relation involving only $x$ immediately places one endpoint on a curve. An equation involving $x,y,z$ jointly may allow every pair of endpoints and determine only which third point is to be used. The latter is the new case treated here.
]
#pagebreak()
= 2. Three geometric inputs
Call a family of records a *table* when its three roles use disjoint sets of points, and knowledge of any two entries determines the whole record. From any selected family on a set with line cap $k$ one can extract a table of at least $1/(27k^3)$ of its size. Keep one record per line and independently color each point with one of three colors. Some coloring retains at least a fraction $1/27$ in the desired role order. Two points then determine a line and thus a record.

#mapref("GreenRecords.triples.extract")

== Input A. Concentration on one role
Say a set $X$ has crossing bound $J$ if for each $1<=m<=abs(X)$ it admits a partition into at most $J abs(X)/m$ blocks of size at most $m$ such that each affine line crosses at most $J$ blocks. A line crosses a block if the block meets both closed halfplanes. Touching counts.

For fixed $k,J,eta>0$, if at least $eta n^2$ selected records on a capped set $A$ of $n$ points meet $X subset.eq A$ of crossing bound $J$, a single irreducible cubic contains all three marks of $Omega(n^2)$ of those records for large $n$. In particular this applies to points of $A$ on any nonzero polynomial of bounded degree. See _Complete triples in the inverse orchard problem_.

#mapref("GreenRecords.selected_capture  ·  GreenFreeze.enlarge  ·  GreenBlocks.curve_partitions")

== Input B. Cubes
For a table, $Omega(n^5)$ cube diagrams force $Omega(n^2)$ records on one irreducible cubic. The precise diagram is in §4. It is the configuration of #web(repo+"pull/262804")[CongressionalInsights] with complete record capture as in the same note.

#mapref("GreenRecords.cubes_capture  ·  richOn.exact_degree")

== Input C. Seven drawings
Suppose a dense table admits seven drawings with the same pivots, one the original, in which at every record the seven carriers are distinct. If each drawing separately satisfies the table conditions, size and line cap, one irreducible cubic carries $Omega(n^2)$ original records. See _Fixed pivots in the inverse orchard problem_, Theorem 2.

#mapref("GreenChanges.seven_cubic")
#pagebreak()
= 3. Group labels
Consider a group $G$ and any maps $f,g,h:A -> G$. We use multiplicative notation. They label a record when
$ f(x)h(z)=g(y) . #eqn("3.1") $
We require no topology, ordering, commutativity or algebraic structure on $G$ beyond the group axioms.

#theorem(2,[One family of controlled fibers])[
Fix $k,J$ and $delta>0$. Suppose at least $delta n^2$ selected records in a planar set $A$ of line cap $k$ satisfy (3.1). Suppose that for every $a in G$ the class
$ X_a=setof(x in A : f(x)=a) $
has crossing bound $J$ relative to its own size. Then for sufficiently large $n$ one irreducible cubic contains all three marks of $Omega_(k,J,delta)(n^2)$ of those records.
]
There is no restriction on the geometry of the classes of $g$ or $h$. In particular the hypothesis is automatic for injective $f$. The case $G=(RR,+)$ says that an equation
$ F(x)+H(z)=G_(0) (y) $
suffices if the level sets of $F$ have the required crossing bound. The scalar functions can be arbitrary on the finite sets. They may take repeated values of very different multiplicities.

#mapref("GreenLabels.group_labels  ·  scalar_labels")

== Plan of proof
Extract a table, keeping the labels and their original classes on $A$. We may take the number of records at least $n^2/C$ for a fixed positive integer $C$. Split by the size of the first class of each record. If at least half the records use small classes, the allowed pairs of transitions give many cubes. Otherwise we use the geometry of each large class separately. The cutoff is a constant depending on $k,J,C$, chosen using the large-class argument.

This order of choosing constants will matter in the analytic application, where the crossing bound comes from a polynomial equation of fixed degree.
#pagebreak()
= 4. Small first classes
Let $T$ be a table of at least $n^2/C$ records satisfying (3.1), with $abs(X_(f(x)))<=H$ at each active first mark $x$. For $q=(y,y')$ let the layer $L_q$ consist of pairs $w=(x,x')$ for which some $z$ satisfies
$ (x,y,z) in T, quad (x',y',z) in T . $
Given $q,w$, that witness is unique. Counting by $z$ and applying Cauchy–Schwarz gives
$ sum_q abs(L_q)=sum_z deg(z)^2 >= n^3/C^2 . $
Two ordered layers $q,q'$ and two ordered pairs $w,w'$ form a *cube* if both pairs belong to both layers. This gives eight records including the four witnesses. Coincidences are allowed.

#fig(122pt,{
  for x in (38pt,145pt) {
    seg(x,21pt,x,100pt,c:accent,th:1.55pt)
  }
  for y in (21pt,100pt) {
    seg(38pt,y,145pt,y,c:blue,th:1.55pt)
  }
  for (x,y,s) in ((38pt,21pt,[$z_1$]),(145pt,21pt,[$z_2$]),(38pt,100pt,[$z_3$]),(145pt,100pt,[$z_4$])){
    spot(x,y,s,c:col,dx:if x==38pt{-15pt}else{14pt},dy:-6pt)
  }
  place(top+left,dx:79pt,dy:1pt,text(fill:blue)[$w$])
  place(top+left,dx:79pt,dy:103pt,text(fill:blue)[$w'$])
  place(top+left,dx:24pt,dy:53pt,text(fill:accent)[$q$])
  place(top+left,dx:149pt,dy:53pt,text(fill:accent)[$q'$])
},[#labelt[Four witnesses.] At each corner the displayed first pair is linked through the displayed middle pair by one last mark. Each link contributes two records. The row pairs can repeat and the column pairs can repeat.])

For $w in L_q$ the difference in group coordinates is fixed,
$ f(x') f(x)^(-1)=g(y') g(y)^(-1) . $
This follows by canceling the common right factor $h(z)$. Thus for a fixed $w$, there are at most $H n$ other pairs $w'$ sharing any layer with it. Once the first mark of $w'$ is fixed, the label of its second mark is prescribed, and that class is small if the pair occurs.

Let $m(w,w')$ count the common layers. Since there are at most $n^2$ layers, Cauchy–Schwarz gives
$ sum_(w,w') m(w,w')=sum_q abs(L_q)^2 >= n^4/C^4 . $
The sum has at most $H n^3$ nonzero terms. Another Cauchy–Schwarz inequality gives at least $n^5/(H C^8)$ cubes, the sum of the squares of $m(w,w')$. Apply Input B to this very table. #ending

#mapref("GreenLabels.layer_delta  ·  short_near  ·  transition_cubes  ·  small_first")
#pagebreak()
= 5. Charging the large classes
Suppose now that all active first classes in $T$ are large. Again assume $abs(T)>=n^2/C$, replacing the original $C$ by twice its value if necessary. Group the records by their first two labels $a,b$. Write the three relevant classes and the corresponding block of records as
$ X=f^(-1)(a), quad Y=g^(-1)(b), quad Z=h^(-1)(a^(-1)b), \
  T_(a b)= T inter (X times Y times Z) . $
The inverse notation here denotes inverse images of singletons. Give this block the cost
$ p_(a b)=abs(X)abs(Y)+abs(X)abs(Z)+abs(Y)abs(Z) . $
When summed over all occupied blocks, the first terms count disjoint subsets of $A times A$. The same holds for the second and third terms. Indeed any two of $a,b,a^(-1)b$ determine the remaining label, in the specified order. Thus
$ sum_(a,b) p_(a b)<=3n^2 . $

#mapref("GreenLabels.product_charge  ·  total_charge")

Keep the blocks with $p_(a b)<=D abs(T_(a b))$ for $D=6C$. The discarded blocks account for at most $3n^2/D<=abs(T)/2$ records. Each retained block has positive size $t$ and
$ t<=min(abs(X)abs(Y),abs(X)abs(Z),abs(Y)abs(Z)) $
by pairwise determination in the table.

== The support of a retained block
For instance, $abs(X)abs(Y)<=D t<=D abs(Y)abs(Z)$ gives $abs(X)<=D abs(Z)$. Multiplying by $abs(X)$ gives $abs(X)^2<=D^2 t$ using the cost bound again. Each of the three class sizes satisfies the same estimate, so for $W=X union Y union Z$,
$ abs(W)^2<=9D^2 t . #eqn("5.1") $
This allows the same density threshold on every retained block, including blocks of very different sizes.

#mapref("GreenLabels.xy_bound  ·  yz_bound  ·  xz_bound  ·  affordable")
#pagebreak()
= 6. A short list for each class
Choose a retained block. The set $W$ inherits the cap $k$. Every record of $T_(a b)$ meets $X$, which has crossing bound $J$ relative to its own size. One can use the same blocks for $X$ inside $W$ by assigning the remaining points to separate groups. For block sizes greater than $abs(X)$ use one group for $X$.

By (5.1) and Input A, once $abs(X)$ exceeds a fixed threshold some irreducible cubic $F$ carries at least $abs(W)^2/K$ records of this block. The constant $K$ depends only on $k,J,C$. Since at most $abs(Y)$ records of this block can use each first mark,
$ abs(X inter F)>= abs(W)^2/(K abs(Y)) >= abs(X)/K . $
Here and below we use the same letter for a curve and its real locus.

#lemma(3,[Short lists])[
If $X$ has at least $18K^2$ points, there are at most $2K$ distinct irreducible cubics containing at least $abs(X)/K$ of them. Scalar multiples are identified.
]
Two different cubics have at most nine common points by Bézout. Each qualifying curve is therefore determined by its trace on $X$, so the list is finite. Write $s=abs(X)$, $q$ for the number of traces, $b$ for their total size and $r_x$ for the number through $x$. Then
$ b^2 <= s sum_(x in X) r_x^2 <= s b + 9s q^2 <= s b + b^2/2 , $
where we used $s q<=K b$ in the last step. Consequently $b<=2s$ and $q<=2K$. #ending

#mapref("GreenChanges.small_catalogue  ·  GreenLabels.share_first  ·  capture_box")

== The first lists
Choose the large-class cutoff to cover both thresholds. For each large $X$ form the list in Lemma 3. Call a record certified if it lies entirely on a member of its first class’s list. Each retained block has at least a fraction $1/K$ certified, since $t<=abs(W)^2$. In total at least $n^2/(2C K)$ records are certified.

#mapref("GreenLabels.estimate_label  ·  total_estimate  ·  dense_lists")
#pagebreak()
= 7. A single global list
The number of first classes could be large. The next step removes this dependence from the cubic count.

#lemma(4,[An abundant cubic])[
Let $U$ be any subfamily of the certified records with $abs(U)>=n^2/E$. Some irreducible cubic carries a record of $U$ and contains at least $n/(2E K)$ points of $A$.
]
Some first class $X$ accounts for at least $n abs(X)/E$ records in $U$, since the sizes of the nonempty first classes sum to $n$. Choose such a nonempty class. Its list has at most $2K$ members, so one cubic $F$ from that list contains at least
$ n abs(X)/(2E K) $
whole records using $X$. Each such record is specified by its first mark in $X$ and its pivot on $F$. Dividing by $abs(X)$ proves the claim. #ending

#mapref("GreenLabels.one_listed  ·  dense_fiber  ·  cubic_trace")

== Proof of Theorem 2
Take $E=4C K$ and form the list in Lemma 3 on $A$ with threshold parameter $2E K$. This list has at most $4E K$ members for sufficiently large $n$. Remove all certified records lying entirely on one of them.

If the remaining certified records number at least $n^2/E$, apply Lemma 4 to those remaining records. It gives a member of the global list carrying a remaining record, a contradiction. Thus at least $n^2/E$ records were removed. One member of the global list carries at least $n^2/(4E^2 K)$ records. This finishes the large-class case.

Together with §4 and the density split of §3, the proof is complete. #ending

#mapref("GreenLabels.from_certified  ·  large_first  ·  labels_table  ·  group_labels")

#boxnote[
The short list for $X$ need only apply to records using $X$. The global list is found by considering *every* dense subfamily of the certified records, which allows the second counting argument to be used after deletions.
]
#pagebreak()
= 8. A hypothetical sequence
#obl #h(4pt) We now prove Theorem 1. Assume it fails. For fixed $k,d,delta$ there is a sequence with $n -> infinity$ in which no irreducible cubic carries more than $o(n^2)$ of the selected records, uniformly over cubics. The polynomial $P$ may change along this sequence. All arguments below are uniform in its coefficients.

Extract a table of density at least $rho=delta/(27k^3)$ as in §2. Repeatedly remove any point used by fewer than $rho n/2$ remaining records, deleting those records. At most $rho n^2/2$ are lost. Keep the notation $A,T$ for the remaining marks and records, using $n$ always for the original size. The remaining support has size between $sqrt(rho/2)n$ and $n$, since two entries determine a record.

#lemma(5,[General position])[
For each fixed $D$, every nonzero polynomial of degree at most $D$ in the two coordinates vanishes at $o(n)$ points of $A$, uniformly. For fixed $l$ and $D$, every nonzero polynomial of degree at most $D$ on $(RR^2)^l$ vanishes on $o(n^l)$ ordered tuples of $A^l$.
]
If the first assertion fails along a subsequence, a bounded-degree curve contains at least a fixed positive fraction of the marks. By the minimum incidence and division by three, a fixed positive fraction on the $n^2$ scale of the selected records meet this curve. Input A contradicts the choice of sequence.

For the second assertion, write the polynomial in its last point, with coefficients depending on the first $l-1$ points. At least one coefficient is a nonzero polynomial. Inductively it vanishes on $o(n^(l-1))$ tuples. At each remaining tuple apply the first assertion to the last point. #ending

== Consequences
We may remove any bounded number of bounded-degree exceptional sets in any projection to two roles at a cost of $o(n^2)$ records, provided each set is contained in the zero locus of a nonzero polynomial on the pair. In particular we may remove all records meeting any one bounded-degree plane curve. Both facts also follow by pairwise determination in the table.
#pagebreak()
= 9. Uniformity for real algebraic sets
We give the precise tools used to pass from the finite table to an identity on an open set. Constants in these tools depend only on fixed complexity bounds.

== Fixed formulas
A bounded semialgebraic description uses a bounded number of polynomials of bounded degree in a bounded number of variables, with Boolean operations and quantifiers of bounded complexity. All coefficients are allowed as parameters. We use two standard results from Basu, Pollack and Roy, _Algorithms in Real Algebraic Geometry_.

+ #web(BPR+"#page=78")[Quantifier elimination, Theorem 2.77], gives a quantifier-free description with uniform bounds. Apply it once with all coefficients treated as free variables. For instance the derivatives of a differentiable function with such a graph have bounded descriptions by the limit definition.
+ #web(BPR+"#page=169")[Cylindrical decomposition, Theorem 5.6], partitions these sets into boundedly many connected cells with bounded descriptions. Put the parameters first in the decomposition, then take fibers. In particular the number of connected components and the number of isolated points are uniformly bounded. Each component is a union of some of these cells.

Any such set of empty interior is contained in the zeros of a single nonzero polynomial of bounded degree. Indeed discard identically zero sign tests after specializing and multiply the remaining test polynomials. Away from the zeros of the product all signs are locally constant.

== Plane strips
In two dimensions we may use open strips of the form
$ U=lr({(u,v) | u in I, a(u)<v<b(u)}), $
where $I$ is an open interval and the limits may be infinite. Below we discard the lower-dimensional cells by Lemma 5. The open strips are connected and simply connected. Finite boundary functions may be taken analytic after subdivision. To see the last detail, factor a polynomial vanishing on the graph of a boundary function and discard the finitely many base values at which a leading coefficient, discriminant of a square-free part, or vertical factor vanishes. The ordered roots on the remaining intervals are analytic by the implicit function theorem. All these operations have bounded complexity.
#pagebreak()
= 10. Choosing a regular branch
The parameter polynomial $Q$ in §1 is nonzero and of bounded degree. Discard the pairs $(x,z)$ at which it vanishes identically in $t$, using Lemma 5 on a nonzero coefficient. Outside a further proper hypersurface in the pair coordinates, its distinct real roots form locally analytic branches.

In detail, over $RR(x,z)$ remove repeated factors and clear denominators. Discard the zeros of the denominators, leading coefficients and the discriminant of the resulting polynomial. Include the exceptional factors required for the factorizations to specialize, using the bounded degrees of the original polynomial. If its degree in $t$ is zero there are no remaining records. Otherwise the ordered real roots are simple and depend analytically on the pair on each open region where the number of real roots is fixed.

There are boundedly many root indices. On one index we retain $Omega(n^2)$ records. We have an analytic function of bounded semialgebraic description
$ y=F(x,z)=x+tau(x,z)(z-x) $
on an open domain of pairs. Take the domain where that ordered root exists with the preceding exclusions and $x!=z$, $tau!=0,1$. It need not yet be a product.

== Invertibility in both arguments
Consider the two maps from this domain to $RR^4$,
$ (x,z) |-> (x,F(x,z)), quad (x,z) |-> (F(x,z),z) . $
Their critical values have empty interior by Sard’s theorem. The maps are analytic, and the sets of critical values have bounded semialgebraic descriptions by §9. Lemma 5 therefore excludes all but $o(n^2)$ records at these critical values, applied to the first and middle or to the middle and last marks. Each such pair determines at most one record.

Restrict the domain to where both partial derivative matrices $F_x,F_z$ are invertible. This is open. The remaining graph on first and last marks still has $Omega(n^2)$ edges.

#boxnote[
The critical sets in the *input* domain might include an entire region for some polynomial. Passing first to critical values in the other two pair projections handles exactly that possibility.
]
#pagebreak()
= 11. Finding an open product
#lemma(6,[One product])[
There are open strips $U,V$ of bounded description with $U times V$ in the regular domain and $Omega(n^2)$ records on the chosen branch with $x in U,z in V$.
]
Take a quantifier-free description of the regular domain and let $B(x,z)$ be the product of its nonzero sign polynomials. Delete exceptional pairs on $B=0$. For fixed $z$ with $B(dot.c,z)$ identically zero there is no remaining edge. For all other $z$ the curve $B(dot.c,z)=0$ has bounded degree.

Use #web(KMS+"#page=6")[Guth–Katz polynomial partitioning, as in Kaplan, Matoušek and Sharir, Theorem 2.6]. For any fixed integer $p>=2$ a nonzero polynomial $S$ of degree $O(p)$ cuts the first marks off its zero set into connected open cells with at most $n/p^2$ marks per cell. The number of cells is $O(p^2)$ by #web(KMS+"#page=12")[the same paper, Lemma 6.2]. Lemma 5 discards the marks on $S=0$ at cost $o(n^2)$ records.

For each eligible $z$, at most $O(p)$ cells meet $B(dot.c,z)=0$. Remove components contained in $S=0$. By Bézout there are $O(p)$ intersection points with $S=0$ on the remaining algebraic curve. The latter splits into boundedly many points and arcs by cylindrical decomposition before cutting at those intersection points. Removing them leaves $O(p)$ connected pieces, proving the bound.

Discard all edges to $z$ from the cells it meets in this way. The total cost is at most $O(n^2/p)$. Choose $p$ large but fixed so positive density remains. One cell $U_0$ retains $Omega(n^2)$ edges. For each of their last marks $z$, all signs are constant in $x in U_0$, so $U_0 times setof(z)$ belongs to the domain. The set of $z$ with this property has bounded description by quantifier elimination. Decompose both $U_0$ and this set into strips as in §9, discarding lower-dimensional pieces. Some pair of strips retains positive density. #ending
#pagebreak()
= 12. A cycle of eight outputs
On $U times V$ consider the cycle with four first inputs $x_1,dots,x_4$ and four last inputs $z_1,dots,z_4$. Its eight outputs are
$ cal(F)(bold(x),bold(z)) =
  ( F(x_i,z_i), F(x_(i+1),z_i) )_(1<=i<=4), quad x_5=x_1 . $
This is an analytic map of sixteen real variables to sixteen real coordinates, on the full product $U^4 times V^4$.

#theorem(7,[Cycle identity])[
For every sufficiently late member of the sequence, the determinant of the Jacobian of $cal(F)$ is identically zero on this product.
]
The proof occupies §§12–14. Assume otherwise along a subsequence. By the analytic identity theorem on a connected open set, the singular locus has empty interior. By §9 and Lemma 5 it contains only $o(n^8)$ ordered input cycles on the finite marks. Every *nonsingular* preimage of a given output is isolated by the inverse function theorem. Thus there are only $O(1)$ such preimages for each prescribed output, uniformly in the parameters.

== Two paths between opposite vertices
Keep only edges of the selected table in the product. A path of length four starting and ending at first marks is specified by
$ x_1, z_1, x_2, z_2, x_3 . $
Its ordered four outputs are the middle marks on these edges. Repetitions are permitted. Two paths with the same endpoints give an input cycle, taking the second path in reverse order. The ordered pair of paths is recovered from the cycle with this numbering.

#fig(118pt,{
  for (x,y,u,v) in ((13pt,59pt,46pt,15pt),(46pt,15pt,92pt,15pt),(92pt,15pt,138pt,15pt),(138pt,15pt,171pt,59pt),(13pt,59pt,46pt,103pt),(46pt,103pt,92pt,103pt),(92pt,103pt,138pt,103pt),(138pt,103pt,171pt,59pt)){
    seg(x,y,u,v,c:slate,th:1.55pt)
    spot((x+u)/2,(y+v)/2,[],c:col)
  }
  for (x,y) in ((13pt,59pt),(171pt,59pt),(92pt,15pt),(92pt,103pt)){spot(x,y,[])}
  for (x,y) in ((46pt,15pt),(138pt,15pt),(46pt,103pt),(138pt,103pt)){spot(x,y,[],c:blue)}
  place(top+left,dx:1pt,dy:39pt,text(fill:accent)[$x_1$])
  place(top+left,dx:165pt,dy:39pt,text(fill:accent)[$x_3$])
},[#labelt[Ordered path pairs.] We compare the four outputs on top with those below, in order from left to right. For fixed endpoints each path has only three free planar inputs. This deficit of one planar input gives the saving.])
#pagebreak()
= 13. Counting output cells of a path
Partition the middle marks by a polynomial $S$ of degree $O(p)$ for a new large integer $p$. Each connected component of $RR^2 without Z(S)$ has at most $n/p^2$ marks. Discard edges with outputs in $Z(S)$, at cost $o(n^2)$ for fixed $p$. The symbol $Z(S)$ denotes the real zero set.

#lemma(8,[Cell count])[
Fix $x_1,x_3$ in $U$. Among all paths with the three intermediate inputs in $V times U times V$, at most $O(p^6)$ ordered quadruples of output cells can occur. The constant does not depend on $p$, the endpoints, or the branch coefficients.
]
It suffices to control the zero set of each of the four pulled-back functions $S(F(x,z))$. Here one or both inputs on the edge are free. The domain of the free edge variables is connected. The map to the output is a submersion since both partial derivatives are invertible. In particular $S(F(x,z))$ cannot vanish identically, even when an endpoint is prescribed.

== Elimination with a degree bound
In the root equation of §10 substitute the fixed endpoint if present. Its leading coefficient remains nonzero on the product. Factor in the free input coordinates and $t$ over the reals. Some irreducible factor $q$ of positive $t$-degree vanishes identically at the chosen analytic root. Indeed a finite product of analytic functions on a connected open set can vanish identically only if one factor does. A factor independent of $t$ could not vanish on the open input domain.

Form the resultant in $t$ of $q$ and
$ R(x,z,t)=S(x+t(z-x)) . $
It is nonzero. Otherwise $q$ divides $R$ by irreducibility and Gauss’s lemma, contradicting nonvanishing of the composition as a function. Its zero set contains every input where the output lies on $S=0$. The degree in the free inputs is $O(p)$. In the Sylvester determinant there are $O(p)$ rows of coefficients of $q$, of bounded degree, and only $O(1)$ rows of coefficients of $R$, of degree $O(p)$.

This linear dependence on $p$ is the reason for using an explicit root equation in the elimination step.
#pagebreak()
== Applying the component bound
Regard the four resultants as polynomials in the six coordinates of $(z_1,x_2,z_2)$. Multiply them and the bounded list of nonzero polynomials in a description of the open domain of these three inputs. This gives one nonzero polynomial of degree $O(p)$.

Each occupied cell quadruple is realized on a nonempty open set of inputs. It is therefore realized away from this auxiliary zero set. On any component of the complement containing such a realization, the input stays in the domain by constancy of signs. Each output varies continuously without meeting $Z(S)$, so stays in the same cell. #web(KMS+"#page=12")[The component bound of Warren] in dimension six gives $O(p^6)$ quadruples. #ending

= 14. Proof of the cycle identity
For every fixed $p$ and sufficiently large $n$, at least $c n^2$ edges remain, with $c>0$ independent of $p$. There are at least $c^4 n^5$ ordered four-edge paths. Indeed the number of ordered two-edge paths between last vertices through a first vertex is at least $c^2 n^3$ by Cauchy–Schwarz. For the required four-edge count one can also start with two-edge paths between first vertices. If $b(v)$ is the number of those ending at the first vertex $v$, concatenation gives $sum_v b(v)^2>=c^4 n^5$.

Group these paths by their ordered endpoints and the four output cells. There are at most $O(n^2 p^6)$ groups by Lemma 8. Summing squares, we get at least
$ c_1 n^8/p^6 $
ordered path pairs in common groups and hence that many cycles. Here $c_1>0$ is independent of $p$.

The four upper outputs have at most $n^4$ choices. Each corresponding lower output must be in the same cell, giving at most $(n/p^2)^4$ further choices. By §12 the total number of cycles is at most
$ c_2 n^8/p^8 + o(n^8) . $
First choose $p$ such that $c_2/p^2<c_1/2$, then take $n$ sufficiently large. This contradicts the lower bound and proves Theorem 7. #ending
#pagebreak()
= 15. What the differential transports
For $x in U,z in V$ define the invertible real matrix
$ D(x,z)=- F_(z) (x,z)^(-1) F_(x) (x,z) . $
If the edge output stays fixed to first order, its two velocities satisfy $dot(z)=D(x,z)dot(x)$. Traversing the edge backward uses the inverse. Theorem 7 says that around *every* eight-cycle the product of transports has a nonzero fixed vector. Indeed a kernel vector of the full differential specifies these velocities at all the vertices. If any one velocity vanishes, invertibility forces all of them to vanish.

The identity holds even when some input values coincide. In this calculation separate visits to the same point are still separate variables. This will let us concatenate two arbitrary four-cycles.

== Choosing coordinates on the velocity spaces
Fix $x_*$ and $z_*$ in the two strips. Write velocities as $dot(x)=A(x)u$ and $dot(z)=B(z)v$, with
$ A(x)=D(x,z_*)^(-1)D(x_*,z_*), quad B(z)=D(x_*,z) . $
The matrices for the new transports are
$ M(x,z)=B(z)^(-1)D(x,z)A(x), $
so $M(x_*,z)=M(x,z_*)=I$. These changes of coordinates are analytic with bounded semialgebraic descriptions.

For any $M=M(x,z)$ consider the four-cycle
$ x_* -> z_* -> x -> z -> x_* . $
The product of the four normalized transports is $M$. Concatenating this cycle with a second one giving $N$ proves
$ det(N M-I)=0 . #eqn("15.1") $
We may take $N=I$. Thus $det(M-I)=0$ for every $M$. This argument uses two independent four-cycles, so (15.1) holds for *every pair* of matrices in the family.

#boxnote[
A single singular four-cycle identity would allow the fixed direction to vary with the cycle. Equation (15.1) relates these choices across cycles.
]
#pagebreak()
= 16. A common vector or covector
#lemma(9,[The two alternatives])[
On $U times V$, at least one of the following holds with analytic, nowhere-zero fields of bounded semialgebraic description.
+ There are column vectors $u(x),v(z)$ with $D(x,z)u(x)=v(z)$.
+ There are row vectors $a(x),b(z)$ with $b(z)D(x,z)=a(x)$.
]
For a matrix $M$ other than the identity write $M-I=u r$ for a nonzero column $u$ and row $r$. For $N-I=v s$ likewise,
$ N M-I=u r + v(s M) . $
If $u,v$ are independent, (15.1) implies that $r$ and $s M=s+(s u)r$ are dependent. Hence $r$ and $s$ are proportional. In other words, any two of the nonzero updates $M-I$ have the same image line or the same kernel line.

If two have different image lines, they have a common kernel line. Every further update has image different from at least one of those two, hence the same kernel. Otherwise all have the same image. Identically zero updates are harmless.

== Undoing the coordinate changes
In the common-kernel case choose a fixed nonzero column $u_0$ on this line. All $M$ fix it. Then
$ u(x)=A(x)u_0, quad v(z)=B(z)u_0 $
work. If all $M=I$ the same choice works with any nonzero $u_0$.

In the common-image case take a nonzero row $b_0$ annihilating the image. Then $b_0 M=b_0$, so use
$ a(x)=b_0 A(x)^(-1), quad b(z)=b_0 B(z)^(-1) . $
These fields have the asserted regularity since we use only evaluation, matrix arithmetic and fixed parameters. #ending

The first alternative gives actual local symmetries of the output. The second requires a further test of the two differential forms. We treat both cases with the same original dense table of records on the chosen branch.
#pagebreak()
= 17. Moving endpoints
Suppose the first alternative of Lemma 9 holds. Start the corresponding two ordinary differential equations at every active first and last mark. For sufficiently small times $t$, denote their solutions at initial points $x,z$ by $x(t),z(t)$. Existence and uniqueness hold locally since the vector fields are analytic. There are finitely many starting points at each stage of the sequence, so we can take a common time interval, however small.

Along every active edge we have
$ dif/(dif t) F(x(t),z(t))
   =F_x u(x(t)) + F_z v(z(t)) = 0 , $
where the two derivative matrices are evaluated at the moving pair. The first equality is the chain rule, and the second uses $v=D u$ and §15. Consequently its output $y$ stays fixed. The formula for $F$ ensures collinearity for all times in this interval.

== Preserving the hypotheses of the table
Distinct marks remain distinct for a sufficiently short interval. Every originally noncollinear triple remains noncollinear, by continuity and finiteness. Thus no new line with more than $k$ points can occur, since among any $k+1$ original marks there is a noncollinear triple. We can assume $k>=3$ since the table contains records. Each active label follows one trajectory, so all pairwise determination conditions persist.

At each first mark $x$, the velocity $u(x)$ is nonzero. Discard the records whose carrier at time zero is parallel to it. There are at most $k$ per first mark, by the cap and the pivot’s determining the record together with $x$. This costs $O_(k) (n)$ records.

For every remaining record the carrier at all sufficiently small nonzero times differs from its original one. Indeed
$ [x(t)-y,x-y]=t [u(x),x-y]+o(t) $
has nonzero linear coefficient. Choose six more times inductively, each sufficiently close to zero to avoid the original direction and all previously chosen directions at every record. Avoidance of earlier nonoriginal directions follows by continuity. There are only finitely many constraints.

These seven drawings satisfy Input C. They force an irreducible cubic carrying $Omega(n^2)$ whole records in drawing zero, contradicting §8.
#pagebreak()
= 18. The two forms
It remains to consider the second alternative of Lemma 9. Regard $a$ and $b$ as one-forms, and write
$ dif a=alpha(x) dif x_1 ∧ dif x_2, quad
  dif b=beta(z) dif z_1 ∧ dif z_2 . $
Locally an output level set $F(x,z)=y$ is a graph $z=phi(x)$ since $F_z$ is invertible. Implicit differentiation gives $D phi=D(x,z)$ there, where the left side denotes the derivative of $phi$. Thus $phi^* b=a$ on this graph. Taking exterior derivatives,
$ alpha(x)=det(D(x,z)) beta(z) . #eqn("18.1") $
This identity holds at every point of the product, since a local graph exists at every such point.

== If one form is not closed
By invertibility and the product domain, if one scalar in (18.1) is ever nonzero, both are nowhere zero. Write $J$ for a rotation by ninety degrees. The matrix identity $D J D^⊤=det(D)J$ implies
$ D (J a(x)^⊤)/(alpha(x)) = (J b(z)^⊤)/(beta(z)) . $
Here we substituted $a=b D$. This gives the first alternative of Lemma 9 and the contradiction in §17.

== Closed forms give scalar labels
Both forms are therefore closed. On the simply connected strips choose primitives $R,S$ with $dif R=a,dif S=b$. On each local graph above,
$ dif (R(x)-S(phi(x)))=0 . $
The difference is locally constant on each fiber of $F$ and hence constant on each connected component. Each such fiber has a bounded semialgebraic description, so the number of components is bounded uniformly, by §9.

For each middle mark $y$ choose the most frequent of these values on the actual records at $y$, naming it $T_(0) (y)$. Keeping just those records leaves $Omega(n^2)$ satisfying
$ R(x)-S(z)=T_(0) (y) . #eqn("18.2") $
The primitives need not be semialgebraic. In the next step only their derivatives enter the complexity estimate.
#pagebreak()
= 19. Controlling the level sets
#lemma(10,[One controlled family])[
After keeping $Omega(n^2)$ records in (18.2), the first marks of each fixed $R$-value have crossing bound $O(1)$ relative to their own size, uniformly over levels and over the sequence.
]
At every first mark the row $a$ is nonzero. Choose one coordinate derivative of $R$ and one strict sign holding on a positive proportion of the records. After interchanging coordinates if necessary, take this to be the vertical derivative. Split the corresponding open semialgebraic set into strips as in §9, and keep a strip containing first marks from $Omega(n^2)$ records. Discarding lower-dimensional pieces is legitimate by Lemma 5.

Write $(u,v)$ for coordinates on this strip. Each vertical fiber of a level $R=c$ has at most one point by strict monotonicity. Order the finite marks on this level by $u$. We claim that along the order any line has only boundedly many changes of side, with constants independent of $c$.

== Comparing with a nonvertical line
Write the line as $v=L(u)=p u+q$. Divide the base interval into boundedly many points and intervals according as $L$ is above, below, on the boundary of, or strictly inside the vertical interval of the strip. This is possible by §9. On pieces outside the strip the comparison has fixed sign.

On inside intervals use the function $u |-> R(u,L(u))$. Its derivative
$ a_(1) (u,L(u))+p a_(2) (u,L(u)) $
has bounded semialgebraic description. Subdivide into boundedly many points and intervals of constant derivative sign, including zero. The function itself is monotone on each interval. Its comparison with $c$ has boundedly many sign runs and, by vertical monotonicity, this controls precisely the side of every level mark there. A vertical line gives at most one strict change directly.

Partition the ordered marks into consecutive blocks of at most $m$, filling all but the last. For $m$ up to the number of marks there are at most twice that number divided by $m$ blocks. A crossed block contains a mark on the line, costing at most $k$ such blocks, or contains a strict change. The latter blocks are uniformly bounded. #ending
#pagebreak()
== Proof of Theorem 1
Use Theorem 2 with the additive group of the reals and the three labels in (18.2), taking the last label to be $-S(z)$. To make the first map total on the original sample, give every point outside the active first marks its own fresh value avoiding the finite set of active first labels. These new classes are singletons. Extend the other maps arbitrarily.

Lemma 10 gives a fixed bound on the crossing numbers. We still have positive density in the original sample. Theorem 2 now yields a single irreducible cubic carrying $Omega(n^2)$ of the selected records. This contradicts §8 and completes the proof. #ending

= 20. The remaining question
Write $bb(G)$ for the assertion in #web(green)[Green’s Problem 69] over the real plane. A pair of distinct marks is rich if their line contains a third mark. The assertion asks for $Omega(n)$ marks on one cubic whenever there are $Omega(n^2)$ rich ordered pairs and the line cap is fixed.

#thm[
#labelt[Corollary 11.] The assertion $bb(G)$ is equivalent to the following condition. For every fixed cap and positive density, there are a degree bound $D$, a positive fraction $epsilon$ and a size threshold such that in every sufficiently large table of the stated density some additional polynomial of degree at most $D$ vanishes at $epsilon n^2$ records.
]
Sufficiency follows by extracting a table from the rich pairs with one selected witness each, then applying Theorem 1. A cubic carrying a positive fraction of the table contains a linear number of marks by pairwise determination. The finitely many smaller sizes are covered by a smaller positive constant, since a line through one point suffices for nonempty sets.

Conversely, assuming $bb(G)$, prune the table as in §8. The remaining dense core has quadratically many rich pairs. A linear subset lies on a nonzero polynomial $F$ of degree at most three. By the minimum incidence and pigeonholing the three roles, a positive fraction of the records meet $F=0$ on one specified role. Use that single role as the argument of $F$ to obtain an additional equation. #ending
#pagebreak()
= 21. Consequences and limits
== A semialgebraic condition
Theorem 1 applies to any uniformly bounded semialgebraic description of a set of records with empty interior in the five-parameter space of collinear triples. Pull it back under $(x,z,t) |-> (x,x+t(z-x),z)$. The empty-interior observation in §9 gives a single nonzero polynomial in these parameters with bounded degree. Apply the parameter version of Theorem 1.

For example, consider predictions of the pivot from the endpoints by a bounded list of bounded-degree rational functions, with arbitrary selection among the predictions. If these give the correct mark on a positive fraction of the $n^2$ scale, the theorem applies. No regularity is needed in the selection.

== A necessary feature of a counterexample
Take any putative sequence of dense tables without a cubic containing a linear number of marks. For every fixed $D$, the fraction of the selected records captured by any one nonzero polynomial of degree at most $D$ in $x,z,t$ must tend to zero uniformly. In this precise sense the five parameters of a record are in algebraic general position.

The same applies to any fixed number $l$ of independently selected records, using a nonzero polynomial of bounded degree in their $5l$ parameters. View it as a polynomial in the last five parameters. A nonzero coefficient vanishes only on a vanishing fraction of the choices of the preceding records by induction. Else apply the one-record conclusion to the last record.

#boxnote[
This argument does not give the same conclusion for records conditioned to share a point. Such conditioning keeps only a vanishing fraction of the independent choices. It also gives no fixed complexity bound on the rule for an arbitrary table in which each endpoint pair has a unique selected pivot.
]

== The quantitative scope
All positive fractions in this note are uniform at fixed input complexity, density and line cap. The proof does not give a practical numerical threshold. Its use of polynomial partitioning is twice at constant degree, chosen before sending the number of marks to infinity.
#pagebreak()
= 22. Sources and verification
== Incidence geometry
For the original problem see #web(green)[Ben Green, Problem 69]. The cube input and the prepared row theorem used in the fixed-pivot argument build on #web(repo+"pull/262804")[CongressionalInsights, High Reidemeister energy forces a cubic]. The exact upstream sources and credits occur in the accompanying Lean files.

See _Complete triples in the inverse orchard problem_ for the two complete-record inputs and _Fixed pivots in the inverse orchard problem_ for the seven-drawing theorem. We use only the results checked in Lean from these notes, independently of their additional written consequences.

== External inputs to the written proof
#web(KMS)[Kaplan, Matoušek and Sharir, _Simple proofs of classical theorems in discrete geometry via the Guth–Katz polynomial partitioning technique_]. We use their Theorems 2.4 and 2.6 and Lemma 6.2 for Bézout in the plane, discrete partitioning and the complement component bound.

#web(BPR)[Basu, Pollack and Roy, _Algorithms in Real Algebraic Geometry_, second edition]. Theorems 2.77 and 5.6 supply quantifier elimination and cylindrical decomposition. The analytic ingredients are the implicit and inverse function theorems, Sard’s theorem, the analytic identity theorem, local existence of ordinary differential equation flows, and exactness of closed one-forms on simply connected planar domains.

== Lean 4.33.1
#lean("GroupLabels.lean") extends #lean("FixedPivots.lean") in the project’s pinned environment. The verification command checks source digests and combines the entire sequence of dependencies before running Lean.
#block(fill:soft,inset:9pt,width:100%)[#lean("python3 -I verify-labels.py /path/to/formal-conjectures")]
The 32 declaration checks in #lean("labels-audit.log") use only propositional extensionality, classical choice and quotient soundness. The principal declarations are #lean("GreenLabels.group_labels") and #lean("GreenLabels.scalar_labels").

The additional-equation theorem, including §§8–21, is a written argument. It has no claimed Lean verification or project acceptance as a solution of Green 69.
