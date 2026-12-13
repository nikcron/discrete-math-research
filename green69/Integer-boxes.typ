#set document(title:"Projections from integer boxes",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[INTEGER BOXES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let marknote=[_One algebraic mark in a collinear triple_]
#let small=[_Small doubling in the inverse orchard problem_]
#let PP=math.frak($p$)
#let Sx=math.cal($S$)
#let RRat="https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=13"
#let schl="https://www.numdam.org/item/AST_1995__228__189_0.pdf#page=2"
#format[Projections from integer boxes]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Suppose the first coordinates of $n$ real planar marks come from a rational function on a fixed-dimensional integer box of volume at most $n(log n)^(1/100)$. Its real coefficients can depend on the input. We prove Green’s cubic conclusion under this hypothesis, with a quadratic number of complete records on one irreducible cubic. The second coordinates are arbitrary reals.
]
#fig(140pt,{
  for i in range(5){
    for j in range(5){
      spot(9pt+13pt*i,43pt+13pt*j,[],c:if calc.even(i+j){accent}else{slate})
    }
  }
  seg(74pt,69pt,107pt,69pt,c:muted)
  seg(107pt,69pt,101pt,65pt,c:muted)
  seg(107pt,69pt,101pt,73pt,c:muted)
  place(top+left,dx:78pt,dy:45pt,[$f$])
  seg(142pt,7pt,142pt,130pt,c:slate)
  for y in (16pt,32pt,41pt,49pt,73pt,91pt,102pt,114pt,119pt){
    spot(142pt,y,[],c:col)
  }
},[#labelt[A second form of the result.] One may also take arbitrary real roots of a fixed integer polynomial with box parameters. In particular the abscissae need not lie in a common number field of bounded degree. We allow bounded lists of maps and controlled variation of the integer coefficients.])

== Three features
The parameter set may be sparse inside the box. Several marks may have the same abscissa. A projective transformation may be made before testing the hypothesis.

The proof uses a determinant estimate with a different change of scale at each prime, a bound on the discriminants of individual fields forced by the records, and a count of the possible coefficients around short cycles.
#v(1fr)
#tag[WRITTEN PROOF  ·  GREEN 69  ·  ARITHMETIC AND INCIDENCE GEOMETRY]
#pagebreak()
= 1. The hypotheses
Put $L=log n$ and suppose $n>=3$. Fix positive integers $k,r,d,s$ and real constants $C,delta>0$. An integer box is
$ cal(B)=product_(j=1)^r {0,1,dots,N_j - 1}, quad N_j>=1. $
Take at most $s$ boxes with total volume at most
$ C n L^(1/100). #eqn(1) $
Use one of the following two rules throughout the configuration, with a separate function or equation on each box.

#thm[
#labelt[Rule R. Rational functions.] On a box take two real polynomials $P,Q$ in its parameters, of degrees at most $d$. The allowed values are $P(v)/Q(v)$ for $v in cal(B)$ with $Q(v)!=0$. The coefficients are unrestricted.
]
#thm[
#labelt[Rule A. Algebraic values.] On a box take an integer polynomial $F(v,T)$ of total degree at most $d$ whose coefficients have absolute values at most $exp(C L^(1/50))$. At a label $v in cal(B)$ require that $F(v,T)$ be a nonzero polynomial in $T$. Every real root is allowed.
]

The boxes need not be filled. They need not have comparable sizes, and the functions can have large fibers. Both rules allow variation with $n$. Side lengths equal to one allow boxes of fewer than $r$ effective dimensions.

== Examples
Rule R includes arbitrary real linear combinations of the parameters, fractions $i/j$ for $j!=0$, polynomial images such as $i^2+theta j^3$, and changes of projective coordinate on a line. Rule A includes either sign of $sqrt(i)$ and all real roots of $a T^2+b T+c$ when $a,b,c$ range over three short integer intervals in a box of volume satisfying (1). Translations of label intervals can also be encoded by changes of the polynomial, subject to the given coefficient bound for Rule A.
#pagebreak()
= 2. A theorem about selected triples
A mark is a point in the real affine plane. A record is an ordered triple of distinct collinear marks. A table is any set of records.

#theorem(1,[One projection])[
Suppose $A$ consists of $n$ marks with at most $k$ on a line. In some invertible real projective chart defined on $A$, let every first coordinate be an allowed value as in §1. If a table on $A$ has at least $delta n^2$ records, one irreducible real cubic contains all three marks of at least $c n^2$ of these records, where $c>0$ depends only on the fixed parameters. This holds for all sufficiently large $n$.
]

The conclusion holds in the original plane. Indeed homogeneous pullback by an invertible linear change preserves irreducibility. The equation of an irreducible cubic remains of degree three upon passing to an affine chart, since otherwise the homogenization would contain the line at infinity. We work in the specified chart throughout.

For Green’s problem choose one third mark for each ordered pair whose line contains another mark. The conclusion about records supplies at least $sqrt(c/k)n$ marks on one cubic since $m$ marks determine at most $k m^2$ records. The remaining bounded values of $n$ in the point-count statement are covered by reducing the constant and using a single mark when the set is nonempty.

== Strategy
Assume the theorem fails. We have a sequence of tables as above in which no irreducible cubic contains more than $o(n^2)$ whole records. All constants in the proof may depend on the fixed parameters. We write *polylogarithmic* for at most $L^b$ for some fixed $b$, once $n$ is sufficiently large.

We will replace the drawing by an algebraic one. A height estimate then bounds the number of different coefficients needed to write many of its records as linear relations, after individual scalings of the homogeneous representatives. The line cap precludes so few coefficients.
#pagebreak()
= 3. Guide to the proof
The proof treats two separate sources of arithmetic complexity. Under Rule R the functions have finitely many arbitrary parameters. Under Rule A the coordinates are individually algebraic but can generate an extension of enormous degree together.

#table(columns:(27%,1fr),align:left,stroke:(x,y)=>if y==0{(bottom:1pt+accent)}else{(bottom:0.45pt+slate)},inset:7pt,
 table.header([#labelt[Sections]],[#labelt[Role]]),
 [4–8],[Choose a core and replace ordinary real coordinates by a drawing of small logarithmic height. Keep the tests needed to transfer cubic curves back.],
 [9–10],[Control concentration on curves in this drawing and set the scales used later.],
 [11–14],[Estimate projective residue classes and valuations using the integer labels.],
 [15–17],[For Rule A, control the number of individual fields by exploiting the way a moved mark forces other marks to move.],
 [18–21],[Bound the average projective closeness at all remaining primes using one determinant.],
 [22–25],[Cancel vertex-dependent terms on cycles, count the resulting coefficients and apply an energy estimate.]
)
#v(9pt)
#boxnote[
Two earlier mathematical inputs are important. The power saving in #marknote lets us work with a growing determinant. The energy inequality in _Arithmetic height in the inverse orchard problem_ rules out the final short list of coefficients. The reduction of ordinates and the cycle argument extend those of #small.
]
#pagebreak()
= 4. A core with distinct abscissae
Delete the vertical records. There are at most $k^2 n$, since after fixing the first point each of the others has at most $k$ choices. Keep one record per remaining carrier line. The line cap loses at most a factor $k^3$. Choose one mark independently and uniformly from each occupied column. Each retained record survives with probability at least $k^(-3)$, since the columns within it are distinct. Fix a choice with at least $delta n^2/(2k^6)$ records.

Put $tau=delta/(4k^6)$. Repeatedly remove a mark incident to fewer than $tau n$ surviving records. This deletes at most $tau n^2$ records. The remaining set $S$, called the initial core, has at least $tau n^2$ records and minimum degree at least $tau n$. Write $s_0=abs(S)<=n$. All abscissae $x_i$ are distinct. Any two marks determine at most one surviving record, since its carrier is determined. We keep the original $n$ as a size parameter.

For each mark choose a box and a label $v_i$ giving its first coordinate. A label in one box occurs at most once in Rule R and at most $d$ times in Rule A. We keep these labels fixed.

== The tests to preserve
We impose the following tests on the model.
+ Preserve vanishing and nonvanishing of every collinearity determinant with rows $(1,x_i,y_i)$ at three marks.
+ Preserve nonvanishing of every ten by ten evaluation determinant at ten marks, using all monomials in two coordinates of total degree at most three.

The second condition in the direction we need is just preservation of nonvanishing. If a subset in the model lies on a polynomial of degree at most three, every such ten-row minor on that subset vanishes. Hence a nonzero polynomial of degree at most three vanishes on the original marks of the subset by linear algebra. This works also for sets of fewer than ten marks.
#pagebreak()
= 5. Short descriptions of ordinates
A seed is a mark whose ordinate we temporarily retain as an independent variable. On a given collinear triple the ordinate at $l$ is obtained from the two others using
$ (x_i-x_j)y_l=(x_l-x_j)y_i+(x_i-x_l)y_j. #eqn(2) $

#lemma(2,[Seeds and supports])[
There are $O(L)$ seeds. Each ordinate is given by a linear form in their ordinates, whose coefficients use at most $O(L)$ abscissae in total for that form. The coefficients are rational functions of these abscissae, with a common denominator for the form, degrees $O(L)$ and logarithms of integer coefficient sums $O(L)$. The denominators do not vanish on the input.
]

#labelt[Proof.] We give the construction since the support bound will be used in a field argument. In one operation we may add a new seed, then use it and each previously generated mark in (2), generating third marks simultaneously. Alternatively take one round of arbitrary pairs of generated marks. We can keep just the desired outputs in either operation.

Suppose $U$ is the set of indices still ungenerated. If $0<abs(U)<tau n/2$, each has some record with both other indices already generated. Indeed at most $abs(U)-1$ records there meet another member of $U$. One round of arbitrary pairs finishes the construction.

Otherwise, when $abs(U)>=tau n/2$ at least $tau^2 n^2/6$ records touch $U$. Put $eta=tau^2/18$. At least $eta n^2$ records meet $U$ in the same positive number of positions.

If this number is one, one round of arbitrary pairs gains at least $eta n$ new marks since every mark occurs in at most $n$ records. If it is two, some member of $U$ belongs to at least $eta n$ such records. Choosing it as a new seed gains the other members of $U$ in all these records, which are distinct by pair uniqueness.
#pagebreak()
== When all three indices are ungenerated
If at least $eta n^2$ records are inside $U$, peel their vertices to minimum degree at least $eta n/2$, losing at most half the records. Within this nonempty part start a fresh batch $B$ of generated marks with one seed. While $abs(B)<eta n/4$, each mark in $B$ has at least $eta n/4$ records with both other indices in the part outside $B$.

Some choice of a new seed outside $B$ participates in at least $eta abs(B)/4$ such records. Pair uniqueness gives distinct outputs. One operation with this seed multiplies the batch size by at least $1+eta/4$. Thus $O(L)$ such operations gain at least $eta n/4$ marks. This gives a bounded number of batches overall, so we use $O(L)$ operations with a seed and $O(1)$ rounds of arbitrary pairs.

== Cost per output
Keep each expression with a common denominator for all its coefficients. Starting with the coordinate seed forms, (2) increases the maximum of the degree, the log of the sum of absolute coefficients plus one and the number of abscissae used by at most an absolute additive constant in a seed step. In an arbitrary pair step the bound at most doubles plus that constant, by multiplying denominators. Only boundedly many doublings occur. This proves Lemma 2. #ending

#boxnote[
Under Rule R, substituting the polynomial quotients in these expressions gives rational functions of the finitely many map coefficients. Clearing powers of the individual denominators gives polylogarithmic degrees and coefficient bit lengths. Indeed every label entry is $O(n L)$, each map has fixed degree and each form has $O(L)$ abscissae with degrees $O(L)$ in them.
]
#pagebreak()
= 6. Height and specialization
Let $K$ be a number field of degree $D$. Count embeddings into $CC$ separately, including conjugate embeddings. For each nonzero prime ideal $PP$ write $v_(PP)$ for its integer valuation, $p$ for the underlying rational prime, $q_(PP)=p^(f_(PP))$ for the norm, and $e_(PP)=v_(PP)(p)$. We use $sum_(PP divides p) e_(PP) f_(PP)=D$.

The absolute logarithmic Weil height is
$ D h(x)=sum_sigma log max(1,abs(sigma x))
   + sum_(PP) max(0,-v_(PP)(x)) log q_(PP). #eqn(3) $
Here $h(0)=0$. This is independent of the field. The product formula gives $h(1/x)=h(x)$ for $x!=0$. A sum costs at most the sum of the heights plus the log of the number of terms, and a product at most the sum of the heights. More generally, if $G$ is an integer polynomial of degree $b$ with coefficient sum $M$ in absolute values, then
$ h(G(t))<= log max(1,M)+b sum_i h(t_i). #eqn(4) $
Both inequalities follow place by place. A determinant of size $a$ with entries of heights at most $H$ has height at most $log(a!)+a^2 H$ by bounding each term with the product of the positive size bounds on all entries.

== A fixed number of real parameters
Under Rule R we use the following sampling result, Lemma 2 in #small. In a fixed number of real variables, any finite list of integer polynomials of polylogarithmic degree and coefficient bit length admits a point preserving all signs at a specified point, with coordinates in a real number field of polylogarithmic degree and of polylogarithmic height.

The bound is independent of the length of the list. In the proof one preserves all Sylvester ranks along an inductive path, using coefficient and minor tests for the projection. The ordered real roots can then be followed continuously, and at the final algebraic base point one takes a root or a point in the required interval.
#pagebreak()
= 7. A model over a number field
#lemma(3,[Algebraic drawing])[
The initial core has a drawing satisfying the tests of §4, with distinct first coordinates and heights of both coordinates at most $L^a$ for a fixed $a$.
+ Under Rule R the new first coordinates use the same labels and maps of the same degree bounds. Their new coefficients belong to one number field of degree at most $L^a$ and have height at most $L^a$.
+ Under Rule A the abscissae are unchanged. Each new ordinate belongs to the field generated by a set of $O(L^2)$ individual abscissae. No uniform bound on the degree of the field of the whole drawing is asserted.
]

#labelt[Proof.] Impose all zero collinearity determinants as a linear system on the seed ordinates of Lemma 2. Pick a maximum nonsingular minor at the actual parameters, possibly empty. Express the corresponding dependent seed variables by Cramer’s rule in terms of the free seeds. In any specialization preserving this minor as nonzero and the next larger minors as zero, the formulas still describe all solutions.

For the other tests we must address nonlinear dependence on the seeds. Substitute the solved expressions in *each originally nonzero determinant* of §4. In the free seeds this gives a polynomial of bounded absolute degree that is nonzero at the original seed values. Choose a coefficient which is nonzero there, meaning at the original map parameters.

It is essential to preserve only nonvanishing for the ten-point tests. Our linear system enforces all the required zeros for the collinearity tests, and those are the only zeros we will need.
#pagebreak()
= 8. Implementing the tests
Under Rule R use the sign specialization of §6 on the map coefficients. Record the required minor conditions, the nonzero coefficients selected in §7, the nonzero abscissa differences and all formula denominators. The cleared tests have polylogarithmic degrees and bit lengths. This follows from §5 and determinant expansion with matrices of size $O(L)$, clearing for example the product of all denominators in each selected matrix. Coefficient sums of products grow at most multiplicatively.

Consequently the model parameters belong to a real number field of polylogarithmic degree and heights. In Rule A no specialization is required. Each given abscissa is a root of a nonzero integer polynomial of degree at most $d$ with $O(L)$ coefficient bit length. Its height is $O(L)$ by the usual root bound applied to the monic normalization at all places.

In both cases the rational formulas in the abscissae and Cramer’s rule now give seed coefficients of polylogarithmic height by (4). The nonzero tests are nonzero polynomials in the free seeds. There are $O(n^10)$ of them, each of bounded degree. Their product cannot vanish on an entire integer grid with more entries in each coordinate than its degree, by successive univariate interpolation. Choose the free seeds on such a grid with $O(L)$ bits. If there are no free seeds the tests are nonzero constants. This proves the height assertion.

Finally, each row of the seed system involves just three expressions of Lemma 2 and hence $O(L)$ abscissae. Only $O(L)$ rows enter the solved equations. Including the form at the output mark gives the $O(L^2)$ support under Rule A. The fields referred to here are fields over $QQ$, as all chosen free coordinates are integers. #ending

#boxnote[
Passing to the algebraic drawing keeps all selected records and the line cap. It also keeps the absence of a cubic with many complete records, as verified next.
]
#pagebreak()
= 9. Removing rich curves
Theorem 1 of #marknote gives absolute $c_0>0,B>=1$ such that at most
$ (2k d')^B n^(2-c_0) #eqn(5) $
records touch any specified nonzero polynomial of degree at most $d'>=1$ without lying entirely on an irreducible cubic factor of that same polynomial. Decrease $c_0$ to at most $1/2$. This bound also applies to sets of at most $n$ marks.

No cubic in the model contains more than $o(n^2)$ whole records. Indeed the subset covered would be covered originally by a polynomial of degree at most three by §4, and (5) there reduces the count to one irreducible cubic, if any, plus $o(n^2)$ exceptions.

Put $a_0=c_0/4$ and remove every mark on any model irreducible cubic with at least $n^(1-a_0)$ marks. There are $O(n^(a_0))$ such cubics. Otherwise take $ceil(2n^(a_0))$ distinct ones. Their union has at least $2n-O(n^(2a_0))$ marks by Bézout since each pair shares at most nine, a contradiction.

The total of their internal record counts is $o(n^2)$. Here is a justification that also covers large curves with few records. If $T_j$ is the count and $m_j$ the number of marks on the $j$th cubic, then
$ sum_j T_j <= sqrt(k max_j T_j) sum_j m_j = o(n^2), $
since $T_j<=k m_j^2$ and $sum_j m_j<=n+O(n^(2a_0))$. If there are no such cubics the count is zero. All other records lost are bounded by summing (5) with $d'=3$, costing $O(n^(2-c_0+a_0))$.
#pagebreak()
== The working set
Peel once more to minimum degree at least $tau n/4$, leaving at least $tau n^2/2$ records for large $n$. Write $A_*$ for these $N$ remaining marks, so $N$ is comparable to $n$.

#lemma(4,[Nonconcentration])[
There is an absolute $b>0$ such that every nonzero plane polynomial of degree at most $n^b$ contains at most $n^(1-b)$ marks of $A_*$, for large $n$.
]

#labelt[Proof.] For such a polynomial, (5) and the upper bound on the size of every remaining cubic give at most
$ (2k)^B n^(2-c_0+B b) + k n^b n^(2-2a_0) $
records touching the polynomial. Each covered mark contributes at least $tau n/4$ records with multiplicity at most three. Choose $b>0$ so $c_0-B b>2b$ and $2a_0-b>2b$. #ending

== A determinant with two prescribed rows
Take any fixed $b_1>0$, set $t=ceil(L^(b_1))$ and $m=t^2$. Use the evaluation rows
$ R_i=(x_i^a y_i^b)_(0<=a,b<t). #eqn(6) $
A uniformly random $m$-element subset of $A_*$ has nonsingular evaluation matrix with probability $1-o(1)$, even conditioned on containing two given distinct marks.

Indeed the two rows are independent by distinctness. Until full rank is reached choose a nonzero annihilating functional for the rows so far. It gives a nonzero plane polynomial of degree at most $2t$. The probability that the next row fails to raise rank is at most $n^(1-b)/(N-m)$. The union bound over $m$ steps is $o(1)$ by Lemma 4, uniformly in the initial pair.
#pagebreak()
= 10. Large and small sides
We fix the hierarchy once. Let $a>=2$ dominate the height exponents in Lemma 3 and the field degree exponent under Rule R. Choose fixed integers
$ J>a+5, quad b_1>J+a+5, quad R>2 b_1+5. #eqn(7) $
Use $t,m$ from §9 with this $b_1$. Under Rule R use the field of the model. Under Rule A use the normal closure $K$ of the field generated by all abscissae of the initial core. The $D$ of §6 is the degree of the field in use.

Color a mark by the name of its box and by its coordinates in sides of length below $Z=L^u$, with $u$ a sufficiently large fixed exponent. All remaining variables, called large variables, have side lengths at least $Z$. There are at most $s L^(u r)$ colors. A box with no large sides contributes only a polylogarithmic number of marks.

Our estimates will involve a set $S$ of rational primes containing those at most $L^(R+2)$. We require only that $sum_(p in S) log p$ be polylogarithmic. Its exponent may depend on $u$. In estimates where a very large $u$ must dominate the number of exceptional primes we will use a gap in the side lengths.

#boxnote[
To arrange the gap, first choose a candidate $u_0$ greater than $R+10a+20$. Choose successive candidates $u_(j+1)$ larger than any fixed linear function of $u_j$ required below. Of $r s+1$ successive disjoint half-open ranges
$ [L^(u_j), L^(u_(j+1))) $
one contains no side length. Use $u=u_(j+1)$ from that range and $u_-=u_j$. Then the number of colors is at most $s L^(r u_-)$, while the large sides still have size at least $L^u$.
]
#pagebreak()
= 11. Preparing the color classes
For Rule R write $P_i,Q_i$ for the numerator and denominator evaluated at the mark’s label. On each color the two polynomials in the large variables have coefficients of height $O(L^a+u_- log L)$ by (4). A constant quotient contributes at most one mark by distinctness. Discard such colors. For each remaining color choose a nonzero two by two minor of the vectors of coefficients of $P,Q$. Include in $S$ all rational primes under a nonintegral coefficient or under a zero or pole of this minor. For a nonzero number of height $H$ the sum of the logs of rational primes under its zeros and poles is at most $2D H$ by (3). Thus the extra log sum is $O(L^(r u_- +2a+1))$.

For Rule A first specialize the small variables. In each color take the product of the distinct irreducible integer factors involving both $T$ and at least one large variable. Call it $f(V,T)$, with $V$ the list of large variables. Remove all constant-root values from factors in $T$ alone. These cost at most $d$ marks per color. A factor in $V$ alone cannot vanish at a chosen label since the input equation there is nonzero as a polynomial in $T$.

The retained polynomial has coefficients of bit length $O(L^(1/50)+u_- log L)=O(L^(3/100))$. To see the factor bound, substitute powers of one variable with exponents $1,d+1,(d+1)^2,dots$ in all variables. This preserves the coefficient lists without collisions. Univariate degrees are bounded in terms of $r,d$ alone. For integer factors their leading coefficients divide the original leading coefficient, and their roots satisfy the usual root bound. Expanding proves the stated estimate for the factors and their product.

Discard colors with no remaining roots. Denote by $l(V)$ the leading coefficient in $T$ and by $D_(f) (V)$ the discriminant of the remaining polynomial. Both are nonzero polynomials by squarefreeness and Gauss’s lemma.
#pagebreak()
== Removing exceptional specializations
Remove the labels at which $l D_f$ vanishes. A nonzero polynomial of degree at most $b$ on a product of integer intervals of side lengths at least $Z$ vanishes at a fraction at most $b/Z$, by the elementary grid zero bound. Accounting for the multiplicity at most $d$ per label, the loss is $O(n L^(1/100)/Z)=o(n)$.

The coefficients of $f$ considered as a polynomial in $V$ are univariate integer polynomials in $T$ with no common complex zero. Indeed a common zero would give a pure $T$ factor over $QQ$. Homogenize them to the same $T$ degree, namely the degree in $T$ of $f$. They have no common projective zero, since at least one coefficient has that degree.

These univariate polynomials have a combination over $ZZ[T]$ equal to a nonzero integer of bit length $O(L^(3/100))$. Use the Euclidean algorithm over $QQ$ for the gcd and clear denominators. The number of polynomials, degrees and arithmetic operations are bounded. Include the prime divisors of this integer in $S$, and also of one chosen nonzero top coefficient. Thus the absence of a common projective zero persists modulo all remaining primes, even over residue extensions. The extra log sum is $O(L^(r u_- +1))$.

== Conventions after these deletions
The total additional loss in either rule is $o(n)$ marks. Each cost in records is at most $n$ per mark. We may use the remaining set in §9, still writing its size as $N$ since it is comparable to $n$. Nonconcentration and the conditional determinant estimate in §9 persist. The movement argument in §15 will use the earlier initial core, before any deletions after §8.

The exponent of the current log sum over $S$ is at most
$ w=R+r u_-+2 a+10. $
We ask that $u>2w+10a+20$, which is a permissible condition in §10.
#pagebreak()
= 12. Projective residue classes
The residue of an abscissa $x_i$ at $PP$ means the projective class of $(x_i,1)$, first scaled locally so both entries are integral and one is a unit. The vertical direction $[1:0]$ of this projective line is allowed.

#lemma(5,[Small classes])[
For each $PP$ over a prime $p$ outside $S$, any given projective residue of the abscissae occurs on at most $n/L^R$ marks.
]

#labelt[Proof.] Under Rule R, fix a color and a residue $[u:v]$. A necessary condition on its label is
$ v P(V)-u Q(V)=0 mod PP. $
Even when both values reduce to zero the condition is necessary. It is a nonzero polynomial condition over the residue field, by the chosen coefficient minor.

Under Rule A reduce the homogenized equation in its last variable. A root reducing to $[u:v]$ satisfies
$ f^("hom")(V,u,v)=0 mod PP. $
This polynomial in $V$ is nonzero by §11. This also covers a specialization in which the degree drops modulo $PP$.

In each case the independent large coordinates in a uniform box have maximum residue probability at most $1/p+1/Z$, since each is uniform on a consecutive integer interval. The fraction satisfying the equation is at most $d(1/p+1/Z)$ by induction on the number of variables, conditioning on a nonzero leading coefficient.

Sum over colors with the volumes of their boxes of large coordinates, and include the label multiplicity. The bound is $O(n L^(1/100)(1/p+1/Z))$, which is at most $n/L^R$ since $p>L^(R+2)$ and $Z=L^u$. #ending

#boxnote[
This estimate is for each specific prime ideal. Its use later incurs no factor equal to the degree of the field.
]
#pagebreak()
= 13. Interpolation at the other places
Let $H$ be a nonzero polynomial of degree at most $b>=1$ in $r'$ large variables. Use a uniform random label $V$ in their box. We also use products of two boxes, with $r'<=2r$. At a finite place set $mu$ equal to the minimum valuation of a nonzero coefficient. At an embedding put
$ M=max_alpha abs(sigma H_alpha) product_j N_j^(alpha_j) $
using the coefficients $H_alpha$. In this section the degree and number of variables are bounded independently of $n$.

#lemma(6,[Two tails])[
For integers $l>=1$ and real $t>=0$,
$ Pr(v_(PP)(H(V))-mu >= l) ≲ p^(-ceil(l/(e_(PP) b r'))) + 1/Z, #eqn(8) $
$ Pr(abs(sigma H(V)) <= M exp(-t)) ≲ exp(-t/(b r')) + 1/Z. #eqn(9) $
The constants can depend on $b,r'$. Zero values count in both events.
]

#labelt[Proof.] First take one variable and write $e=e_(PP)$. If $b+1$ arguments in the event of (8) occupy distinct classes modulo $p^j$, each Lagrange denominator has valuation at most $e b(j-1)$. The numerators of the basis polynomials have integral coefficients. Taking $j=ceil(l/(e b))$ would make all coefficients have valuation greater than $mu$. Thus at most $b$ residue classes occur.

For (9) rescale the variable by its side length, obtaining arguments in $[0,1]$ and largest coefficient modulus $M$. If $b+1$ successful arguments have pairwise separations at least $a$, interpolation gives
$ M <= (b+1)2^b M exp(-t) a^(-b). $
Thus at most $b$ intervals of radius $C_b exp(-t/b)$ cover the successful arguments, for $C_b$ large enough, by a maximal separated selection. Counting the grid points in each interval proves (9).
#pagebreak()
== Induction in several variables
For (8), one can prove the bound $O(p^(-j)+1/Z)$ for the strict inequality
$ v_(PP)(H(V))-mu > e b r'(j-1) $
for any positive integer $j$. Choose a coefficient of the last variable, itself a polynomial in the preceding variables, which achieves the minimum coefficient valuation. Apply induction with $r'-1$ to this polynomial. Except for the stated error the new minimum after specialization has risen by at most $e b(r'-1)(j-1)$. Apply the one-variable estimate at the same $j$ for the remaining variable. Taking $j=ceil(l/(e b r'))$ proves (8).

For (9) select a coefficient of the last variable giving the maximum after scaling all sides. Induct on this coefficient with threshold $(r'-1)t/r'$. Except for a fraction $O(exp(-t/(b r'))+1/Z)$ the specialized maximum in the last variable is at least $M exp(-(r'-1)t/r')$. The remaining threshold $t/r'$ is handled by the one-variable bound. #ending

== Averages for finite primes
For Rule R take polynomials with coefficients in the model field of height $O(L^a+u_- log L)$. For Rule A take integer polynomials with coefficient bits $O(L^(3/100))$. Omit zero values, assigning them cost zero. At finite places take the total excess
$ 1/D sum_(p in S) sum_(PP divides p) (v_(PP)(H(V))-mu_(PP)) log q_(PP). #eqn(10) $
In Rule A this is exactly the rational sum using the ordinary $p$-adic valuations, since the argument and coefficients are integers. In Rule R all individual nonzero log sizes in (10), before the division by $D$, are $O(L^(2a+2))$ by (3), (4) and $D<=L^a$. The same bound in the rational calculation for Rule A follows directly from the integer sizes.
#pagebreak()
== Summation of the tails
Sum (8) over positive integers $l$ up to the stated size cutoff. The infinite sum of the first term is at most $e_(PP)b r'/(p-1)$. The second term contributes in total
$ O(L^(2a+2) Z^(-1) sum_(p in S) log p)=o(1), $
using $sum_(PP divides p) f_(PP)<=D$ and the choice of $u$. For the first term use $sum_(PP divides p)e_(PP)f_(PP)=D$. The mean of (10) is therefore
$ O(1+sum_(p in S) (log p)/(p-1))=O(1+log L). #eqn(11) $

For the last equality split at $L^(w+2)$ since $sum_(p in S) log p<=L^w$. For the primes up to an integer $B$ we use $sum_(p<=B)(log p)/p=O(log B)$. This follows immediately by counting their multiples among the first $B$ integers and bounding $log(B!)$ by $B log B$. Larger primes in $S$ contribute $o(1)$.

For Rule A the cost of the reference values themselves, $sum_(p in S) mu_p log p$, is at most $O(L^(3/100))$ by using one nonzero integer coefficient. Thus the mean of the sum of *actual* valuations times $log p$ is also $O(L^(3/100))$ in this case.

== Archimedean places in Rule R
For each embedding the value is at most a constant times $M$, by the bounded number of monomials. For a nonzero value the absolute difference between its log modulus and $log M$ is at most $O(L^(2a+2))$. Integrate (9) up to this bound. Its expected absolute difference, assigning zero cost to zeros, is $O(1)$ uniformly per embedding. The average over embeddings obeys the same bound.
#pagebreak()
= 14. Differences of abscissae
Put $Delta_(i j)=x_i-x_j$ for distinct marks. In Rule R use the polynomials
$ P_i Q_j-P_j Q_i, quad Q_i,quad Q_j $
in the two label vectors, separately for each ordered pair of colors. Their values are nonzero at every pair under consideration. For $Delta_(i j)$ take the reference valuation at $PP$ to be that for the first polynomial minus those for the others. Take the log reference at an embedding in the same way. All these references depend only on the ordered colors and on the place.

For each such pair define its error to be the sum of absolute deviations from those references. Use weights $(log q_(PP))/D$ at finite places above $S$ and $1/D$ at embeddings. By §13, averaging over a whole product of boxes costs $O(1+log L)$ per pair. Restricting to the actual marks can only lower the total, since all errors are nonnegative. By (1), the sum of the errors over actual ordered pairs is
$ O(n^2 L^(2/100)(1+log L)). #eqn(12) $
Only color pairs occurring on distinct marks need to be considered. In particular no identically zero polynomial needs a reference.

#boxnote[
For Rule R a small number of colors suffices to cancel even very large systematic valuation contributions. For Rule A we can bound the finite contributions directly. The large extension degree in Rule A will require a separate treatment at the embeddings.
]

== Rule A and the resultant
For the two colors choose their polynomials $f(V,T),g(W,T)$ from §11 in independent variable lists and let $R(V,W)$ be their resultant in $T$. This polynomial is nonzero. Otherwise an irreducible factor of positive $T$ degree over $QQ[V,W]$ would divide both polynomials by Gauss’s lemma. It would have to involve neither $V$ nor $W$, contrary to the removal of factors in $T$ alone.
#pagebreak()
The zero set of this resultant costs $O(n^2 L^(2/100)/Z)$ label pairs by the grid bound. Omit those pairs for now. Consider any other pair at a finite place. Write $a,b$ for the leading coefficients of the specialized univariate polynomials at that pair. Let
$ M_p=v_(p) (a)+v_(p) (b)+v_(p) (R(V,W)) $
with ordinary rational valuations. Then
$ abs(v_(PP)(Delta_(i j))) <= C_d e_(PP) M_p. #eqn(13) $

To check this, pass to a splitting field with valuation normalized to give $p$ value one. Each root of the first polynomial has valuation at least $-v_(p) (a)$, since multiplying it by $a$ makes it integral. Use the same observation for the other polynomial. Each difference of two roots thus has valuation at least $-v_(p) (a)-v_(p) (b)$. The resultant is, up to sign, the product of all such differences times powers of $a,b$. Isolate our difference and use the lower bounds on the other terms. This proves (13).

Use the error for Rule A given by
$ 1/D sum_(p in S) sum_(PP divides p) abs(v_(PP)(Delta_(i j))) log q_(PP). $
The polynomials $a,b,R$ have integer coefficients of bit length $O(L^(3/100))$. The actual-valuation bound of §13 and (1) show that the total over all remaining ordered pairs is
$ O(n^2 L^(5/100)). #eqn(14) $
Here we include at most $d^2$ choices of roots per pair of labels. We have imposed no conditions on real conjugates.

For both rules the number of pairs excluded, or with error greater than $L^(1/10)$, is $o(n^2)$ by (12) and (14). Each pair costs at most one surviving record by simplicity.
#pagebreak()
= 15. A moved mark forces other moves
Sections 15–17 concern only Rule A. Recall that $K$ is the normal closure over $QQ$ of the field generated by the abscissae of the initial core. The conclusions of Lemma 3 about supports hold in this field.

#lemma(7,[Discriminant primes])[
Let $S_0$ be the set of rational primes dividing the absolute discriminant of $K$. Then
$ sum_(p in S_0) log p=O(L^3). #eqn(15) $
]
The degree of $K$ plays no part in this bound.

#labelt[Proof.] For an initial mark $j$ choose an integer polynomial of degree at most $d$ with $O(L)$ bits having root $x_j$. Its existence is part of Rule A. We can replace it by the primitive irreducible equation of $x_j$ without changing the order of the bit bound, by the univariate factor estimate from §11. Let $B_j$ be the absolute value of the product of its leading coefficient and discriminant. This is a positive integer with $log B_j=O(L)$.

Fix $p in S_0$ and a prime ideal $PP$ above $p$. There is a nonidentity automorphism $sigma$ of $K$ acting trivially on residues of all algebraic integers at $PP$. To see this take an integral basis of the ring of integers and the matrix of all its images under the automorphisms of $K$. Its squared determinant is the discriminant. Thus reduction modulo $PP$ leaves linearly dependent rows.

Distinct ring homomorphisms to a field are linearly independent as functions. Indeed, in a shortest relation choose an input separating two homomorphisms. Evaluate the relation on products with this input and subtract a multiple of the original relation to kill one of those terms. The other survives. It follows that two automorphisms give the same reduction map. Compose the first with the inverse of the second to obtain $sigma$.
#pagebreak()
== Counting how much must move
Conjugate $sigma$ and the prime ideal together if necessary to ensure that some $x_i$ moves. This is possible since all conjugates of the abscissae generate $K$. If $p$ does not divide $B_j$ then $sigma$ fixes $x_j$. For example multiply every conjugate of $x_j$ by the leading coefficient. These are algebraic integers whose pairwise differences are all nonzero modulo $PP$ by the discriminant condition. The automorphism has to preserve each such residue.

For an initial mark $i$, take the support of its ordinate from Lemma 3 and include $i$ itself. Call this set of indices $I_i$. Thus $abs(I_i)=O(L^2)$ and
$ C_i=product_(j in I_i) B_j quad "satisfies" quad log C_i=O(L^3). $
Whenever $p$ does not divide $C_i$, the whole mark $(x_i,y_i)$ is fixed by $sigma$.

Consider a mark moved by $sigma$. If both other marks of one of its records are fixed, the carrier line is invariant and contains both the mark and its image, possibly a complex point. At most one of the distinct carriers through the moved mark has this property. Two such lines would meet only at the mark itself, forcing it to be fixed.

Since its degree in the initial core is at least $tau n$, at least $tau n-1$ carriers contain a second moved mark. These second marks are all distinct. Consequently at least $tau n$ of the integers $C_i$ are divisible by $p$. Summing gives
$ tau n sum_(p in S_0) log p <= sum_i log C_i = O(n L^3), $
as required. #ending

#boxnote[
This argument applies before peeling the model or deleting the exceptional specializations of §11. Only the original core, the short representations in its abscissae, and exact collinearity are used here.
]
#pagebreak()
= 16. The individual fields
For each remaining mark put $K_i=QQ(x_i)$ and write $D_i$ for the absolute value of its field discriminant. Every prime divisor of $D_i$ belongs to $S_0$.

For completeness, the ring of integers of $K_i$ is a saturated subgroup of the ring of integers of $K$, since the quotient of an element of $K_i$ by a nonzero integer stays in $K_i$. Thus its integral basis extends to an integral basis of $K$. If $p$ divides $D_i$, the matrix of the embeddings of this smaller basis has dependent columns modulo a prime above $p$ in $K$. The corresponding columns for the larger field just repeat the rows of this matrix, up to permutation, so they too are dependent. This proves the assertion.

== Comparing with the label polynomial
At a retained label $V=v_i$ of a given color, write $b$ for the degree in $T$ of $f(V,T)$ and $a=l(V)$ for its nonzero leading coefficient. The polynomial
$ a^(b-1) f(V,T/a) $
is monic integral and separable, with root $a x_i$. The monic minimal polynomial of this root divides it in $ZZ[T]$. The discriminant of a monic factor divides the discriminant of the whole polynomial by the product formula for discriminants. The discriminant of the power basis of $a x_i$ is the field discriminant times an integer square. Consequently
$ D_i divides abs(a)^(b(b-1)) abs(D_(f) (V)), #eqn(16) $
where we have allowed extra powers of $a$. Indeed scaling the roots changes their squared difference product by $a^(b(b-1))$, while $D_(f) (V)$ already includes a factor $a^(2b-2)$ relative to the product of squared differences.

Only primes of $S_0$ on the right of (16) need be counted. We use (15) to apply the estimate of §13 with $S_0$ in place of $S$.
#pagebreak()
= 17. Few fields on almost all marks
The univariate leading coefficient and discriminant in (16), as polynomials in the label parameters, have bounded degrees and coefficient bit lengths $O(L^(3/100))$. From §13 the mean of their log contributions over $S_0$ on the whole box of a color is $O(L^(3/100))$, ignoring zero values. The proof of (11) applies since $sum_(p in S_0) log p=O(L^3)$ and $Z=L^u$ exceeds the required powers.

By the volume bound (1) and label multiplicity at most $d$,
$ sum_i log D_i = O(n L^(4/100)). #eqn(17) $
In particular discard $o(n)$ marks so all those remaining satisfy $log D_i<=L^(1/10)$. We can simply discard the incident records and leave the marks available for use in the determinant argument.

#lemma(8,[Field lists])[
In Rule A the abscissae in the surviving records belong individually to a list of at most
$ exp(O(L^(1/10))) $
number fields, each of degree at most $d$.
]
#labelt[Proof.] For fixed degree $b>=2$ the number of fields up to isomorphism of discriminant of absolute value at most $X$ is $O_(b) (X^((b+2)/4))$ by #web(schl)[Schmidt, equation (1.1)]. Each has at most $b$ images in $CC$. Degree one contributes only $QQ$. Apply the estimate to (17) after the discards. #ending

#boxnote[
A product involving a bounded number of these abscissae belongs to a field of bounded degree once we have specified the corresponding entries of the list. There is no need to bound the degree of the field generated by the entire list.
]
#pagebreak()
= 18. Adjusting the ordinate at each prime
We now work with both rules. Use the $N$ marks from §11, and keep the determinant conventions of §9. We consider all prime ideals $PP$ above rational primes outside $S$. At one such place write $v$ for its valuation and $pi$ for a local uniformizer. We work in the localized ring of integers, with fraction field $K$. Normalize each point with its own power of $pi$ after a common change to the second coordinate.

Choose the least integer $s_(PP)>=0$ for which at most $n/L^J$ marks have
$ s_(PP) + v(y_i) < min(v(x_i),0), #eqn(18) $
using $v(0)=+infinity$. This is finite. For positive $s_(PP)$ more than $n/L^J$ ordinates had $-v(y_i)>=s_(PP)$ before the change. Thus
$ 1/D sum_(PP) s_(PP) log q_(PP) <= L^(J+a) #eqn(19) $
by (3) and Lemma 3. Here and through §21 all prime sums run over the indicated places outside $S$.

For this one place put $s=s_(PP)$ and
$ b_i=-min(v(x_i),v(y_i)+s,0), quad
 U_i=pi^(b_i) (x_i,pi^s y_i,1). #eqn(20) $
The three coordinates of $U_i$ are integral with at least one unit. Define the defect
$ l_i=min(v(U_(i,1)),v(U_(i,3))) = b_i + min(v(x_i),0). $
This is a nonnegative integer. It is positive exactly for the marks of (18), and $l_i<=b_i<=max(0,-v(x_i))+max(0,-v(y_i))$.

#boxnote[
The changes in (20) are local. We will apply the product formula to the original determinant and sum the exact valuation corrections over the primes. We never need to choose one global element simultaneously realizing the local scalings.
]
#pagebreak()
= 19. Light and heavy residue classes
Write $c_(i j,PP)$ for the minimum of the valuations of the three two by two minors of the rows $U_i,U_j$ for $i!=j$. It is a finite nonnegative integer. At level $l>=1$, two rows are in the same class if they agree up to a unit modulo $pi^l$. This is equivalent to $c_(i j,PP)>=l$. Indeed normalize a unit coordinate of one row to one. The minor conditions force the same coordinate of the other to be a unit and give the claimed congruence upon dividing by it.

Call a class light if it has size at most $N/(10m)$, and heavy otherwise. At each level a pair contributes one unit to $c_(i j,PP)$ precisely when in the same class. We separate these units according to the class size *at that level*.

#lemma(9,[Depth of heavy classes])[
If a class at level $l$ is heavy, all its marks satisfy $l_i>=l$.
]
#labelt[Proof.] Suppose one mark has $l_i<l$. Then all members have that same defect, since their normalized triples are congruent up to units at level $l$. Divide just the first and last entries by $pi^(l_i)$ and reduce modulo $pi$. They have a fixed projective class, exactly the residue of $(x_i,1)$. By Lemma 5 this gives at most $n/L^R$ choices of mark, less than $N/(10m)$ by (7). #ending

For each marked $i$ there are thus at most $l_i$ levels of heavy membership, with at most $n/L^J$ partners each by (18). By (3) and Lemma 3 the total heavy contribution over ordered pairs, summed with weights $(log q_(PP))/D$, is at most
$ n/L^J sum_i (h(x_i)+h(y_i)) = O(n^2 L^(a-J))=o(n^2). #eqn(21) $
#pagebreak()
= 20. A determinant counts the light levels
For an ordered selection of $m=t^2$ distinct marks let $D_0$ be the determinant of their rows (6). Homogenize every entry to degree $w=2t-2$, so an entry $x_i^a y_i^b$ comes from the monomial with exponents $(a,b,w-a-b)$. Evaluate these homogeneous rows at the $U_i$ of (20) and let the local determinant be $D_(PP)$.

For $D_0!=0$ its valuation is
$ v(D_(PP))=v(D_0)+w sum_i b_i+s_(PP) sum_(0<=a,b<t) b. #eqn(22) $
Here $i$ runs over the selection. The two corrections are exactly a row scaling and a column scaling.

#lemma(10,[Determinant budget])[
For each nonsingular selection,
$ 1/D sum_(PP) v_(PP)(D_(PP)) log q_(PP)
  = O(m log m + m t L^(J+a)). #eqn(23) $
Moreover at every one of these places
$ v_(PP)(D_(PP)) >= sum_(l>=1)(m-N_l), #eqn(24) $
where $N_l$ counts occupied classes of the selection at level $l$.
]
#labelt[Proof.] The contributions of the two corrections in (22) satisfy the bound in (23) by (19) and the height bounds on each chosen mark. For the first term bound its positive part using $h(1/D_0)=h(D_0)$. At each place the absolute value of a term in the original determinant is at most the product, over the selected marks, of
$ max(1,abs(x_i))^(t-1) max(1,abs(y_i))^(t-1) $
with the absolute values at that place. Only at infinity do we need an extra factor of $m!$ to bound the sum. Thus $h(D_0)<=log(m!)+2 m t L^a$. This proves (23).
#pagebreak()
== Congruences in the rows
For each row after the first pick an earlier row maximizing their pair depth $c$ at this prime. Subtract a unit multiple of that earlier homogeneous evaluation row to make every entry divisible by $pi^c$. This is possible by homogeneity, taking the $w$th power of the unit from the original three-coordinate congruence. At depth zero leave the row unchanged. Work from last row to first so each earlier row is still original when used.

The determinant has valuation at least the sum of the maximal depths. At level $l$ a row contributes to this sum exactly if some earlier row has the same class at that level. This counts all but the first row in each occupied class. Summing proves (24). #ending

#fig(140pt,{
  for i in range(6){
    spot(15pt+26pt*i,10pt,[],c:ink)
  }
  for t in ((15pt,28pt),(41pt,28pt),(67pt,106pt),(93pt,106pt),(119pt,106pt),(145pt,106pt)){
    seg(t.at(0),11pt,t.at(1),50pt,c:slate)
  }
  for t in ((28pt,28pt),(106pt,80pt),(106pt,132pt)){
    seg(t.at(0),50pt,t.at(1),90pt,c:slate)
  }
  for t in ((28pt,15pt),(28pt,41pt),(80pt,80pt),(132pt,119pt),(132pt,145pt)){
    seg(t.at(0),90pt,t.at(1),129pt,c:slate)
  }
  for x in (28pt,106pt){spot(x,50pt,[])}
  for x in (28pt,80pt,132pt){spot(x,90pt,[],c:blue)}
  for x in (15pt,41pt,80pt,119pt,145pt){spot(x,129pt,[],c:col)}
},[#labelt[Six selected rows.] For the three levels shown there are two, three and five occupied classes. They contribute at least $(6-2)+(6-3)+(6-5)=8$ to the determinant valuation.])

#boxnote[
The lower bound counts all powers of a prime, including the ones beyond a change from heavy to light. Controlling only distinct prime divisors would not bound the contribution of very deep coincidences to the height of a ratio.
]
#pagebreak()
= 21. Sampling the rows
#lemma(11,[Mean projective closeness])[
Over the $N$ marks in the determinant argument,
$ sum_(i!=j) 1/D sum_(PP) c_(i j,PP) log q_(PP) = o(n^2). #eqn(25) $
]
#labelt[Proof.] Choose $m$ distinct marks uniformly without replacement. Give a singular selection determinant budget zero. For nonsingular selections take the left side of (23). Its expected value obeys the same upper bound.

Fix two distinct marks in a light class at some place and level. The probability both are chosen is $m(m-1)/(N(N-1))$. Conditional on this, the chance of any additional selection from that class is at most
$ (m-2)/(N-2) dot N/(10m)<1/5 $
for large $n$. The conditional chance of singularity is $o(1)$ by §9. Hence with conditional probability at least $1/2$ the determinant is nonsingular and the two marks are the only ones selected from this class.

At each level, classes containing exactly two selected marks are counted in $m-N_l$ with weight one. Thus by (24), linearity of expectation bounds the total light part in (25) by
$ O(n^2/m^2) dot O(m log m +m t L^(J+a))=o(n^2) $
since $m=t^2$ and $t>=L^(J+a+5)$. Counting ordered pairs in place of unordered ones costs just a factor of two. All sums are nonnegative and may first be taken over finite subsets. Add (21) to finish. #ending

Remove the records with any pair whose weighted sum in (25) exceeds one. This costs $o(n^2)$ records, including the aggregate over all primes outside $S$. We have preserved at least $c_1 n^2$ records for some $c_1>0$, after all deletions in §§11, 14, 17 and 21.
#pagebreak()
= 22. Canceling the local scalings
For a surviving record on $i,j,l$ set
$ a_i=Delta_(j l), quad a_j=Delta_(l i), quad a_l=Delta_(i j). $
The coefficients depend on the record. The original model representatives $P_i=(x_i,y_i,1)$ satisfy
$ a_i P_i+a_j P_j+a_l P_l=0. #eqn(26) $
At a place outside $S$ apply the common change of the second coordinate and then the individual scalings in (20). The relation on $U_i,U_j,U_l$ has coefficients $a_i pi^(-b_i)$ and its analogues.

Take its exterior product with $U_l$. The two remaining terms cancel, so the minimum valuations of their coordinates are the same. In the notation of §19,
$ v(a_i/a_j)=b_i-b_j+c_(j l,PP)-c_(i l,PP). #eqn(27) $
The last two quantities have weighted sums at most one each. The potentially large terms $b_i-b_j$ depend only on the two vertices and will cancel around a closed walk.

== Finding short walks
Peel once more to minimum degree at least $c_1 n/2$. This leaves at least $c_1 n^2/2$ records. Join all three pairs of each record by edges. The graph has minimum degree at least $c_1 n$, with every edge in just one supplied record.

Take any nonempty component. It has at least $c_1 n$ vertices and at least $c_1^2 n^2/6$ records by the minimum degree in records. Its diameter is at most $3/c_1+3$ since open neighborhoods of vertices spaced three edges apart on a shortest path are disjoint.

For adjacent indices put $r_(i j)=a_i/a_j$ on their unique record. Reversal inverts the ratio. For each vertex $i$ fix a shortest path to a common root and let $gamma_i$ be the product of the oriented ratios along it, using one at the root.
#pagebreak()
= 23. Coefficients from the walks
Take the new representatives $Q_i=gamma_i P_i$. In the resulting relation the quotient of the coefficients at $i,j$ is
$ t_(i j)=r_(i j) gamma_j/gamma_i. #eqn(28) $
This is the product along a walk going from $i$ to $j$, then to the root and back to $i$. There is an absolute bound in terms of $c_1$ on the number of edges. Consequently (27) gives
$ 1/D sum_(PP " outside " S) abs(v_(PP)(t_(i j))) log q_(PP) = O(1). #eqn(29) $
Here each edge costs at most two after all the $b_i$ cancel.

#fig(133pt,{
  let pts=((92pt,14pt),(46pt,50pt),(138pt,50pt),(24pt,99pt),(159pt,99pt))
  for t in ((0,1),(0,2),(1,3),(2,4)){
    let a=pts.at(t.at(0))
    let b=pts.at(t.at(1))
    seg(a.at(0),a.at(1),b.at(0),b.at(1),c:accent,th:1.55pt)
  }
  seg(24pt,99pt,159pt,99pt,c:col,th:1.55pt)
  for a in pts {spot(a.at(0),a.at(1),[])}
  place(top+left,dx:75pt,dy:5pt,[$o$])
  place(top+left,dx:22pt,dy:106pt,[$i$])
  place(top+left,dx:156pt,dy:106pt,[$j$])
},[#labelt[Cancellation.] Take the edge $i j$ followed by the path from $j$ to $o$ and the reverse path from $o$ to $i$. Paths may overlap. Only bounded length is needed.])

#lemma(12,[Counting coefficients])[
The number of distinct quotients in (28) is at most $exp(O(L^(1/10)))$.
]
We prove this separately for the two rules. Each quotient is a product and quotient of a bounded number of differences of abscissae.

== Rule A
By §14 the sum of absolute valuations at places over $S$, with the same weights as in (29), is $O(L^(1/10))$ for each (28). By (29) this now holds over *all* finite places.
#pagebreak()
== Controlling the embeddings
Group the expressions by the tuple of individual fields from Lemma 8 of all participating abscissae, including the third mark of each edge record. The number of groups is $exp(O(L^(1/10)))$, and each group belongs to one fixed compositum of bounded degree.

All expressions have height $O(L)$ since each constituent abscissa does by §8. Within each group, further classify the expressions by the integer parts of the logs of their moduli at every embedding of its compositum. The number of these classes in a group is polylogarithmic by bounded degree and the product formula.

Divide each member of a class by one fixed member of that same class. The log modulus of the quotient at every embedding has absolute value at most one. The total weighted absolute valuation at finite places is $O(L^(1/10))$ by the previous page. These normalized sums are unchanged under extension of the field. Thus the quotient has absolute logarithmic height $O(L^(1/10))$ and bounded degree.

There are at most $exp(O(L^(1/10)))$ algebraic numbers of this degree and height. For example the coefficients of the monic minimal polynomial of one such number are rational elementary symmetric functions in boundedly many conjugates of equal height. Each coefficient has height $O(L^(1/10))$, so has at most $exp(O(L^(1/10)))$ choices by counting rational numerators and denominators. This proves Lemma 12 under Rule A.

#boxnote[
Merely knowing that each abscissa has bounded degree would not give these few classes. Lemma 8 was needed so that comparisons of the archimedean sizes could be made in a common field of bounded degree for each group.
]
#pagebreak()
= 24. Rule R and a rational vector space
Group (28) by the ordered list of pairs of colors in the factors $Delta_(a b)$, recording also which factors are inverted. There are only polylogarithmically many groups. Divide by one representative within each group. By definition all references of §14 cancel, and the total remaining weighted absolute error at places over $S$ and at infinity is $O(L^(1/10))$. By (29) each quotient therefore has height $O(L^(1/10))$.

The original map coefficients are a list of bounded length. Here we use their specialized values. Each expression just obtained is a quotient of two polynomials of bounded degree in that list, with rational coefficients. Indeed an abscissa is a ratio of two linear forms in the coefficients, evaluated at an integer tuple. Subtracting two such ratios and taking a bounded number of products and quotients preserves the claimed degree bound. Thus both numerator and denominator belong to one rational vector space of bounded dimension.

#lemma(13,[Ratios in a rational space])[
For a vector space $V$ over $QQ$ of dimension $r>=1$ in a number field, there are at most $exp(O_(r) (1+H))$ distinct quotients of two members of $V$ having logarithmic height at most $H$. This bound is independent of the number field degree.
]
We recall the proof from §8 of #small. Choose a positive integer $m$ depending on $r$ with
$ (m+1)^r>binom(m r+r-1,r-1). $
Take any finite set $T$ of the indicated quotients. In an $r$-tuple $t_i=u_i/v_i$ from $T$, multiply all monomials $t^e$, $0<=e_i<=m$, by the common denominator $product_i v_i^m$. They are now products of $m r$ members of $V$, so their rational span has dimension at most the binomial coefficient. Thus the original monomials have a nontrivial rational dependence.
#pagebreak()
== Counting the possible dependences
These monomials have heights at most $m r H$. Take a minimally dependent subfamily and express one member in terms of the others. If it is zero, we already have a relation with small coefficients. Otherwise the coordinates are rational and unique.

Use all embeddings of the number field as rows and the independent members of the subfamily as columns. The resulting matrix has full column rank. To see it extend the members to a rational basis and compare with the invertible Vandermonde matrix of a power basis. Select a nonsingular square minor. Cramer’s rule expresses the rational coordinates as quotients of determinants of bounded size, whose entries are conjugates of the original monomials. Compute heights in a common normal closure and use the determinant estimate in §6.

Each rational coefficient thus has height $O_(r) (1+H)$. Clearing the bounded number of denominators gives a nonzero integer polynomial of bounded degree and coefficient bit length $O_(r) (1+H)$ vanishing at the chosen tuple. There are at most $exp(O_(r) (1+H))$ such polynomials, each with at most $m r abs(T)^(r-1)$ zeros in $T^r$. Summing and canceling $abs(T)^(r-1)$ when $T$ is nonempty proves Lemma 13. #ending

Applying Lemma 13 with $H=O(L^(1/10))$ in each of the groups in §24 proves Lemma 12 for Rule R. #ending

#boxnote[
This is why the coefficients of a rational function are allowed to be arbitrary real numbers before specialization. Their number is bounded. The degree of the specialized field need not be bounded independently of $n$.
]
#pagebreak()
= 25. Energy excludes the short lists
Project the points $Q_i in RR^3$ of the component by a generic real linear map to the plane. They are distinct since they represent distinct projective points. The resulting set $B$ has $m>=c_1 n$ elements and at most $k$ on a line.

Indeed any three noncollinear marks of the drawing have linearly independent homogeneous representatives even after the scalings. Their two difference vectors are independent. Avoid the nontrivial polynomial condition making these differences dependent after projection, simultaneously for every such triple. Likewise avoid all collapses of pairs. Any collinear subset now comes from an originally collinear subset.

For differences in $B$ put
$ r(v)=abs(setof((x,y) in B^2 : x-y=v)), quad E(B)=sum_v r(v)^2. $
The checked energy estimate #lean("GreenPeriods.energy_drop") gives, for fixed $k$ and sufficiently large $m$,
$ E(B)<=m^3 exp(-c_k (log m)^(1/5)). #eqn(30) $
Here $c_k>0$. To see the exponent, the #wiki("6ecad115edbe537b397b")[finite result] gives $2^j E(B)<m^3$ for $m>2^(520 r^5)$ and $r>=ceil(log_2 k)+5(26+10j)+1$. Take $j$ the integer part of a sufficiently small positive constant times $(log m)^(1/5)$ and $r$ minimal.

For nonzero real $u,v$ let $N(u,v)$ count solutions of
$ u x+v y+z=0, quad x,y,z in B. $
Cauchy–Schwarz over $z$ gives
$ N(u,v)^2 <= m sum_w r(w) r(-(u/v)w) <= m E(B). $
Indeed two solutions with a common $z$ have their two differences in the displayed proportion, and $x,y$ determine $z$.
#pagebreak()
== Completing the proof
Normalize the last coefficient of each record relation on the $Q_i$ to one. Each remaining coefficient belongs to the set counted in Lemma 12. The projection preserves these linear relations and is injective on the chosen marks. The records are therefore among the solutions counted by $N(u,v)$ for at most $exp(O(L^(1/10)))$ ordered choices of $(u,v)$.

With (30), their total number is at most
$ n^2 exp(O(L^(1/10))-c'_(k,c_1) L^(1/5))=o(n^2). $
This contradicts the component count in §22. The proof of Theorem 1 is complete. #ending

== Why a contradiction gives uniform constants
A failure of uniformity would give, for each positive integer $j$, arbitrarily large examples in which every irreducible cubic carries fewer than $n^2/j$ selected records. Taking one such example of increasing size gives precisely the sequence used in §2. None of the exponents in the argument depends on the individual coefficients, label values or heights of the original ordinates.

#boxnote[
The conclusion includes choices of all real roots at the same label, with no consistent choice of a particular analytic branch as the label varies. The preassigned polynomial equation in Rule A is the only connection required between these roots.
]

#pagebreak()
= 26. Sources and dependencies
#labelt[Statement.] B. Green, #web(green)[_100 open problems_], Problem 69. We follow the #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures version] with a fixed line cap. The extra assumption on one projection remains essential to this proof.

#labelt[Arithmetic.] For absolute heights and the product formula see J. H. Silverman, #web(RRat)[Arizona Winter School notes, §4]. For the count of fields of bounded discriminant use W. M. Schmidt, #web(schl)[_Number fields of given degree and bounded discriminant_], equation (1.1), Astérisque 228 (1995). The movement argument in §15 proves the discriminant-prime estimate directly from the incidence constraints and the bounded supports of the formulas.

#labelt[Prior geometric inputs.] #marknote, Theorem 1, for (5), using _Two algebraic ends and an arbitrary pivot_. The proofs of both estimates are written in the accompanying notes. The former also uses the #wiki("eaf7b04dcc8cc29c50d9")[balanced rectangle] result of #lean("OnePivot.lean").

#labelt[Other companion proofs.] #small, §5, for the sampling of sign conditions with a fixed number of real parameters. The arguments in §§5–8 and 22–25 of the present note extend its model and cycle arguments. For (30) see #lean("AlmostPeriods.lean") and _Arithmetic height in the inverse orchard problem_, §§5–7.

#labelt[Verification status.] The supporting #wiki("6ecad115edbe537b397b")[energy estimate] has been checked in Lean 4.33.1 on the project pin. The #wiki("5add1701f32cb0aa5846")[complete-record theorem] for one short arithmetic progression has also been checked there. The extension to integer boxes in this note is a written proof. The linked Wiki entries are stored as unverified.
