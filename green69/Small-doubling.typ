#set document(title:"Small doubling in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[SMALL DOUBLING]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let freiman="https://arxiv.org/pdf/math/0505198#page=2"
#let heights="https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=13"
#let ssz="https://arxiv.org/pdf/1102.5391#page=2"
#let prime=[$frak(p)$]
#let PP=math.frak($p$)
#let dd=math.upright("d")
#let pl=[$L=log n$]
#format[Small doubling in the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Suppose a real planar set of $n$ points has boundedly many points on any line. Let $X$ be its set of first coordinates. Assume $abs(X+X)=O(n)$. We give a proof that a positive density of collinear triples forces a positive fraction of the triples onto a single graph $y=f(x)$ of degree three. The second coordinates are arbitrary real numbers.
]
#fig(137pt,{
  // A rank two sumset on a line
  for i in range(4){
    for j in range(4){
      let xx=9pt+18pt*i+25.456pt*j
      let yy=11pt+24pt*j
      seg(xx,yy,xx,120pt,c:slate,th:0.65pt,dash:true)
      place(top+left,dx:xx - 2.45pt,dy:yy - 2.45pt,circle(radius:2.45pt,fill:accent))
      place(top+left,dx:xx - 1.7pt,dy:118.3pt,circle(radius:1.7pt,fill:col))
    }
  }
  seg(2pt,120pt,170pt,120pt,c:col)
},[The sixteen sums $i+j sqrt(2)$, for $0<=i,j<=3$, have a sumset of size $49$. They cannot all belong to any one arithmetic progression. The dots above the axis indicate the four translates used to build the set of abscissae.])
= Two parts of the proof
The arithmetic part works in a number field of varying degree. Outside a controlled set of prime ideals, ratios of the three coefficients of a collinearity equation have valuations given by differences of weights on individual marks. These contributions cancel around cycles.

The geometric part compares sums of roots on lines through different pivots. A count of incidences with translated curves makes it applicable to sets with small doubling.

This is a written theorem about a class of instances of #web(green,[Green’s problem 69]). For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
#pagebreak()
= 1. The theorem
A *mark* is a point in the real affine plane. A *record* is an ordered triple of distinct collinear marks. We count sets of records, so there are no repetitions. Different records may have the same carrier line. Write $T[B]$ for the records of $T$ with all three marks in $B$.

#theorem(1,[Small doubling in one projection])[
Fix $k>=2$, $C>=1$ and $delta>0$. There are $c>0$ and $n_0$, depending only on those parameters, for which the following holds.

Let $A subset RR^2$ have $n>=n_0$ marks and at most $k$ on a line. Write $X={x:(x,y) in A}$ and assume
$ abs(X+X)<=C n. #eqn(1) $
If $T$ is any family of at least $delta n^2$ records of $A$, some real polynomial $f$ of exact degree three satisfies
$ abs(T["graph"(f)])>=c n^2. #eqn(2) $
]

Since $abs(X)>=n/k$, (1) is equivalent, up to constants, to bounded doubling of $X$. Repeated abscissae are allowed. The statement applies in any projective frame defined at the marks. Undoing that change gives an irreducible cubic in the initial plane.

== Consequences
Taking one third mark for each ordered pair counted by Green proves his desired linear bound under (1). Indeed $m$ marks support at most $k m^2$ records. Also, for each $epsilon>0$, all but $epsilon n^2$ records can be assigned to boundedly many cubic graphs, all three marks at once. Apply Theorem 1 to the remaining records with $delta=epsilon$ and remove the records on the graph just found. This takes at most $k/c$ steps.
#pagebreak()
= 2. Strategy
Put #pl. Throughout this proof, *polylogarithmic* means bounded by $L^B$ for a fixed constant $B$ and all sufficiently large $n$. Constants may depend on $k,C,delta$. The exponents need no optimization. There is one important order of choices, given below.

+ Put the abscissae in a bounded-rank real progression. The ordinates of a dense core can be generated from few seeds. We make an algebraic drawing in which the number field degree and all logarithmic heights are polylogarithmic. We preserve five-point tests for transferring cubic graphs.
+ Clear frequent denominator prime ideals. We then choose the threshold $W=L^B$ for a large prime. Its exponent can depend on all height bounds. Two marks congruent at a large prime form a link.
+ On records without a link, take products of ratios around short cycles. The remaining contributions have small height relative to one representative per class. A counting lemma independent of the number field degree bounds the number of these ratios. A planar energy estimate shows that the unlinked records are negligible.
+ Sample a determinant to cover both ends of almost all links by one curve of polylogarithmic degree. The cutoff $W$ will dominate every fixed power needed in this sampling. We never need to preserve such high-degree curves in the change of drawing.
+ Project two ends to a grid of sums. A translation argument forces many affine matches. Comparing two coefficients of a polynomial on a moving secant and changing the pivot twice forces a cubic graph.

#boxnote[
The short sides of the progression need special care. Their values become colors only in the cycle argument, *after* the height bounds and $W$ are fixed. Their number remains polylogarithmic.
]
#pagebreak()
= 3. A core with distinct abscissae
By #web(freiman,[Green and Ruzsa, Theorem 1.1]), a finite subset of the additive reals satisfying (1) with $abs(X)>=n/k$ lies in a progression
$ b+sum_(j=1)^r theta_j [0,N_j), quad product_(j=1)^r N_j<=C_0 n. #eqn(3) $
Here intervals in the sum contain integers only. Both $r$ and $C_0$ are bounded in terms of $k,C$. The finite subgroup in their theorem is trivial. The progression can be taken proper. Discard sides of length one and take $N_1$ largest. Then $N_1>=(n/k)^(1/r)$. Translate and rescale the first coordinate, so $b=0$ and $theta_1=1$. This preserves the class of cubic polynomial graphs.

Discard the at most $k^2 n$ vertical records. Keep one per remaining carrier. Each carrier costs at most $k^3$ records. Every pair of marks now occurs at most once. Choose a uniformly random mark in each occupied column, independently. Each retained record survives with probability at least $k^(-3)$. Fix a choice with at least $delta n^2/(2k^6)$ records.

Peel vertices of current degree less than $tau n$ and their incident records until none remain, where $tau=delta/(4k^6)$. This loses fewer than $tau n^2$ records in total. The resulting set $S$, with $s<=n$ marks, has distinct abscissae, at least $tau n^2$ records, and minimum degree at least $tau n$. Write
$ x_i=sum_(j=1)^r theta_j v_(i j), quad 0<=v_(i j)<N_j, quad i in S, #eqn(4) $
with distinct integer vectors $v_i$. We retain the original value of $n$ as the size parameter. In particular any estimate for bad ordered pairs of vectors in the whole box in (3) also bounds their number on $S$.
#pagebreak()
= 4. Height conventions
In a number field $K$ of degree $D$ write $sigma$ for a complex embedding, counting conjugate embeddings separately. For a nonzero prime ideal $PP$, let $v_(PP)$ be the integer valuation, $q_(PP)$ its norm and $p$ its residue characteristic. Thus
$ q_(PP)=p^(f_(PP)), quad v_(PP)(p)=e_(PP), quad
  sum_(PP divides p) e_(PP) f_(PP)=D . $
We use the absolute logarithmic Weil height
$ D h(z)=sum_sigma log max(1,abs(sigma z))
  + sum_(PP) max(0,-v_(PP)(z)) log q_(PP), #eqn(5) $
with $h(0)=0$. This normalization is independent of the field. For the product formula and height conventions see #web(heights,[Silverman, §4]).

The product formula gives $h(z^(-1))=h(z)$ for $z!=0$. Products cost at most the sum of the heights. A sum of $m$ terms costs at most the sum of their heights plus $log m$. For an integer vector of coefficients $c$ the value of a polynomial of degree $d$ at $z_1,dots,z_r$ has height at most
$ log max(1,norm(c)_1)+d sum_i h(z_i). #eqn(6) $
Use the triangle inequality at infinity and the ultrametric inequality at each finite prime.

== Two useful bounds
A determinant of size $m$ with entry heights at most $H$ has height at most $log(m!)+m^2 H$. Indeed each term in the determinant uses any entry at most once. At each place the product of the positive size bounds on all entries dominates every term.

For $z!=0$, both the numerator and denominator ideals of $z$ have norms at most $exp(D h(z))$. In particular the number of prime ideals in either is at most $(D h(z))/(log 2)$.
#pagebreak()
= 5. Real algebraic samples
We give the sampling fact in the form needed here. There is no bound on the number of polynomials in the family except finiteness.

#lemma(2,[Sampling signs])[
Fix $r$. Given integer polynomials in $r$ variables of degrees and coefficient bit lengths at most $H>=2$, every point of $RR^r$ can be joined to a real algebraic point by a continuous path preserving all their signs, including zeros. The field degree of the final tuple and the logarithmic heights of its coordinates are bounded by $H^(O_(r) (1))$.
]

#labelt[Proof.] Induct on $r$, starting with the empty tuple. Expand each polynomial in the last variable $Z$. Include among the projection polynomials all its coefficients. Include also all minors of the Sylvester matrices for each pair of input polynomials and for each input polynomial paired with its $Z$ derivative. Form these matrices for every possible truncation to nonzero actual degrees, so that a degree drop is allowed. Constant polynomials and zero polynomials require no matrix. All these polynomials have degree and coefficient bit length $H^(O_(r) (1))$, by the determinant expansion and the bound on coefficient sums of products.

Take an inductive path in the first $r-1$ coordinates preserving the signs of those projection polynomials. Along the path the degree in $Z$ of every polynomial is constant or the polynomial stays identically zero. Every relevant Sylvester rank stays constant. For two nonzero polynomials the rank deficiency of the Sylvester matrix is the degree of their common divisor. Indeed after dividing out the gcd, a relation $U f+V g=0$ in the two Sylvester degree ranges is a multiple of the pair of coprime cofactors with opposite signs, with the multiplier of degree below the gcd degree.

It follows that the number of distinct complex roots of each nonconstant polynomial is fixed, as is each pairwise gcd degree.
#pagebreak()
== Lifting the path
Roots of a polynomial of fixed degree vary continuously as an unordered multiset. To see the only local consequence we need, normalize to monic polynomials and take a converging sequence of coefficient tuples. Roots are uniformly bounded by the usual root bound, and every convergent subsequence of ordered root lists has the prescribed limiting multiset by factorization.

Near a parameter value take small disjoint discs around all distinct roots. Each polynomial keeps the same multiplicity count in each disc. It cannot split a root inside a disc, since its total number of distinct roots is constant. A real root stays real by conjugation. Two coincident roots from different polynomials stay coincident, since otherwise the pairwise gcd degree would decrease and no new coincident roots could appear in another disc.

The ordered distinct real roots of the whole family are therefore continuous along the path and their incidences with the polynomials are fixed. Continue the given last coordinate on its root if it is a root, and otherwise in the same interval. In a bounded interval continuously change its relative position to the midpoint. In a ray change its distance from the finite endpoint to one. If there are no roots, move to zero. This preserves all signs.

== Size of the sample
At the final base tuple, the coefficients have polynomially bounded height by (6). A root of a degree-$d$ polynomial over the base field has relative degree at most $d$. Its logarithmic height is at most $log 2$ plus the sum of the heights of the nonleading coefficients of the monic normalization. This follows by the ordinary Cauchy root bound and its ultrametric version. Using at most two such roots to construct a midpoint preserves polynomial bounds for the degree and height. This completes the induction. #ending

#boxnote[
Constancy of the ranks is used only along one path. We do not enumerate the cells of a cylindrical decomposition.
]
#pagebreak()
= 6. Few seeds for many ordinates
A line through three marks gives
$ (x_i-x_j)y_l=(x_l-x_j)y_i+(x_i-x_l)y_j . #eqn(7) $
View $theta_2,dots,theta_r$ as real parameters. Each difference in (7) is an integer linear form, possibly with constant term, of coefficient sum $O_(r) (C_0 n)$. The terms are nonzero at the actual parameters.

#lemma(3,[Short expressions])[
Choose $O_(tau) (log n)$ seed ordinates. All the ordinates on the core can be expressed as linear forms in these seeds with coefficients rational functions of the parameters. Each expression has one common denominator. Numerators and denominators have polylogarithmic degrees and logarithms of coefficient sums. The denominators do not vanish at the original parameters.
]

#labelt[Proof.] Keep a set $B$ of generated indices and write $V=S without B$. Two types of operations suffice.
+ Introduce one new seed $a$. Using this seed and any member of $B$, simultaneously generate third ordinates by (7).
+ Combine arbitrary pairs in $B$ once to generate their available third ordinates.

We can take only some of the outputs of an operation. If degree and logarithmic coefficient size are both at most $H$, the first operation gives bounds $H+O(log n)$. This uses the common denominator for the generated input, while the seed has denominator one. The second gives $2H+O(log n)$ by using a product of two denominators.

We now show that $O_(tau) (log n)$ operations of the first kind and $O_(tau) (1)$ of the second kind suffice. This distinction keeps the growth polylogarithmic.
#pagebreak()
== Growing the generated set
If $0<abs(V)<tau n/2$, every index there has a record with its two other marks already generated. Indeed at most $abs(V)-1$ records through a fixed index contain a second index of $V$, by pair uniqueness. Finish with one operation of the second kind.

If $abs(V)>=tau n/2$, at least $tau^2 n^2/6$ records touch $V$. Put $eta=tau^2/18$. At least $eta n^2$ records have the same number of indices in $V$, counting one, two or three.

*One.* Combining generated pairs adds at least $eta n$ new indices, since at most $n$ records touch one index.

*Two.* Some $a in V$ occurs in at least $eta n$ such records. Introduce it. Their other indices in $V$ are distinct and become generated.

*Three.* Peel the records internal to $V$ to minimum degree at least $eta n/2$, losing at most $eta n^2/2$ records. In the nonempty remainder start a fresh batch $B'$ with one seed. While $abs(B')<eta n/4$, each index of $B'$ has at least $eta n/4$ records with both other indices outside $B'$. Each such record supplies two choices of new seed outside $B'$. Some seed has at least $eta abs(B')/4$ such records with the batch. Their third indices are distinct. One operation of the first kind increases $abs(B')$ by a factor at least $1+eta/4$.

This last batch adds at least $eta n/4$ previously ungenerated marks in $O_(tau) (log n)$ steps. Each of the three cases gains a fixed positive fraction of $n$, hence only a bounded number of cases is needed. The growth bounds of §6 prove the claim. #ending

#mapref[SeedOrdinates.lean  ·  integer-column version of the construction]

#pagebreak()
= 7. A drawing over a small number field
#lemma(4,[Preservation])[
There is a drawing $(x_i,y_i)$ of the core with coordinates in a real number field $K$. Its degree $D$ and all coordinate heights are polylogarithmic. Its abscissae are still given by (4) with the same integer vectors and $theta_1=1$, and the new coefficients $theta_j$ also belong to $K$ with polylogarithmic height. The abscissae stay distinct and the following two tests keep their zero or nonzero status.
+ The collinearity determinant for any three marks.
+ The determinant on any five marks with columns $1,x,x^2,x^3,y$.
]
In particular the line cap is unchanged. For the second test, the four powers at any four distinct abscissae have full rank. Thus if four or more specified marks lie on a polynomial graph of degree at most three in the new drawing, they do so in the original one.

#labelt[Proof.] Substitute the expressions of Lemma 3 into both types of determinant. Each determinant is linear and homogeneous in the seed ordinates. Clear the denominators of just the participating marks. This gives a matrix of integer polynomials in the parameters, with one column per seed. The number of rows is $O(n^5)$, the number of columns $O_(tau) (log n)$, and the degrees and coefficient bit lengths are polylogarithmic.

Distinguish the rows that vanish on the original seed vector and call them the zero tests. At the original parameter value record a maximal nonsingular minor of the zero-test matrix. Record also that every minor of the next larger size vanishes. For each nonzero test, adjoining its row increases the row rank by one, since that row does not annihilate the original seed vector. Record one larger nonzero minor witnessing this. This description includes rank zero, using the empty determinant.
#pagebreak()
== Transferring the kernel
Apply Lemma 2 to the recorded minors, the expression denominators and all abscissa differences in the core. All hypotheses hold with polylogarithmic bounds since the number of parameters is fixed and determinants have size $O_(tau) (log n)$. The specialized parameters belong to a real number field of polylogarithmic degree and have polylogarithmic height. The rank tests still hold.

Over that field the kernel of the zero-test matrix has a basis of polylogarithmic height. Use the specified square minor, set one free variable at a time to one with the others zero, and apply Cramer’s rule. The height bound follows from (6) and the determinant estimate. No nonzero test vanishes on the whole kernel. Hence an integer combination of the basis vectors with coefficients between zero and the number of tests inclusive avoids all the nonzero tests. Each unwanted hyperplane excludes at most one choice in one coordinate when the others are fixed. If the kernel is zero dimensional there can be no nonzero tests, and its zero vector works.

The specialized ordinates obtained from this choice still have polylogarithmic height by (6) and the bound on the number of seeds. This proves Lemma 4. #ending

#boxnote[
The specialization controls only triples and five-point tests. In particular its field degree and height bounds can be fixed *before* selecting the degree of the auxiliary curve in the sieve.
]

== Notation from here on
Use $S$ also for the new drawing. Call its abscissa set $X$ for the rest of the proof. Whether or not the new progression is proper on the full box, we still have
$ abs(X+X)<= product_j (2N_j-1) <= 2^r C_0 n. #eqn(8) $
Injectivity is needed only on the chosen vectors.
#pagebreak()
= 8. Counting small ratios uniformly
We will control a finite set of ratios in $K$ without paying for the field degree.

#lemma(5,[Ratios in a rational space])[
Let $V$ be a vector space over $QQ$ of dimension $r>=1$ contained in a number field. If $T$ is a finite subset of
$ V/V = {u/v:u,v in V, v!=0} $
and $h(t)<=H$ for all $t in T$, then
$ abs(T)<= exp(C_r (1+H)). #eqn(9) $
The constant is uniform in the field and the space.
]
#labelt[Proof.] Choose $m$ depending on $r$ so that
$ (m+1)^r > binom(m r+r-1,r-1). $
For any tuple $(t_1,dots,t_r) in T^r$, choose $t_i=u_i/v_i$. Multiply the $(m+1)^r$ monomials $t^e$, $0<=e_i<=m$, by the common denominator $product_i v_i^m$. They are now products of $m r$ elements of $V$. Such products lie in the rational span of all degree-$m r$ monomials in a basis of $V$, of dimension at most the binomial coefficient above. Consequently the original monomials are linearly dependent over $QQ$.

Each has height at most $m r H$. We claim there is a nontrivial integer dependence of coefficient bit length $O_(r) (1+H)$. A zero monomial gives one immediately. Otherwise take a minimally dependent subfamily and express one member in terms of the others. All the coordinates of this expression are rational and unique.
#pagebreak()
== Bounding the rational coefficients
The matrix with these independent members as columns and all field embeddings as rows has full column rank. To verify this, complete the members to a rational basis of the field. The embeddings matrix on a power basis is an invertible Vandermonde matrix by separability, and every other rational basis gives an invertible change of columns.

Select a maximal square minor on the independent members. Use the same embeddings on the dependent member. Cramer’s rule now computes the unique rational coefficients as quotients of determinants of size bounded in terms of $r$ only. Each entry has height at most $m r H$, since absolute height is invariant under conjugation. Compute heights in any common normal closure. The determinant estimate gives logarithmic height $O_(r) (1+H)$ for each rational coefficient. Clearing their bounded number of denominators proves the claim.

Thus every point of $T^r$ is a zero of one of at most $exp(O_(r) (1+H))$ nonzero integer polynomials, each of degree at most $m r$. Each polynomial has at most $m r abs(T)^(r-1)$ zeros there by the elementary grid zero bound. Summing proves (9). #ending

#boxnote[
We also use (9) for quotients of products of $j$ elements of $V$. For fixed $j$ these products lie in a space of dimension at most $binom(j+r-1,r-1)$. No height bound on the generators of $V$ is needed for either statement.
]

The freedom in the field degree matters here. An estimate obtained just by counting all algebraic numbers of degree at most $D$ and height at most $H$ would grow too quickly in $D$ for our application.

#pagebreak()
= 9. Removing frequent denominator primes
If $y_i=0$, regard it as integral at every prime ideal. First choose $R_0>=2$ fixed so that $D$ and all the heights in Lemma 4 are at most $L^(R_0)$. At most $2 L^(2R_0)$ prime ideals occur in the denominator of any one ordinate, by (5).

Call a prime ideal frequent if more than $n/L^(4R_0)$ ordinates are nonintegral there. There are at most $2L^(6R_0)$ such primes. For each frequent prime ideal $PP$ choose a positive integer $m_(PP)$ clearing the largest denominator order there. One can take its residue characteristic to the power $max_i max(0,-v_(PP)(y_i))$. Then
$ log m_(PP)<=D max_i h(y_i)<=L^(2R_0). $
Multiply all ordinates by the product of these integers. This is a single affine change. It preserves the cap, collinearity and the zero tests on five marks, and it introduces no denominator primes.

For each mark the number of partners with a common remaining denominator prime is at most
$ 2 L^(2R_0) n/L^(4R_0)=o(n). $
Discard all records containing such a pair. This costs $o(n^2)$ records, even with a bounded number of records per pair.

#boxnote[
Henceforth at each prime ideal and on each remaining record, at most one ordinate is nonintegral.
]

Fix $R>=10$ large enough that $D$ and the heights of the new ordinates, the abscissae and all $theta_j$ are at most $L^R$. The choice of $R$ will be kept fixed for the rest of the proof.
#pagebreak()
= 10. Large primes and links
Use the cutoffs
$ d=ceil(L^(6R)), quad W=L^(120R), quad J=L^(200R). #eqn(10) $
Let $cal(S)$ contain all prime ideals over rational primes $p<=W$, together with all prime ideals where any $theta_j$ is nonintegral. There are $O_(r) (L^(2R))$ primes of this additional kind, so $abs(cal(S))<=2 L^(121R)$ for large $n$. At every prime ideal outside $cal(S)$ all abscissae are integral.

Call two distinct marks *linked* if at some $PP$ outside $cal(S)$ both ordinates are integral and
$ x_i equiv x_j, quad y_i equiv y_j mod PP . #eqn(11) $
Here congruences are in the local ring and both are taken modulo the same prime ideal. A linked record has at least one linked pair.

#lemma(6,[Small classes])[
At any one prime ideal outside $cal(S)$ each abscissa residue occurs at most $2C_0 n/W$ times.
]
#labelt[Proof.] In the whole box of (3) fix all integer coordinates except $v_1$. Since $theta_1=1$, a specified residue gives at most one class of $v_1$ modulo the rational prime $p$. There are at most $N_1/p+1$ choices. Multiply by the other side lengths and use $N_1>=W$ for large $n$. #ending

== Why a second cutoff is needed
We will divide the primes into two regimes according to $W$. In the estimates at the exceptional primes in $cal(S)$ and at infinity, it is convenient to know which sides of the progression have length at least $J$. There is always at least one such side. Even in a very asymmetric box, products of the smaller side lengths are at most $J^r$.
#pagebreak()
= 11. Normalizing abscissa differences
Color an index by the vector of all its integer coordinates on sides of length below $J$. For each ordered color pair $c,c'$ the difference $Delta_(i j)=x_i-x_j$ is of the form
$ Delta=h_(c c')+sum_(l in B) theta_l z_l, quad z_l=v_(i l)-v_(j l), #eqn(12) $
where $B={l:N_l>=J}$, and $h_(c c')$ is the fixed contribution of the smaller sides. There are at most $J^r$ colors.

For a finite prime $PP in cal(S)$ define
$ mu_(PP)=min(v_(PP)(h_(c c')),min_(l in B) v_(PP)(theta_l)). $
For a complex embedding $sigma$ put
$ M_sigma=max(abs(sigma h_(c c')),max_(l in B) N_l abs(sigma theta_l)). $
These numbers depend on the color pair. We take $v_(PP)(0)=+infinity$. Since $1 in B$ and $theta_1=1$, each $mu_(PP)$ is finite and at most zero, and $M_sigma>=1$.

For a nonzero difference (12) define
$ E(Delta,c,c') = 1/D (
  sum_(PP in cal(S)) (v_(PP)(Delta)-mu_(PP)) log q_(PP)
  +sum_sigma abs(log abs(sigma Delta) - log M_sigma) ). #eqn(13) $
Each term in these sums is nonnegative. Assign zero cost to differences equal to zero when averaging over the full box. On our selected distinct marks such differences do not occur.

#lemma(7,[Deviation])[
For each pair of colors the mean of (13) on the *full boxes of those colors*, with independent uniform choices in both, is $O(log L)$. Consequently, among the actual ordered pairs of distinct marks in $S$, only $o(n^2)$ have cost above $L^(1/10)$.
]
#pagebreak()
= 12. The finite places
#labelt[Proof of Lemma 7.] We first note crude bounds, used only to truncate sums. For any nonzero value of $Delta$ or $h_(c c')$ in the full box, its absolute height is $O_(r) (L^R+log n)$ by (6). The same holds for all nonzero terms of (12). By (5), applied also to inverses, every single valuation weighted by $log q_(PP)$, and every single archimedean logarithm in absolute value, is $O_(r) (L^(2R))$. Thus for large $n$ a bound $L^(3R)$ suffices for the weighted deviations at each place, on nonzero differences.

Fix $PP$ over $p$. If the minimum $mu_(PP)$ occurs only at the offset $h_(c c')$, the valuation of every difference equals that minimum. Otherwise choose a large side $l$ attaining the minimum. Hold all variables but $v_(i l)$ fixed, including $v_(j l)$. For any integer $t>=1$,
$ Pr(Delta!=0, v_(PP)(Delta)>=mu_(PP)+t)
  <= p^(-ceil(t/e_(PP)))+1/J. #eqn(14) $
Indeed subtract two solutions. Their integer coordinates differ by an integer of valuation at least $t$, hence by a multiple of $p^(ceil(t/e_(PP)))$. The length of the interval is at least $J$.

Summing the tail and weighting by $log q_(PP)$, the contribution before division by $D$ is at most
$ (e_(PP) f_(PP) log p)/(p-1) + O(L^(3R)/J). $
For the error term, stop the sum at the integer part of $L^(3R)/(log q_(PP))$. With the choices in (10), summing all these errors costs $o(1)$.
#pagebreak()
== Adding over the primes
For primes above $p<=W$, the first terms of (14) after summation and normalization cost at most
$ sum_(p<=W) (log p)/(p-1) = O(log W)=O(log L). $
One elementary bound follows by taking $m=floor W$ and using
$ m log m>=log(m!)>=sum_(p<=m) floor(m/p) log p
   >= m/2 sum_(p<=m) (log p)/p. $
There are only $O_(r) (L^(2R))$ additional prime ideals in $cal(S)$ over larger primes. Each contributes at most $O((log W)/W)$ after division by $D$, since $e_(PP) f_(PP)<=D$ and $p>W$.

== The infinite places
Fix $sigma$. The upper bound $abs(sigma Delta)<=(r+1) M_sigma$ is immediate. If all $N_l abs(sigma theta_l)<M_sigma/(2r)$ on large sides, the offset dominates and $abs(sigma Delta)>=M_sigma/2$. Otherwise vary one integer coordinate with $N_l abs(sigma theta_l)>=M_sigma/(2r)$. For $t>=0$,
$ Pr(0<abs(sigma Delta)<M_sigma exp(-t)) <= 4r exp(-t)+1/J. $
This follows by intersecting the disk with a line of equally spaced points in the complex plane. Integrate the tail only up to $L^(3R)$ as before. The mean absolute logarithmic deviation is $O_(r) (1)$. There are exactly $D$ embeddings in our convention.

The bounds are uniform in the color pair. Averaging over the full box gives total cost $O(n^2 log L)$ since its size is at most $C_0 n$. Restriction to our chosen pairs cannot increase this total. Markov’s inequality gives the last assertion of Lemma 7. #ending

#pagebreak()
= 13. The valuation at an unlinked record
Remove records with a pair violating the last bound of Lemma 7, in either order. The total loss is $o(n^2)$. We now show that only $o(n^2)$ further records can be unlinked.

For an unlinked record on $i,j,l$ put
$ a_i=Delta_(j l), quad a_j=Delta_(l i), quad a_l=Delta_(i j). $
All three scalars are nonzero. For the homogeneous representatives $P_i=(x_i,y_i,1)$, collinearity says
$ a_i P_i + a_j P_j + a_l P_l=0 . #eqn(15) $
For $PP$ outside $cal(S)$, abbreviate $v=v_(PP)$ and write
$ b_i=max(0,-v(y_i)), quad c_i=v(a_i)-min(v(a_i),v(a_j),v(a_l)) $
with the analogous definitions on the other marks. Here $b_i$ depends just on $i$ and the chosen prime. The order $c_i$ can depend on the entire record.

#lemma(8,[The cancellation rule])[
At every such prime on an unlinked record, $c_i=b_i$ at each of its marks. In particular
$ v(a_i/a_j)= b_i-b_j . #eqn(16) $
]
#labelt[Proof.] Divide the coefficients in (15) by one of minimal valuation. The resulting coefficients are integral at the prime. At most one $b$ is positive, by §9. The second coordinate of (15) therefore gives $c_i>=b_i$ for each $i$.

If $c_i>b_i$, the other two normalized coefficients must be units, since the three sum to zero. Hence the other ordinates are integral. The first and second terms of $P_i$ multiplied by its normalized coefficient vanish modulo $PP$, as does the last term. The remaining two coefficients sum to zero modulo $PP$, so $P_j$ and $P_l$ agree there. This is a link, a contradiction. #ending
#pagebreak()
= 14. Short paths
Suppose along a subsequence at least $epsilon n^2$ unlinked records survive, where $epsilon>0$ is fixed. Peel again until the minimum unlinked record degree is at least $epsilon n/2$. This removes at most $epsilon n^2/2$ records. Form a graph by joining the three pairs in each remaining record. Each graph edge comes from a unique record.

Every vertex has at least $epsilon n$ neighbors by pair uniqueness. Select one component. It has at least $epsilon n$ vertices and thus at least $epsilon^2 n^2/6$ records. Its diameter is at most $3/epsilon+3$. Indeed on a shortest path the open neighborhoods of vertices spaced three edges apart are pairwise disjoint.

For adjacent $i,j$ write $r_(i j)=a_i/a_j$, using their record. Reversing the edge inverts this number. Fix a root $o$ and for each $i$ a shortest path to $o$. Let $gamma_i$ be the product of the oriented $r$ along that path. Use the empty product for $o$.

#fig(142pt,{
  let pts=((92pt,18pt),(49pt,55pt),(134pt,55pt),(25pt,103pt),(158pt,103pt))
  for (i,j) in ((0,1),(0,2),(1,3),(2,4)){
    let a=pts.at(i)
    let b=pts.at(j)
    seg(a.at(0),a.at(1),b.at(0),b.at(1),c:accent,th:1.55pt)
  }
  seg(25pt,103pt,158pt,103pt,c:col,th:1.55pt)
  spot(92pt,18pt,[$o$])
  spot(49pt,55pt,[],c:accent)
  spot(134pt,55pt,[],c:accent)
  spot(25pt,103pt,[$i$],c:col,dy:6pt)
  spot(158pt,103pt,[$j$],c:col,dy:6pt)
},[The edge $i j$ followed by the path from $j$ to $o$ and the reverse path from $o$ to $i$ gives a closed walk of bounded length. Repetitions in the walk cause no problem.])

By (16) we have $v(gamma_i)=b_i-b_o$ at each prime outside $cal(S)$. The marks can now be scaled simultaneously, with no choice of generators of ideals.
#pagebreak()
= 15. Counting cycle products
Use the new representatives $Q_i=gamma_i P_i$. In (15), the coefficient at $Q_i$ is $a_i/gamma_i$. Thus the new ratios are
$ u_(i j)=r_(i j) gamma_j/gamma_i, quad
  v_(PP)(u_(i j))=0 quad (PP in.not cal(S)). #eqn(17) $
Each $u$ is a quotient of two products of the same bounded number of abscissa differences.

#lemma(9,[Few new ratios])[
The number of possible $u_(i j)$ in the component is at most $exp(O(L^(1/10)))$, with constants allowed to depend on $epsilon$.
]
#labelt[Proof.] Group these quotients according to the number of factors and the ordered color pairs of the differences at each position in numerator and denominator. There are only polylogarithmically many classes, since the paths have bounded length. Fix one representative $u_0$ in a nonempty class.

For each ratio $u$ in the class, the quotient $u/u_0$ has zero valuation outside $cal(S)$ by (17). At primes in $cal(S)$ match the corresponding differences in $u$ and $u_0$. Their reference valuations $mu_(PP)$ agree exactly. Their reference archimedean logarithms $log M_sigma$ likewise agree at each embedding. Hence by (5), the triangle inequality and (13),
$ h(u/u_0) <= sum_"occurrences" E(Delta,c,c') = O(L^(1/10)). $
Here the sum includes the factors of both quotients, with multiplicity. Each difference came from a surviving record, so has the required bound.

Each individual difference belongs to $V="span"_(QQ) (theta_1,dots,theta_r)$. Thus every $u/u_0$ is a quotient of products of a bounded number of elements of $V$. Apply Lemma 5 to those products. It gives the asserted count in each class, and the number of classes is absorbed since $log L=o(L^(1/10))$. #ending
#pagebreak()
= 16. The energy contradiction
We use a previously proved additive-energy bound, in the following direct form. If $B$ has $m$ real planar points and at most $k$ on a line, write
$ R(z)=abs({(b,c) in B^2:b-c=z}), quad E(B)=sum_z R(z)^2 . $
For $m$ sufficiently large in terms of $k$,
$ E(B)<= m^3 exp(-c_k (log m)^(1/5)). #eqn(18) $
A proof appears in Sections 5–7 of _Arithmetic height in the inverse orchard problem_. The #wiki("6ecad115edbe537b397b",[finite Lean theorem]) gives $2^j E(B)<m^3$ whenever $m>2^(520 r^5)$ and
$ r>=ceil(log_2 k)+5(26+10j)+1. $
Take $j$ to be a sufficiently small constant times $(log m)^(1/5)$, rounded down, and take $r$ minimal. This gives (18).

Project the $Q_i$ by one generic real linear map $RR^3 -> RR^2$. Distinct representatives have distinct images. If three marks were noncollinear, their homogeneous representatives were linearly independent. The same holds after the individual scalings, so their two difference vectors are independent. The maps making their images collinear satisfy a nontrivial polynomial identity. Avoid the finitely many bad loci. The resulting set $B$ retains the cap and has $m>=epsilon n$ marks.

For fixed nonzero $u,v$ the number of solutions of
$ u b+v c+d=0, quad b,c,d in B, $
is at most $sqrt(m E(B))$. Apply Cauchy–Schwarz over $d$. Two solutions with a common $d$ satisfy $c-c'=-(u/v)(b-b')$, and the first pair $b,c$ determines $d$. Thus the squared count is at most
$ m sum_z R(z) R(-(u/v) z) <= m E(B). $
#pagebreak()
== Applying the bound
Normalize the last coefficient of each scaled record to one. The other two coefficients occur among the ratios in Lemma 9. There are at most $exp(O(L^(1/10)))$ ordered choices for the pair. Equation (18) therefore bounds the total number of records in the component by
$ n^2 exp(O(L^(1/10))-c'_(k) L^(1/5))=o(n^2). $
This contradicts the lower bound of §14.

#boxnote[
Among the records on the algebraic drawing after §9, all but $o(n^2)$ have a link. The proof allows highly nonuniform distributions of prime factors of the individual ordinates.
]

The use of an absolute height in Lemma 9 and a real energy bound here serve separate purposes. A small cycle product need only have small height *relative to its class representative*. That controls the number of possible coefficients, even when their real magnitudes vary enormously.

== What remains
We still need to put two marks of many linked records on an auxiliary curve. We will first cover both ends of almost all links by one polynomial, using the small residue classes outside $cal(S)$. Its degree can grow with $n$. After the arithmetic part, the only feature of the projection that we need is (8).

#pagebreak()
= 17. Integer rows over the number field
Use the parameter $d$ of (10) and $m=d^2$. For a mark $(x_i,y_i)$ let
$ V_i=(x_i^a y_i^b)_(0<=a,b<d). $
Choose a positive rational integer $e_i$ so that $U_i=e_i V_i$ has entries in the ring of integers of $K$. One can take the product of the norms of the two denominator ideals raised to power $d$. Indeed a nonzero integral ideal contains its norm, as the order of its quotient ring annihilates that quotient. Thus
$ log e_i <= 2 d D L^R. #eqn(19) $

#lemma(10,[Prime divisors of a determinant])[
For a nonzero determinant of $m$ rows, each either an $U_i$ or a standard basis vector, the number of its distinct prime ideal divisors is
$ O(d^3 L^(3R))=o(m^2). #eqn(20) $
]
#labelt[Proof.] At an embedding $sigma$ the log of the maximum entry magnitude of row $U_i$ is at most
$ log e_i + d log max(1,abs(sigma x_i)) + d log max(1,abs(sigma y_i)). $
Use the determinant expansion and sum over the embeddings. By (5) and (19) the log of the absolute norm of the determinant is at most
$ D log(m!)+m D (2d D L^R+2 d L^R)=O(d^3 L^(3R)). $
A nonzero algebraic integer has at most its log norm divided by $log 2$ distinct prime ideal divisors. Finally $m^2=d^4$ and $d>=L^(6R)$. #ending

If two rows come from a linked pair, then every witnessing prime ideal divides the determinant. The raw rows $V_i,V_j$ are integral and equal modulo that prime. Their individual scalings give dependent rows there, including the case when one becomes zero.
#pagebreak()
= 18. Erasing rich curves
Call a cut the zero set of a nonzero real polynomial with degree below $d$ in each variable. While some cut contains more than $n/d^3$ remaining marks, record that cut and remove all its remaining marks. This gives fewer than $d^3$ layers. Write $Y$ for the final remainder. Its marks are outside every recorded cut.

#lemma(11,[Links between layers])[
For a fixed $i in Y$ and a fixed layer $B$, the number of marks of $B$ linked to $i$ is $O(d^3 L^(3R) n/W)$.
]
#labelt[Proof.] The row $U_i$ is outside the real span of the rows $U_j$ with $j in B$. Indeed the coefficient vector of that cut kills all the latter rows and is nonzero on $U_i$. Take a basis of the layer rows, adjoin $U_i$, then extend to $m$ rows with standard basis vectors. Let $Delta$ be this nonzero determinant.

If $j in B$ is linked to $i$ at $PP$, replace the row $U_i$ by $V_j$. The new determinant vanishes identically since $V_j$ belongs to the span of the basis rows. All the entries of this new determinant are integral at $PP$. Replacing $V_j$ by $V_i$ gives the same determinant modulo $PP$. Multiplying that row by $e_i$ proves that $PP$ divides $Delta$.

There are only $O(d^3 L^(3R))$ possibilities for $PP$ by (20). At each prime Lemma 6 bounds the number of partners by $2C_0 n/W$. #ending

Across all layers the number of such crossing links is therefore
$ O(d^6 L^(3R) n^2/W)=o(n^2). $
The use of the *unscaled* replacement row matters. It avoids any need to divide by an integer that might vanish in the residue field.
#pagebreak()
= 19. Links inside the remainder
#lemma(12,[Sampling])[
There are $o(n^2)$ links between marks of $Y$.
]
#labelt[Proof.] Otherwise take a subsequence on which the number of unordered links there is at least $epsilon n^2$ for some fixed $epsilon>0$. In particular $abs(Y)>=epsilon n$. Assign one witnessing prime ideal to each linked pair. Sample $m$ marks independently with replacement from $Y$.

The probability that the matrix of the sampled rows $U_i$ is singular is at most
$ m n/(d^3 abs(Y)) <= 1/(epsilon d). $
Indeed, before any step there are fewer than $m$ preceding rows, so there is a nonzero vector annihilating them. It defines a cut, and a dependent new row belongs to that cut. The stopping rule bounds the number of such marks.

With probability $1-o(1)$ no two distinct unordered position pairs in the sample both see the same assigned prime. For two position pairs there is a position in the second pair absent from the first. Condition on all other samples. The first pair fixes its assigned prime if linked, and the fresh mark has at most $2C_0 n/W$ choices by Lemma 6. The union bound costs $O(m^4/(epsilon W))=o(1)$.

Outside these two exceptional events each linked pair of positions supplies a distinct prime ideal divisor of the nonzero determinant. By (20) the number of linked position pairs there is $o(m^2)$. Even charging all position pairs in the exceptional events, the expectation is $o(m^2)$. The assumed density gives expectation at least $2epsilon binom(m,2)$, a contradiction. #ending

The sampling takes place in $K$, using the real drawing to certify independence and integral representatives to count the prime divisors.
#pagebreak()
= 20. The output of the arithmetic argument
Multiply the polynomials of all recorded cuts, using the constant one for the empty product. The resulting nonzero polynomial $H$ has total degree at most $2d^4$. Lemmas 11 and 12 imply that all but $o(n^2)$ linked pairs have both marks on $H=0$.

Each pair belongs to at most one retained record. By §16 all but $o(n^2)$ surviving records have a link. We may therefore make the following conclusion.

#thm[
#labelt[Two algebraic ends.] In the algebraic drawing of the core there are at least $tau n^2/2$ records for which two members lie on one fixed nonzero real polynomial curve of polylogarithmic degree. The abscissae are distinct and satisfy (8).
]

Call the two indicated marks the *ends* and the remaining mark the *pivot*. Choose just one arrangement of roles per record. We remember the original record order, and any complete record count transfers across this relabeling.

#fig(133pt,{
  for i in range(60){
    let x=-1.05+2.10*i/60
    let y=-1.05+2.10*(i+1)/60
    seg(88pt+72pt*x,101pt-65pt*x*x,88pt+72pt*y,101pt-65pt*y*y,c:accent,th:1.55pt)
  }
  seg(10pt,47pt,169pt,47pt,c:muted)
  spot(22.36pt,47pt,[$X$],c:accent,dy:-19pt)
  spot(153.64pt,47pt,[$Y$],c:accent,dy:-19pt)
  spot(95pt,47pt,[$P$],c:col)
},[The argument so far forces two ends onto a common curve. At this stage the pivot may be anywhere on their line.])

The rest of the proof uses only real incidences and (8). We give the geometric argument in some detail because the curve degree is allowed to grow and the abscissae may have no common lattice spacing.

#pagebreak()
= 21. Translates on a grid of sums
Here is the first place in the geometric argument where small doubling replaces a spacing assumption. Let $X subset RR$ have at most $n$ elements and at least $c_1 n$ elements, with $abs(X+X)<=C_1 n$. Constants below may depend on $c_1,C_1$.

#lemma(13,[Nonlinear curves])[
For a nonlinear irreducible real plane polynomial $F$ of degree $e$, the number of zeros on $X times X$ is $O(e^2 n^(2/3))$.
]

#labelt[Proof.] Suppose there are $m>0$ such zeros. Translate the curve by each vector in $X times X$. A nonzero translation cannot give an associated polynomial. Otherwise iterating from a real zero gives a whole line on the original curve, impossible. By Bézout any two distinct points lie on at most $e^2$ of the translates. Indeed the translation vectors must belong to two distinct reflected translates of the original curve. Bézout here and below applies to relatively prime real polynomials, since any common complex factor with its conjugate would give a common real factor.

All translates together give at least $m abs(X)^2$ incidences with the grid $Y times Y$, where $Y=X+X$. Use $h=ceil(n^(2/3))$. Split each copy of $Y$ in its usual order into at most $h$ consecutive blocks of size at most $ceil(abs(Y)/h)$. Draw the separating vertical and horizontal lines strictly between the coordinates and use an outer rectangle containing the entire grid in its interior.

Each translate visits at most $O(e h+e^2)$ occupied rectangles. Here we may count just the rectangles containing one of its grid points. There are $O(e h)$ rectangles whose boundary meets the curve, by the univariate root bound on the separating lines and the four outer sides.
#pagebreak()
== The remaining rectangles
In any further visited rectangle the curve has a point of maximal first coordinate in the interior. Its partial derivative with respect to the second coordinate must vanish there, by the implicit function theorem. This derivative polynomial is nonzero. A univariate nonlinear irreducible real polynomial has no real root. Bézout thus gives at most $e(e-1)$ further visited rectangles.

Charge one incidence per visited rectangle and translate. Any additional incidence in that rectangle for the same translate can be charged to a pair of distinct grid points in the rectangle, one being the first point. Every pair costs at most $e^2$ over all translates. Hence
$ m abs(X)^2 <= O(n^(2) (e h+e^2)+e^2 h^2 ceil(abs(Y)/h)^4)
              =O(e^2 n^(8/3)). $
This proves Lemma 13. #ending

#fig(140pt,{
  for i in range(6){
    seg(12pt+30pt*i,8pt,12pt+30pt*i,130pt,c:slate)
    seg(12pt,8pt+24.4pt*i,162pt,8pt+24.4pt*i,c:slate)
  }
  for i in range(50){
    let x=-1.24+2.48*i/50
    let y=-1.24+2.48*(i+1)/50
    seg(87pt+60pt*x,27pt+54pt*x*x,87pt+60pt*y,27pt+54pt*y*y,c:accent,th:1.55pt)
  }
  for j in (0,1,2,3) {
    let x=0.76+0.07*j
    spot(87pt+60pt*x,27pt+54pt*x*x,[],c:col)
  }
},[Count the first visit by the curve and additional visits by pairs of grid points. The partition uses the ranks in the sumset, so the coordinate intervals can have unequal lengths.])

This is a product-grid incidence argument. Its elementary proof makes the dependence on the degree explicit. We will also use a linear version to count all the possible slopes at once.
#pagebreak()
= 22. Slopes of long lists
#lemma(14,[A common menu])[
The number of nonzero real slopes occurring on lines with at least $m$ points of $X times X$ is $O(n^3/m^3)$ for $2<=m<=n$.
]
#labelt[Proof.] For each such slope take one line and translate it vertically by each member of $X$. This gives $abs(X)$ distinct parallel lines per slope, each with at least $m$ points of $X times (X+X)$.

Here is the elementary grid count for these lines. For $m>=16$ put $h=floor(m/8)$ and partition both axes into at most $h$ blocks as in §21. Each line visits at most $2h$ occupied rectangles, because its two block indices are monotone in the first coordinate, one possibly decreasing. Thus at least $m/2$ incidences per line remain after the first incidence in each rectangle. Charge these to pairs of points in the rectangle. Every pair determines at most one line. The total number of available pairs is
$ O(h^2 (n/h)^4)=O(n^4/m^2). $
The number of lines is therefore $O(n^4/m^3)$. Divide by $abs(X)$ for the required slope count. When $2<=m<16$, counting pairs in the full grid gives the same estimate, with an absolute adjustment of the constant. #ending

#boxnote[
Choosing $m=ceil(n^(3/4))$ leaves only $O(n^(3/4))$ possible slopes. The intercept of the line may still vary with the pivot. That is why the next step studies affine matches with arbitrary shifts.
]

These two incidence estimates are in the spirit of #web(ssz,[the Szemerédi–Trotter and Pach–Sharir bounds]). No dependence on an unspecified constant for curves of growing degree enters either proof.
#pagebreak()
= 23. An equation for projected pairs
Let $D_0=max(2,deg H)$, still polylogarithmic. Factor the auxiliary polynomial $H$ over $RR$. Drop records with an end on any linear factor, costing at most $2k D_0 n$ records by the cap and pair uniqueness. Assign every end a single nonlinear irreducible factor containing it. We use the same assignment in both positions.

Fix a pivot $P=(a,b)$ and factors $F,G$ of degrees $f,g$ for the ends $(x,y)$ and $(u,v)$. The abscissae are distinct. If $t$ is the common slope from $P$, then
$ F(x,b+t(x-a))=0, quad G(u,b+t(u-a))=0. #eqn(21) $
Let $A_(F) (t)$ and $A_(G) (t)$ be the coefficients of $x^f$ and $u^g$ respectively. They are the corresponding top forms at $(1,t)$, hence nonzero polynomials. Remove the records at the at most $f+g$ exceptional slopes where one coefficient vanishes, at cost at most $(f+g)k^2$.

#lemma(15,[Elimination])[
The remaining pairs $(x,u)$ for these factors and pivot lie on a nonzero polynomial curve of degree at most $4 f g (f+g)$.
]
#labelt[Proof.] For every $i<=l$, equation (21) reduces $A_(F) (t)^l x^i$ to a linear combination of $x^r t^w$ with $r<f$ and $w<=l f$. Induct on $l$. If $i>=f$, use one copy of $A_F$ to lower the $x$ exponent by at least one, at cost at most $f$ in the degree in $t$. The assertion for $i<f$ is immediate. The same holds for $G$.

For $l=2 f g(f+g)$ the $(l+1)^2$ products have span of dimension at most $f g ((f+g) l+1)<(l+1)^2$. Take a nontrivial dependence and cancel the common nonzero multiplier. #ending
#pagebreak()
= 24. From a curve to affine matches
Split each polynomial from Lemma 15 into real irreducible factors. Sum its degree bounds over the ordered pairs of end factors at a fixed pivot. We get at most $8D_0^3$ since the original degrees sum to at most $D_0$.

For one fixed pivot, all projected pairs are distinct. Lemma 13 therefore bounds the total number on nonlinear projected factors by $O(D_0^6 n^(2/3))$ per pivot. Of the projected lines discard those with fewer than $m=ceil(n^(3/4))$ assigned pairs. This costs $O(D_0^3 m)$ per pivot. We assign points on several factors to one of them before applying this cutoff. A vertical or horizontal line cannot have two pairs at one pivot, by pair uniqueness and distinct abscissae.

We have thus discarded $o(n^2)$ records in total, including the exceptional slopes in §23. On each remaining list we have
$ u=alpha x+beta, quad alpha!=0 . #eqn(22) $
The slope $alpha$ is among $O(n^(3/4))$ possibilities by Lemma 14, uniformly over all pivots and factors. The lists have more than $2D_0^2$ records for large $n$.

#thm[
#labelt[The last classification step.] Fix the two original factors and the slope $alpha$ in (22). Except for $O(k^2 D_0^2 n)$ records across all pivots and shifts, the original factors coincide up to a scalar and are cubic polynomial graphs containing the pivot as well. In this case $alpha=-1$.
]

This is the affine classification in _Sums of roots in the inverse orchard problem_. We include the proof in §§25–27. The total exception bound after summing over all slopes and factor pairs is $O(k^2 D_0^4 n^(7/4))=o(n^2)$.

#pagebreak()
= 25. Removing one known intersection
Keep $F,G,alpha$ fixed. Ignore pivots singular on either factor. There are $O(D_0^2)$ of them by Bézout with nonzero partial derivatives, each costing at most $k n$ records. For the other pivots split the lists into four classes with fixed indicators
$ r=bold(1)_(F(P)=0), quad s=bold(1)_(G(P)=0). $
The letters $r,s$ in §§25–27 are local to this argument.

For one list put $w=alpha z+beta$ and use the indeterminates $z,t$ to define
$ R(z,t)=F(z,b+t(z-a)), quad S(z,t)=G(w,b+t(w-a)). $
Then $R$ has a factor $(z-a)^r$ with exactly this multiplicity, since the coefficient of $z-a$ in the expansion about $a$ is $(partial_1 F)(P)+t (partial_2 F)(P)$. Similarly $S$ has exact factor $(w-a)^s$.

Now $F$ divides
$ (z-a)^(D_0) S(z,(y-b)/(z-a)) . $
The right side is a polynomial in $z,y$ of degree at most $2D_0$. It vanishes on the more than $2D_0^2$ distinct first ends of the list. Apply Bézout. Substituting $y=b+t(z-a)$ yields $R divides (z-a)^(D_0) S$. Interchanging the ends using the inverse affine map gives $S divides (w-a)^(D_0) R$.

The divided polynomials $R/(z-a)^r$ and $S/(w-a)^s$ have no real vertical factors $z-c$. This follows from the exact multiplicities and the absence of a vertical line component of the original curves. Cancel vertical factors in both divisibilities to see that the divided polynomials are proportional. In particular their common degree in $z$ is
$ m=f-r=g-s>=1. #eqn(23) $
#pagebreak()
= 26. The sum of roots
Expand
$ F(z,t z+h)=A_(F) (t) z^f+[B_(F) (t)+h C_(F) (t)] z^(f-1)+dots . $
Here $A_(F) (t)=F_(f) (1,t)$, $B_(F) (t)=F_(f-1)(1,t)$ and $C_F=(A_F)'$ by the binomial theorem, using homogeneous components. For any $t$ with $A_(F) (t) A_(G) (t)!=0$ write $B_F^*=(B_(F) (t))/(A_(F) (t))$ and $C_F^*=(C_(F) (t))/(A_(F) (t))$, and similarly for $G$.

The negative sum of the roots of $R/(z-a)^r$ as a polynomial in $z$ is $B_F^*+(b-a t) C_F^*+r a$. Compute the corresponding expression for the other factor in $w$, add $m beta$ and divide by $alpha$ to change from $w$ to $z$. Equating coefficients using proportionality gives
$ m beta=alpha B_F^*-B_G^* +(b-a t)(alpha C_F^*-C_G^*)+(alpha r-s)a. #eqn(24) $

Suppose the class has more than $10 k^2 D_0^2 n$ records. Then it has more than $k$ distinct pivots. Comparing (24) at any two ordinary slopes $t,t'$ gives two affine functions of the pivot coordinates $a,b$ that agree at more than $k$ marks. By the line cap their coefficients agree. With $J(t)=alpha C_F^*-C_G^*$ this says
$ J(t)=J(t'), quad t J(t)=t' J(t'). $
Thus $J(t)=0$ for every ordinary slope. The remaining constant term of (24) is independent of $t$. All the records in this class satisfy
$ u=alpha x+gamma a+c, quad m gamma=alpha r-s. #eqn(25) $

If $gamma=0$, then fixing the first end determines the second column. This costs at most $k^2 n$ records, impossible. Hence $r=1$ or $s=1$. By interchanging the ends if necessary assume $r=1$.
#pagebreak()
= 27. Two changes of pivot
Use the first end as pivot, keeping $P$ as first end and the old second end. They lie on $F,G$ respectively. For each new pivot (25) gives one list of slope $gamma$ and shift $alpha x+c$. Ignoring lists of size at most $2D_0^2$ and pivots singular on either curve costs at most $(2D_0^2+2k D_0^2)n$. Thus more than $k$ new pivots are eligible. At each the first indicator is one, forcing the same $m$ and the same second indicator $s$ by (23). Compare (25) for these lists at two distinct new pivot abscissae. We get
$ m alpha=gamma-s, quad m gamma=alpha-s. $
Thus $alpha=gamma$, and $s=0$ would imply $m=g=1$, impossible. So $s=1$ as well.

Use the second end as pivot with ends on $F,G$, now with relation
$ a=-(alpha/gamma)x+u/gamma-c/gamma. $
The identical size argument applies. The new second indicator is one, again forcing the same $m$ and both indicators one. Hence $m/gamma=-alpha/gamma-1$. We get
$ m=-2alpha, quad (m-1)alpha=-1, quad m(m-1)=2. $
It follows that $m=2$, $alpha=-1$ and $f=g=3$. The slope conclusion survives reversing the ends.

All original pivots of this class lie on both factors. Their number exceeds $D_0^2$, so $F,G$ are proportional. In (24) the starred quantities for the two factors coincide. Now $J=0$ gives $(A_F)'=0$ and the constant term gives $B_F$ constant as well. This holds identically, since all but finitely many slopes were ordinary. The equation of $F$ is therefore
$ c_3 x^3+c_2 x^2+c_1 x+c_0+b_1 y=0, quad c_3!=0. $
The existence of a real zero and nonlinear irreducibility give $b_1 != 0$. Thus $F$ defines a cubic graph. Each class below the threshold costs at most that threshold. This proves the classification of §24.
#pagebreak()
= 28. Returning to the real drawing
At least $tau n^2/3$ records have survived for large $n$. Associate each with its single cubic graph, using the assignments of §23. Each end is assigned to that graph and its pivot lies on the same graph.

Let $m_j$ count marks assigned as ends to graph $j$, and $T_j$ the number of records assigned to it. Then $sum_j m_j<=n$ and $T_j<=k m_j^2$, by choosing the ends and the third mark. If $T^*$ is the maximum of the $T_j$, then
$ tau n^2/3 <= sum_j T_j <= sqrt(k T^*) sum_j m_j <= n sqrt(k T^*). $
In particular $T^*>=tau^2 n^2/(9k)$.

Take all the marks on that graph in the model. There are more than four for large $n$. Undo the common scaling of ordinates, which preserves the polynomial graph property. Every five of these marks pass the graph determinant test. Hence the corresponding original marks pass the same tests by Lemma 4. Interpolate through four of them at the distinct original abscissae to obtain one polynomial graph of degree at most three through all of them.

A polynomial graph of degree two contains no triple of distinct collinear marks. Degree at most one is excluded by the cap. The degree is therefore exactly three. Undoing the original translation and scaling in the first coordinate keeps that degree. The complete records counted by $T^*$ were selected in the input table, so this proves Theorem 1. #ending

#boxnote[
Neither the large auxiliary curve nor its irreducible factors have to lift back through the field specialization. Only the final polynomial graph needs to lift. This is the reason five-point tests sufficed.
]

#pagebreak()
= 29. Inputs, scope and checks
This is a written proof. Its main arithmetic inputs developed here are the uniform ratio count in §8, the separation of color-dependent reference sizes in §§11–12 and their cancellation in §§13–15. These steps allow ranks greater than one and algebraic numbers of unbounded degree.

== Sources
#labelt[The question.] B. Green, #web(green,[100 open problems, Problem 69]). We use the ordered-pair and cubic conventions of the #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean",[formal statement]).

#labelt[Additive structure.] B. Green and I. Z. Ruzsa, #web(freiman,[_Freiman’s theorem in an arbitrary abelian group_, Theorem 1.1]). This is needed only to pass from small doubling to the box representation (3). The proof works directly given that representation of fixed rank and linear size.

#labelt[Heights.] For conventions and the product formula see J. H. Silverman, #web(heights,[Arizona Winter School 2024 notes, §4]). We use the standard prime ideal decomposition of rational primes, elementary height inequalities, and separability in characteristic zero.

#labelt[Incidences.] The ordinary plane Bézout inequality is used throughout. The product-grid estimates in §§21–22 were proved here. Compare H. Kaplan, J. Matoušek and M. Sharir, #web(ssz,[_Simple proofs of classical theorems in discrete geometry via the Guth–Katz polynomial partitioning technique_]).

== Companion verifications
The proof uses #wiki("6ecad115edbe537b397b",[GreenPeriods.energy_drop]) from _Arithmetic height in the inverse orchard problem_. The integer-column theorem with arbitrary real ordinates is checked separately in #wiki("50b4f145d3879ab33791",[ArithmeticProjection]). The formal proof of the change of pivot is in #wiki("096c2454d24bf6a032c3",[PivotExchange]). The accompanying proof index gives the local source files, exact prerequisites and reproduction commands. Wiki entries are stored as unverified. The small-doubling result as a whole has not been kernel-checked.
