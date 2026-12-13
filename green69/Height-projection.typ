#set document(title:"Sparsity at the height scale of one projection",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ALGEBRAIC ABSCISSAE]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let boxes=[_Projections from integer boxes_]
#let two=[_Two algebraic ends and an arbitrary pivot_]
#let marknote=[_One algebraic mark in a collinear triple_]
#let fei="https://arxiv.org/pdf/2611.38354v1#page=5"
#let schl="https://www.numdam.org/item/AST_1995__228__189_0.pdf#page=2"
#format[Sparsity at the height scale \ of one projection]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Allow all real algebraic abscissae of degree at most $d$ and naive height at most $H$. Give the marks arbitrary real ordinates, subject only to a fixed line cap. At the scale $n asymp H^(d+1)$ we prove that the number of ordered collinear triples is $o(n^2)$, with quantitative bounds. Rational abscissae are included.
]
#fig(122pt,{
  for b in range(1,10){
    for a in range(-b,b+1){
      if calc.gcd(calc.abs(a),b)==1{
       spot(93pt+a*8pt,112pt - b*10pt,[],c:if b < 5 {accent}else{blue})
      }
    }
  }
  seg(11pt,112pt,175pt,112pt,c:slate)
  seg(93pt,4pt,93pt,115pt,c:slate)
},[#labelt[The rational case.] Each primitive pair $(a,b)$ with $b>0$ represents one coordinate $a/b$. The diagram shows the portion $abs(a)<=b<=9$. The other portion is treated by interchanging numerator and denominator.])

== Two estimates
In degree at least two we use the elementary fact that moving a single mark by a field automorphism forces many more marks to move. This controls the primes allowed in the discriminants.

In degree one the discriminants give no information. We instead combine a bound for rational coordinates on a real cubic with a determinant and an additive energy estimate.
#v(1fr)
#tag[WRITTEN PROOF  ·  GREEN 69  ·  ARITHMETIC AND INCIDENCE GEOMETRY]
#pagebreak()
= 1. Statement
Let $d,k$ be positive integers. The naive height of a real algebraic number is the maximum absolute coefficient of its primitive irreducible integer polynomial. For a reduced fraction $a/b$ this is $max(abs(a),abs(b))$.

An ordered triple of distinct collinear marks is a record. In the following result there is no restriction on the ordinates or on the number fields containing the coordinates.

#theorem(1,[One projection])[
Suppose a real planar set of $n$ marks has at most $k$ on a line and admits an invertible real projective chart defined on the marks in which every abscissa is algebraic of degree at most $d$ and naive height at most $H$. Put
$ M=H^(d+1), quad L=log H, quad
 alpha=cases(1/8 quad & "if" d=1, 1/2 quad & "if" d>=2). $
For all sufficiently large $H$, its number of records is at most
$ C n M exp(-c L^alpha sqrt(log L)) #eqn(1) $
for positive $c,C$ depending only on $k,d$.
]

The chart can depend on the input. All records and the line cap are preserved by it, so we work in those coordinates. We take $H$ integral, rounding down if necessary. A nonzero polynomial of degree at most $d$ has at most $d$ distinct real roots. Counting coefficient tuples and using the cap on vertical lines shows $n=O_(k,d)(M)$.

#boxnote[
This gives Green’s conclusion when $M=O(n)$ for fixed $k,d,delta$. In fact no sequence of increasing size then has $delta n^2$ rich ordered pairs. Each such pair would supply a different record. Decreasing the constant in Green’s conclusion covers the remaining bounded values of $n$.
]
#pagebreak()
= 2. Scales and core
We prove that a table of at least $rho M^2$ records is impossible for large $H$, where
$ rho=exp(-a L^alpha sqrt(log L)), quad U=1/rho. #eqn(2) $
Here $a$ will be a sufficiently small positive constant. The notation $U^(O(1))$ uses exponents depending only on $k,d$ and independent of $a$. We have $U=H^(o(1))$, and every fixed power of $L$ is eventually at most $U$.

This suffices for (1). When $n>=M sqrt(rho)$ use the estimate $rho M^2<=sqrt(rho)n M$. For smaller sets use the trivial bound $k n^2<=k sqrt(rho)n M$.

== Selecting a simple table
Delete the $O_(k) (n)$ vertical records. If $d>=2$, delete all marks of degree below $d$. They number $O_(k,d)(H^d)$ and the number of records meeting them is $O_(k,d)(H^d n)=o(rho M^2)$ by the line cap.

Choose one record per remaining carrier line and then one mark uniformly and independently in each occupied column. The first step costs a factor of at most $k^3$, the second an expected factor at most $k^3$ since the three columns are distinct. Fix a choice with at least $c_(k,d) rho M^2$ records.

Delete marks with current degree in the table below $c'_(k,d) rho M$, repeatedly, with $c'_(k,d)$ small enough using $n=O_(k,d)(M)$. We obtain a simple table, meaning at most one record per line, on $N<=C_(k,d)M$ marks with distinct abscissae. There are at least $c_0 rho M^2$ records and every mark is in at least $c_0 rho M$ records. The constant $c_0>0$ depends only on $k,d$. In particular $N>=c_0 rho M$.
#pagebreak()
= 3. Short supports at decreasing density
#lemma(2,[A model])[
Change only the ordinates so that exactly the same triples of core marks are collinear. Each ordinate can be chosen in the field generated by at most $U^(O(1))$ of the core abscissae. When $d=1$ all new ordinates are rational and their numerator and denominator have bit length $U^(O(1))$.
]

#labelt[Proof.] We give the quantitative detail extending §§5–8 of #boxes. Since every pair occurs at most once in the table, minimum degree is at least $tau N$ with $tau>=c_1/U$. On a record $(i,j,l)$ the collinearity equation is
$ (x_i-x_j)y_l=(x_l-x_j)y_i+(x_i-x_l)y_j. #eqn(3) $

We generate formal expressions for the ordinates, linear in seed ordinates. A seed can be a new mark or a copy of an already generated mark. In a step we use this seed and individual earlier expressions to generate third ordinates simultaneously via (3). One last step may use arbitrary pairs of earlier expressions.

Let $V$ be the ungenerated marks. If $0<abs(V)<tau N/2$ then every mark there has a record with its other two marks already generated. Use the last step. Otherwise, when $abs(V)>=tau N/2$, there are at least $tau^2 N^2/6$ records incident to $V$. Put $eta=tau^2/18$. At least $eta N^2$ records have the same positive number of marks in $V$.

If the number is one or two, some mark outside $V$ or inside $V$, respectively, occurs in at least $eta N$ such records. Use it as the new seed, taking a copy in the first case. Each of the records yields one new mark, distinct by simplicity.
#pagebreak()
== The bound for the third case
If the number is three, peel the internal records to minimum degree at least $eta N/2$, losing at most half. In the nonempty remainder start a batch $B$ of generated marks with one seed. While $abs(B)<eta N/4$, every mark of $B$ has at least $eta N/4$ records with both other marks in the remainder outside the batch. One further seed can therefore increase its size by a factor at least $1+eta/4$.

Thus in $O(eta^(-1) log N)$ seed steps we gain at least $eta N/4$ marks. The total number of steps is $O(tau^(-4) log N)=U^(O(1))$. All rounding is harmless since $tau^2 N$ tends to infinity.

With a common denominator for each expression, a seed step increases by at most a constant the maximum number of abscissae used by a single expression. For rational abscissae it increases the bit lengths in the expression by $O(log H+log N)$, by (3). The final arbitrary step at most doubles each bound plus this increment.

== Solving the remaining equations
Impose all originally vanishing collinearity determinants on these expressions. Include equality of each copied seed with the earlier expression it copied. These are homogeneous linear equations consistent at the original seed values. Solve by Cramer’s rule on a maximal nonsingular minor with at most $U^(O(1))$ rows. The number of abscissae used by all these rows together is still $U^(O(1))$. In the rational case bit lengths remain $U^(O(1))$ by clearing the product of the denominators and expanding determinants.

Each initially nonzero determinant is a nonzero linear form in the remaining free variables. Choose integer values from $[0,N^3+1]$ avoiding all their zeros, by a union bound over the grid. This proves Lemma 2. #ending

#pagebreak()
= 4. A divisor estimate at two scales
We state the common arithmetic estimate for the two cases. Fix a positive constant $b<1/4$. Put
$ Y=U^A, quad Q=exp(b L^(2alpha)), #eqn(4) $
where $A>=1$ is a fixed constant. An integer is $Y$-smooth if every prime divisor is at most $Y$. The $Y$-part of a positive integer is its largest $Y$-smooth divisor.

#lemma(3,[A short smooth divisor])[
Let $N_0$ be a positive integer drawn from a finite probability space. Suppose for all $h<=H$,
$ Pr(h divides N_0) <= C product_(p^j parallel h) C_0 p^(-ceil(j/D)) #eqn(5) $
with fixed $C,C_0,D>=1$. The product uses the exact prime powers dividing $h$. Then for any fixed $K>0$, if $a$ in (2) is sufficiently small depending on the stated constants and $b,A,K$, we have
$ Pr("the " Y"-part of " N_0 " exceeds " Q) <= U^(-K). $
The same holds if the divisor bound is for $N_0!=0$ and we count only nonzero values.
]

#labelt[Proof.] For large $H$, $Y<Q$ and $Q^2<=H$. On the indicated event multiply prime factors with multiplicity until crossing $Q$, giving a divisor $h$ in $(Q,Q^2]$. For any $s>0$ the probability is therefore at most
$ C Q^(-s) product_(p<=Y) (1+C_0 sum_(j>=1) p^(s j-ceil(j/D))). #eqn(6) $
The restriction $h<=H$ is used only when applying (5). Enlarging the resulting sum to all smooth integers gives the Euler product.
#pagebreak()
== Choosing the small moment
Take $s=lambda (log L)/(log Y)$ for a fixed positive $lambda$ with $D lambda<alpha/2$. For large $H$ we have $D s<1/2$. Group terms of the inner sum of (6) by $l=ceil(j/D)$, so $j<=D l$. This bounds the sum by
$ D sum_(l>=1) p^(-(1-D s)l) <= C_D p^(D s)/p. $
Thus the log of the product is at most
$ O_(D,C_0)(Y^(D s) sum_(p<=Y) 1/p)
    = O_(D,C_0)(L^(D lambda) log L). $
For the prime sum we use $sum_(p<=Y)1/p=O(1+log log Y)$, following for example from $sum_(p<=y) log(p)/p=O(log y)$ by partial summation. The latter follows from $log(floor(y)!)$ by counting multiples.

On the other hand
$ s log Q = (lambda b)/(A a) L^alpha sqrt(log L). $
The log of the product is of smaller order, and $a$ can be chosen to make $lambda b/(A a)>2 K a$. This proves Lemma 3. #ending

#boxnote[
The parameter $A$ can be any fixed large constant. Later choices of the height and sampling parameters require powers of $U$ with large exponents. We fix all these exponents first and then take $a$ small.
]
#pagebreak()
= 5. Degree at least two
Assume now $d>=2$ and $alpha=1/2$. For a coefficient vector $v=(a_0,dots,a_d)$ let
$ f_(v) (X)=sum_(j=0)^d a_j X^j, quad
 B(v)=a_d^(d(d-1)+1) "disc"(f_v). #eqn(7) $
The discriminant is taken as a polynomial of the coefficients in degree $d$. For each retained mark take $v_i$ to be its primitive irreducible coefficient vector with positive leading coefficient. In particular $B(v_i)!=0$ and $log abs(B(v_i))=O_(d) (L)$. Each vector serves at most $d$ different abscissae.

The absolute discriminant $D_i$ of $QQ(x_i)$ divides $abs(B(v_i))$. Indeed multiplying $x_i$ by $a_d$ gives an algebraic integer with monic minimal polynomial $a_d^(d-1) f_(v) (X/a_d)$, taking $v=v_i$. The discriminant of the integral power basis is the field discriminant times an integer square. The change in the product of squared root differences gives the asserted divisibility.

#lemma(4,[Few primes])[
If $S$ is the set of rational primes dividing at least one $D_i$, then $abs(S)<=U^(O(1))$.
]

#labelt[Proof.] Use Lemma 2 and the Galois argument of §§15–16 of #boxes. For clarity we give it here. Let $K$ be the normal closure of the field generated by the abscissae. Each $p in S$ divides its discriminant. Indeed an integral basis in a smaller field extends to an integral basis of $K$, since the sublattice is saturated. The corresponding columns in the embedding matrix just repeat the rows of the smaller embedding matrix. A column dependence modulo a prime over $p$ therefore persists.
#pagebreak()
== Moving the specified abscissae
The matrix of the images of an integral basis of $K$ under all its automorphisms has squared determinant the field discriminant. Reduce modulo a prime above $p$. Two of the automorphisms must give the same reduction map on the integers, since distinct homomorphisms to a field are linearly independent. The last fact follows by shortening a minimal relation by multiplication with an argument distinguishing two homomorphisms.

Thus a nonidentity automorphism acts trivially on residues. Conjugate it together with the prime so that it moves some $x_i$, possible since their conjugates generate $K$. Whenever $p$ does not divide $B(v_j)$, the automorphism fixes $x_j$. Its conjugates, multiplied by the leading coefficient, are integral and have distinct residues.

For each mark let $C_i$ be the product of the $abs(B(v_j))$ over its own index and its ordinate support in Lemma 2. Thus $log C_i<=U^(O(1))$. Marks with $p$ not dividing $C_i$ are fixed.

Through a moved mark, at most one record has both other marks fixed. Otherwise the two different lines through it, each determined by two fixed marks, would force their intersection to be fixed. The remaining records at that mark each give a different second moved mark. Hence at least $c_0 rho M$ of the marks move, so
$ c_0 rho M sum_(p in S) log p <= sum_i log C_i <= M U^(O(1)). $
This proves Lemma 4. #ending

#boxnote[
The common normal closure could a priori have enormous degree. Only the number of input abscissae actually used in the expression for each individual ordinate enters this count.
]
#pagebreak()
= 6. Smooth parts of discriminants
Choose $A$ sufficiently large in terms of $k,d$ that $abs(S)<=U^(A/2)$ and $A>=12$. For each $p in S$ above $Y=U^A$, at most $O_(d) (M(1/p+1/H))$ integer vectors $v$ in $[-H,H]^(d+1)$ satisfy $p divides B(v)$. This follows by the grid zero bound for the fixed nonzero polynomial modulo $p$ with coordinate residue probabilities at most $1/p+1/H$. Only a fixed finite set of primes divides the content, all eventually below $Y$. The union costs $O_(d) (M U^(-A/2))$ vectors.

To apply Lemma 3 to the other primes, take a uniform integer vector in this box. For every $h<=H$ we claim (5) for $abs(B(v))$. One can first remove the fixed content of $B$ and restore it at the cost of a constant. For a primitive polynomial, with a uniform input modulo $p^j$, the chance of vanishing modulo $p^j$ is
$ <= C_d p^(-ceil(j/D)) #eqn(8) $
where $D$ is the product of its degree and the number of variables. This is Lemma 6 of #boxes, or the direct interpolation argument below.

In one variable of degree at most $e$, more than $e$ distinct successful residues modulo $p^r$ would give an interpolation denominator at each node of valuation at most $e(r-1)$. If $j>e(r-1)$ this contradicts primitivity. In several variables take the coefficient of a power of the last variable having primitive reduction at $p$ as a polynomial in the preceding variables. Induct to bound the probability that its valuation exceeds $e(r-1)$ times the number of preceding variables. Otherwise use the univariate argument with the remaining valuation budget. This gives (8) with $r=ceil(j/D)$.
#pagebreak()
== Passing to the full modulus
By the Chinese remainder theorem the bounds multiply for uniform vectors modulo $h$. Each coordinate residue of the original box has probability at most $2/h$, so the extra factor is at most $2^(d+1)$. Restoring fixed content $g$ replaces $h$ by $h/gcd(h,g)$ and changes the bound by at most another fixed factor. This proves (5).

Lemma 3 with $K=4$ and $alpha=1/2$ bounds the number of vectors with nonzero discriminant product having $Y$-part above $Q=H^b$ by $O_(d) (M U^(-4))$. Together with the large primes estimate, all but $o(rho M)$ marks thus have $D_i<=H^b$.

#lemma(5,[Field count])[
For $b$ sufficiently small in terms of $d$, the total number of distinct real algebraic numbers of degree $d$, naive height at most $H$ and field discriminant of absolute value at most $H^b$ is $o(rho M)$.
]

By #web(schl)[Schmidt’s theorem], the number of possible fields is $O_(d) (H^(b(d+2)/4))$. This includes the choice of embedding in $CC$ up to an extra factor of $d$. We show next that the contribution of any one such field is $O_(d) (H^(2) (1+log H)^(2d))$, uniformly in its discriminant. This will give Lemma 5 because $2<d+1$ and $rho=H^(-o(1))$.

#boxnote[
For this case the proof does not need any theorem about curves capturing records. Only the short linear representations, the movement argument and a count in an individual number field are used.
]
#pagebreak()
= 7. A single field
Fix a number field $K$ of degree $d$, and an element $x$ of degree $d$ in it with primitive polynomial $f_v$ as in §5. Write $a=a_d>0$ and $q$ for the norm of the denominator ideal of $x$. Then
$ q=a, quad product_(sigma) max(1,abs(sigma x)) <= C_d H/q. #eqn(9) $

For the first identity factor $f_v$ at a rational prime $p$ into linear factors over a splitting field. Its maximum coefficient norm is one by primitivity. This norm on polynomials is multiplicative, as seen by normalizing the two factors to have integral coefficients and nonzero reductions and multiplying the reductions. Thus
$ 1=abs(a)_p product_(sigma) max(1,abs(sigma x)_p) $
over the $d$ embeddings into an algebraic closure of $QQ_p$. The factor for a prime ideal of ramification index $e$ and residue degree $f$ occurs $e f$ times and uses the absolute value $p^(-v/e)$. Hence the last product is exactly the $p$-part of $q$.

At infinity choose a point of the unit circle at angular distance bounded below in terms of $d$ from the arguments of all nonzero conjugates. Its distance from each conjugate is at least a constant times the maximum of one and the modulus of that conjugate. Evaluate $f_v$ at this point and use its coefficient bound to get (9).

== Counting denominator ideals
There are at most $H(1+log H)^(d-1)$ ideals of norm at most $H$. For each prime power $p^j$ the possible exponents on the primes above $p$ solve a weighted sum equal to $j$ in at most $d$ variables. Multiplying each exponent by its weight gives an injection into the ordered weak compositions into $d$ parts. Multiply over $p$ and sum the resulting ordered divisor count, bounding all but one factor by harmonic sums.
#pagebreak()
== Packing at infinity
For one denominator ideal of norm $q$, distinct elements $x,y$ with that denominator satisfy
$ abs("Norm"_(K/QQ)(x-y)) >= 1/q. #eqn(10) $
Indeed the ideal generated by $x-y$ times the denominator ideal is integral and nonzero.

Use real embedding coordinates and one complex coordinate from each conjugate pair. Take dyadic upper bounds $B_j>=1$ for each modulus, repeated with weight $w_j=1$ for real embeddings and two for complex pairs. By (9), $V=product_j B_j^(w_j)<=C'_d H/q$. There are $O_(d) ((1+log H)^d)$ choices of bounds.

In the resulting product of intervals and discs, cut each real coordinate, and each real and imaginary component of a complex coordinate, into
$ R=ceil(10(q V)^(1/d)) $
equal intervals in its bounding box. Two points in one subbox would have absolute norm of their difference at most $3^d V/R^d<1/q$, contradicting (10). Thus at most $R^d=O_(d) (H)$ elements occur per choice of bounds. Combining with the ideal count proves the claimed bound per field and hence Lemma 5. #ending

== Finishing degree at least two
Choose $b>0$ small enough for Lemma 5 and then choose $a$ in §2 small enough for Lemma 3. Section 6 and Lemma 5 imply only $o(rho M)$ distinct abscissae in the core. This contradicts $N>=c_0 rho M$ and proves (1) for $d>=2$.

#boxnote[
In particular at the natural quadratic-algebraic scale $M=H^3$, even an arbitrary assignment of real ordinates to the allowed abscissae cannot yield a positive density of records under a fixed line cap.
]
#pagebreak()
= 8. Rational coordinates on a real curve
We turn to $d=1$, so $M=H^2$. The new ingredient is scarcity of records on a cubic in this particular projection. First we bound rational pairs on a fixed-degree real curve. All constants in the next lemma can depend on the degree bound.

#lemma(6,[A four-row determinant])[
Suppose $P(x,y)$ is an irreducible real plane polynomial of bounded degree with no nonzero multiple in the span of $1,x,y,x y$. Then it has at most $O(H^(8/5))$ zeros with both coordinates rational of height at most $H$. This is uniform in its coefficients.
]

#labelt[Proof.] Split each coordinate according to whether its absolute value is at most one. Replace a coordinate in the other part by its reciprocal. The transformed coordinates $u,v$ lie in $[-1,1]$ and have height at most $H$. Any nonzero bilinear equation in $1,u,v,u v$ gives a nonzero equation of the same form in the original coordinates by multiplying by the appropriate coordinates. This is just a permutation of the four monomials.

In each part the curve, apart from boundedly many points, can be covered by boundedly many analytic graph pieces, interchanging $u,v$ if needed, on which
$ v=g(u), quad abs(g')<=1, quad g' " is monotone". #eqn(11) $
This follows from the sign decomposition in §§3–4 of #two. Clear the denominators of the coordinate changes on their domains. At smooth points split according to which partial derivative is larger in absolute value, and by the sign of the second derivative on the resulting graph, obtained by implicit differentiation. These are bounded-degree tests, so cylindrical decomposition in the chosen coordinate order gives the assertion. Singular points of the original curve cost a bounded number by Bézout. A factor splitting over the complex numbers has only boundedly many real points and can be handled directly.
#pagebreak()
== Subdivision in value and derivative
Choose $l=c H^(-8/5)$ with a small absolute $c>0$. Subdivide $[-1,1]$ into intervals of length at most $l$ and use the same subdivision for both $u$ and $g'(u)$. By monotonicity only $O(1/l)$ pairs of intervals are visited on a piece. Here we may take equal intervals of length between $l/2$ and $l$.

In one pair of intervals take four marked zeros, writing $(u_0,v_0)$ for the first. The determinant with rows $(1,u,v,u v)$ is unchanged by replacing its columns by the evaluations of
$ 1, quad u-u_0, quad v-v_0-g'(u_0)(u-u_0), quad (u-u_0)(v-v_0). $
The last two columns have size at most $l^2$ by the mean value theorem and (11), including monotonicity between the chosen arguments. Thus the determinant is at most $24 l^5$ in absolute value.

Clear the two denominators in each row at cost at most $H^2$ per row. The resulting integer has absolute value at most $24 H^8 l^5<1$ and is zero. Every such four-row minor vanishes. Hence a common nonzero bilinear equation holds for the whole interval pair, also when there were fewer than four points. Its intersection with $P$ has bounded size by the hypothesis and Bézout. Summation gives Lemma 6. #ending

#fig(118pt,{
  seg(13pt,102pt,168pt,102pt,c:slate)
  seg(13pt,10pt,13pt,102pt,c:slate)
  for i in range(35){
    let h=i - 17
    seg(88pt+4pt*h,35pt+0.18pt*h*h,92pt+4pt*h,35pt+0.18pt*(h+1)*(h+1),c:blue,th:1.55pt)
  }
  seg(80pt,28pt,144pt,57pt,c:col)
  spot(108pt,39.5pt,[],c:col)
},[#labelt[Determinant sizes.] Subtract a tangent in the third column and translate each factor in the fourth column. The resulting four powers of the interval length are $0,1,2,2$.])
#pagebreak()
= 9. Spacing and fractional linear maps
Write $v=(a,b)$ for the primitive vector of a reduced fraction $a/b$ of height at most $H$, with $b>0$. For two such vectors put $[v,w]=v_1 w_2-v_2 w_1$.

#lemma(7,[Spacing])[
If every pair in a set of such fractions satisfies $q divides [v,w]$, where $q>=1$, the set has size $O(1+H^2/q)$.
]
#labelt[Proof.] Restrict to $abs(a)<=b$. Distinct values in $[-1,1]$ have separation at least $q/H^2$. For the other values use reciprocals, with the same determinant condition up to sign. #ending

An invertible fractional linear map taking at least three distinct rationals of height at most $H$ to rationals of that height has a primitive integer matrix $B$ of entries $O(H^6)$. Indeed three matches determine a projective transformation uniquely. Their three homogeneous linear conditions on the four entries have rank three, since an independent second matrix in the nullspace would give, by a small perturbation, another invertible solution. Use the signed maximal minors. Each coefficient of a condition is a product of two integers of size at most $H$.

When the input vector is $v$, the primitive output vector is $B v/g$ up to sign, where $g$ is the positive gcd of the two entries of $B v$. We have $g divides det B$ by multiplying by the adjugate and using primitivity of $v$.

Fix $g$. If $B v$ and $B w$ both vanish modulo $g$, then $[v,w] B$ vanishes modulo $g$ by multiplying the matrix with columns $v,w$ by its adjugate. Since the entries of $B$ have gcd one, $g divides [v,w]$. Lemma 7 applies to all these inputs.
#pagebreak()
= 10. Only a few maps can be rich
#lemma(8,[The short list])[
Fix $epsilon=1/100$. There are at most $O(H^(12epsilon))$ fractional linear maps taking at least $H^(2-epsilon)$ distinct rationals of height at most $H$ to rationals of height at most $H$.
]

#labelt[Proof.] We can suppose $H$ is large. For a fixed map, $0<abs(det B)=O(H^12)$, so there are $H^(o(1))$ possible gcd values $g$. This uses the elementary divisor bound. For each fixed $a>0$, $j+1<=p^(a j)$ for primes $p>=2^(1/a)$, and for the finitely many smaller primes the same inequality holds up to constants independent of $j$.

The total number of inputs with $g>H^(2epsilon)$ is $O(H^(2-2epsilon+o(1)))$ by §9. Thus at least $H^(2-epsilon)/2$ primitive vectors of norm at most $H$ in the maximum norm satisfy
$ norm(B v)_infinity <= H^(1+2epsilon). $
For either row of $B$ with maximum coefficient of modulus $R$, fix the input coordinate multiplying the other coefficient. The number of choices of the remaining integer coordinate is at most $1+2 H^(1+2epsilon)/R$. Hence
$ H^(2-epsilon)/2 <= (2 H+1)(1+2 H^(1+2epsilon)/R). $
This implies $R=O(H^(3epsilon))$ for each row, and counting the four integral entries gives the claim. #ending

#boxnote[
The short list is common to the entire height box. In particular it works for the maps which occur at many different pivots, even though the equation of the projected pair is allowed to change with the pivot.
]
#pagebreak()
= 11. Triple scarcity on one cubic
#lemma(9,[The cubic estimate])[
In a simple table on distinct rational columns of height at most $H$, the number of records lying entirely on any one irreducible real cubic is $O(M^(2-1/200))$, uniformly in the cubic.
]

#labelt[Proof.] Fix a pivot $P$ in the middle role. Consider all pairs of abscissae of two other points on the cubic forming a record with $P$. They satisfy a nonzero real polynomial of bounded degree. Indeed this set is described by a fixed-dimensional formula of bounded degree. At each first abscissa there are at most three points on the cubic. Each one distinct from $P$ determines a line with it, which again meets the cubic only finitely often. Thus the set has empty interior and the conclusion follows from Lemma 3 of #two.

Factor this polynomial. Every irreducible factor other than a bilinear equation contributes at most $O(H^(8/5))$ pairs by Lemma 6. Bilinear factors here mean nonzero polynomials in the span of $1,x,y,x y$. A vertical or horizontal factor contributes at most one record by simplicity and distinctness of the columns. Every other irreducible bilinear equation gives a fractional linear map with nonzero determinant.

If such a map occurs at fewer than $H^(2-epsilon)$ distinct inputs at this pivot, charge the records to the pivot. This and all previous costs sum to $O(M H^(2-epsilon))$ over all pivots, since there are $O(M)$ columns.

Every remaining map belongs to the single list of Lemma 8. Each such map gives at most $O(M)$ records over *all* pivots. For each first point its image abscissa determines the last point uniquely and the pair determines the record. The total additional cost is $O(M H^(12epsilon))$. This proves the estimate. #ending
#pagebreak()
= 12. The rational drawing cannot concentrate
Apply Lemma 2 in degree one and write $(x_i,y_i)$ for the rational model of the core. It has the same abscissae, line cap and surviving records. Its ordinates have numerators and denominators of bit length at most $U^(b_0)$ for a fixed $b_0$.

#lemma(10,[Avoidance])[
For some fixed $gamma>0$, any nonzero polynomial of degree at most $M^gamma$ vanishes on at most $M^(1-gamma)$ marks in this drawing.
]

#labelt[Proof.] By Theorem 1 of #marknote, among all records touching the polynomial at most
$ O_(k) (M^(2-c+B gamma)) $
do not lie entirely on one of its irreducible cubic factors. Here $B,c>0$ are absolute and we used $N=O_(k) (M)$. Each cubic factor accounts for $O(M^(2-1/200))$ of our selected records by Lemma 9, and there are at most $M^gamma$ factors.

Choose $gamma$ so that $c-B gamma>3gamma$ and $1/200>4gamma$. Thus at most $O_(k) (M^(2-3gamma))$ selected records touch the polynomial. Every mark is incident to at least $c_0 M/U$ such records if covered. Counting with multiplicity at most three and using $U=M^(o(1))$ gives the claim. #ending

== The sampling consequence
For $t=ceil(U^b)$ with any fixed $b>0$, choose $m=t^2$ marks uniformly without replacement. The determinant of the rows
$ (x_i^r y_i^s)_(0<=r,s<t) $
is nonzero with probability $1-o(1)$, even after prescribing the first two distinct marks. Their two rows are independent. At any remaining step a nonzero annihilating functional gives a polynomial of degree at most $2t$, so the probability of failing to raise the rank is at most $M^(1-gamma)/(N-m)$. The union bound suffices.
#pagebreak()
= 13. Common denominator primes
Write $x_i=a_i/b_i$ in lowest terms, $b_i>0$. We first change the ordinates by a single common factor to reduce conflicts between their denominators. This change keeps every line incidence, nonzero evaluation determinant from §12 and the avoidance statement there.

Fix $J>b_0+10$. Call a rational prime frequent if it divides at least $M/U^J$ ordinate denominators in lowest terms. Multiply all ordinates by the product of the frequent primes, each raised to its maximum denominator exponent. The sum of log denominators before this operation is $O(M U^(b_0))$. Hence the number of frequent primes is $O(U^(J+b_0))$ and the log of the multiplier is $O(U^(J+2b_0))$.

Write the new ordinates $z_i$ and put
$ Y_i=b_i z_i, quad B_i=(a_i,Y_i,b_i). $
The denominators of $Y_i$ can only divide the old ones. The ordered pairs of marks having any common prime in those denominators number
$ O(M^2 U^(b_0-J))=o(M^2/U). #eqn(12) $
Indeed each remaining prime occurs fewer than $M/U^J$ times, and the sum of all occurrence counts is $O(M U^(b_0))$.

For each $B_i$ clear its denominator to get a primitive integer vector $V_i$. It is already primitive after this clearing since $a_i,b_i$ are coprime. Its log maximum size is at most $U^(b_1)$ for a fixed $b_1>b_0$. These vectors give the same projective points as the marks of the rescaled drawing.

#boxnote[
The frequent-prime step uses one global multiplier, regardless of its numerical size. Its bit length has polynomial cost in $U$. This makes it possible to choose the sampling parameter after clearing denominators.
]
#pagebreak()
= 14. Removing large congruences
Take $b_2>b_1+10$, put $t=ceil(U^(b_2))$ and $m=t^2$. Choose a fixed $A>4 b_2+20$ in (4), so $Y=U^A$. Call a pair linked if $V_i,V_j$ represent the same projective point modulo some $p>Y$.

#lemma(11,[Large primes])[
The number of linked pairs is $o(M^2/U)$.
]
#labelt[Proof.] Discard pairs of (12) in this count. At a linking prime outside those pairs, both $Y_i,Y_j$ are integral locally. Indeed if just one has a denominator divisible by $p$, its cleared vector reduces to $[0:1:0]$, unlike the other. Thus
$ p divides [ (a_i,b_i),(a_j,b_j) ]. $
For a given nonvertical residue point in this sense, its entire class has size $O(1+M/p)$ by Lemma 7, since the first and third entries give the same projective coordinate.

Use the $m$-row sample of §12 and homogenize its monomials to degree $w=2t-2$, evaluating the homogeneous rows on the $V_i$. Nonsingularity is unchanged by the row and column scalings. Each entry is an integer of log size at most $w U^(b_1)$, so a nonzero determinant has log absolute value at most
$ log(m!)+m w U^(b_1). #eqn(13) $

Assign one linking prime to each remaining linked pair. Conditional on the inclusion of that pair, the probability of selecting any additional mark from its residue class is
$ O(m (1+M/Y)/(N-m))=o(1). $
The determinant is also nonsingular with conditional probability $1-o(1)$. Call the pair witnessed in the sample if both good conditions hold and both marks are selected.
#pagebreak()
== Several pairs at one prime
At any given prime, the witnessed unordered pairs assigned to it lie in distinct residue classes and hence are disjoint. For each such pair subtract a suitable multiple of one homogeneous evaluation row from the other. This gives one distinct row divisible by the prime for each pair, because the two representative vectors are proportional modulo that prime and the monomials have common degree.

Thus the total number of witnessed unordered pairs is at most (13) divided by $log 2$, also when the determinant vanishes since then no pair is witnessed. Each assigned pair has probability at least $m^2/(4N^2)$ of being witnessed for large $H$. Comparing expectations, there are at most
$ O(M^2 (log(m)/m+ U^(b_1)/t))=o(M^2/U) $
assigned pairs. Together with (12) this proves Lemma 11. #ending

== What remains
Remove all records containing a linked pair. There is at most one per pair. For a surviving record $i,j,l$ put
$ D_(i j)=[(a_i,b_i),(a_j,b_j)], quad
 c_i=D_(j l), quad c_j=D_(l i), quad c_l=D_(i j). $
The three nonzero integer coefficients satisfy
$ c_i B_i + c_j B_j + c_l B_l=0. #eqn(14) $
Write $V_i=e_i B_i$ with $e_i$ the denominator of $Y_i$. At every prime $p>Y$,
$ v_(p) (c_i/c_j)=v_(p) (e_i)-v_(p) (e_j). #eqn(15) $
Indeed the coefficients $c_i/e_i$ on the primitive vectors must all have the same valuation. If only one attained the minimum, reduction after dividing by that power of $p$ would make a primitive vector zero. If exactly two attained it, those two vectors would be proportional modulo $p$, contrary to the deletion.
#pagebreak()
= 15. Small divisors and short walks
Here $alpha=1/8$, so $Q=exp(b L^(1/4))$. We will choose $b$ sufficiently small in §16. For $h<=H$ the number of ordered pairs of distinct primitive fraction vectors of height at most $H$ with determinant divisible by $h$ is $O(M^2/h)$. For fixed first vector $v$, the possible second vectors are multiples of $v$ modulo $h$, since $v$ extends to a unimodular basis. Their pairwise determinants are therefore multiples of $h$. Apply Lemma 7.

Use Lemma 3 with $D=1$ on the absolute determinant of two fraction vectors, counting only nonzero values and assigning value zero to invalid pairs in the full box $[-H,H] times [1,H]$ of each vector. The bound just proved verifies (5). For suitably small $a$, at most $O(M^2/U^4)$ pairs have $Y$-part exceeding $Q$. Remove all the corresponding records. We still have at least $c_2 M^2/U$ records for some $c_2>0$.

== A radius-two selection
Make a graph on the $N$ marks joining the three pairs of each remaining record. Let $d_i$ count records with first mark $i$. There are at least $2d_i$ graph neighbors of $i$, since no pair occurs twice. Counting over roots $o$ the records whose first mark is adjacent to $o$ gives at least
$ 2 sum_i d_i^2 >= 2(c_2 M^2/U)^2/N. $
Some root therefore has at least $c_3 M^2/U^2$ such records, with $c_3>0$ fixed. Every mark of every selected record is at distance at most two from this root. For each of these marks choose a path of length at most two to the root, using the whole remaining graph.

For every oriented edge $i j$ put $r_(i j)=c_i/c_j$ using the unique record giving the edge. For each selected vertex let $gamma_i$ be the product of these ratios on its path to the root.
#pagebreak()
= 16. Cancellation and the energy estimate
In (14) replace $B_i$ by $P_i=gamma_i B_i$, adjusting the coefficients by division. The corresponding quotient at $i,j$ is
$ r_(i j) gamma_j/gamma_i. #eqn(16) $
This product follows a closed walk of length at most five. By (15) the valuation of (16) vanishes at every $p>Y$. At primes up to $Y$ each edge contributes a quotient of two integers whose $Y$-parts are at most $Q$. Thus the reduced numerator and denominator of (16) have absolute value at most $Q^5$.

There are at most $2 Q^10$ possible ratios, including signs. Normalizing the last coefficient to one, we have at most $4 Q^20$ ordered pairs of coefficients for all selected relations.

Project the $P_i$ to the real plane by a generic linear map. Distinct representatives have distinct images. Any originally noncollinear triple gives three linearly independent representatives, so their two differences are independent. Avoid the finitely many polynomial conditions collapsing such pairs or making such triples collinear. The resulting set $W$ of $m_0$ points keeps the line cap and every selected linear relation.

#boxnote[
The projection here is a linear map on the scaled three-dimensional representatives. This is separate from the initial chart of Theorem 1.
]

For a finite set $W$ in the plane with cap $k$ use the energy bound
$ E(W) <= m_0^3 exp(-c_k (log m_0)^(1/4)) #eqn(17) $
for $m_0$ large. Here $E$ counts ordered solutions of $x-y=x'-y'$. This estimate is proved in §8 of _Arithmetic height in the inverse orchard problem_ using #web(fei)[Fei, Corollary 1.9]. Since at least $c_3 M^2/U^2$ selected records remain, $m_0^2>=c_3 M^2/U^2$ by simplicity. In particular $log m_0>=L$ for large $H$.
#pagebreak()
== Completing the proof
For fixed nonzero scalars $u,v$ the number of triples of points of $W$ satisfying $u x+v y+z=0$ is at most $sqrt(m_0 E(W))$. Indeed apply Cauchy–Schwarz over $z$ and then to the two difference counts, since a common $z$ gives $y-y'=-(u/v)(x-x')$.

Multiplying by the number of possibilities for the coefficient pair gives
$ c_3 M^2/U^2 <= 4 Q^20 m_0^2 exp(-c_k/2 L^(1/4)). $
Use $m_0=O_(k) (M)$. Take $b>0$ with $20b<c_k/4$ and $b<1/4$, then take $a$ small enough in Lemma 3. Since $log U=o(L^(1/4))$, this is impossible for large $H$. This proves Theorem 1 also in degree one. #ending

== A version using the elementary energy proof
The #wiki("6ecad115edbe537b397b")[checked energy estimate] in #lean("AlmostPeriods.lean") gives exponent $1/5$ in place of $1/4$ in (17). Substituting $alpha=1/10$ throughout the degree-one argument then yields
$ O_(k) (n H^2 exp(-c'_k L^(1/10) sqrt(log L))). $
This variant uses the elementary additive estimate in §§5–7 of the companion on height. The geometric and arithmetic parts here remain written proofs.

#boxnote[
The rational case allows all heights up to $H$ at once. There is no common denominator assumption, nor any requirement that the second coordinates be algebraic or lie in a bounded interval.
]
#pagebreak()
= 17. Sources and dependencies
#labelt[Question.] B. Green, #web(green)[_100 open problems_], Problem 69. We follow the #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures version]. A projection condition is still imposed in this note.

#labelt[Arithmetic.] W. M. Schmidt, #web(schl)[_Number fields of given degree and bounded discriminant_], Astérisque 228 (1995), equation (1.1), for the polynomial count of fields used in §6. For height and product formula conventions see #web("https://swc-math.github.io/aws/2024/2024SilvermanNotes.pdf#page=13")[J. H. Silverman, Arizona Winter School, §4].

#labelt[Energy.] The exponent $1/4$ in (17) uses #web(fei)[Yumou Fei, _Improved Almost-Periodicity Bounds and the Bogolyubov–Ruzsa Lemma_], Corollary 1.9, through §8 of the companion on height. The variant with the elementary energy argument uses no such improvement.

#labelt[Geometry.] The rational case uses the fixed-dimensional counting facts in #two and the power saving in #marknote. The quantitative reduction to short supports, the discriminant argument and the treatment of the valuation sums are related to §§5–8, 15–17 and 18–23 of #boxes. In the present argument the paths through a single root have bounded length even when the density decreases.

#labelt[Verification status.] Theorem 1 is a written proof. Its rational projection hypothesis concerns only one coordinate. The earlier #lean("FifthRoot.lean") theorem treats bounded homogeneous coordinates of all three entries together.
