#set document(title:"Many positive representations by a Markoff cubic",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("185a80")
#let accent2=rgb("a24614")
#let soft=rgb("f0f6f9")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:12.45pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.75em,spacing:0.94em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[ANALYTIC NUMBER THEORY #h(1fr) #text(fill:accent)[POSITIVE REPRESENTATIONS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
 footer:context {line(length:100%,stroke:0.45pt+slate);v(4pt);set text(font:sans,size:8.5pt,fill:muted);[AI-GENERATED RESEARCH  ·  \@nikcron  ·  #sys.inputs.agent  ·  #sys.inputs.model #h(7pt) · #h(7pt) OEIS A352356 #h(1fr) #counter(page).display("1")]})
#show heading.where(level:1):it=>block(above:0.9em,below:0.55em,sticky:true,text(font:sans,size:18pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2):it=>block(above:0.78em,below:0.4em,sticky:true,text(font:sans,size:13.3pt,weight:"bold",fill:accent,it.body))
#show math.equation.where(block:true):set block(above:0.63em,below:0.63em)
#let labelt(s)=text(font:sans,weight:"bold",fill:accent,s)
#let tag(s)=text(font:sans,weight:"bold",fill:accent2,size:8.7pt,tracking:0.6pt,s)
#let boxnote(body)=block(fill:soft,stroke:(left:2.1pt+accent),inset:(x:11pt,y:9pt),width:100%,breakable:false,body)
#let lean(s)=text(font:"DejaVu Sans Mono",size:8.65pt,fill:muted,s)
#let mapref(s)=block(above:0.85em,below:0.65em,[#tag[LEAN] #h(3pt) #lean(s)])
#let web(url,body)=link(url,text(fill:accent,body))
#let wiki(key,body)=web("https://wiki.lefttosolve.com/api/lemmas/"+key,body)
#let mw="https://arxiv.org/abs/2408.06846v1"
#let gs="https://arxiv.org/abs/1706.06712"
#let oeis="https://oeis.org/A352356"
#let sun="https://mathoverflow.net/questions/418058/"
#let setof(x)=math.lr([#math.brace.l #x #math.brace.r])
#let avg=math.op("𝔼")
#let thm(body)=block(above:1em,below:1em,inset:(left:10pt,right:6pt,y:1pt),stroke:(left:1.55pt+accent),body)
#let ending=[$quad square.stroked$]

#v(8pt)
#tag[RESEARCH NOTE  ·  NUMBER THEORY]
#v(9pt)
#text(size:29.5pt,weight:"bold",font:"Libertinus Serif")[Many positive representations \ by a Markoff cubic]
#v(3pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(8pt)
#boxnote[
Zhi-Wei Sun asks if, for every $n >= 0$, the equation
$ 2x^2 + 5y^2 + 9z^2 + x y z = 12n + 5 $
has a solution in nonnegative integers. This note proves that almost every index has many solutions with all three coordinates positive. It also gives an exact test for solutions on the coordinate planes, verifies smooth congruence solutions for every index, and corrects a separate conjecture about uniqueness.
]

== The quantitative result
Let $a_+(n)$ count the positive ordered triples and write $a(n)$ for the count allowing zero coordinates, as in #web(oeis)[OEIS A352356]. Put $L=log N$ and $l=log log N$ for large $N$. With an absolute constant $c>0$ we obtain
$ \# setof(N < n <= 2 N : a_+(n) < c L^2 / l^(5/2)) lt.double (N l^5) / L^2 . $
Thus the conjecture holds outside a set of density zero. The same bound on the number of exceptions holds for the whole interval $[1,N]$, with a change of constant. The argument does not exclude an infinite sparse exceptional set.

== Three kinds of evidence
#labelt[Analysis.] Sections 1–8 prove the bound for a family of cubics. The main external input is #web(mw)[Victor Y. Wang's Theorem A.1] on quaternary forms. This part is a mathematical proof on paper, without a Lean formalization.

#labelt[Exact arithmetic.] Sections 9–10 treat the local and boundary questions. The supplied Lean proofs also certify that $a(874830) = 1$. Its unique triple is $(1237,9,481)$. The index is missing from the proposed list in the OEIS comments.

#labelt[Enumeration.] Section 11 describes a separate computation through $n=10^9$. All counts there are positive and exactly ten equal one. No finite search is used in the proof of the density theorem.
#pagebreak()
= 1. A family of cubic polynomials
Fix positive integers $A,B,C,D$. Throughout the analytic argument put
$ F(x,y,z) = A x^2 + B y^2 + C z^2 + D x y z, $
and let $r(m)$ count the solutions of $F=m$ in positive integers. A level $m$ is *smoothly admissible* here if for each prime dividing $6 A B C D$ there is a solution modulo that prime with at least one partial derivative nonzero. This is a fixed finite set of tests. For any other prime, Section 2 gives a smooth point on every level.

Let $j$ be the number of squares in the list $A B, A C, B C$, counted with multiplicity, and put $b=(5+j)/2$. Thus $b$ is $5/2$, $3$, or $4$.

#thm[
#labelt[Theorem 1.] For all sufficiently large $T$ there are, among the smoothly admissible integers $m in [T,2T]$, at most
$ O(T (log log T)^(2 b) / (log T)^2) $
for which
$ r(m) < c (log T)^2 / (log log T)^b . $
Here $c>0$ and all implied constants may depend on the four coefficients. The same conclusion holds counting only triples with $z<y<x$.
]

For Sun's coefficients $2,5,9,1$ there is no square among $10,18,45$. Section 9 verifies smooth admissibility for $m=12n+5$. Applying the theorem to a bounded number of dyadic intervals gives the assertion on the opening page. Summing dyadically down to $sqrt(N)$ and bounding the rest by $sqrt(N)$ gives its initial-interval version.

== Relation to the classical Markoff surface
#web(gs)[Ghosh and Sarnak] initiated the almost-all approach to $x^2+y^2+z^2-x y z=m$. #web(mw)[Mishra, with an appendix by Wang], obtained the stronger logarithmic estimate for the exceptional set in that family. The sign of $z$ switches the conventions when arbitrary integer points are allowed. Coefficients and positivity matter for the problem here.

We follow their variance strategy. Two features simplify the application. We use separated positive ranges to count collisions within one slice by a divisor estimate. We also pass from an additive approximation to a short product by a direct mean-square comparison. The loss from the small primes is expressed in terms of the square classes of the coefficients.

#pagebreak()
= 2. Counting smooth residues
Call a prime *good* if $p$ does not divide $6 A B C D$. Write $chi$ for the quadratic character modulo such a prime, with $chi(0)=0$. Given a fixed $z$ and level $m$ put
$ Delta_z = D^2 z^2-4 A B , quad R=D^2 m-4 A B C. $
Completing the square makes the equation on this slice
$ (2A x + D z y)^2 = Delta_z y^2 + 4A(m-C z^2). $

#thm[
#labelt[Lemma 2.] The number $N_(p)(m)$ of triples modulo a good prime satisfying $F=m$ is
$ p^2+1+p chi(R) (chi(m)+chi(A)+chi(B)+chi(C)). $
At most five of these triples have all three derivatives zero. In particular every level has a smooth point at every good prime.
]

#labelt[Proof.] For $a b !=0$, the sum of $chi(a y^2 + b)$ over $y$ equals $-chi(a)$. Indeed, after dividing by $a$, factor the difference of two squares. There are $p-1$ ordered factor pairs of a given nonzero element. When $b=0$ the sum is $(p-1)chi(a)$, and when $a=0$ it is $p chi(b)$. Thus the slice count equals
$ p - chi(Delta_z) + p bold(1)_(m=C z^2) chi(Delta_z)
  + p bold(1)_(Delta_z=0) chi(A(m-C z^2)). $
Summing the first two terms gives $p^2+1$. There are $1+chi(C m)$ choices with $m=C z^2$, on which $chi(Delta_z) = chi(C)chi(R)$. There are $1+chi(A B)$ choices with $Delta_z=0$, on which $chi(A(m-C z^2))=chi(A)chi(R)$. The formula follows, including when both conditions hold.

The critical equations are $2A x = -D y z$, $2B y=-D x z$ and $2C z=-D x y$. A zero coordinate forces the origin. Otherwise
$ D^2 z^2=4 A B, quad D^2 y^2=4 A C, quad 2A x=-D y z. $
There are at most four such points. Since $p^2+1-4p>5$ for $p>=5$, a smooth point always remains. #ending

== Lifting
Write $sigma_(p,e)(m)=p^(-2 e) N_(p^e)(m)$, with $N_(p^e)$ defined like $N_p$ at precision $p^e$. Each smooth residue lifts in exactly $p^2$ ways at each successive precision by solving one nontrivial linear equation in the three correction digits. Consequently
$ sigma_(p,e)(m) >= (N_(p)(m)-5) / p^2 $
for good primes and $e>=1$. At each of the finitely many other primes smooth admissibility gives the lower bound $p^(-2)$.
#pagebreak()
= 3. Additive approximations
Let $e_(q)(t) = exp(2 pi i t/q)$, let $sum^*$ denote summation over units and write $avg$ for an average over the indicated finite residue set. The additive coefficients and their short sum are
$ u_(q)(m)=sum_(a "mod" q)^* avg_(bold(x) "mod" q) e_(q)(a(F(bold(x))-m)), quad
 S_(K)(m)=sum_(q<=K) u_(q)(m). $
The vector has three coordinates. Set $u_1=1$. The coefficients are real by pairing opposite frequencies, multiplicative in $q$ by the Chinese remainder theorem and bounded by $q$. Sorting additive characters by exact denominator gives
$ sigma_(p,e)(m)=sum_(i=0)^e u_(p^i)(m). $

== Orthogonal energies
Define $J_q=avg_(m "mod" q) u_(q)(m)^2$. Distinct reduced denominators are orthogonal. More precisely, averaging $u_q u_r$ modulo $q r$ gives zero if $q!=r$ and $J_q$ otherwise. Orthogonality also gives
$ J_q = sum_(a "mod" q)^* abs(avg_(bold(x) "mod" q) e_(q)(a F(bold(x))))^2
       = avg_(bold(x) "mod" q) u_(q)(F(bold(x))) . $
These identities include $q=1$. In particular $J_q$ is nonnegative and multiplicative.

#thm[
#labelt[Lemma 3.] For every good prime and $e>=1$, uniformly in the level,
$ abs(u_(p^e)(m)) lt.double p^(-e/2), quad abs(u_(p)(m)) lt.double p^(-1). $
Moreover $sum_(q>=1) q^(1/4) J_q < infinity$.
]

#labelt[Proof.] Lemma 2 gives the estimate at $e=1$. For the higher powers first observe that the Hessian is invertible modulo $p$ at each critical point. This is immediate at zero. At a nonzero critical point, multiply its rows and columns by $x,y,z$, respectively. The resulting matrix is $D x y z$ times the matrix with diagonal $-1$ and all other entries $1$. Its determinant is $4 (D x y z)^3$.

When $e>=2$ and $a$ is a unit, only the critical classes modulo $p$ contribute to the complete sum for $a F$. Indeed, translating within a class by $p^(e-1)$ times a digit vector inserts the linear character of the gradient. This averages to zero in every noncritical class.

Take an integral representative $bold(v)$ of a critical class. Substitution of $bold(v)+p bold(w)$ replaces $F$ by $F(bold(v))+p^2 G(bold(w))$, where $G$ is integral and reduces to a quadratic with nonsingular Hessian modulo $p$. The normalized sum on this class is therefore $p^(-3)$ times a phase times the normalized sum for $G$ at exponent $e-2$. Each new polynomial has just one critical class modulo $p$, and the substitution preserves the same property. At exponent one a nonsingular ternary quadratic has normalized sum of modulus $p^(-3/2)$, by squaring and summing the linear difference over translations. At exponent zero the normalized sum is one. Induction therefore gives the bound $5 p^(-3e/2)$ before summation over units. Summing trivially gives the assertion.

#pagebreak()
== The exceptional Euler factors
For a fixed bad prime, the required convergence does not need nonsingularity of the gradient. For any prime $p$, let $q=p^e$ and, for $a$ a unit, define
$ V_(q)(a,z)=avg_(x,y "mod" q) e_(q)(a (A x^2+B y^2+D z x y)). $
We shall also need this estimate at good primes in Section 6.

#thm[
#labelt[Lemma 4.] Uniformly in $p,e,z,a$ one has
$ abs(V_(q)(a,z)) lt.double q^(-1) gcd(q,Delta_z)^(1/2), $
with constant one at good primes. The number of roots of $Delta_z$ modulo $p^e$ is bounded independently of $p,e$.
]

#labelt[Proof.] Squaring the modulus and translating one pair of variables by $(u,v)$ leaves only the kernel of the matrix
$ mat(2A,D z; D z,2B) quad ("mod" q). $
The squared modulus is at most the kernel size divided by $q^2$. Eliminating $u$ gives $Delta_z v=0$ modulo $q$. Each such $v$ gives at most $gcd(2A,q)$ choices of $u$. This proves the first assertion.

At good primes the roots are simple, so there are at most two. At any remaining fixed prime the valuation of $4 A B$ is fixed. For $e$ larger than that valuation a solution forces $v_(p)(D z)=v_(p)(4 A B)/2$. Divide out this fixed power of $p$ in the square equation. The resulting unit square congruence has at most two roots at odd primes and at most four at two, with only a bounded number of extra digit choices on undoing the division. The smaller exponents are bounded as well. #ending

#labelt[Completion of Lemma 3.] The mean of $gcd(p^e,Delta_z)^(1/2)$ over $z$ modulo $p^e$ is at most
$ 1 + O(sum_(i=1)^e p^(i/2) p^(-i)) = O(1). $
Thus the complete normalized sum in three variables is $O(q^(-1))$, by averaging Lemma 4 over $z$. This gives $J_(p^e) lt.double p^(-e)$ at every prime. At good primes Lemma 2 improves $J_p$ to $O(p^(-2))$. Hence
$ sum_p sum_(e>=1) p^(e/4) J_(p^e) < infinity $
by comparison at good primes with $sum_p (p^(-7/4)+p^(-3/2))$. The Euler product proves Lemma 3. #ending

#pagebreak()
= 4. A lower bound off a small set
From now on $P=sqrt(T)$, $theta=1/10000$, $K=P^theta$ and $U=(log P)^16$. Integer summation bounds need no rounding notation. Define
$ cal(P)(m)=product_(p<=U) sigma_(p,E_p)(m), quad
 E_p=floor((log U) / (log p)). $

#thm[
#labelt[Lemma 5.] For smoothly admissible $m$ one has
$ cal(P)(m) gt.double (log log P)^(-b). $
Except for $O(P^2 (log log P)^(2 b) / (log P)^4)$ such $m$ in $[P^2,2 P^2]$, the same lower bound holds for $S_(K)(m)$.
]

#labelt[Proof of the product bound.] Lemma 2 and smooth lifting bound each good factor below by $1-b_p/p-4/p^2$, where
$ b_p = 1 + abs(chi(A)+chi(B)+chi(C))
       = 5/2 + (chi(A B)+chi(A C)+chi(B C))/2. $
The equality follows by considering whether all three signs coincide. For any bounded set of primes use the positive lower bounds from smooth lifting.

We record the elementary upper estimates
$ sum_(p<=U) 1/p <= log log U + O(1), quad
 sum_(p<=U) chi_(p)(d)/p <= O_(d)(1) $
for any fixed positive nonsquare $d$, omitting the prime two in the second sum. Here $chi_p$ denotes the symbol at $p$. For completeness, set $s=1+1/(log U)$. Replacing $1/p$ by $p^(-s)$ and extending to all primes costs $O(1)$ in absolute error, by the Chebyshev bound $pi(x) lt.double x/(log x)$ and partial summation. Below $U$ use $1-p^(1-s)<= (s-1)log p$. Above $U$ the integral is bounded by $integral_1^infinity exp(-v) (dif v)/v$ after the substitution $v=(log x) / (log U)$.

Taking logarithms of Euler products now gives the first inequality from $zeta(s) lt.double 1/(s-1)$. For the second, the symbol is a fixed nonprincipal quadratic Dirichlet character in the prime variable away from finitely many primes, by reciprocity. Its series is bounded for $s>1$ near one by periodic cancellation, and its Euler product is positive there. Only an upper estimate for its logarithm is needed.

For a square $d$ the first inequality applies. Thus $sum_(p<=U,"good") b_p/p <= b log log U + O(1)$. Taking logarithms of the positive lower bounds for the large primes gives $cal(P)(m) gt.double (log U)^(-b)$, as claimed.
#pagebreak()
== From the product to the short sum
Put $Q=product_(p<=U) p^(E_p)$. The product expands exactly as $sum_(q divides Q) u_(q)(m)$. We first show that truncating this expansion at $q<=K$ has uniformly negligible cost, despite the size of $Q$.

Take $eta=1/(log U)$. For $1<=e<=E_p$ one has $p^(e eta)<=exp(1)$. At good primes Lemma 3 implies
$ sum_(e=1)^(E_p) p^(e eta) abs(u_(p^e)(m)) lt.double 1/p . $
Use the sharper bound for $e=1$ and the geometric sum starting at $e=2$. At the finitely many bad primes the trivial bound gives $O(U)$ per sum. Thus for some fixed $c_1$,
$ sum_(q divides Q, q>K) abs(u_(q)(m))
  <= K^(-eta) product_(p<=U) (1+sum_(e=1)^(E_p) p^(e eta) abs(u_(p^e)(m)))
  lt.double K^(-eta) U^(c_1). $
This is smaller than every fixed negative power of $log P$ as $P$ tends to infinity.

The part of $S_K$ absent from the truncated product is the sum $D_(K)(m)$ over $q<=K$ which do not divide $Q$. Every such $q$ exceeds $U$. For any pair $q,r<=K$, the average of $u_q u_r$ over a complete period $q r$ is $bold(1)_(q=r) J_q$. Discarding an incomplete period in an interval gives error $O(q^2 r^2)$ in the sum, since $abs(u_q u_r)<=q r$. By Lemma 3,
$ sum_(P^2<=m<=2 P^2) abs(D_(K)(m))^2
  lt.double P^2 sum_(q>U) J_q+K^6
  lt.double P^2 U^(-1/4)+K^6 . $
A level with $abs(D_(K)(m))$ smaller than half the uniform lower bound for $cal(P)(m)$ satisfies the desired assertion for large $P$. The number of other levels is at most the last display times $O((log log P)^(2 b))$. This proves Lemma 5. #ending

#boxnote[
#labelt[Why two truncations?] The product supplies a uniform pointwise lower bound. The additive approximation has small periods for the variance calculation. Removing the large denominators first avoids any need to average over a period as large as $Q$.
]

#pagebreak()
= 5. Counting positive points in slices
Fix smooth functions $w,v$ with values in $[0,1]$, compactly supported in $(1/4,3)$ and $(1,3/2)$ respectively. Take $w=1$ on $[1/2,2]$ and $v$ nonzero. Consider integer $z$ and dyadic scales $Y$ in
$ cal(Z)=[P^(8 theta),P^(10 theta)], quad
 cal(Y)=setof(2^k : P^(1-7 theta)<=2^k<=P^(1-6 theta)). $
Define $X=X_(z,Y)=P^2/(D z Y)$, and
$ W_(z,Y)(x,y)=w(x/X) v(y/Y), quad
 R(m)=sum_(z,Y) sum_(F(x,y,z)=m) W_(z,Y)(x,y). $
Here and below sums over slices range over $cal(Z) inter ZZ$ and $cal(Y)$, and the unrestricted $x,y$ sums are over integers. Since
$ P^(1-4 theta)/D <= X <= P^(1-theta)/D, $
we have $0<z<y<x$ on all supports for large $P$. Distinct dyadic $Y$ have disjoint $y$ supports, so $R(m)$ is bounded by the count in Theorem 1.

== Real density of one box
With $s=x/X$, $t=y/Y$, the scaled expression $G(s,t)=F(X s,Y t,z)/P^2$ satisfies
$ G(s,t)=s t+ (A X^2 s^2+B Y^2 t^2+C z^2)/P^2 =s t + O(P^(-2 theta)) $
on a fixed bounded neighborhood of the supports, with the same error in any fixed number of derivatives. The derivative in $s$ is bounded below there, taking the neighborhood small. Let $h_(z,Y)$ be the density of $G$ against $w(s)v(t) dif s dif t$. Then
$ h_(z,Y)(u)=h(u)+O(P^(-2 theta)), quad
 h(u)=integral w(u/t) v(t) (dif t)/t . $
Indeed for fixed $t$ one changes variables from $s$ to $G$. On the image of the support the inverse is $u/t+O(P^(-2 theta))$, and its derivative is $1/t+O(P^(-2 theta))$. Extending the smooth weight by zero gives the stated uniform estimate, including at the support boundaries.

The densities have support in a fixed compact interval, and $h$ is smooth and bounded below by a positive constant on $[1,2]$. Thus
$ I=integral_RR h(u)^2 dif u >0. $
The density in the original level variable $m$ for the continuous box is $h_(z,Y)(m/P^2)/(D z)$, since $X Y/P^2=1/(D z)$.
#pagebreak()
== The variance we will prove
Write
$ H=sum_(z in cal(Z)) 1/z, quad J=\# cal(Y), quad L=J H/D. $
We have $H asymp J asymp log P$ and $L asymp (log P)^2$. From here on, $z in cal(Z)$ in a sum always means integral $z$. The variance estimate is
$ sum_(m in ZZ) (R(m)-L h(m/P^2) S_(K)(m))^2 = P^2 L I_0 + O(P^(2-delta)) .  #h(12pt) "(1)" $
We define $I_0$ just below and take $delta=theta/10$. Smooth admissibility will enter only after we have bounded this variance.

== Equal slices in the second moment
Expand $sum_m R(m)^2$ into pairs of boxes indexed by $(z,Y)$ and $(z',Y')$. First take $z=z'$. If $y=y'$ then $x=x'$ because $F$ increases strictly with $x>0$. Disjoint support forces $Y=Y'$. Set $I_0=(integral w(s)^2 dif s)(integral v(t)^2 dif t)>0$. Comparing sums with integrals separately in $x$ and $y$, this contribution is
$ sum_(z,Y) (X Y I_0+O(X+Y+1)) = P^2 L I_0 + O(P^(1+10 theta) J). $

For $y!=y'$, completing the square gives
$ (2A x+D z y)^2-(2A x'+D z y')^2= Delta_z (y^2-y'^2). $
The right hand side is nonzero for large $P$ and of size at most a fixed power of $P$. For given $z,y,y'$ each pair of integer factors determines at most one pair $x,x'$. The elementary divisor bound gives $O_(epsilon)(P^epsilon)$ choices for any fixed $epsilon>0$. Summing the two $y$ coordinates and then $z$ bounds this contribution by
$ O_(epsilon)(P^(10 theta) P^(2-12 theta) P^epsilon)
    = O_(epsilon)(P^(2-2 theta+epsilon)). $
We use here that a given $y$ belongs to at most one box for fixed $z$. The divisor estimate follows, for example, by bounding $k+1$ by $p^(k epsilon)$ at sufficiently large primes and absorbing the finitely many others into the constant, with the exponent adjusted to the range.

#boxnote[
#labelt[The role of the ranges.] The total expected mass is of order $P^2 (log P)^2$, while the pairs with the same $z$ but different $y$ contribute a power less than $P^2$. The remaining pairs have $z!=z'$ and hence a nonzero right side in a quaternary quadratic equation.
]

#pagebreak()
= 6. The slice singular series
For fixed $z,z'$ put $k=C(z'^2-z^2)$. With $V_q$ as in Lemma 4 extended to all $q$, set
$ B_(q)(z,z')=sum_(a "mod" q)^* e_(q)(-a k) V_(q)(a,z) overline(V_(q)(a,z')). $
The phases in this definition come from the two constant terms. The function is real and multiplicative in $q$, as is seen by replacing $a/q$ by reduced fractions from the Chinese remainder theorem. Trivially $abs(B_q)<=q$, also when $z=z'$. By the definition of $J_q$ we have
$ avg_(z,z' "mod" q) B_(q)(z,z') = J_q . #h(12pt) "(2)" $

#thm[
#labelt[Lemma 6.] Suppose $z,z' in cal(Z)$ and $z!=z'$. Put $g=gcd(Delta_z,Delta_(z'))$. For every $epsilon>0$,
$ sum_(q>=1) q^(1/4) abs(B_(q)(z,z')) lt.double_epsilon P^epsilon g^(1/4). $
In particular $frak(S)(z,z')=sum_(q>=1) B_(q)(z,z')$ converges absolutely.
]

#labelt[Proof.] For a prime $p$, put $h_p=v_(p)(g)$. For $e>=1$, Lemma 4 gives
$ abs(B_(p^e)) lt.double p^(-e+(min(e,v_(p)(Delta_z))+min(e,v_(p)(Delta_(z'))))/2)
    <= p^(-max(e-h_p,0)/2). $
The implied constant in the first inequality is one at good primes. Summing after multiplication by $p^(e/4)$, the full factor starting at $e=0$ is $O(p^(h_p/4))$, with a uniform constant.

This bound is enough for primes dividing $6 A B C D k Delta_z Delta_(z')$, a nonzero integer of polynomial size in $P$. The product of its constant factors is $O_(epsilon)(P^epsilon)$, since for any fixed $c>=1$, $c^(omega(n)) lt.double_epsilon abs(n)^epsilon$ for nonzero $n$, with $omega$ the number of distinct prime factors.

At every other prime, both binary forms diagonalize with unit diagonal entries. Their normalized complete sums modulo $p^e$ are independent of the unit $a$ and have modulus $p^(-e)$. Indeed for the unnormalized one-variable quadratic sum with unit coefficient $d$, translation by $p^(e-1)$ times a digit gives the recursion $G_(e)(d)=p G_(e-2)(d)$ for $e>=2$. At $e=1$ the multiplier from changing $d$ to $a d$ is $chi(a)$, and the two multipliers cancel.
#pagebreak()
Summing the remaining phase over $a$ therefore contributes the Ramanujan sum at $k$, up to a constant factor of modulus $p^(-2 e)$. Since $p$ does not divide $k$, this Ramanujan sum is $-1$ for $e=1$ and zero otherwise. The factors at these primes are $1+p^(-7/4)$, whose product converges. This proves Lemma 6. #ending

== Averaging the tail
For nonnegative expressions $f(z,z')$ use the weighted sum
$ cal(A)(f)=sum_(z,z' in cal(Z), z!=z') (f(z,z'))/(z z'). $
We claim $cal(A)(g^(1/4)) lt.double_epsilon P^epsilon$. Split into dyadic blocks $z asymp Z$ and $z' asymp Z'$ and take $Z<=Z'$ by symmetry. For fixed $z$, bound the fourth root of the gcd by the sum of fourth roots of its divisors. Lemma 4 and the Chinese remainder theorem give at most $c^(omega(d))$ roots of $Delta_(z')=0$ modulo $d$ for a fixed $c$. Hence
$ 1/(Z') sum_(z' asymp Z') g^(1/4)
 <= O(1) sum_(d divides Delta_z) d^(1/4) c^(omega(d)) (1/d+1/(Z'))
 lt.double_epsilon P^epsilon (1+Z^(1/2)/(Z')). $
For this upper bound we may include the diagonal. We used $abs(Delta_z) lt.double Z^2$ and the divisor bound. Since $Z<=Z'$, summing the weighted blocks proves the claim upon adjusting $epsilon$.

Consequently
$ cal(A)(abs(frak(S))) lt.double_epsilon P^epsilon, quad
 cal(A)(sum_(q>K) abs(B_q)) lt.double_epsilon K^(-1/4) P^epsilon . #h(7pt) "(3)" $

== Averaging small denominators
For a function $f$ of period $q$, bounded by $M$, summation by parts gives
$ sum_(z in cal(Z)) f(z)/z = H avg_(z "mod" q) f(z) + O(M q P^(-8 theta)). $
Indeed the partial sums after subtracting the mean are bounded by $2 M q$. Apply this in each variable to $B_q$ with $M=q$. The omitted diagonal costs $O(q P^(-8 theta))$. By (2) and (3), writing $J(K)=sum_(q<=K) J_q$,
$ cal(A)(frak(S))=H^2 J(K)+ O(H K^3 P^(-8 theta)+K^(-1/4) P^epsilon). #h(5pt) "(4)" $
The same notation for $cal(A)$ now means the finite weighted sum of signed values. The error saves a power of $P$ for sufficiently small $epsilon$.

#pagebreak()
= 7. Counting the unequal slices
Let $z!=z'$ and fix the scales $Y,Y'$, with corresponding $X,X'$. The relevant form in the variables $x,y,x',y'$ is
$ f=A x^2+B y^2+D z x y -(A x'^2+B y'^2 + D z' x' y'). $
We need the sum of $W_(z,Y)(x,y) W_(z',Y')(x',y')$ on the level $f=k$ with $k=C(z'^2-z^2)!=0$.

== The external input and its parameters
We use #web(mw)[Wang, Appendix A, Theorem A.1, pp. 22–23] in Mishra's paper. For a fixed smooth weight supported on a compact annulus in four dimensions, with the four arguments scaled by $lambda_i/P$, the weighted count on a nonzero integral level of a nonsingular integer-valued quadratic form is the real density times the singular series plus an error. For a symmetric matrix $M$ with integral diagonal and doubled off-diagonal entries integral, put $H_0=1+max_(i,j) abs(M_(i j))$. In this notation the error bound we use is
$ O_(epsilon)(P^(3/2+epsilon)
  ( (H_0^(32+3/4+epsilon) (product_i lambda_i)^15)/abs(det M)^8
  +H_0^(11/4+epsilon) (max_i lambda_i)^4 )). $
The implied constant also depends on the fixed weight. The singular series uses the sum over primitive frequencies of the four-variable normalized complete sum. With our choices it is exactly $frak(S)(z,z')$.

Here the weight is the fixed product $w times v times w times v$ in separate arguments. Its support is bounded away from zero and infinity. Take
$ lambda=(P/X,P/Y,P/X',P/Y'). $
The two binary blocks in $M$ have determinants $-Delta_z/4$ and $-Delta_(z')/4$. Thus $abs(det M)=abs(Delta_z Delta_(z'))/16$ is bounded below for all large $P$. The level is nonzero and
$ H_0 lt.double P^(10 theta), quad product_i lambda_i=D^2 z z' <= D^2 P^(20 theta),
  quad max_i lambda_i lt.double P^(7 theta). $
Using $epsilon=1/100$ in this external estimate gives error at most $O(P^(1.51+628 theta))$ per pair. There are $O(P^(20 theta) J^2)$ ordered pairs of boxes. Since $theta=1/10000$, the total error is $O(P^(8/5))$.
#pagebreak()
== The real factor
The real density in Wang's normalization is the limit as $rho arrow.r 0^+$ of the weighted volume of $abs(f-k)<=rho$ divided by $2 rho$. Equivalently it is the density at zero of the difference of the two continuous levels $F(x,y,z)$ and $F(x',y',z')$. Applying the real density calculation in Section 5 to the two factors gives
$ sigma_infinity
  = P^2/(D^2 z z') integral_RR h_(z,Y)(u) h_(z',Y')(u) dif u
  = P^2/(D^2 z z') (I+O(P^(-2 theta))). $
In particular the coefficient independent of the slices is exactly the same $I$ as in Section 5. This identity is important for the cancellation in the variance.

== Summing the main terms
By (3), the errors from replacing both real densities by $h$ total
$ O_(epsilon)(P^(2-2 theta+epsilon) J^2). $
The remaining main terms from unequal slices sum to
$ (P^2 J^2 I)/D^2 cal(A)(frak(S))
   = P^2 L^2 I J(K)+O(P^(2-delta)), $
by (4). Here and below $delta>0$ may shrink. For instance, take $epsilon=theta/16$ in the divisor and series estimates and $delta=theta/10$. The terms with $K^(-1/4) P^epsilon$ save $3 theta/16$ before logarithms. We use a different $epsilon$ in Wang's theorem, as specified above.

Combining this calculation with the equal-slice estimate in Section 5 gives
$ sum_(m in ZZ) R(m)^2=P^2 L^2 I J(K)+P^2 L I_0+O(P^(2-delta)). #h(14pt) "(5)" $

#boxnote[
#labelt[Where the logarithmic loss enters.] After subtracting the approximation, the leading term in the variance comes entirely from pairing each point with itself. Summing the squares of the individual weights gives $P^2 L I_0$ up to an error saving a power of $P$. Relative to the main scale $P^2 L^2$, this costs $1/L$, which is of order $1/(log P)^2$.
]

#pagebreak()
= 8. Closing the variance estimate
Put $A_(K)(m)=L h(m/P^2) S_(K)(m)$. We now evaluate the other two sums in the expansion of (1). All errors here save a power of $P$.

== The square of the approximation
Break the sum into pairs $q,r<=K$. As in Section 4, the period is $q r$ and the mean is $bold(1)_(q=r) J_q$. Multiplication by $h(m/P^2)^2$ preserves the $O(q^2 r^2)$ discrepancy bound by summation by parts, because the total variation of the rescaled weight is bounded. The integral of the weight in the level variable is $P^2 I$, with sum-integral error $O(1)$. Consequently
$ sum_m A_(K)(m)^2=P^2 L^2 I J(K)+O(L^2 K^6). #h(10pt) "(6)" $

== The mixed term
For fixed $q,z$ write
$ a_(q)(z)=avg_(x,y "mod" q) u_(q)(F(x,y,z)). $
It is periodic in $z$ with modulus $q$, bounded by $q$, and its mean over $z$ is $J_q$ by Section 3.

For one box, sum first by residue classes in $x,y$. The function on the rescaled variables is $w(s)v(t) h(G(s,t))$. It has uniformly bounded first derivatives, with support inside a fixed compact set. In any residue pair the mesh is $q/X$ by $q/Y$. The sum equals $X Y/q^2$ times the continuous integral with error $O((X+Y)/q+1)$. This follows by comparing each mesh rectangle with its corner value, using the derivative bound on a fixed enlargement of the support. Thus
$ sum_(x,y) W_(z,Y)(x,y) h(F(x,y,z)/P^2) u_(q)(F(x,y,z)) $
$ = X Y a_(q)(z) (I+O(P^(-2 theta))) + O(P q^2+q^3). $
For the integral we used $integral h h_(z,Y)=I+O(P^(-2 theta))$. For the discretization error we summed over the $q^2$ residue pairs and used $abs(u_q)<=q$.

In the error from the real integral we need the saving to survive summation over $q<=K$. Bounding $a_q$ trivially would spend $K^2=P^(2 theta)$, exhausting it. We record an extra bound next.
#pagebreak()
== Controlling the mixed real error
Cauchy–Schwarz over the primitive frequencies yields
$ abs(a_(q)(z))
  <= J_q^(1/2) (sum_(a "mod" q)^* abs(V_(q)(a,z))^2)^(1/2)
  <= (q J_q)^(1/2) . $
Here the first factor is exactly the square root of the energy in Section 3. In particular
$ sum_(q<=K) abs(a_(q)(z))
  <= (sum_q J_q)^(1/2) (sum_(q<=K) q)^(1/2) lt.double K . $
The real error summed over boxes and denominators, including the factor $L$ in $A_K$, is therefore $O(P^(2-2 theta) L^2 K)$. This saves a power of $P$. The discretization errors total $O(L J P^(10 theta) (P K^3+K^4))$.

For the main terms use the weighted period estimate from Section 6 to replace $sum_z a_(q)(z)/z$ by $H J_q$ with error $O(q^2 P^(-8 theta))$. As $X Y=P^2/(D z)$, the resulting error is $O(P^(2-8 theta) L J K^3)$. We conclude that
$ sum_m R(m) A_(K)(m)=P^2 L^2 I J(K)+O(P^(2-delta)). #h(10pt) "(7)" $

== End of the proof
Equations (5)–(7) imply (1) upon expanding the square. For $m in [P^2,2 P^2]$, the function $h(m/P^2)$ is bounded below. Outside the exceptional set in Lemma 5, every smoothly admissible level therefore has
$ A_(K)(m) gt.double L/(log log P)^b. $
If $R(m)$ is below half this lower bound, then $abs(R(m)-A_(K)(m))^2 gt.double L^2/(log log P)^(2 b)$. By (1) there are at most
$ O(P^2 (log log P)^(2 b)/L) $
such levels. This also absorbs the exception count from Lemma 5. Since $L asymp (log P)^2$, the assertion of Theorem 1 follows with $T=P^2$. The support restriction proves the ordering assertion at the same time. #ending

#boxnote[
#labelt[Scope.] This is a lower bound for a positive subcollection of the integer points. The proof gives no asymptotic formula for the full count $r(m)$ on each individual level.
]

#pagebreak()
= 9. Smooth solutions at every modulus
Specialize $F=2x^2+5y^2+9z^2+x y z$ and $M=12n+5$. Here is a stronger local result than needed in Theorem 1.

#thm[
#labelt[Theorem 7.] For any positive integer $m$ and any bound $B_0$ there exist integers $x,y,z>B_0$ with
$ F(x,y,z) equiv M quad (mod m), quad gcd(4x+y z,m)=1. $
]
#labelt[Proof.] At two, take the residue of $(1,1,1)$. The value $17$ and the derivative $5$ are odd. At three, take $(1,0,2)$ with value $38$ and derivative $4$. For larger primes use
$ 2(F(x,y,2)-36) = (2x+y)^2+(3y)^2, $
$ 2(F(x,y,6)-324) = (2x+3y)^2+y^2. $
Since $324-36=288$ has no prime divisor above three, choose the slice with nonzero right side after setting $F=M$. In a field of odd prime order every element is a sum of two squares. Indeed the set of squares and its reflection about half the desired value each have more than half the elements of the field. For a nonzero sum one may exchange the entries to make the first nonzero. Both displayed changes of variables are invertible. The derivative $4x+y z$ is twice the first entry and is therefore nonzero.

For a solution at precision $p^i$ with $i>=1$, adding $p^i h$ to $x$ changes the value by
$ p^i h (4x+y z)+2p^(2 i) h^2 . $
There is a unique digit $h$ modulo $p$ correcting the value at precision $p^(i+1)$, and the derivative remains a unit. Apply this at each prime power and combine the three residues separately by the Chinese remainder theorem. Adding arbitrary multiples of $m$ to each coordinate proves the last assertion. #ending

#mapref("Local.lean   ·   SunLocal.prime_simple, lift_quadratic, local_positive")
The #wiki("273e7371f35561de8c8d")[Lean code] uses Mathlib's finite-field sum-of-two-squares theorem. The shift in $x$ specializes an earlier simple-root proof for a different polynomial, credited in the file.

#boxnote[
The three coordinates can be positive in every finite congruence test, even when no solution has a zero coordinate. The lifted residues need not be small enough to solve the equality in integers.
]
#pagebreak()
= 10. The coordinate planes
For an odd positive integer $u$ write $[d]_u$ for the assertion that $-d$ is a square modulo $u$, allowing zero. The variable $s$ below accounts for a common factor of the two remaining coordinates.

#thm[
#labelt[Theorem 8.] Let $M equiv 5 quad (mod 12)$ be positive. There is a nonnegative solution of $F=M$ with $x y z=0$ if and only if $M=s^2 u$ for positive integers $s,u$ for which
$ [2]_u or [5]_u or (M equiv 5 quad (mod 8) and [10]_u). $
In particular every such $M$ which is a prime times a square has a solution on a coordinate plane.
]

#labelt[Necessity.] On the planes the value is one of
$ (3z)^2+2x^2, quad (3z)^2+5y^2, quad 2x^2+5y^2. $
In the last case reducing modulo four forces $x$ even and $y$ odd, so $M equiv 5 quad (mod 8)$. Divide out the square of the gcd of the two entries to get $u=a X^2+b Y^2$, with $a$ equal to one or two and $gcd(X,Y)=1$. In the second possibility $Y$ is odd. Hence $Y$ is coprime to both $a$ and $u$. Modulo $u$, the square of $a X/Y$ is $-a b$, which gives the indicated test.

== A small multiple
Conversely, if $M=s^2 u$, then $s$ is coprime to six and $s^2 equiv 1 quad (mod 24)$. Thus $u$ retains the residues of $M$ modulo three and eight. Suppose $t^2 equiv -d quad (mod u)$. Set
$ U=floor(sqrt(2u)), quad V=floor(sqrt(u/2)). $
There are more than $u$ lattice points in $[0,U] times [0,V]$ since $(U+1)(V+1)>u$. Two have the same value of $i-t j$ modulo $u$. Their nonzero difference, with signs retained, satisfies $i equiv t j quad (mod u)$. Taking absolute values $a,b$ of the entries gives
$ a^2+d b^2=k u, quad 1<= k < (4+d)/2 . $
Indeed $a^2<=2u$ and $2 b^2<u$ because $u$ is odd. This argument works also at composite moduli.

#mapref("Planes.lean   ·   SunBoundary.rectangle, small_multiple, factor_norm")
#pagebreak()
== Removing the multiplier
Each of the three tests leads back to a binary representation of $u$.

#labelt[The case $d=2$.] We have $k=1$ or $2$. If $k=2$ then $a=2r$ and division by two gives $u=b^2+2r^2$.

#labelt[The case $d=5$.] Now $k<=4$. Squares modulo eight are $0,1,4$, so $a^2+5 b^2$ is never $2,3,7$ modulo eight. Since $u$ is one or five modulo eight, this rules out $k=2,3$. For $k=4$ the value is four modulo eight, forcing both coordinates even. Divide both by two.

#labelt[The case $d=10$.] Here $u equiv 5 quad (mod 8)$ and $1<=k<=6$. The value $a^2+10 b^2$ is never five or seven modulo eight, ruling out $k=1,3$. It is never $20$ modulo $32$, ruling out $k=4$. Indeed $10 b^2$ is among $0,8,10,26$ modulo $32$, and none of their differences from $20$ is a square. For $k=6$, $u equiv 2 quad (mod 3)$ gives $6u equiv 3 quad (mod 9)$, which cannot be the sum of two squares modulo nine. We are left with
$ k=2, quad a=2r, quad u=2r^2+5 b^2, $
or
$ k=5, quad a=5r, quad u=2 b^2+5r^2. $

In the first two cases $u=a'^2+d b'^2$ with $d=2$ or $5$. Modulo three this forces $3 divides a'$. We therefore have one of the indicated plane forms in every case. Multiply the coordinates by $s$ to obtain $M$.

== Prime times a square
If $u$ is prime and $u equiv 1 quad (mod 8)$, the supplementary law for two gives $[2]_u$. Otherwise $u equiv 5 quad (mod 8)$, and two is a nonsquare. Either $-5$ is a square, including zero, or $-5$ and two are both nonsquares and their product is a square. The test always passes. This proves Theorem 8. #ending

#mapref("Planes.lean   ·   SunBoundary.boundary_iff, prime_times_square")
The #wiki("5b1fd683da8c49d70569")[Lean proof] checks the small residue tables in the kernel. Its rectangular argument adapts a square-box pigeonhole lemma, with the original source credited in the file.

#pagebreak()
= 11. A missing singleton
The comments on #web(oeis)[OEIS A352356] suggest nine indices with precisely one representation and mention a positivity check through a million. Here is an additional singleton within that range.

#thm[
#labelt[Theorem 9.] Among all nonnegative integers $x,y,z$,
$ F(x,y,z)=10 thin 497 thin 965 quad arrow.l.r.double quad (x,y,z)=(1237,9,481). $
Thus $a(874830)=1$. This contradicts the suggested list of singleton indices. It is consistent with the positivity conjecture.
]
#labelt[Proof by a checked finite certificate.] Let $M=10 thin 497 thin 965$. Necessarily $y<=1448$ and $z<=1080$, by comparing $5y^2$ and $9z^2$ separately with $M$. The identity
$ (4x+y z)^2=8M+(y z)^2-40 y^2-72z^2 $
gives a modular screen. For each of the moduli
$ 25,7,11,19,13,17,23,29,31,41,37,43,16,53,47,61,49,9,73,59 $
the allowed $z$ values at fixed $y$ can be recorded by the bits of a natural number. The table for $y$ repeats modulo the chosen modulus. The Lean proof verifies that each table includes every possible square residue, then checks the intersections over the entire rectangle. Only the following pairs survive.

#align(center, table(columns:4,align:(right,right,right,right),gutter:0pt,
  stroke:(x,y)=>if y==0{(bottom:0.65pt+accent)}else{(bottom:0.35pt+slate)},
  inset:(x:15pt,y:4pt),
  [$y$],[$z$],[Nonnegative square root],[Implied $x$],
  [9],[481],[9 277],[1 237],
  [369],[23],[12 269],[945.5],
  [889],[163],[145 081],[43.5],
  [951],[23],[22 939],[266.5],
))
Only the first gives an integer $x$, and substitution verifies the equality. The bounds in the definition of $a(n)$ include this triple. #ending

#mapref("Singleton.lean   ·   SunCubic.unique_triple, one, omitted_singleton")
The #wiki("ebc92d64b789b476aeaf")[certificate] checks the bit tables in Lean's kernel. Its verification is independent of the large-scale enumeration on the next page.
#pagebreak()
== A separate enumeration through a billion
The two programs accompanying this note enumerate all triples in intervals of target indices. The range is $0<=n<=10^9$, including both endpoints. They use the quadratic and cubic terms as nonnegative bounds. Each program computes a vector of counts for one interval at a time.

#labelt[Sorted enumeration.] #lean("scan.cpp") uses the six possible orders of the coordinates, resolving ties by the coordinate label. For the two smaller entries fixed, the value is $a+b t+c t^2$ in the last one. Its lower endpoint is corrected by exact inequalities after an approximate initial guess. Among its possible residues modulo twelve, only those giving value five modulo twelve are visited. The step in the index when $t$ increases by twelve is $b+c(2t+12)$, with second difference $24c$.

#labelt[Maximum enumeration.] #lean("recheck.cpp") chooses the last coordinate attaining the maximum and leaves the other two in their original order. It finds the lower endpoint by integer bisection. It tests congruences modulo three and four and evaluates the polynomial directly at each visited triple. The two programs agreed on all 461 interval reports, including the low-count lists and rolling checksums. Each aborts if an individual count would overflow its counter.

#align(center,table(columns:2,align:(left,right),
  stroke:(x,y)=>if y==0{(bottom:0.65pt+accent)}else{(bottom:0.35pt+slate)},
  inset:(x:14pt,y:4.7pt),
  [#labelt[Quantity]],[#labelt[Value]],
  [Indices checked],[1 000 000 001],
  [Ordered triples counted],[126 757 781 119],
  [Sum of squared counts],[18 577 811 103 559],
  [Minimum and maximum counts],[1 and 692],
  [Indices with counts 0, 1, 2, 3],[0, 10, 28, 54],
))
The ten singleton indices in the range are
$ 0,2,5,12,65,86,155,338,21030,874830. $

The first program also agrees term by term with the #web("https://oeis.org/A352356/b352356.txt")[first 10 001 published values]. The supplied interval logs give the extrema, two moments, a rolling checksum, low-count frequencies and rare indices. They permit comparison without storing a billion entries.

#boxnote[
#labelt[Interpretation.] Theorem 9 is a formal result. The billion-index calculation is numerical evidence. Both statements concern nonnegative triples, while the asymptotic lower bound in Theorem 1 counts strictly positive triples.
]
#pagebreak()
= 12. An equivalent pair of problems
Write $M=s^2 u$ with $u$ squarefree. The tests in Theorem 8 need to be made only at this one value of $u$. Indeed, if $M=t^2 v$, comparing valuations gives $2 v_(p)(t) <= 2 v_(p)(s)+1$ for every prime $p$. Hence $t divides s$, so $u divides v$. Any root modulo $v$ gives a root modulo $u$. Conversely $u$ itself is one allowed cofactor. This also proves invariance of the plane criterion under multiplication by a square, provided both levels are five modulo twelve.

Call a squarefree $u equiv 5 quad (mod 12)$ *interior* here if there is a prime factor at which $-2$ is a nonsquare, a prime factor at which $-5$ is a nonsquare, and, when $u equiv 5 quad (mod 8)$, a prime factor at which $-10$ is a nonsquare. The prime factors may coincide. The Chinese remainder theorem and the preceding paragraph show that this means precisely that no point lies on a coordinate plane at that level. By Theorem 8 an interior $u$ is composite.

#thm[
#labelt[Theorem 10.] Sun's conjecture is equivalent to the conjunction of two statements.

#labelt[H1.] For every interior $u$ there are positive integers $y,z,r$ with $r>y z$, $r equiv y z quad (mod 4)$ and
$ r^2+40y^2+72z^2=(y z)^2+8u. $

#labelt[H2.] If $m equiv 5 quad (mod 12)$ has a positive representation and has no representation with a zero coordinate, then $p^2 m$ has a positive representation for every prime $p>3$.
]

#labelt[Proof.] The equation in H1 is exactly the square completion in Section 11 with $x=(r-y z)/4$. Thus Sun's conjecture gives H1. It also gives H2 since $p^2 equiv 1 quad (mod 12)$ and the plane criterion cannot change.

Conversely, an unrepresented level has no point on a coordinate plane. A least such level cannot be squarefree by H1. Write it as $p^2 m$ for a prime $p>3$. Then $m$ is smaller and congruent to five modulo twelve. It has a representation by minimality, necessarily positive by invariance of the plane criterion. H2 gives the contradiction. #ending

#mapref("oeis-a352356.R1.lean   ·   core_iff, square_invariance, necessary, main")
The reduction verifies both implications in Lean. H1 and H2 are open. Direct coordinate scaling solves the zero-coordinate case, but multiplies the mixed term by $p^3$ in the interior.
#pagebreak()
= Sources and verification
== Mathematical sources
#labelt[Sun.] Zhi-Wei Sun, #web(sun)[MathOverflow question 418058] and #web(oeis)[OEIS A352356], including its comments and associated value table. The positivity question and singleton suggestion are distinct. The list discussed in Section 11 is the one consulted in December 2026.

#labelt[Ghosh and Sarnak.] Amit Ghosh and Peter Sarnak, #web(gs)[_Integral points on Markoff type cubic surfaces_], Inventiones Mathematicae 229 (2022). The variance method and the role of the equal and unequal slices follow the approach to Markoff surfaces developed there.

#labelt[Mishra and Wang.] Hrishabh Mishra, #web(mw)[_Integral Hasse principle for Markoff type cubic surfaces_], arXiv:2408.06846v1, with Appendix A by Victor Y. Wang. We use the uniform quaternary estimate in #web("https://arxiv.org/pdf/2408.06846v1#page=22")[Theorem A.1] directly. The positive ranges, local calculations and truncation arguments in this note are given explicitly for the coefficient family of Theorem 1.

== Scope of mechanical checks
The three standalone Lean files and the reduction use the statement module of #web("https://lefttosolve.com/p/oeis-a352356")[Left To Solve problem oeis-a352356] and Mathlib. Each was compiled with Lean 4.33.1. The axiom reports for the named results contain only #lean("propext"), #lean("Classical.choice") and #lean("Quot.sound") or a subset. None uses the conjectured theorem from the statement module.

The rectangular estimate in #lean("Planes.lean") is based on the #web("https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/mo-98278.lean#L1093-L1130")[square-box argument for MO 98278]. The lifting calculation in #lean("Local.lean") adapts a #web("https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/oeis-a401478.R1.H1.lean#L87-L137")[simple-root argument for A401478]. Both were located via the LTS Wiki. Wiki contributions can be read independently of site verification.

== What remains open
A counterexample, if it exists, would have to fail the three tests of Theorem 8 for every square factor, pass the congruence tests of Theorem 7 and lie in the exceptional set left by Theorem 1. The present arguments do not show whether any such counterexample exists.
