#set document(title:"Recovering polynomial data on lines from transverse intersections",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[TRANSVERSE INTERSECTIONS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let strips="Strip-averages.pdf"
#let rev="Revision.md"
#let thrub="https://hexagonmath.org/pdf/2612.01655v1"
#format[Recovering polynomial data on lines \ from transverse intersections]
#v(6pt)
#text(fill:muted,size:11pt)[A compactness theorem for Green 69 · December 2026]
#v(9pt)

#boxnote[
Give each line a column $w in RR^m$ and a polynomial of degree less than $k$ in the horizontal coordinate. Suppose the data on lines close to a typical point have a common local fit by evaluating their columns against a single vector. Under spatial distribution and spanning hypotheses, almost all the polynomials come from *one vector polynomial on the plane*. Its total degree is at most $(m+1)k-2$. This bound is sharp.
]

The proof recovers the individual coefficients by testing along one chord at a time. Only lines crossing that chord at a definite angle enter the recovery formula. Weak limits of their data suffice. This makes smoothness a consequence of an explicit formula and works even when the directions have atoms.

The question arose from Nempnett Thrubwell's #web(thrub)[_Collinear triples, cubic curves and visibility Ramsey_] and the stationary argument in the companion note #web(strips)[_Quadratic identities and strip averages_]. We give a deterministic theorem here. Its application supplies a different proof of the chord comparison in that note, with a simpler passage from local estimates to a polynomial field.

#pagebreak()
= 1. Data in the unit disk

Fix integers $m,k>=1$. Write $D$ for the open unit disk in the plane and $D_r$ for the open disk of radius $r$ about the origin. Put
$ n_s=(-s,1)^top / sqrt(1+s^2), quad ell(s,d)=setof(t in RR^2 : n_s^top t=d). $
We write $t=(x,y)$ and use arclength $dif l$ on a line.

For each positive integer $N$ take a finite list
$ z_i=(s_i,w_i,d_i,a_i), quad q_(i) (x)=a_i^top p(x), quad
  p(x)=(1,x,dots,x^(k-1))^top . $
Its first three entries specify a line $ell_i$ and a column. Assume the pairs $(s_i,w_i)$ lie in a fixed compact subset $K$ of $RR times RR^m$, $d_i in [-1,1]$ and $a_i in RR^k$ are uniformly bounded. All four entries and the list may vary with $N$. The slopes need not be distinct.

#labelt[Global distribution.] Assume weak convergence of finite measures
$ 1/N sum_i delta_(s_i,w_i,d_i) "  →  " nu(d s,d w) dif d #eqn(1) $
on $K times [-1,1]$, with Lebesgue measure in the offset. In particular there are $O(N)$ lines. Write $Sigma$ for the support of $nu$.

#labelt[Spanning.] Assume that for each real $s$,
$ op("span") setof(w' : (s',w') in Sigma and s' != s) = RR^m. #eqn(2) $
Equivalently the Gram matrix integrating $w' (w')^top$ over $s'!=s$ is positive definite. The equivalence follows from continuity of each linear functional and openness of the slope exclusion. There may be an atom at $s$ even when the span condition holds.

#pagebreak()
= 2. A local fit and the conclusion

Let $epsilon=epsilon_N>0$ tend to zero. Write
$ chi_(i) (t)=1/(2 N epsilon) bold(1)_(abs(n_(s_i)^top t-d_i)<=epsilon). $
All convergence in measure below uses plane area on compact subdisks of $D$.

#labelt[Local distribution.] Assume for each continuous $g$ on $K$
$ sum_i chi_(i) (t) g(s_i,w_i) "  →  " integral g dif nu
  quad "in measure." #eqn(3) $
This also holds for a fixed slope interval with null endpoints inserted in the sum and the integral. Sandwich its indicator by continuous functions, first for nonnegative $g$ and then by subtraction. Finite unions of such intervals are allowed.

#labelt[Local fit.] Assume there are measurable vector fields $f_N$ on $D$ such that
$ sum_i chi_(i) (t) abs(q_(i) (x)-w_i^top f_(N) (t)) "  →  " 0
  quad "in measure." #eqn(4) $
There is no uniform bound required on the fields.

#theorem(1,"Transverse recovery",[
Under (1)–(4) there are vector polynomials $P_N : RR^2 -> RR^m$ of total degree at most $(m+1)k-2$ with uniformly bounded coefficients, such that for every $0<r<1$
$ max_(i: abs(d_i)<=r) norm(q_(i) (x)-w_i^top P_(N) (x,s_i x+d_i sqrt(1+s_i^2)))_"coeff" = o(1) $
after omitting $o(N)$ indices. The norm is the largest absolute coefficient. For *every* $(s,w) in Sigma$,
$ (partial_x+s partial_y)^k (w^top P_N)=0. #eqn(5) $
])

One can choose the approximants simultaneously for all fixed interior radii. An empty maximum is taken to be zero. The statement concerns an approximation in coefficients, including the leading one, even on short chords.

#pagebreak()
= 3. Counts on two families of strips

For a finite union $I$ of intervals with null endpoints put
$ c_I=nu(I), quad N_I=sum_(s_i in I) chi_i, quad
  G_I=integral_I w w^top dif nu. $
An interval in a subscript always selects the slope coordinate. The notation $N_I$ suppresses dependence on $N$. By (3), $N_I -> c_I$ in measure.

#lemma(2,"No transverse concentration",[
If $I,J$ have positive separation, then locally on $D$
$ N_I -> c_I quad "and" quad N_I N_J -> c_I c_J quad "in" L^1. $
])

#labelt[Proof.] Fix a smooth nonnegative test $psi$ with compact support in $D$. Integrating first along one line gives
$ integral psi chi_i = 1/N (integral_(ell_i) psi dif l+O(epsilon)) . $
We extend $psi$ by zero. The error inside the parentheses is $O(epsilon)$, uniformly in the parameters, by translation in the normal direction. The line integral is continuous in the parameters. Integrate it in the limit (1), using normal and tangential coordinates. We obtain $integral psi N_I -> c_I integral psi$.

For $s_i in I$, $s_j in J$, let $t_(i j)$ be the intersection of the lines and $Delta_(i j)=abs(det(n_(s_i),n_(s_j)))$. This determinant has a positive lower bound. Using the two signed distances as coordinates gives
$ integral psi chi_i chi_j =
  (psi(t_(i j))+O(epsilon))/(N^2 Delta_(i j)). #eqn(6) $
The parallelogram of integration has diameter $O(epsilon)$. Both estimates are uniform for tests with a common Lipschitz bound and support in a fixed compact subset.

#pagebreak()
= 4. Fitting with the transverse family

Sum (6) and use the product of the two empirical measures. For fixed slopes, change variables from the two offsets to the intersection. The Jacobian cancels $Delta_(i j)$ and every point in the support of $psi$ corresponds to offsets in $(-1,1)$. Thus
$ integral psi N_I N_J -> c_I c_J integral psi. $
Choose $psi$ equal to one on the desired compact set. For the two nonnegative sequences multiplied by $psi$, convergence in measure and convergence of integrals imply convergence in $L^1$, by taking minima with the respective limits. This proves Lemma 2. #ending

Suppose now that $G_J$ is positive definite. Define
$ T_(J) (t)=sum_(s_j in J) chi_(j) (t) w_j w_j^top, quad
 U_(J) (t)=sum_(s_j in J) chi_(j) (t) w_j q_(j) (x). $
By (3) and (4), $T_J -> G_J$ and $U_J-T_J f_N ->0$ in measure. The vectors $U_J$ are bounded in measure since their norms are at most a constant times $N_J$ on $D$. The inverses of $T_J$ are bounded outside a set of vanishing area. It follows that $f_N$ is bounded in measure, and
$ f_N - G_J^(-1) U_J -> 0 quad "in measure." $

#boxnote[
Consequently
$ E_(I J)=sum_(s_i in I) chi_i abs(q_i-w_i^top G_J^(-1) U_J) -> 0
  quad "in" L^1_("loc") (D). #eqn(7) $
Indeed (4) and the last estimate give convergence in measure. The left side is at most $C N_(I) (1+N_J)$, uniformly integrable on compact subsets by Lemma 2.
]

This is where separation matters. We have made no assumption on products of strips of nearly parallel lines.

#pagebreak()
= 5. A formula on the limiting support

Pass to an arbitrary subsequence. All parameters lie in a fixed compact metric space, and the total masses are bounded by (1). By weak compactness pass further so that
$ mu_N=1/N sum_i delta_(z_i) "  →  " mu $
weakly. Its marginal without the coefficient vector is (1). For $z=(s,w,d,a)$ set $q_(z) (x)=a^top p(x)$ and use primes for a second label. Let $t_*=(x_*,y_*)$ be the intersection of their lines and write $Delta=abs(det(n_s,n_(s')))$. We only use this notation for separated slopes.

#lemma(3,"One line",[
Fix $I,J$ as in Section 4. For every $z$ in the support of $mu$ with $s$ interior to $I$, and every smooth $psi$ compactly supported in $D$,
$ integral_(ell(s,d)) psi(t) q_(z) (x) dif l =
  integral_(s' in J) (psi(t_*))/Delta w^top G_J^(-1) w' q_(z') (x_*) dif mu(z'). #eqn(8) $
])

#labelt[Proof.] For each $i$ with $s_i in I$ consider
$ N integral psi chi_i (q_i-w_i^top G_J^(-1) U_J). $
The sum of their absolute values divided by $N$ tends to zero by (7). By the single-strip formula and (6), each displayed expression is the difference of the two sides of (8) at $z_i$, with $mu_N$ in place of $mu$, up to a uniform $O(epsilon)$ error.

We may replace $mu_N$ by $mu$ at uniform cost $o(1)$. Indeed after restriction to $J$ the measures still converge weakly, by the null boundaries. The kernels are continuous on a product of compact sets, with slopes in the two separated closures. A finite uniform net in the first variable gives the assertion.

The resulting difference is continuous in the first label. If nonzero at a support point with slope interior to $I$, it is bounded away from zero in a neighborhood in that band, contradicting the vanishing mean absolute error. #ending

#pagebreak()
= 6. Smooth recovery of every coefficient

Take any $(s,w) in Sigma$ and $abs(d)<1$. By (2) we can take $I$ about $s$ and $J$ the complement of a slightly larger closed interval, both with null endpoints and $G_J$ positive definite. Indeed the matrices for $J$ tend to the matrix omitting just the exact slope. All intervals can be restricted to a fixed bounded range larger than the slope range.

Choose $psi$ smooth, nonnegative, compactly supported in $D$ and strictly positive on a subdisk reached by the line. Set
$ A(s,d)=integral_(ell(s,d)) psi(t) p(x)p(x)^top dif l. $
This matrix is positive definite, since $x$ varies along a segment and a nonzero polynomial cannot vanish on that interval.

#boxnote[
Use (8) with each entry of $psi p$ in place of $psi$. The result is
$ a=A(s,d)^(-1)
  integral_(s' in J) (psi(t_*))/Delta p(x_*) w^top G_J^(-1) w' q_(z') (x_*) dif mu(z'). #eqn(9) $
The column on the right depends only on $(s,w,d)$.
]

Every $(s,w,d) in Sigma times (-1,1)$ has some lift in the support of $mu$, by (1) and compactness. Equation (9) makes the lift unique. It also gives a smooth local extension of the coefficient vector in *all* three parameters. For $A$ use normal and tangential coordinates. In the other integral differentiate under the integral sign using separation and compactness. In both cases the inverses persist locally.

Denote the resulting polynomial by $Q(s,w,d;x)$. Local formulas agree on the support. All derivatives in the offset and horizontal variable of any fixed order are uniformly bounded on smaller closed disks, by a finite covering. No regularity of $nu$ in the slope or column variable was used.

#pagebreak()
= 7. A single smooth field

For a slope set $J$ write
$ V_(J) (t) = integral_J w' Q(s',w',n_(s')^top t;x) dif nu(s',w'). $
On compact subdisks every offset in this formula is interior, and the functions $V_J$ are smooth by Section 6.

Use (9) to view $mu$ on interior offsets as the graph of its coefficient function over (1). In (8) change variables from $d'$ to the intersection point on the fixed line. Here $abs(dif d')=Delta dif l$, so the Jacobian cancels the denominator. The test only sees interior offsets. For every $t=(x,y)$ on the chord,
$ Q(s,w,d;x)=w^top G_J^(-1) V_(J) (t). #eqn(10) $
Indeed the difference is continuous and integrates to zero against every smooth test on the chord, by (8). Such tests extend to the plane locally.

Now shrink the omitted interval about $s$ to the single slope through null endpoints. The corresponding $I$ in (8) can shrink as well. This is possible even at an atom, since there are at most countably many atoms in the slope marginal. In (10) the left side is fixed, and on the right we obtain $J=setof(s' : s' != s)$ by bounded convergence and (2).

#labelt[Why atoms cause no problem.] Put $b=G_J^(-1) V_(J) (t)$ for this last $J$. Every column $w$ at slope $s$ gives the same formula $Q=w^top b$ with $d=n_s^top t$. Thus the contribution from that slope to $V$ is exactly its contribution to $G$ applied to $b$. Adding it back gives $V_"all"=G_"all" b$.

In particular $b$ does not depend on $s$. We have found the common smooth field
$ P(t)=G_"all"^(-1) V_"all" (t), quad
 Q(s,w,n_s^top t;x)=w^top P(t) #eqn(11) $
for every $(s,w) in Sigma$ and $t in D$.

#pagebreak()
= 8. Why the degree is bounded

Write $D_s=partial_x+s partial_y$. Fix $(s,w) in Sigma$ and put $g=w^top P$. Along any chord in direction $(1,s)$ the right side of (11) has degree less than $k$ in $x$. Hence $D_s^k g=0$.

By (2) write $w$ as a linear combination of a basis $w_1,dots,w_m$ from the support with slopes $s_j != s$. Since $D_(s_j)^k$ kills $w_j^top P$ and the operators commute,
$ product_(j=1)^m D_(s_j)^k g=0 . $
Write $D_(s_j)=D_s+(s_j-s)partial_y$. Expand the product and divide by the nonzero coefficient of $partial_y^(m k)$. With $h=m k$ we have constants $c_i$ satisfying
$ partial_y^h g=sum_(i=1)^h c_i D_s^i partial_y^(h-i) g. #eqn(12) $

#lemma(4,"Two equations",[
All derivatives of $g$ of order $h+k-1$ vanish.
])

#labelt[Proof.] At that order take $D_s^a partial_y^(h+k-1-a) g$. For $a>=k$ it vanishes. For smaller $a$ the exponent of $partial_y$ is at least $h$. Apply (12) and commute the derivatives. Every term has strictly larger $a$, so descending induction proves the assertion. The two directions span. #ending

Since the columns span, every component of $P$ has the same vanishing. Taylor's formula on segments from zero shows that $P$ is a polynomial on the disk of total degree at most $(m+1)k-2$. Its extension to the whole plane satisfies (5) as a polynomial identity, since the identity holds in the disk.

#pagebreak()
= 9. Returning to the finite lists

For an interior offset $d$ the chord has positive length. The two sides of (11) along this chord are polynomials in $x$, so they agree coefficient by coefficient. Therefore $mu$ is supported over interior offsets on the graph of the coefficients of
$ w^top P(x,s x+d sqrt(1+s^2)). $
No mass is at the two boundary offsets by (1). Define $e(z,P)$ to be the coefficient norm of the difference from $q_z$. This is continuous, even on the boundary, and bounded on the compact parameter set for the given $P$.

Consequently $integral e(z,P) dif mu_N ->0$ on our subsequence. In fact one can include *all* the indices, without restricting the radius.

#labelt[Uniform bounds.] The polynomials $P$ arising in the construction have uniformly bounded coefficients. Indeed (11) and the uniform bounds for $a,w$ give a fixed bound on $P$ throughout $D$ via $G_"all"^(-1)$. In the finite degree range all norms on the space of polynomials are equivalent. One can use the supremum on the closed half disk.

Minimize the mean error $integral e(z,P) dif mu_N$ over the resulting closed coefficient ball subject to (5). The feasible set is compact and contains zero. Every subsequence has a further subsequence where the minimum tends to zero by the preceding proof. Thus the minima tend to zero. Discarding $o(N)$ indices by the mean bound gives Theorem 1. #ending

#boxnote[
The same argument gives the stronger statement
$ 1/N sum_i e(z_i,P_N) ->0. $
In particular a single exceptional set works for all the radii, even if the remaining chords approach tangency.
]

#pagebreak()
= 10. Sharpness

The degree bound in Theorem 1 cannot be lowered, even with exact local distribution in the limit for just $m+1$ directions. Choose distinct slopes $s_0,dots,s_m$ and the $m$ coordinate columns and their sum as the $m+1$ columns. Any deletion leaves a spanning system. When $m=1$ the same column occurs at both slopes.

Set $b=(m+1)k-2$. In the space of $m$ homogeneous polynomials of degree $b$ impose
$ D_(s_i)^k (w_i^top P)=0 quad (0<=i<=m). $
The dimension before imposing equations is $m(b+1)$. The number of scalar conditions is at most $(m+1)(b-k+1)$, allowing zero when $b=k-1$. The difference is one. Take a nonzero solution $P$.

For each slope take the lines at normal offsets $j/N$ for integers $abs(j)<=N$, with polynomial data given by restriction of $w_i^top P$ to the corresponding line. These restrictions have degree less than $k$ and bounded coefficients. Equations (1) and (3) hold with unit mass on each slope-column pair by ordinary Riemann sums and by counting offsets in an interval, using $epsilon=N^(-1/2)$. In (4) take $f_N=P$. For each contributing line, moving vertically to that line costs $O(epsilon)$, giving the required error.

If the same conclusion held with a smaller bound, take a converging subsequence of the putative bounded approximants. On every fixed smaller disk the limit agrees in all projected restrictions. This follows by continuity from the dense offset grids, since only $o(N)$ lines may be omitted. Spanning gives the same field on that disk. The field has degree exactly $b$, a contradiction. For $b=0$ this last observation excludes the zero field as a substitute.

#pagebreak()
= 11. Finding the exact polynomial space

The dimension bound is sometimes far from the degree actually needed. One can find the smallest possible space of fields in Theorem 1 by finite linear algebra on the support.

In (5) take a spanning list for the following set of columns of length $m(k+1)$,
$ setof((w,s w,dots,s^k w) : (s,w) in Sigma). $
It takes at most $m(k+1)$ support pairs. Testing just these pairs suffices, by expanding the power of the directional derivative. For a homogeneous part $P_b$ of degree $b>=k$, the test for an individual pair is
$ (y-s x)^(b-k+1) mid w^top P_(b) (x,y). $
Indeed, in coordinates $x,y-s x$ the derivative is the ordinary derivative in the first variable with the second fixed. Distinct homogeneous parts give outputs of distinct degrees. All degrees below $k$ are unrestricted.

== Fewer spanning columns
In Section 8, it suffices to write $w$ in terms of just $l$ columns at other slopes, even if they do not form a basis. For a nonzero column this proves
$ deg (w^top P) <= (l+1)k-2. $
A basis of columns for which $l$ is small gives an improved bound on the whole field. One can also use different orders of differentiation in the auxiliary directions. The integer $h$ in (12) then becomes the sum of those orders.

== Why the exclusion of one slope occurs
Even for $m=1$ a single slope is insufficient. Assign the data $|d|$ on horizontal lines at the grid offsets of Section 10. The field $abs(y)$ gives (4), while no polynomial fits the limiting restrictions. More generally, an invisible column direction at all but one slope permits an arbitrary continuous function of its normal offset in that direction.

#pagebreak()
= 12. Application to the chord comparison

Theorem 3 in #web(strips)[_Quadratic identities and strip averages_] requires constant and affine data in a stationary arrangement. Use its notation. The ingredients through Section 15 of that note give the present hypotheses.

+ Take $N$ to be the disk radius, the offsets to be the rescaled normal distances, and the lines to be $Gamma_N$. The proof works verbatim for a sequence of positive real radii tending to infinity. Sections 8 and 9 there give bounded columns, (1) and (2).
+ Use the small radius from Section 14 there divided by $N$ as $epsilon$. For (3), take a countable dense list of continuous functions on the compact parameter set and include the first finitely many at each stage of the diagonal choice, as in Section 15. Approximation in the uniform norm and the test $g=1$ give (3) for all continuous functions. Take a countable exhaustion by subdisks in the same choice.
+ The maximal error estimate (7) of that note implies (4) by multiplication by the strip count, which converges in measure on each subdisk. The hypothesis on the coefficients gives the required boundedness.

Here the span identities from Section 10 of that note also apply. Let $e_0,e_1$ be the two coordinate columns with $w^top e_0=1$, $w^top e_1=s$ on the support.

#boxnote[
For $k=1$ the admissible fields are
$ A+c(y e_0-x e_1). $
For $k=2$ they are
$ A+x B+y C+(a x+b y)(y e_0-x e_1). $
In each display the capital letters are arbitrary constant columns and lower-case parameters other than $x,y$ are real scalars.
]

#pagebreak()
= 13. The two special spaces

For $k=1$, equation (5) and the companion's linear identity give $P_x=-c e_1$, $P_y=c e_0$ pointwise. Equality of mixed derivatives makes $c$ constant.

For $k=2$ the quadratic identity gives, pointwise,
$ P_(y y)=c e_0, quad 2P_(x y)=d e_0-c e_1, quad P_(x x)=-d e_1. $
Here is the compatibility check. Comparison of $partial_x P_(y y)$ with $partial_y P_(x y)$ gives $c_y=0$ and $2c_x=d_y$. Comparison of $partial_y P_(x x)$ with $partial_x P_(x y)$ gives $d_x=0$ and $2d_y=c_x$. Thus all first derivatives of $c,d$ vanish. The quadratic part is the one in Section 12 with $a=d/2$, $b=c/2$. Conversely the forms displayed there have the required degrees on the lines, since $w^(top) (y e_0-x e_1)=y-s x$.

This finishes a second proof of the chord comparison, replacing the smoothing and derivative estimates of Sections 16–19 in the companion note. The rigidity argument of its Sections 20–24 may then proceed as written.

== Scope and sources
This is a written proof. Its intersection calculation and local hypotheses are motivated by the work of #web(thrub)[Nempnett Thrubwell] and the companion note. The #web(rev)[credited Lean revision of PR 286368] uses a different argument for compactness. Its kernel replay does not verify Theorem 1, its application here or the underlying assertions of the cited preprint.

The real planar statement under discussion is #web(green)[Ben Green's Problem 69]. The sharp degree in Section 10 concerns the general recovery theorem, with no interpolation or incidence assumptions beyond (1)–(4).
