#set document(title:"Almost quadratic counts and few marks on every cubic",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[SPHERICAL LAYERS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let cube="Ternary.pdf"
#let ss="https://arxiv.org/abs/1107.0327"
#let RRt=math.op("Re")
#let CCt=math.op("Im")
#format[Almost quadratic counts and \ few marks on every cubic]
#v(6pt)
#text(fill:muted,size:11pt)[A construction with spherical layers · 14 December 2026]
#v(9pt)

Can the quadratic hypothesis in #web(green)[Green's Problem 69] be relaxed to a slightly lower pair count without losing all power savings on the size of the guaranteed cubic? Even with no four collinear, a loss of order $exp(-C sqrt(log n))$ in the pair density allows all cubic supports to drop to $O(sqrt(log n))$.

#boxnote[
  #labelt[Example.] For all sufficiently large $n$ there exist $n$ integer planar points with no four collinear, at most $sqrt(log n)$ on every cubic, and at least
  $ n^2 exp(-4.36 sqrt(log n)) $
  distinct three-point lines. All logarithms are natural.
]

The construction builds on the high-dimensional sphere method of #web(ss)[Solymosi and Stojaković]. Our extra requirement is the simultaneous bound on *every* cubic, including all reducible ones. We use a geometric restriction on generic projections and a deletion argument for circles in the original lattice. We also obtain a tradeoff for fixed bounds on cubic support.

This is a written proof. Its geometric input is the first four sections of #web(cube)[_Twelve points on a cubic_]. Neither argument relies on a claimed solution of Green's problem or on a numerical search. These results remain outside Lean.

#pagebreak()
= 1. Two tradeoffs

Let $t_k$ count lines with exactly $k$ marks. When no line has more than $k$, each such line contributes $k(k-1)$ ordered rich pairs. Write $M$ for the largest number on a nonzero polynomial of total degree at most three.

#theorem(1,"A growing bound",[
Fix an integer $k>=3$, a real $b>0$ and
$ C> 2 sqrt(2 log(k-1)) + (2(k-2))/b . $
For every sufficiently large $n$ there is an $n$-point integer planar set with no $k+1$ collinear, $M<=b sqrt(log n)$ and
$ t_k>=n^2 exp(-C sqrt(log n)) . $
])

#theorem(2,"A fixed bound",[
Fix $k>=3$ and an integer $m>=max(14,4k)$. For every
$ gamma < 2-(2(k-2))/(m-k-2) $
and every sufficiently large $n$ there is an $n$-point integer planar set with no $k+1$ collinear, $M<=m$ and $t_k>=n^gamma$.
])

For instance, take $k=3,m=19$ and any $gamma<13/7$. For smaller fixed $m$ the signed vectors of the #web(cube+"#page=9")[companion note] can give better exponents. At $m=12$ they give $1.84046$ with no four collinear.

== Background
Solymosi and Stojaković obtain an almost quadratic number of collinear $k$-tuples with no $k+1$ collinear, for $k>3$. We arrange the positions of each progression in different horizontal layers. This lets the same construction treat even and odd $k$, and makes the extra restriction on cubic support accessible.

#pagebreak()
= 2. A sphere in three-space

We start with the one exceptional rank in #web(cube+"#page=5")[Theorem 4 of the companion note]. Say a set has the projection property if every linear map on homogeneous coordinates to three coordinates sends it to a cubic, ignoring zero images.

#lemma(3,"The spherical case",[
A finite set $T$ on a two-dimensional sphere in Euclidean three-space, with no four coplanar and having the projection property, has at most fourteen members.
])

#labelt[Proof.] Suppose $N=|T|>=15$. Normalize to the unit sphere. Choose a mark $p$ as north pole. Stereographic projection from $p$ gives $N-1$ points on a real cubic of degree at most three. Indeed it is a linear projection on homogeneous coordinates with $p$ in its kernel. No three images lie on a line and no four lie on a circle, by taking plane sections of the sphere.

Use coordinates $x,y$ in this chart, and complex variables $u=x+i y$, $v=x-i y$. The homogeneous parametrization of the sphere is
$ S=(2x,2y,x^2+y^2-1,x^2+y^2+1). $
Each entry has degree at most one separately in $u$ and $v$. Thus the pullback of a homogeneous cubic has bidegree at most $(3,3)$. A real polynomial has the same degree in $u$ and $v$ by conjugation. A real polynomial of bidegree at most $(1,1)$ is a linear combination of $1,x,y,x^2+y^2$.

The stereographic cubic has an absolutely irreducible real factor $G$ of degree three through all the images, or of degree two through all but at most two of them. Indeed lines cover at most two each and a nonreal pair of conjugate lines covers at most one real point. In either case $G$ has bidegree $(a,a)$ with $a>=2$.

#pagebreak()
= 3. A second pole

Choose a marked image $q$ on $G$, smooth there. An irreducible cubic has at most one singular point, as seen by joining two purported singularities. Project from the corresponding sphere point to a plane. Let $H$ be the pullback to the first chart of a cubic from the projection property.

This polynomial is nonzero since the projection of the sphere contains an open set. It vanishes on every marked image and to order at least three at $q$, because all three coordinates of the second projection vanish there. Its total degree is at most five. In fact the degree-six term would be a multiple of $(x^2+y^2)^3$ with coefficient given by evaluating that second cubic at the projected first pole, which is also a mark.

#boxnote[
  #labelt[Intersection count.] If $G$ has degree three, we have at least $N-1+2>15$ intersections counting multiplicity. For degree two we have at least $N-3+2>10$. By Bézout's theorem $G$ divides $H$ in either case.
]

If $a=3$, the quotient is constant, contrary to the order at $q$. Thus $a=2$. The real quotient has bidegree at most $(1,1)$ and vanishes to order at least two at $q$. It must be a nonzero constant times the squared distance to $q$. Consequently *all* $N-1$ marked images lie on $G$.

== A symmetry to finish
Project orthogonally to the plane perpendicular to a unit vector $w$. The new cubic pulls back to a nonzero polynomial $J$ that is invariant in its zero set under reflection of the sphere across that plane through the origin. We next show $G$ divides $J$, for every such $w$.

#pagebreak()
= 4. Reflection in the chart

For a conic $G$ this follows from $N-1>12$ and $deg J<=6$. If $G$ is cubic of bidegree $(2,2)$ its degree-three part is divisible by $x^2+y^2$, since the monomials $u^3,v^3$ are absent. It therefore passes through the circular points at infinity. Homogenize $J$ to degree six using the displayed sphere parametrization. The four quadratic entries of $S$ vanish at both circular points, so $J$ has multiplicity at least three at each. The total intersection is at least $N-1+6>18$, again proving divisibility.

Reflection across a plane through the origin acts on the stereographic chart by a fractional linear transformation of the conjugate coordinate. For instance, with $w=(h,j,c)$ and $a=h+i j$ one obtains
$ u'=(c-a v)/(overline(a)+c v) . $
Indeed substituting $r mapsto r-2(r dot w)w$ in the parametrization gives this ratio after cancellation of $c u+a$. Only the fact that the two variables are interchanged by invertible fractional linear maps will be used.

Choose the reflection so that some smooth real point of $G$ goes to a finite point off $G$. This is possible since reflection with normal along the difference of two sphere points interchanges them.

The reflected curve $G'$ is distinct and absolutely irreducible, with bidegree $(2,2)$ again. To see the degree statement, homogenize separately in $u$ and $v$. Swapping variables and applying invertible linear substitutions on the two pairs preserves both degrees and irreducibility. There is no factor supported at infinity. The polynomial $J$ vanishes on an arc of $G'$ by reflection, so $G'$ also divides it. The product has bidegree $(4,4)$, impossible. This proves Lemma 3. #ending

#pagebreak()
= 5. From cubic supports to circles

Take a finite set $P$ in $RR^d times RR$ supported on $k$ distinct horizontal layers. Suppose in each layer it is on a Euclidean sphere, with spheres of radius zero allowed. Its line cap is at most $k$ for $k>=3$. Within a layer a line gives at most two points. Across layers it gives at most one per layer.

#theorem(4,"A circle in a layer",[
Project $P$ generically as in #web(cube+"#page=2")[Lemma 1 of the companion note]. If a cubic contains the images of a set $T subset.eq P$ with $|T|>max(14,4k)$, then all but at most $k$ points of $T$ are on one circle in one layer.
])

#labelt[Proof.] Apply #web(cube+"#page=5")[the general projection restriction] to $T$. In the exceptional case the affine span is a three-space with no four coplanar. More than $3k$ marks give four in one layer and these span that three-space. All of $T$ is then in the layer and lies on a two-sphere in its affine span. The projection property restricts to that span by extending linear maps. Lemma 3 rules this out.

In the other case a plane contains at least $|T|-2k>2k$ marks. A plane transverse to the layers would meet each in at most two marks. Thus this plane lies in one layer, where its intersection with the sphere is a circle.

At least seven points on this circle force its nonsingular projected conic as a component of the cubic. Each mark of $T$ off the plane misses the conic generically, since the map at it can vary independently of the map on the plane. These are finitely many further open conditions. Equivalently we can apply the projection property again with such a choice. The remaining marks are collinear and number at most $k$. #ending

#pagebreak()
= 6. Lattice circles

Let $[h]={1,dots,h}$ with $h>=2$ an integer.

#lemma(5,"Uniform count",[
Every circle in $RR^d$ contains at most $(d h)^(o(1))$ points of $[h]^d$, uniformly as $d h$ grows.
])

#labelt[Proof.] If there are three marks choose those as a frame for the plane. Two coordinate functions $X,Y$ are independent on its translation space. Every other coordinate is affine linear in them with integer numerators and a common nonzero denominator, bounded by a fixed power of $h$ by two-by-two elimination.

In these coordinates the squared Euclidean norm gives, after clearing denominators, a positive definite quadratic part with coefficients bounded by a fixed power of $d h$. Add a linear polynomial and a constant so that the resulting quadratic vanishes at the three marks. This recovers the circle, since the three independent equations determine the three coefficients. Clearing the three-by-three determinant keeps all coefficients polynomially bounded.

Write the equation as $a X^2+b X Y+c Y^2+e X+f Y+g=0$. With $D=4a c-b^2>0$ and $l=2a f-b e$, completing squares gives
$ (D Y+l)^2+D(2a X+b Y+e)^2=l^2+D(e^2-4a g) . $
The two quantities being squared determine $X,Y$. Absorb a square factor of $D$ into the second variable. This leaves an equation
$ U^2+D_0 V^2=J $
with $D_0$ positive squarefree and $J$ positive and bounded by a fixed power of $d h$.

#pagebreak()
= 7. Counting the representations

Separate out $gcd(U,V)=r$. For a primitive representation $u^2+D_0 v^2=m=J/r^2$, the residue $v$ is invertible modulo $m$ and $u/v$ is a square root of $-D_0$ there. The case $m=1$ gives at most four representations directly.

For each fixed root any two solutions have determinant divisible by $m$. Its absolute value is at most $m/sqrt(D_0)$ by applying the area bound to $(u,sqrt(D_0)v)$. A zero determinant allows only a common sign change. Equality for a nonzero multiple requires $D_0=1$ and perpendicular vectors. Thus each root gives at most four solutions.

An odd prime power contributes at most two roots when the prime does not divide $D_0$, by factoring the difference of two squares. For an odd target modulo a power of two there are at most four roots, since of the sum and difference of two odd roots at least one has valuation exactly one if the exponent is at least three. A prime dividing $D_0$ gives a single root modulo the prime and none at higher powers. By the Chinese remainder theorem the number of roots is at most $4 tau(m)$, where $tau$ counts divisors.

There are at most $tau(J)$ choices of $r$, giving at most $16 tau(J)^2$ solutions. For each fixed $epsilon>0$ the elementary estimate $tau(J)=O_epsilon (J^epsilon)$ follows by bounding $a+1<=p^(epsilon a)$ for sufficiently large primes $p$, and absorbing a constant for each smaller prime. This proves Lemma 5. #ending

== Consequence
Fixing all but two coordinates of a point on a sphere leaves at most a circle in the last two coordinates. In particular a sphere in the box has at most $h^(d-2)(d h)^(o(1))$ marks.

#pagebreak()
= 8. Many progressions

Put $r=k-1$. Take pairs of vectors $x,z$ in $[h]^d$ agreeing modulo $r$ in each coordinate. There are at least $h^(2d)/r^d$ ordered pairs by Cauchy–Schwarz. Group them by
$ norm(x)^2, quad x dot z, quad norm(z)^2 . $
There are at most $(d h^2+1)^3$ choices. Use a largest class and mark the points
$ ( ((r-i)x+i z)/r,i ), quad 0<=i<=r $
from each pair in the class. In each layer the first coordinate vector has fixed norm. Thus this construction meets the hypotheses of Theorem 4.

Let $S$ be the number of distinct marks and $W$ the number of displayed progressions. They are distinct $k$-point lines since the endpoints can be recovered from layers zero and $r$. We have
$ S &<= k h^(d-2)(d h)^(o(1)), \
  W &>= h^(2d)/((k-1)^d (d h^2+1)^3) . $
A single mark belongs to at most $S$ of the progressions. Moreover, after fixing that mark, the other marks in these progressions form disjoint groups of $k-1$ elements.

== What to remove
For a desired integer cubic bound $m>=max(14,4k)$, put $t=m-k+1$. Remove at least one mark from every $t$-set on a circle within a layer. Theorem 4 then gives $M<=m$ after generic projection. Three noncollinear points determine a circle in their own plane. By Lemma 5 the number of such forbidden sets is at most
$ S^3 (d h)^(o(1) t), $
where the little-oh factor in the exponent is independent of $t$.

#pagebreak()
= 9. Sampling for a growing bound

Write $L=log n$. Choose constants $s>0$, $a>2/b$, $epsilon>0$. Put
$ d=floor(s sqrt(L)), quad
 h=floor(exp((L+a sqrt(L))/(d-2+epsilon))), quad
 p=exp(-a sqrt(L)) . $
Take $m=floor(b sqrt(L))$. All estimates below are for sufficiently large $n$. We have $log h=(1/s+o(1))sqrt(L)$ and $log S<=L+O(sqrt(L))$.

Keep each point independently with probability $p$. The expected number kept is at most $k n h^(-epsilon+o(1))<= n/2$. The probability of exceeding $n$ is exponentially small in $n$. For example, the expectation of two to the power of the sample size is at most $exp(S p)$, and $log 2>1/2$. Set the sample to empty on that event, losing at most $o(1)$ in the expected number of progressions.

Before deletions the expected number of intact progressions is $p^k W$. The expected number of forbidden sets present is at most
$ S^3 (d h)^(o(1) t) p^t <= exp((3-a b+o(1))L) . $
Deleting a point from each costs at most $S$ progressions per set. Even this crude estimate makes the expected loss exponentially smaller in $L$ than $p^k W$, since $a b>2$ and $log(p^k W)>=2L-O(sqrt(L))$.

We obtain a set of at most $n$ marks with at least $(p^k W)/2$ surviving progressions and the required bound on circles. All original line caps persist.

#pagebreak()
= 10. Optimizing the parameters

The lower bound of Section 8 gives
$ log((p^k W)/2) >= (2d-6)log h-d log(k-1) -k a sqrt(L)-O(log d). $
By the definition of $h$,
$ (d-2+epsilon)log h=L+a sqrt(L)+o(1). $
Combining the two gives a lower bound of
$ 2L-(s log(k-1)+(2+2epsilon)/s+(k-2)a+o(1))sqrt(L) . $
Choose $s=sqrt(2/(log(k-1)))$, then $a$ close enough to $2/b$ from above and $epsilon$ small enough for the coefficient to be below $C$.

== Returning to the plane
Project generically by a rational matrix as in Section 5. This preserves all specified collinearities, distinctness and the line cap. There are more than $m$ marks since there are at least $n^(2-o(1))$ lines. The bound $M<=m$ therefore ensures that the ten cubic monomials have rank ten. By the #web(cube+"#page=10")[padding argument] we can add rational points successively to reach exactly $n$, preserving the bound and avoiding all previously determined lines. A common dilation makes all coordinates integral.

This proves Theorem 1. The first-page example follows from $2 sqrt(2 log 2)+2<4.36$ at $k=3,b=1$. #ending

#pagebreak()
= 11. Sampling for a fixed bound

Keep $m$ fixed as in Theorem 2. Choose a constant $alpha$ with
$ 2/(m-k)<alpha<1/(k-1), quad
 gamma<(2-k alpha)/(1-alpha) . $
This is possible since at the left endpoint the last ratio equals $2-2(k-2)/(m-k-2)$.

Set $L=log n$, $d=floor(sqrt(L))$,
$ h=floor(exp(L/(d(1-alpha)))), quad X=h^d, quad p=X^(-alpha) . $
Then $X=n^(1/(1-alpha)+o(1))$ and $X^(1-alpha)<=n$. The size estimate gives $S p<=n/2$ eventually. We have
$ S<=X^(1+o(1)), quad W>=X^(2-o(1)). $
Sample independently as before. This time one needs to control the number of retained progressions through any point.

For a fixed mark, the number of its progressions having all *other* points retained is a sum of independent indicators with mean at most
$ D=X p^(k-1) . $
Here we used $S<=X$, valid eventually. As $alpha(k-1)<1$, the quantity $D$ is a positive power of $X$. As in Section 9, the probability of exceeding $2D$ is at most $exp(-(2 log 2-1) D)$. Discard the whole sample if this occurs at any mark or the sample size exceeds $n$. By a union bound the resulting loss in expected progression count is $o(1)$.

#pagebreak()
= 12. Deletion cost

There are at most $X^(3+o(1))$ forbidden $t$-sets since $t=m-k+1$ is fixed. Each is retained with probability at most $p^t$. Each deletion destroys at most $2D$ progressions, so the expected cost is at most
$ X^(4+o(1)) p^(t+k-1) . $
Divide this by $W p^k$. The ratio is at most
$ X^(2-alpha(t-1)+o(1))=o(1) $
by the choice of $alpha$. Some sample therefore keeps at least
$ (W p^k)/2 >= n^((2-k alpha)/(1-alpha)-o(1)) $
progressions after deletion. Projection and padding as in Section 10 prove Theorem 2. #ending

== Scope
Both tradeoffs give constructions. The corresponding sharp upper bounds are open in this work. In particular we do not know here whether any fixed constant bound on cubic support allows $n^(2-o(1))$ three-point lines with no four collinear.

== References
+ Ben Green, #web(green)[_100 open problems_], Problem 69.
+ József Solymosi and Miloš Stojaković, #web(ss)[_Many collinear $k$-tuples with no $k+1$ collinear points_]. The high-dimensional method and the almost quadratic count for fixed $k>3$ are theirs.
+ #web(cube)[_Twelve points on a cubic_], §§1–4 and 9. This companion note contains all the projection facts used beyond elementary plane geometry and Bézout's theorem.
