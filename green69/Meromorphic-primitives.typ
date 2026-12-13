#set document(title:"Rational coordinates of two Abelian integrals",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("165950")
#let accent2=rgb("a13b27")
#let soft=rgb("edf5f1")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:14.3pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.91em,spacing:1.19em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[MEROMORPHIC PRIMITIVES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let circles="Circle-grids.pdf"
#let pfaff="https://arxiv.org/pdf/math/0506293#page=1"
#let analytic="https://arxiv.org/pdf/1605.04537#page=2"
#let cells="https://annals.math.princeton.edu/2019/190-1/p03"
#let bnz="https://annals.math.princeton.edu/2024/199-2/p05"
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let eq=eqn
#let den=math.op("den")
#let card=math.op("card")
#let re=math.op("Re")
#let im=math.op("Im")
#let res=math.op("Res")
#format[Rational coordinates of two Abelian integrals]
#v(6pt)
#text(fill:muted,size:11pt)[A uniform estimate for the grid problem in Green 69]
#v(9pt)

Consider a real arc on an algebraic curve. Integrate two meromorphic differentials along it, keeping both integrals between $-1$ and $1$. How often can both coordinates be rational numbers with denominators at most $N$?

#boxnote[
  #labelt[Bound.] In the absence of a polynomial relation, the number of such points is
  $ O_d (log^2 (2N) log log(3N)). $
  Here $d$ bounds the genus, the pole degrees and the degree of a real meromorphic parameter. No separation of branch points is assumed.
]

The main application is to pairs of shifted grids on real elliptic curves and circle groups. We improve the sixth power of the logarithm in #web(circles)[Counting grids on real cubic groups]. Each point may now have its own two denominators.

There are two estimates. A polynomial of degree $D$ cuts the lifted arc in $O_d (D^2)$ points, by two applications of Rolle’s theorem. A gap between branch values, however long in logarithmic coordinates, has an exponentially straight middle. Rational points far enough into the middle lie exactly on a line. Only $O_d (log log(3N))$ bounded analytic charts are needed to handle the two ends.

This paper gives written proofs. The estimates here have not been verified in Lean.

#pagebreak()
= 1. Statement

Let $S$ be a smooth connected projective complex curve with a real structure and genus at most $d$. Let $t$ be a nonconstant real meromorphic function on $S$ of degree at most $d$. Let $alpha,beta$ be nonzero real meromorphic differentials, each with pole divisor of degree at most $d$. Assume $d>=1$. On a connected open arc $I$ in $S(RR)$ free of poles, take real primitives $x,y$ of $alpha,beta$ with $abs(x),abs(y)<=1$.

Write $den(r)$ for the positive reduced denominator of a rational number and $infinity$ for an irrational one. Put
$ L(N)=log^2 (2N) log log(3N), quad N>=1. $

#theorem(1,"Two primitives",[
  Assume no nonzero polynomial in $CC[X,Y]$ vanishes identically at $(x,y)$ on $I$. Uniformly for $a,b in RR$,
  $ card #setof[$p in I: den(x(p)-a), den(y(p)-b)<=N$]
    <<_d L(N). #eq(1) $
])

We count points of the parameter arc even if its image crosses itself. The shifts are fixed throughout the arc. We impose no additional bound on the numerators. The hypothesis on $t$ is mild. At a real point the divisor consisting of $g+1$ copies of the point admits a nonconstant real function by Riemann–Roch in genus $g$. Conjugation on this space has a real form of the same dimension.

#labelt[Dependence.] All constants in this paper can depend on $d$. They are independent of the complex structure of $S$, the sizes of coefficients, the integration constants, $N$ and the arc. We may cut an arc into a bounded number of pieces and treat discarded endpoints separately. An identity on an open subarc propagates along the arc by analytic continuation.

#pagebreak()
= 2. Intersections with plane curves

#theorem(2,"Zero estimate",[
  Under the hypotheses of Theorem 1 a nonzero polynomial $P in CC[X,Y]$ of degree $D>=1$ has at most $O_d (D^2)$ distinct zeros $p$ on $I$ after the substitution $X=x(p), Y=y(p)$.
])

Factor $P$ over $CC$. It suffices to prove a bound $O_d (l^2)$ for each irreducible plane curve of degree $l$. If the curve is different from its complex conjugate, it has at most $l^2$ real points by Bézout. Each has boundedly many preimages because $alpha$ has boundedly many zeros. This follows from the degree $2g-2$ of the canonical divisor.

In all other cases assume the plane curve is real. Put
$ R=beta/alpha : S arrow.r bb(P)^1 . $
It has degree bounded in terms of $d$ and is nonconstant, since a constant would give an affine relation between $x$ and $y$. For a line the zero estimate now follows at once. Cut at zeros of $alpha$ so $x$ is monotone. For a nonvertical line of slope $c$, apply Rolle’s theorem to $y-c x$ minus the intercept. Its derivative in $x$ is $R-c$ and vanishes at a bounded number of points.

For $l>=2$ let $T$ be the normalization of the projective plane curve. View $X,Y$ as meromorphic functions on $T$, each of degree at most $l$. Its genus is at most $(l-1)(l-2)/2$. The tangent slope
$ m=(dif Y)/(dif X) : T arrow.r bb(P)^1 $
is nonconstant. Its degree is $O(l^2)$, since the poles of $dif Y$ have total order at most $2l$ and the zeros of $dif X$ have total order at most $2g(T)-2+2l$.

#pagebreak()
= 3. The first application of Rolle’s theorem

Discard the singular points of the plane curve. There are $O(l^2)$, for instance by intersecting with a nonzero first polar. A smooth real point of the curve lifts to a unique real point of $T$.

Cut $I$ at zeros of $alpha$ and at inverse images under $R$ of its branch values and infinity. This costs $O_d (1)$ points by Riemann–Hurwitz. Fix one remaining interval $J$. The map $x$ identifies $J$ with an open interval of the real line. Write $p(X)$ for the inverse map.

In $T(RR)$ remove the poles of $X,Y$, the zeros of $dif X$, the preimages of the two ends of $x(J)$ and the preimages of the singular points. The latter number is $O(l^2)$, by the degree on $T$ of the pullback of a first polar. Indeed at each preimage the polar vanishes. We have removed $O(l^2)$ points. By the real component bound $g(T)+1$ there are $O(l^2)$ arcs left, on each of which $X$ is strictly monotone. An uncut circle is impossible since $X$ would attain an extremum.

Use arcs with $X in x(J)$. The desired points are zeros of
$ Y(q)-y(p(X(q))) . $
Its derivative with respect to $X$ vanishes precisely at pairs
$ R(p)=m(q), quad x(p)=X(q). #eq(2) $
An identically constant difference on a subarc would give a polynomial relation after translating the second variable.

Rolle’s theorem bounds the number of zeros by the number of pairs in (2) plus $O(l^2)$. This reasoning also applies to every finite selection of zeros, so there is no compactness requirement at the ends. We count the critical pairs on a single algebraic curve.

#pagebreak()
= 4. The tangent fiber product

Let $W$ be the normalization of the reduced projective fiber product of $R$ and $m$. Denote its projections by $u:W arrow.r S$ and $v:W arrow.r T$. We record the bounds
$ deg v=deg R <<_d 1, quad deg u=deg m << l^2,
   quad sum_Z (g(Z)+1) <<_d l^2 #eq(3) $
where $Z$ runs over its complex components.

Indeed each map to the projective line is finite and nonconstant. Each component of the fiber product maps onto both factors, by the local equation of the product of two branched covers, or by flatness. At regular values the fiber sizes give the two degrees, added over components. In particular there are at most $deg R$ components.

The map $v$ is unramified outside the inverse images under $m$ of branch values of $R$. There are $O_d (l^2)$ such points on $T$, each contributing at most $deg v$ to the sum of ramification orders. Applying Riemann–Hurwitz over $T$ proves (3). The bounded degree of this particular projection avoids a larger power of $l$.

The open set of pairs where $R$ is unramified is smooth in the fiber product, by the implicit function theorem. In particular every real pair counted in (2) lifts to a real point of $W$. Non-real components exchanged by conjugation have no real points in the disjoint normalization.

#boxnote[
  #labelt[Why the slope map matters.] The algebraic condition $m(q)=R(p)$ describes the first derivative test. Only the single relation $X(q)=x(p)$ is left to impose on its normalization, and the differential of that relation is meromorphic.
]

#pagebreak()
= 5. The second application of Rolle’s theorem

On $W(RR)$ retain the part over $J$ with $X,Y$ finite. There are $O_d (l^2)$ connected intervals and circles in this part. Indeed (3) bounds the original number of components by the real component bound on each real normalization. The cuts over the ends of $J$ cost at most $2 deg u$, and those over poles of $X,Y$ cost at most $2l deg v$. Further cuts at zeros of $v^* dif X$ can also be made within this budget of order $l^2$.

Consider the function $X compose v - x compose u$ on these intervals. Its differential is
$ omega=v^* dif X-u^* alpha . $
The total order of poles is $O_d (l^2)$. A pole of order $h>=1$ pulls back with order $e(h-1)+1<=e h$ at ramification index $e$. Thus on all components where $omega$ is nonzero its total zero count is $O_d (l^2)$ by (3) and the canonical divisor formula.

If the differential vanishes identically on a component with a retained interval, there
$ v^* dif X=u^* alpha, quad
  v^* dif Y=(m compose v) v^* dif X=(R compose u)u^* alpha=u^* beta . $
It follows that $X=x+c$ and $Y=y+c'$ there. As $u$ is nonconstant, substituting this pair in the plane equation gives a forbidden polynomial identity on an open subarc of $I$.

A second application of Rolle’s theorem therefore gives the required $O_d (l^2)$ bound on (2). This proves Theorem 2. #ending

The order $D^2$ in the zero estimate is necessary. A nonzero polynomial of degree at most $D$ vanishes at any specified $binom(D+2,2)-1$ points by homogeneous linear algebra. The hypothesis of Theorem 1 excludes an identity.

#pagebreak()
= 6. A disk estimate for a function of bounded valency

The analytic part of the proof needs uniform constants as branch points collide. We give the short complex variable estimate used throughout.

#lemma(3,"Logarithmic derivative",[
  Suppose $Q$ is holomorphic and zero free on $abs(z-z_0)<r$ and takes each value at most $M$ times. Then
  $ abs(Q'(z_0)/Q(z_0)) <= C M/r $
  for an absolute $C$. The conclusion also holds for a nonzero constant.
])

Reduce to the unit disk and write $H=log Q$ there, using any branch. Choose $w$ in the closed disk of radius $1/2$ maximizing
$ (1/2-abs(w))abs(H'(w)). $
If the maximum is zero the conclusion is immediate. Write $delta=1/2-abs(w)$ and $A=abs(H'(w))>0$. Thus $delta A >= abs(H'(0))/2$.

On the disk about $w$ of radius $delta/2$, the derivative has modulus at most $2A$. Cauchy’s coefficient inequalities and a geometric sum give
$ abs(H'(z)-H'(w))<=2A/7 quad "for" quad abs(z-w)<=delta/16. $
Integrating radially and using Rouché’s theorem against the linear term on that circle shows that the image contains the disk of radius $delta A/32$ about $H(w)$. Indeed the error plus any displacement of that size is strictly smaller than $delta A/16$.

A disk of radius greater than $2pi M$ would contain $M+1$ points differing by integer multiples of $2pi upright(i)$. Their distinct preimages give the same value of $Q$. This proves the bound, for example with $C=128pi$. #ending

The valency hypothesis will always come from a degree bound on a compact algebraic curve.

#pagebreak()
= 7. A real interval and its logarithmic parameter

Split $I$ using the fibers over $-1,1,infinity$ of $t$. Replacing $t$ by its reciprocal on the outer pieces, we may suppose $abs(t)<=1$. On each chart take all branch values of $t$ and all images under $t$ of zeros and poles of the two meromorphic functions
$ A=alpha/(dif t), quad B=beta/(dif t). $
These functions are nonzero and of bounded degree if nonconstant, by the canonical divisor formula. The list has bounded length, by Riemann–Hurwitz. Include infinity.

Cut the real parameter arc over the real parts of all finite values on the list. We have a bounded number of open real intervals on which $t$ is a coordinate. Take one with image $(a,b)$. Split at its midpoint and consider the left half, reflecting $t$ for the right half. Write
$ t=a+e^u, quad -infinity<u<log((b-a)/2). $
The primitives in this coordinate are $X(u),Y(u)$, with derivatives
$ X'(u)=e^u A, quad Y'(u)=e^u B . #eq(4) $

At every real $u$, the disk in the $t$-plane centered at $a+e^u$ of radius $e^u/2$ avoids the list by the real-part cuts. The chosen branch of the inverse of $t$ therefore extends to the disk. In this branch both $A$ and $B$ are nonvanishing and holomorphic. For either function the number of preimages of a value is bounded by the degree on $S$, unless it is constant.

By Lemma 3 and (4), the logarithmic derivatives of $X',Y'$ are bounded on the entire real interval by a constant depending only on $d$.

#pagebreak()
= 8. Uniform charts even near a branch value

The derivatives in (4) are real, continuous and never zero. On $[u-1,u]$ each absolute derivative is within a bounded factor of its value at $u$ by the logarithmic derivative bound. Each primitive has total variation at most two on this segment since it is monotone. Hence
$ abs(X'(u))+abs(Y'(u)) <<_d 1 #eq(5) $
uniformly on the real half-interval.

Both primitives extend with absolute value $O_d (1)$ to the disk $abs(z-u)<1/8$ about any such real $u$. In fact $abs(e^(z-u)-1)<1/4$. The corresponding $t$ lies in the disk of §7 with a margin of at least $e^u/4$. Apply Lemma 3 there to bound the logarithmic derivatives in the complex parameter $z$. Integrate first to bound $X',Y'$ using (5), then integrate once more for $X,Y$.

#labelt[Exceptional ranges.] For every finite listed value $c!=a$ mark the interval
$ abs(u-log abs(c-a))<=2. $
The total length of these ranges and their number are bounded. The preceding fixed-radius disks suffice to cover them by a bounded number of charts, even when their real positions are very far apart.

It remains to treat the complementary intervals $(a_0,b_0)$ in the $u$-parameter. There are boundedly many. The left endpoint may be $-infinity$. For each of these intervals the whole complex annulus
$ e^(a_0)<abs(t-a)<e^(b_0) $
is free of listed values. More precisely, every point $t$ in it is at distance greater than $abs(t-a)/2$ from every finite listed value. This follows by comparing radii, using either the factor $e^2$ or its reciprocal.

#pagebreak()
= 9. Periodic derivatives in a strip

Pass to the simply connected strip
$ a_0 < re z < b_0, quad t=a+e^z. $
The chosen real branch lifts holomorphically to $S$ throughout the strip. To see this, restrict $t:S arrow.r bb(P)^1$ to the inverse image of the annulus. This is a finite unramified covering. Lift the exponential from the strip starting at the chosen real point.

A turn of the annulus permutes the sheets. For the selected sheet some $h$ with $1<=h<=d$ turns return it to itself. Consequently both derivatives in (4) are periodic with period $2pi upright(i) h$. The primitives themselves are defined by integration on the strip and can have additive periods.

#lemma(4,"A long strip",[
  Throughout the strip $abs(X')+abs(Y')<<_d 1$. For real $u$ write
  $ rho(u)=min(u-a_0,b_0-u) . $
  At any $z$ with $rho(re z)>=1$ we have
  $ (X(z),Y(z))=b_ast + c_ast z + O_d (exp(-rho(re z)/d)) #eq(6) $
  for two fixed real vectors $b_ast,c_ast$. If $L=b_0-a_0>=4$, then $norm(c_ast)<<_d 1/L$. When $L=infinity$, $c_ast=0$.
])

At any complex point apply Lemma 3 on the disk of radius $abs(t-a)/2$ in §8 in the branch through that point. The logarithmic derivatives of $X'$ and $Y'$ in $z$ are bounded on the strip. Integrate along a vertical interval from the real axis of length at most $2pi h$ and use (5). Periodicity gives the first assertion everywhere.

#pagebreak()
= 10. Fourier decay and the affine part

Here is the remaining proof of Lemma 4. A bounded periodic derivative $U$ on the strip is a function of $e^(z/h)$ on an annulus. Write its Laurent expansion
$ U(z)=sum_(j in ZZ) c_j e^(j z/h). $
For $j>0$, Cauchy’s estimates on circles approaching the boundary give
$ abs(c_j)e^(j b_0/h) <<_d 1, quad
  abs(c_(-j)) e^(-j a_0/h) <<_d 1 . $
If $a_0=-infinity$ all the negative coefficients are zero.

Integrate the series. In addition to an affine function, one obtains the modes with coefficients $h c_j/j$ for $j!=0$. Summing their absolute values on the smaller strip $rho(re z)>=1$ gives $O_d (exp(-rho(re z)/d))$ by geometric series. The coefficients are real by reflection across the real axis. The constant of integration is real as well. This gives (6).

Apply (6) at the two real points one unit from the ends when $L>=4$ is finite. Boundedness of $X,Y$ on the real interval bounds $norm(c_ast) (L-2)$ by a constant. If the strip has infinite width the same proof with arbitrarily long real intervals gives $c_ast=0$. #ending

#boxnote[
  #labelt[Growing disks.] At real $u$ with $rho=rho(u)>=2$, both functions are bounded by a constant depending only on $d$ throughout $abs(z-u)<rho/2$. Indeed the affine part at $u$ is bounded by (6) and its variation on this disk is bounded by $norm(c_ast) rho/2$. The error term stays bounded there.
]

The last observation permits geometric subdivision in the logarithmic parameter itself. It is the source of the iterated logarithm in (1).

#pagebreak()
= 11. The middle of a long strip

Fix the strip and the affine part of (6). Put
$ M=C_d log(2N), $
choosing $C_d$ large enough that $M>=2$ and the error in each coordinate for $rho(u)>=M$ is at most $10^(-3) N^(-7)$.

Take three real parameter values in that middle region satisfying the rationality tests in Theorem 1. Form the determinant of their rows
$ (1,X(u),Y(u)). $
It is unchanged by subtracting the two fixed shifts. Clearing the two denominators in each row shows that if the determinant is nonzero its absolute value is at least $N^(-6)$.

On the other hand, replacing the last two entries by the affine pair in (6) gives determinant zero. This also holds if the affine map is constant. Both the original entries and the replacements have magnitude at most two, and each determinant has six signed terms consisting of products of two such entries. Thus the original determinant has magnitude at most $24 dot 10^(-3) N^(-7)$. It vanishes.

#labelt[Conclusion.] The tested points of the plane in the entire middle lie on a single affine line. This includes the case of at most one distinct image. Theorem 2 with $D=1$ gives $O_d (1)$ parameter values. It is important here that the line is permitted to depend on the shifts and on the strip.

The outside pieces $rho(u)<2$ have total length at most four. The fixed-radius disks of §8 suffice for them. In between, for $2<=rho(u)<M$, subdivide at powers of two in the distance from the nearer endpoint. On each side the part with $r<=rho(u)<=2r$ has length at most $r$. There are $O_d (1+log M)$ such parts.

#pagebreak()
= 12. The determinant on a bounded analytic chart

Consider a real interval $J$ on which both functions have holomorphic extensions of modulus at most $B>=1$ to the disks of radius $r>0$ about *each* point. In §10 we can take $r$ to be half the lower endpoint of the dyadic range. In §8 we can take $r=1/8$.

#lemma(5,"Interpolation",[
  Let $D=ceil(log(2N))$. If $J$ has length at most $c_B r$ for a sufficiently small positive constant $c_B$, all tested points of $J$ lie on a single nonzero polynomial of total degree at most $D$.
])

Take $s=binom(D+2,2)$ distinct tested parameters in $J$, and form the square matrix of values of the monomials $X^a Y^b$, $a+b<=D$. Write $Delta$ for its determinant. Order the columns by increasing total degree. Shifting the two coordinates is a unitriangular column operation. In each row after shifting, multiplying by the $D$-th power of the product of the two denominators gives integers. Hence
$ Delta!=0 quad ==> quad abs(Delta)>=N^(-2D s). #eq(7) $

A monomial has modulus at most $B^D$ in the disks. Its derivative of order $j$ divided by $j!$ is at most $B^D r^(-j)$ in magnitude, by Cauchy. Replace each row by the divided difference on the prefix ending there. The diagonal entry of this triangular change is the reciprocal of the product of differences from preceding parameters. By the real mean value theorem for divided differences and the determinant expansion,
$ abs(Delta)<=s! B^(D s) (abs(J)/r)^(s(s-1)/2). #eq(8) $

#pagebreak()
= 13. Completing the estimate

Raise (7) and (8) to the power $2/(s(s-1))$. Since $s-1=D(D+3)/2$ and $log N<=D$,
$ N^(-4D/(s-1))>=e^(-8). $
Also $(s! B^(D s))^(2/(s(s-1)))$ is bounded in terms of $B$ alone, by $s!<=s^s$. Choose $c_B$ making (8) strictly smaller than (7).

Thus every square minor of full column size vanishes. The row span is proper, also when the number of tested parameters is below $s$. A nonzero vector annihilating the rows supplies the required polynomial. This proves Lemma 5. #ending

#labelt[Proof of Theorem 1.] Subdivide each dyadic part of §11 into a bounded number of intervals satisfying Lemma 5. The same holds for the bounded-length pieces covered by §8. All interval endpoints can be counted separately. The total number of intervals is
$ O_d (1+log M)=O_d (log log(3N)). $
Each contributes $O_d (D^2)$ points by Theorem 2 and Lemma 5. The middles of the strips contribute a bounded number of points by §11. Summing proves (1). #ending

#boxnote[
  #labelt[The two costs.] The square of the logarithm pays for the degree in the zero estimate. The iterated logarithm pays for the range of possible distances, in the logarithmic parameter, from the end of a long annulus. In particular the cost does not depend on the modulus of that annulus.
]

Theorems 1 and 2 allow arbitrary orders of poles subject to the given degree bound. In the application below the only poles needed are simple ones.

#pagebreak()
= 14. Shifted points on real cubic groups

Take real elliptic curves or nonsplit one-dimensional real tori $G_1,G_2$. Write $X_i$ for their smooth projective models. In each real component of $G_i$ use an angle normalized to have period one, with any choice of origin. Choose also one phase per component.

#theorem(6,"Varying denominators",[
  Let $C subset.eq X_1 times X_2$ be irreducible, with both projections nonconstant and of degrees at most $d$. Suppose its open part in the product of the groups is not a translate of a connected algebraic subgroup. Then $O_d (L(N))$ points of $C$ have both coordinates real in the groups and each angle minus its phase rational modulo one of denominator at most $N$.
])

The two denominators can vary independently. In particular, let $A,B$ be any cosets of finite subgroups of sizes $m,n$ in the two real groups. Then
$ card(C ∩ (A times B)) <<_d L(max(m,n)). $
Indeed differences of angles within a component have denominators dividing the order of the subgroup.

For the proof use the normalization $S$ of $C$. Its genus and the number of singular points of $C$ are bounded in terms of $d$. One may use the Segre embedding after embeddings by degree-three bundles, followed by generic projection to a plane curve of degree at most $6d$. Each singular point maps to a singular point for a generic projection, and these finitely many images can be kept distinct. If $C$ is different from its conjugate, ordinary Bézout already bounds its real points.

The invariant angle differentials pull back to nonzero real meromorphic forms on $S$. On the elliptic factors they are holomorphic, and on the tori they have simple poles at the two ends of the model. The pole degrees on $S$ are bounded by $2d$.

#pagebreak()
= 15. Periods and the exceptional case

Discard the singular points and cut the real normalization at zeros and poles of the two forms and at the inverse images of one angle cut per component. This gives boundedly many arcs with real primitives in $(0,1)$. A real circle without a cut would map by a local diffeomorphism into an open interval, impossible by compactness.

We recall the period argument of #web(circles)[the companion paper, §3]. If a nonzero polynomial vanishes on a lifted arc, its image lies on an irreducible complex affine curve $B$ in the plane of the two primitives. Continue their germs away from the poles. Around each loop the pair changes by a constant vector, and the continued germ is still on $B$.

There is a loop with nonzero first period. A simple pole gives one by its residue. If the differential is holomorphic on $S$, zero periods would give a single-valued holomorphic primitive on a compact surface and hence a zero differential. We can avoid the second form’s finitely many poles when taking the loop.

It follows that $B$ is invariant under a nonzero translation, since the translated curve and $B$ have a common germ. All integer multiples of the translation preserve it. Hence $B$ contains an affine line and equals it. The two primitive coordinates therefore vary affinely in one parameter.

Exponentiating the line back into the product group gives a translate of a complex one-parameter subgroup. The entire image is in the open part of $C$ by the identity theorem. Its Zariski closure is a translate of a connected algebraic subgroup, by continuity of multiplication and inversion and connectedness of the analytic subgroup. The closure has positive dimension, so equals the open part of $C$. This is precisely the excluded case. Apply Theorem 1 to the remaining arcs. #ending

#pagebreak()
= 16. What changes in Green 69

As in #web(circles)[Counting grids on real cubic groups], take a point in the plane and project two distinct cubics to the pencil of lines through that point. On each model the projection has degree at most three after removing any base point. The correspondence of equal pencil coordinates has both projection degrees at most three. Outside the translates in it, Theorem 6 bounds the number of grid pairs by $O(L(N))$.

The same applies to a tangency test using one or both curves, whenever the condition defines a proper correspondence of bounded degree with both projections nonconstant. To treat a reducible equation first remove constant projections and translates, then sum over the remaining components.

These bounds may replace the two-factor error estimates of the companion paper, including in its §§18–21 on the line cap of three. For the two-factor counts alone one can even use the union of all the denominator grids through order $N$ with a common shift. Counts using group closure and higher-dimensional estimates in the companion paper still require their other hypotheses.

#labelt[Why keep the distinction?] A uniform Mordell–Lang theorem such as the one proposed in #web(hly)[Han, Luo and Yu, Theorem 1.1] gives a constant bound for the non-translate part here. The rational angles with a common shift all lie in a translate of torsion. Our analytic argument gives an increasing bound and applies also when the differentials have no such group interpretation.

#labelt[Example outside the circle setting.] On $[1,2]$ take $x=t/2$ and $y=log t$. The forms are $dif t/2$ and $dif t/t$ on the projective line. Winding about zero translates only the second primitive, excluding a polynomial identity by the same reasoning as in §15. Theorem 1 applies with arbitrary real shifts of both coordinates.

#pagebreak()
= 17. A separate real derivative estimate

We give a second way to control the analytic input. It has a weaker final exponent and uses no complex continuation to estimate derivatives. The underlying real inequality may be useful when the family admits zero counts for derivatives but no convenient complex chart.

#lemma(7,"Sparse zeros at a high order",[
  Let $f in C^m ([-1,1])$, with $abs(f)<=1$, $m>=3$ and $1<=j<=m-2$. If $f^((m))$ has at most $q=m-j-1$ distinct zeros in $(-1,1)$, then
  $ abs(f^((j))(0))/j! <= C^m #eq(9) $
  for an absolute constant $C$.
])

Let $r<=q$ be the number of the zeros at which the sign changes, with locations $t_1,dots,t_r$. Put
$ Q(t)=product_(i=1)^r (t-t_i),
  quad phi(t)=(1-t^2)^m sum_(i=0)^(m-1) binom(m+i-1,i)t^(2i). $
Then $f^((m)) Q$ has constant sign, allowing zeros. The polynomial $phi$ is nonnegative, vanishes to order $m$ at both ends and equals $1+O(t^(2m))$ near zero. The last assertion follows by truncating the Taylor series of $(1-t^2)^(-m)$.

In the next two sections $C$ can increase from one line to the next. The degree of $phi$ is at most $4m$, and the sum of absolute coefficients is at most $C^m$ by the binomial bounds. The coefficient sum of $Q$ is at most $2^r$.

For any polynomial of degree at most $5m$ with coefficient sum at most $C^m$, its derivative of order $m$ has absolute value on $[-1,1]$ at most $C^m (5m)^m <= C_1^m m!$.

#pagebreak()
= 18. Interpolating across changes of sign

Integration by parts $m$ times gives
$ integral_(-1)^1 abs(f^((m)) Q) phi
  = abs(integral_(-1)^1 f (Q phi)^((m))) <= C^m m! . #eq(10) $
The sign is fixed on the left before taking the absolute value, and there are no boundary terms.

Set $T(t)=max(t,0)^q$. Interpolate $T$ at $t_1,dots,t_r$ by the polynomial $H$ of degree less than $r$, taking $H=0$ if $r=0$. We claim that $H$ has coefficient sum at most $C^m$ and
$ abs(T(t)-H(t))<=C^m abs(Q(t)), quad -1<=t<=1. #eq(11) $

For orders $0<=l<=q$, the divided differences of $T$ are bounded by $2^q$. For $l<q$ this follows from the mean value formula and $abs(T^((l)))/l!<=binom(q,l)$. At $l=q$ one may first convolve with a smooth nonnegative kernel of integral one supported in $[-epsilon,epsilon]$. The weak derivative of order $q$ is $q!$ times the indicator of the positive half-line, so the bound for divided differences of order $q$ is one, also after passing to the limit at distinct nodes.

The Newton formula now bounds the coefficient sum by $2^q sum_(l<r) 2^l$. The remainder at $t$ is $Q(t)$ times the divided difference of order $r$ when $t$ differs from the nodes. This proves (11).

It follows that
$ abs(integral_(-1)^1 f^((m)) T phi)<=C^m m! . #eq(12) $
Indeed the error $T-H$ is controlled by (10) and (11), and the term $H$ by integration by parts as in (10).

#pagebreak()
= 19. Recovering a derivative at zero

The integral in (12) equals
$ integral_0^1 f^((m))(t) t^q phi(t) dif t . $
Integrate by parts $m$ times on $[0,1]$. At one there are no boundary terms. At zero all derivatives of $t^q phi(t)$ through order $m-1$ vanish except for the derivative of order $q$, whose value is $q!$. Thus the only boundary term has magnitude $q! abs(f^((m-1-q))(0))$. The remaining integral is again bounded by $C^m m!$ by the coefficient estimate of §17. Since $m-1-q=j$, we have
$ abs(f^((j))(0))/j! <= C^m m!/(q! j!) <= C^m m 2^(m-1). $
Absorb the last factors into the absolute constant to prove Lemma 7. #ending

#labelt[From zero counts to common intervals.] Suppose on an open bounded interval $abs(f)<=1$ and the derivative of order $m$ has at most $A m$ distinct zeros for every $m>=1$. Fix $s>=2$. For each $k=1,2,4,dots$ up to $s$, cut the interval at every $k$-th zero of $f^((4k))$ in increasing order.

There are $O((A+1) log(2s))$ cuts in total. In any resulting interval let $x$ have distance at least $rho$ from the ends. For each $1<=j<s$ choose $k<=j<2k$. Apply Lemma 7 with $m=4k$ after rescaling a closed interval of radius $rho/2$ about $x$. There are at most $k-1$ zeros in it, which is at most $m-j-1$. We obtain simultaneously
$ abs(f^((j))(x))/j! <= (C/rho)^j . #eq(13) $
This uses $m<=4j$. No common monotonicity of the first $s$ derivatives is required.

#pagebreak()
= 20. A count using only real derivatives on arcs

For the data of Theorem 1 cut at zeros of $alpha$ and write $y=f(x)$. All positive derivatives of $f$ are restrictions of meromorphic functions on $S$. The first is $R$, and differentiation replaces $h$ by $dif h/alpha$. A fixed effective divisor of bounded degree multiplied by $m$ bounds the pole divisor of the derivative of order $m$. Indeed at each existing pole the order increases by at most one plus the zero order of $alpha$, and new poles can occur only at zeros of $alpha$. No derivative vanishes identically since that would give a polynomial relation. Thus §19 applies with $A=O_d (1)$.

Use $D,s$ from §12. In each resulting interval remove the ends of length $1/N^2$. The permitted abscissae have spacing at least $1/N^2$ even for variable denominators, so this costs $O(1)$ per end. Decompose the rest dyadically by distance from the nearer endpoint. On a range $[rho,2rho]$, (13) and the product rule bound the absolute derivative of order $j<s$ of any monomial, divided by $j!$, by
$ 2^D (2C/rho)^j . $
To see this distribute the derivatives among at most $D$ factors using at most $2^(D+j)$ weak compositions.

Now the proof of Lemma 5 applies with $B=2$ and $r=rho/(2C)$. The number of intervals used is $O_d (log(2s) log(2N))$, each with $O_d (D^2)$ points by Theorem 2. This gives
$ O_d (log^3 (2N) log log(3N)). $
In the fixed-denominator setting the initial spacing is already at least $1/N$. The analytic strip argument saves another logarithm in both settings.

#pagebreak()
= 21. Methods, sources and verification

The determinant in §§11–13 follows the Bombieri–Pila method. See #web(pfaff)[Jonathan Pila, _Note on the rational points of a pfaff curve_] for a predecessor combining real derivative control, zero estimates and interpolation. The geometric zero count in §§2–5 uses the Rolle method associated with Khovanskii. Here the degree of the projection of the tangent fiber product to the varying plane curve stays bounded.

For complex methods of interpolation and parametrization see #web(analytic)[Gal Binyamini and Dmitry Novikov, _The Pila–Wilkie theorem for subanalytic families_] and their #web(cells)[_Complex cellular structures_]. For a general effective polylogarithmic theorem see #web(bnz)[Gal Binyamini, Dmitry Novikov and Benny Zak, _Wilkie’s conjecture for Pfaffian structures_]. The direct proof here uses the elementary disk estimate of §6, periodic derivatives on a strip and a rational determinant of order three in the middle.

We use the usual results for smooth projective curves, in particular normalization, Bézout, the plane genus bound, Riemann–Roch, Riemann–Hurwitz, Harnack’s bound for real components and the degree of a canonical divisor. The complex analysis uses the covering-space lifting property, Cauchy estimates, Rouché’s theorem and Laurent series.

#labelt[Scope.] This is a written argument from work on #web(green)[Green 69]. The mathematical claims of this paper, including Lemma 7, are outside the Lean verification of the qualitative problem. They require independent review. The previous #web(circles)[grid argument] is available separately. No claim is made to priority for general point-counting methods or to a constant numerical estimate for these integrals.

The source is #web("Meromorphic-primitives.typ")[Meromorphic-primitives.typ]. The complete research archive includes the build script and records the agent and model used in this work.
