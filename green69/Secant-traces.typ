#set document(title:"Sums of roots in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[SUMS OF ROOTS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#format[Sums of roots in the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Suppose two marks of each collinear triple lie on a real algebraic curve. If the two column indices often match by affine maps at individual pivots, changing the choice of pivot forces a cubic polynomial graph. The key invariant is the sum of the abscissae of the intersections with a moving line.
]
#fig(157pt,{
  // f(x) = x^3 - x on a translated scale
  let loc(x)=(92pt+65pt*x,76pt-65pt*(x*x*x - x))
  for i in range(96) {
    let a=loc(-1.3+2.6*i/96)
    let b=loc(-1.3+2.6*(i+1)/96)
    seg(a.at(0),a.at(1),b.at(0),b.at(1),c:accent,th:1.55pt)
  }
  let x=loc(-1.1)
  let a=loc(0.25)
  let u=loc(0.85)
  for t in (x,a,u){seg(t.at(0),t.at(1),t.at(0),141pt,c:slate,dash:true)}
  seg(5pt,141pt,179pt,141pt,c:muted)
  seg(x.at(0),x.at(1),u.at(0),u.at(1),c:col,th:1.35pt)
  spot(x.at(0),x.at(1),[$X$],c:col,dx:4pt,dy:6pt)
  spot(u.at(0),u.at(1),[$Y$],c:col,dx:10pt,dy:2pt)
  spot(a.at(0),a.at(1),[$P$],c:col,dx:-2pt,dy:-22pt)
  for (t,s) in ((x,[$x$]),(a,[$a$]),(u,[$u$])){place(top+left,dx:t.at(0)-3pt,dy:143pt,text(size:12pt,s))}
},[On the graph of $f(X)=X^3-X$, a nonvertical secant with three distinct intersections satisfies $x+u+a=0$. Each of its three points can play the role of pivot.])
= What this proves
We give a finite classification for arbitrary real abscissae, including repeated columns. We then deduce an explicit estimate for integer columns. If $n$ marks with at most $k$ on a line have their abscissae in $[0,N) inter ZZ$, and both ends of a record lie on a curve of degree $D$, all but
$ O(k^2 D^6 n N^(2/3)) $
such records lie wholly on cubic polynomial graphs dividing that curve. The third mark need not be assumed to lie on the input curve.

This shortens the classification in _One arithmetic projection in the inverse orchard problem_. It is a written argument for a restricted case of #web(green,[Green’s problem 69]). For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
#pagebreak()
= 1. Affine matches
Let $A subset RR^2$ consist of $n$ marks with at most $k$ on a line, where $k>=2$. A record is an ordered triple $(X,Y,P)$ of distinct collinear marks. We write
$ X=(x,y), quad Y=(u,v), quad P=(a,b). $
Except where stated, we consider only nonvertical records, so $x,u,a$ are distinct. All families consist of distinct records.

Fix two irreducible real polynomials $F,G$ in two variables, with degrees $2<=f,g<=D$. Their zero sets may coincide. We require $F(X)=G(Y)=0$. Fix a real $alpha != 0$. For a pivot $P$ and a shift $beta$ consider records satisfying
$ u=alpha x+beta. #eqn(1) $
A list consists of records with the same $P$ and $beta$. Call it rich when it has more than $2D^2$ records. The same shift may occur at many pivots.

#theorem(1,[Classification at fixed slope])[
Take any union of rich lists for $F,G,alpha$. With at most $50k^2 D^2 n$ exceptions every record has all the following properties.
+ $F$ and $G$ are constant multiples of $Y-p(X)$, where $p$ has degree three.
+ The pivot also lies on this graph.
+ $alpha=-1$ and $x+u+a=-p_2/p_3$, where $p_i$ is the coefficient of degree $i$.
]

Equivalently, if the factors fail the stated conclusion or $alpha != -1$, the whole union costs at most the exception bound. We use Bézout in the form that two coprime real polynomials of positive degrees $d,e$ have at most $d e$ common real zeros. One may complexify, since a common complex factor and its conjugate would give a common real factor.
#pagebreak()
= 2. Passing to lines through the pivot
Use indeterminates $z,t$ for an abscissa and a slope. Put $w=alpha z+beta$ and
$ R(z,t)=F(z,b+t(z-a)), quad S(z,t)=G(w,b+t(w-a)). $
These polynomials are nonzero. For example, on $z!=a$ the slope variable parametrizes the entire vertical line at $z$. Discard pivot marks singular on either curve. The number of discarded pivots is at most $2D^2$, by Bézout with a nonzero partial derivative. Each pivot costs at most $k n$ records, since fixing the first mark determines the carrier line.

Set $r=1$ when $F(P)=0$ and $r=0$ otherwise. Define $s$ similarly using $G$. Then $R$ has the exact factor $(z-a)^r$. Indeed its constant and linear terms in $z-a$ are
$ F(P), quad (partial_1 F)(P)+t (partial_2 F)(P), $
where the subscripts on the derivatives indicate partial differentiation. The same reasoning in $w$ applies to $S$.

#lemma(2,[Removing the pivot])[
For each remaining rich list the two polynomials
$ R_0=R/(z-a)^r, quad S_0=S/(w-a)^s $
are proportional by a nonzero real constant.
]
#labelt[Proof.] Consider the polynomial
$ H(z,y)=(z-a)^D S(z,(y-b)/(z-a)). $
Its degree is at most $2D$. Indeed a monomial $w^i v^j$ of $G$ contributes $w^i$ times the $j$th power of $b(z-a)+(w-a)(y-b)$ times $(z-a)^(D-j)$. All first marks in the list are zeros of $H$. They are distinct, since $X$ determines the carrier through $P$ and also the second abscissa by (1). Thus there are more than $2D^2$ distinct common zeros with $F$. It follows that $F$ divides $H$.
#pagebreak()
= 3. Comparing coefficients
Substituting $y=b+t(z-a)$ now gives $R divides (z-a)^D S$. In the reverse direction use the inverse affine map to get $S divides (w-a)^D R$.

The polynomial $R_0$ has no factor $z-c$ for real $c$. At $a$ this follows from exact division. At $c!=a$ it follows since $F(c,Y)$ cannot be identically zero for a nonlinear irreducible $F$. Likewise $S_0$ has no real vertical factor. Canceling these factors gives both divisibilities $R_0 divides S_0$ and $S_0 divides R_0$, proving the lemma. This covers $w(a)=a$ as well. #ending

== The first two terms
For a real parameter $t$, write
$ F(z,t z+h) = A_(F) (t) z^f +
  [B_(F) (t) + h C_(F) (t)] z^(f-1) + dots . #eqn(2) $
Here $A_(F) (t)=F_(f) (1,t)$, $B_(F) (t)=F_(f-1)(1,t)$ and $C_F=(A_F)'$, with $F_i$ the homogeneous part of degree $i$. Formula (2) follows by expanding monomials. In particular $A_F$ is a nonzero polynomial. Use analogous symbols for $G$.

Call a slope $t$ ordinary if $A_(F) (t) A_(G) (t)!=0$. At an ordinary slope put $B_F^*=(B_(F) (t))/(A_(F) (t))$ and $C_F^*=(C_(F) (t))/(A_(F) (t))$, and likewise for $G$. The degree in $z$ of the two quotients in Lemma 2 is the same, so
$ m=f-r=g-s>=1 . #eqn(3) $

#boxnote[
The ratio of the second coefficient to the first is the negative sum of the roots, counted with multiplicity. We use the coefficients directly, without choosing any roots or branches.
]
#pagebreak()
= 4. The shift is forced
The ratio for $R_0$ is
$ B_F^*+(b-a t) C_F^*+r a. $
For $S_0$, take the same expression with $G,s$ and substitute $w=alpha z+beta$. This adds $m beta$ to the ratio and then divides it by $alpha$. By Lemma 2 the ratios agree, giving
$ m beta = alpha B_F^* - B_G^* + (b-a t)(alpha C_F^* - C_G^*) + (alpha r-s) a . #eqn(4) $

#lemma(3,[The shift law])[
Fix $F,G,alpha,r,s$. If there are rich lists at more than $k$ distinct nonsingular pivots in this class, there is a constant $c$ such that every record of every such list satisfies
$ u=alpha x+gamma a+c, quad m gamma=alpha r-s. #eqn(5) $
Moreover $alpha C_F^*=C_G^*$ and $alpha B_F^*-B_G^*=m c$ at every ordinary slope.
]
#labelt[Proof.] Compare (4) at two different ordinary slopes. Its left side is unchanged at each pivot. The right sides are affine functions of the two coordinates of the pivot, equal at more than $k$ distinct marks. By the line cap, they agree as affine functions. Thus the coefficients of $b$ agree, as do the coefficients of $a$. Writing $J(t)=alpha C_F^*-C_G^*$, we have
$ J(t)=J(t'), quad t J(t)=t' J(t'). $
Both values must vanish since $t!=t'$. There are infinitely many ordinary slopes. The remaining constant in (4) is therefore independent of $t$, and (5) follows from (1). #ending

If $gamma=0$, (5) fixes $u$ given $x$. For each $X$ there are at most $k$ possibilities for $Y$ and then at most $k$ possibilities for $P$. The whole class has size at most $k^2 n$.
#pagebreak()
= 5. Changing the pivot
We show that any one of the four classes $(r,s)$ with more than
$ 10 k^2 D^2 n #eqn(6) $
records has the asserted cubic form. There must be more than $k$ nonsingular pivots since fixing any one mark in any of the three positions leaves at most $k n$ records. Equation (5) applies with $gamma != 0$. Thus $r=1$ or $s=1$. If necessary interchange the two ends before the following argument. The new lists have slope $1/alpha$ and shift $-beta/alpha$, and their sizes are unchanged. We may assume $r=1$.

== There are enough lists after a change
For each proposed new pivot, (5) specifies one affine match, provided the two other abscissae have nonzero coefficients. This holds here. Ignore groups of at most $2D^2$ records and new pivots singular on either factor. This costs at most
$ 2D^2 n + 2D^2 k n . $
There are more than $k$ eligible new pivots left by (6). The new lists need only be rich in this class itself. We need no assumption on their membership in any previously chosen family of lists.

#fig(122pt,{
  seg(16pt,18pt,164pt,18pt,c:muted)
  seg(16pt,62pt,164pt,62pt,c:muted)
  seg(16pt,106pt,164pt,106pt,c:muted)
  for (yy,j) in ((18pt,1),(62pt,0),(106pt,2)) {
    for (xx,i,s) in ((28pt,0,[$X$]),(91pt,1,[$P$]),(150pt,2,[$Y$])){
      let z=if i==j {col}else{accent}
      spot(xx,yy,s,c:z,dy:-19pt)
      if i==j{place(top+left,dx:xx - 6pt,dy:yy - 6pt,circle(radius:6pt,stroke:0.9pt+z))}
    }
  }
},[In each row the circled mark is the pivot. The carrier is unchanged. The coefficient of the new pivot abscissa in (5) must satisfy the same shift law, computed from the other two roles.])
#pagebreak()
= 6. The degree equation
First take $X$ as pivot, with ends $P,Y$. They belong to the same factors $F,G$ as before, respectively, since $r=1$. Now (5) reads
$ u=gamma a+alpha x+c. $
At a new nonsingular pivot $X$, the new first indicator is $1$ because $X$ lies on $F$. Thus the new $m$ is $f-1$, unchanged. By (3) the other indicator must be $s$. We can apply Lemma 3 to the new lists. Its affine shift agrees with $alpha x+c$ at more than $k$ new pivots, hence at two distinct abscissae. We get
$ m alpha=gamma-s, quad m gamma=alpha-s . #eqn(7) $
Subtracting gives $alpha=gamma$. If $s=0$ then $m=1$ since $alpha!=0$. But then $g=m=1$, contrary to the nonlinear factor assumption.

Thus $s=1$ and both ends can be exchanged with the pivot. Take $Y$ as pivot with ends $X,P$. Its match reads
$ a=-(alpha/gamma)x+u/gamma-c/gamma. $
The new second indicator is $1$ since $Y$ lies on $G$, so (3) again gives the same $m$ and the new first indicator is $1$. As before, Lemma 3 gives
$ m/gamma=-alpha/gamma-1. $
Combining with (7) yields
$ m=-2 alpha, quad (m-1) alpha=-1, quad m(m-1)=2. $
Since $m$ is a positive integer, $m=2$, $f=g=3$ and $alpha=gamma=-1$. This slope is unchanged under reversing the ends.
#boxnote[
The second change of pivot is essential to this computation. The first change forces equal coefficients and excludes the case of only one incident factor.
]
#pagebreak()
= 7. A cubic polynomial graph
All original pivots of this class lie on both $F$ and $G$. By (6), there are more than $D^2$ such pivots. Bézout and irreducibility give $G=lambda F$ for some nonzero real $lambda$. In particular the starred coefficients for $F$ and $G$ agree.

Apply the last assertion of Lemma 3 at slope $alpha=-1$. It gives $C_F^*=0$ and $B_F^*$ constant at every ordinary $t$. By (2) we have $(A_F)'=0$ identically, hence $A_F$ is a nonzero constant. The same constancy holds for $B_F$. The homogeneous parts of degrees three and two are therefore multiples of $X^3$ and $X^2$. The full equation takes the form
$ F(X,Y)=c_3 X^3+c_2 X^2+c_1 X+c_0+d Y, quad c_3 != 0. $
Here $d!=0$. Indeed a univariate polynomial in $X$ cannot be nonlinear irreducible over $RR$ and also have a real zero. Solving for $Y$ gives the graph $Y=p(X)$ of exact degree three. Its intersection with any nonvertical line through three distinct marks has abscissae summing to $-p_2/p_3$ by the cubic root formula for the sum.

== Total exceptions
The initial discard of singular pivots cost at most $2D^2 k n$. There are at most four classes, each either giving the classification throughout or contributing at most (6). The total is at most $50k^2 D^2 n$. This proves Theorem 1. #ending

The proof used neither an integer grid nor an ordering of the marks. In particular the shift law also applies when the abscissae are arbitrary real numbers and the two marked ends come from different components of a reducible curve.

#pagebreak()
= 8. An equation for the two columns
We turn to abscissae in $[0,N) inter ZZ$. For completeness we give a real elimination argument that uses only linear algebra and also works before the integer hypothesis enters. Keep the two irreducible factors $F,G$ of degrees $f,g$ and one fixed pivot $P$.

#lemma(4,[Projection])[
Apart from at most $(f+g) k^2$ records at $P$, all column pairs $(x,u)$ from these two factors lie on one nonzero polynomial in two variables of total degree at most $4 f g(f+g)$.
]
#labelt[Proof.] Discard records whose carrier slope $t$ is exceptional in (2). There are at most $f+g$ such slopes, each giving at most $k^2$ records through the fixed pivot. On the other records regard $x,u,t$ as functions, and let $A(t)=A_(F) (t)$ and $B(t)=A_(G) (t)$. The two identities
$ F(x,b+t(x-a))=0, quad G(u,b+t(u-a))=0 $
express $A(t) x^f$ and $B(t) u^g$ by smaller powers of the same column variables, with coefficients in $t$ of degree at most $f$ and $g$ respectively.

For $0<=i<=l$, it follows that $A(t)^l x^i$ is a linear combination of $x^r t^w$ with $0<=r<f$ and $0<=w<=f l$. Indeed induct on $l$. If $i<f$ this is immediate. Otherwise use one copy of $A$ to lower the exponent to at most $i-1$, increasing the required degree in $t$ by at most $f$. Likewise for $B(t)^l u^j$ with $j<=l$.

The $(l+1)^2$ functions $A(t)^l B(t)^l x^i u^j$ thus lie in a space of dimension at most $f g ((f+g) l+1)$. Choose $l=2f g(f+g)$. There is a nontrivial real dependence. Cancel the nonzero multiplier at each record. The resulting polynomial in $x,u$ is nonzero and has degree at most $2l$. #ending
#pagebreak()
= 9. Integer marks on nonlinear factors
We recall the elementary lattice estimate used in _Arithmetic height in the inverse orchard problem_. Write $q=ceil(N^(1/3))$, with $N>=1$.

#lemma(5,[Grid estimate])[
A nonlinear irreducible real plane curve of degree $e$ contains $O(e^2 q^2)$ integer points in $[0,N)^2$.
]
#labelt[Proof.] Use squares of side $q$ aligned with the axes, taking half-open squares for assigning points and their closures for testing the boundary. The curve has no line component. Intersecting with the grid lines shows that $O(e(N/q+1))$ squares have boundary meeting the curve.

For each additional occupied square, the part of the curve in the closed square is compact and nonempty. The maximum first coordinate occurs in the interior, and the partial derivative in the second coordinate vanishes there. Otherwise the implicit function theorem would extend the curve to the right. This gives $O(e^2)$ further squares by Bézout. If that derivative is identically zero the polynomial is univariate, and nonlinear irreducibility precludes a real zero.

Take one point in each occupied square. Every further point gives a nonzero integer difference vector from the chosen point in its square, of magnitude at most $q$ in either coordinate. There are $O(q^2)$ possible vectors. For any one of them the initial point lies on both the curve and its translate. The curves are coprime. Otherwise translation invariance would give a whole line on the curve by iterating the translation from a real point and restricting the polynomial to that line. Bézout gives at most $e^2$ initial points per vector. Since $N/q<=q^2$, the claim follows. #ending

#mapref[GreenGrid.arc_count  ·  GridPrimes.lean]
This argument counts *all* grid zeros of a nonlinear irreducible factor. It requires no line cap on the projected pairs. The cap applies to the original marks.
#pagebreak()
= 10. A uniform estimate for the records
#theorem(6,[Two ends in short columns])[
Let $K$ be a nonzero real polynomial of total degree at most $D>=2$. Assume the abscissae of $A$ lie in $[0,N) inter ZZ$. Among all records with $K(X)=K(Y)=0$, at most
$ O(k^2 D^6 n N^(2/3)) #eqn(8) $
fail to lie wholly on a graph $Y=p(X)$ of degree three for which $Y-p(X)$ divides $K$. The implied constant is absolute.
]
#labelt[Proof.] Vertical records cost at most $k^2 n$. Factor $K$ over the reals. Discard marks on linear factors from the two end positions. There are at most $k D$ such marks, so the cost is at most $2 k^2 D n$. Assign each remaining end to one nonlinear irreducible factor containing it.

At each pivot apply Lemma 4 separately to every ordered factor pair $F,G$. The initial loss over the pairs is at most $2k^2 D^2$ per pivot. The sum of the resulting degree bounds is
$ sum_(F,G) 4 f g(f+g) <= 8 D^3, $
since the sum of factor degrees is at most $D$. Split each projecting polynomial into irreducible real factors. There is no cost for a nonzero constant polynomial, whose zero set is empty. Assign each projected record to one factor.

By Lemma 5 the nonlinear factors together cost $O(k^2 D^6 q^2)$ records per pivot, where $q=ceil(N^(1/3))$. Indeed each projected lattice point has at most $k^2$ original records at a given pivot, and the sum of squared degrees is bounded by the square of the sum. There remain at most $8D^3$ lists on lines at this pivot, one for each linear factor across all the projected equations.
#pagebreak()
== Counting the possible slopes
Discard lists of size at most
$ (2D^2+k^2+1) q^2. $
This costs $O(k^2 D^5 q^2)$ per pivot. In particular we may discard vertical and horizontal lines of column pairs. For example, a fixed first column gives at most $k$ first marks and each determines a carrier through the pivot with at most $k$ second marks.

Every surviving list is rich for Theorem 1 and has more than $q^2$ distinct lattice points. Its slope is a nonzero reduced rational $p/r$ with $r>0$. Distinct lattice points on it are separated by at least $r$ horizontally and $abs(p)$ vertically. Thus
$ max(r,abs(p)) <= N/q^2 <= q. $
Across all pivots the affine matches therefore have at most $2q^2$ possible slopes.

#fig(122pt,{
  for i in range(10){
    for j in range(7){
      place(top+left,dx:15pt+16pt*i,dy:8pt+16pt*j,circle(radius:1.04pt,fill:slate))
    }
  }
  seg(16pt,105pt,160pt,9pt,c:accent)
  for (i,j) in ((0,6),(3,4),(6,2),(9,0)){
    place(top+left,dx:13.3pt+16pt*i,dy:6.3pt+16pt*j,circle(radius:2.72pt,fill:col))
  }
  seg(64pt,73pt,112pt,73pt,c:blue,dash:true)
  seg(112pt,73pt,112pt,41pt,c:blue,dash:true)
},[Two consecutive lattice points along a line of slope $2/3$ are separated by three columns and two rows. A list need only occupy a subset of the lattice points on its line.])

For each of at most $D^2$ ordered pairs of original factors and each slope apply Theorem 1 once to the union of the surviving lists at all pivots. The cost is at most $100 k^2 D^4 q^2 n$. All remaining records lie wholly on the asserted graphs. Adding the previous bounds and using $q<=2N^(1/3)$ proves (8). #ending

#pagebreak()
= 11. One graph contains many records
The proof gives more than membership in the union of cubic graphs. Choose a single assignment of marks to irreducible factors for both end positions, counting associated factors only once. Theorem 1 says that outside the exceptional set the two assigned factors are the very same cubic graph, containing also the pivot.

#theorem(7,[Concentration])[
Suppose a selected family of $T$ records satisfies the hypotheses of Theorem 6. Let $J$ be the exceptional bound in (8) with a sufficiently large absolute constant. If $T>J$, one cubic polynomial graph contains at least
$ (T-J)^2/(k n^2) $
complete selected records, and at least $(T-J)/(k n)$ marks.
]
#labelt[Proof.] For each surviving graph let $m_i$ denote the number of marks assigned to it and $T_i$ the number of surviving records assigned to it. Then $sum_i m_i<=n$ and $T_i<=k m_i^2$, by choosing the two ends and then their third mark. If $T_0^*$ is the maximum of the $T_i$, then
$ T-J <= sum_i T_i <= sqrt(k T_0^*) sum_i m_i <= n sqrt(k T_0^*). $
The mark bound follows for a maximizing graph by $T_i<=k m_i^2$. #ending

== Degree and length
When $N=O(n)$ and $k$ is fixed, (8) is $o(n^2)$ even for $D=o(n^(1/18))$. More generally the same conclusion holds when $D^9 N=o(n^(3/2))$. For a positive density of records Theorem 7 then puts a positive fraction on one cubic graph.

This estimate is conditional on the two algebraic ends. The end model described on the next page supplies them even when the input ordinates are arbitrary real numbers.
#pagebreak()
= 12. Relation to Green 69
Take $n$ real marks with distinct integer abscissae in $[0,C n)$, a fixed cap $k$ and at least $n^2/C$ collinear records. In this application $C$ is a fixed positive integer. The formal construction in #wiki("65ef50e305061f08d8f9",[AlgebraicEnds]) gives, for any fixed positive integer $E$ and all sufficiently large $n$, a model with the following properties.
+ There are at most $n$ marks with the same cap and abscissa interval.
+ There are at least $c(k,C) n^2$ records whose first two marks lie on a single nonzero curve of degree at most $n^(1/E)$.
+ Any polynomial graph of degree at most three through four or more model marks gives a cubic through as many original marks.

Take $E=19$. The error estimate (8) in the model is $o(n^2)$, using $n$ as an upper bound on the model size. Theorem 7 gives a cubic graph with $Omega_(k,C)(n)$ model marks. The third property transfers this mark count to the original drawing. The finitely many smaller sizes can be handled by singleton sets.
#mapref[GreenAxis.algebraic_ends  ·  AlgebraicEnds.lean]

== Scope of verification
This note gives the classification and the integer-column argument in ordinary mathematics. The endpoint construction in the last application is checked in Lean. Its density cost is independent of $E$. See the local proof index for subsequent verification of the classification.

The longer note _One arithmetic projection in the inverse orchard problem_ treats longer progressions and can transfer complete records. The argument here replaces its Sections 16–22 in the classification step. In particular it avoids the analysis of finite poles and needs no passage to branches over a function field.
