#set document(title:"One equation per center in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ONE EQUATION PER CENTER]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#format[One equation per center in the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Write a collinear triple as $(x, x+t(z-x), z)$. Suppose that at each $x$ one nonzero polynomial in $(z_1,z_2,t)$ vanishes on the selected triples. The coefficients may change arbitrarily from one $x$ to the next.

With bounded degree and a bounded number of points per line, a positive density of triples forces one irreducible cubic carrying a positive density of *complete* triples.
]
#fig(139pt,{
  let x=19pt
  let y=64pt
  for (i,u,v,t) in ((0,148pt,4pt,0.64),(1,174pt,40pt,0.45),(2,156pt,83pt,0.72),(3,135pt,129pt,0.55)){
    seg(x,y,u,v,c:slate,th:1.2pt)
    let w=x + (u - x)*t
    let h=y + (v - y)*t
    spot(w,h,[],c:col)
    spot(u,v,[],c:blue)
    if i==1{
      spot(w,h,[$y$],c:col,dy:5pt)
      spot(u,v,[$z$],c:blue,dy:5pt)
    }
  }
  spot(x,y,[$x$],dx:-10pt,dy:4pt)
},[#labelt[One center.] Each ray has its own pair $(z,t)$. A nonzero equation on the three scalar coordinates cuts the possible pairs down to a surface. The proof finds one partition of the plane that works for all these surfaces at once.])
== What changes
#web(green)[Green’s Problem 69] asks for a linear number of marks on a cubic when many pairs have a third mark on their line. This note gives a sufficient condition for the version with bounded line size. An earlier argument used a single equation in all five parameters of a triple. There is no common equation in the hypothesis here. A polynomial chosen for one center need only describe the triples at that center.

The main assertion and the geometric estimates below have been checked in Lean. The final sections discuss consequences for the distribution of larger configurations in a putative counterexample.
#pagebreak()
= 1. The theorem
Let $A subset.eq RR^2$ have $n$ elements, called marks. At most $k$ lie on a line. Let $T$ be a set of ordered triples of *distinct* collinear marks. We do not assume there is just one witness for a pair. Write
$ y=x+t(z-x), quad (x,y,z) in T. #eqn(1) $
There is a unique $t in RR without \{0,1\}$, possibly negative. A polynomial $p(z,t)=sum_i p_(i) (z)t^i$ has *bound* $d$ if its degree in $t$ and the total degrees of all $p_i$ in the two coordinates of $z$ are at most $d$.

#theorem(1,[One equation per center])[
Fix $k,d$ and $delta>0$. Suppose $abs(T)>=delta n^2$. For each first mark $x$ there is a nonzero real polynomial $p_x$ of bound $d$ with
$ p_(x) (z,t)=0 quad "for every" (x,y,z) in T "as in (1)." $
For all sufficiently large $n$, there is an irreducible real plane polynomial $G$ of degree exactly three with
$ abs(setof((x,y,z) in T : G(x)=G(y)=G(z)=0)) >= c n^2. $
The constant $c>0$ and the threshold for $n$ depend only on $k,d,delta$.
]
#mapref("GreenPrivate.equations  ·  GreenPrivate.private_capture")

For instance, the parameter $t$ may be a rational function of $z$ whose numerator and denominator have bounded degree and are chosen for each $x$. Even a list of boundedly many algebraic alternatives works, by taking a product. No bound on heights, no common formula for the coefficients and no information on the triples outside $T$ is needed.

#boxnote[
One can also choose the role of the center separately for each record, provided the list of equations available at each center has bounded size and degree. Retain one of the six permutations of the roles and apply the theorem there.
]
#pagebreak()
= 2. Passing to a dense core
The proof uses two earlier geometric results. We recall their precise roles before developing the new partition argument.

== Latin tables
Choose one triple on each represented line. At most $k^3$ triples are lost per line including the chosen one. Color the marks independently in three colors and keep triples with colors in the prescribed order. In expectation this keeps $1/27$ of them. The resulting family is a partial Latin table with disjoint roles. Any two entries determine the record, since its line is determined and was used only once. This is the only feature of the coloring needed for the two counts below. The disjointness of roles is used in the geometric inputs.

Suppose the table has at least $eta n^2$ records. Repeatedly delete a mark incident to fewer than $eta n/2$ surviving records, together with those records. This removes at most $eta n^2/2$ records in total. Relabel the surviving mark set as $A$, its size as $n$ and its records as $T$. The new $n$ is at least a constant times the old one since $abs(T)<=n^2$. For some fixed $gamma>0$ we have
$ abs(T)>=gamma n^2, quad abs(I(X))>=gamma n abs(X) quad (X subset.eq A), #eqn(2) $
where $I(X)$ is the set of records meeting $X$. A record contributes at most three times in summing degrees. The Lean proof maximizes a score to obtain (2) directly.
#mapref("GreenRecords.triples.extract  ·  GreenFreeze.find_core  ·  GreenRect.spread_core")

== The first geometric input
By the factor theorem in _Complete triples in the inverse orchard problem_, if a nonzero polynomial of bounded degree vanishes on at least $beta n$ marks, then some irreducible cubic factor contains all three marks of $Omega(n^2)$ records. Indeed (2) gives $abs(I(X))>=gamma beta n^2$ for the marked zeros $X$, exactly the required hypothesis for that result. Here $beta>0$ is fixed independently of $n$.

#mapref("GreenRecords.factor_capture  ·  GreenPrivate.nonsparse")
#pagebreak()
= 3. Pairs of labels
Choose labels $f(y),g(z)$ with at most $m$ marks per label, using at most $J n/m$ different labels for $f$. The labels can come from two unrelated partitions. Count the distinct keys
$ (x,f(y),g(z)) quad "of records" (x,y,z) in T. $
#lemma(2,[Block criterion])[
In a core (2), suppose there are at most $J n^2/m$ keys. For $m$ sufficiently large in terms of $k,gamma,J$ and then $n$ sufficiently large in terms of these constants and $m$, one irreducible cubic carries $Omega(n^2)$ complete records.
]
By Cauchy–Schwarz the number of ordered pairs of records with the same key is at least $gamma^2 n^2 m/J$. Some one $f$-class $B$ accounts for at least $gamma^2 n m^2/J^2$ pairs.

Keep the records with $y in B$ and view them as the edges $x z$ of a bipartite graph. Each pair just counted gives a walk $z,x,z'$ with $g(z)=g(z')$. There are at most $n m$ possible ordered ends $(z,z')$. Hence a second application of Cauchy–Schwarz gives at least
$ (gamma^2 n m^2/J^2)^2/(n m) = (gamma^4/J^4) n m^3 #eqn(3) $
ordered closed walks of length four, allowing repetitions. The Latin property ensures the walks specify the participating records.

#fig(105pt,{
  for y in (22pt,84pt){
      seg(23pt,y,158pt,106pt - y,c:slate)
      seg(23pt,y,158pt,y,c:slate)
  }
  spot(23pt,22pt,[$x$])
  spot(23pt,84pt,[$x'$],dy:6pt)
  spot(158pt,22pt,[$z$],c:col)
  spot(158pt,84pt,[$z'$],c:col,dy:6pt)
  seg(23pt,22pt,158pt,22pt,c:accent,th:1.25pt)
  seg(23pt,22pt,158pt,84pt,c:accent,th:1.25pt)
},[#labelt[Two walks with the same ends.] The four edges can have different middle marks, all from $B$. The upper left vertex and the lower left vertex give the two walks counted together.])
#mapref("GreenPrivate.linked_curve  ·  GreenPrivate.efficient.pick")
#pagebreak()
= 4. Why the walks suffice
Here is the second geometric input, in the form needed to finish Lemma 2. The result on frozen pivots in _One endpoint in the inverse orchard problem_ says the following. For any fixed $alpha>0$ and all sufficiently large $m$, the middle marks $B$, with $abs(B)<=m$, determine a nonzero polynomial $F_B$ of degree bounded in terms of $k,alpha,m$. In *every* such partial Latin table supported on at most $3m$ marks with middle marks in $B$, fewer than $alpha m^2$ records have both endpoints off $F_B=0$. Importantly, the same polynomial works on all local tables.

Fix a root edge $(x,z)$ of the graph from §3. Every opposite edge $(x',z')$ in a closed walk rooted there belongs to
$ N(z) times N(x), $
where $N$ denotes neighbor sets in the graph. Each neighborhood has size at most $m$, by the Latin property at the middle marks. Together with $B$ they therefore support all the opposite records on at most $3m$ marks. Apply the frozen pivot result to those records.

There are at most $n m$ root edges, so at most $alpha n m^3$ walks have their opposite edge off the zero set at both ends. In (3) take $alpha=gamma^4/(2J^4)$. Each opposite edge participates in at most $m^2$ walks, by reversing its role with the root. Consequently at least $alpha n m$ edges meet the zero set at an endpoint. Since degrees are at most $m$, at least $alpha n/2$ marks lie on $F_B=0$.

Apply the first geometric input from §2. Although the degree of $F_B$ can grow quickly with $m$, it is fixed before $n$ tends to infinity. This proves Lemma 2. #ending

#mapref("GreenFreeze.local_barrier  ·  GreenRect.rect_curve  ·  GreenPrivate.core_capture")
#boxnote[
The same key bound on the original family implies the same conclusion. Indeed keep the labels when restricting to the core. The two counts only decrease, and the change in $n$ costs a bounded factor. This is #lean("GreenPrivate.block_capture").
]
#pagebreak()
= 5. The geometric task
Set $R=floor(n/m)+1$, with $1<=m<=n$. The central estimate is the following. A *matching at* $a$ is a set of pairs $(z,t)$ with $t!=0$ such that both
$ z quad "and" quad y=a+t(z-a) $
belong to $A$, and each appears at most once in its own role. We do not require $a in A$ in this definition.

#theorem(3,[A common partition])[
There is a partition of $A$ into $O(R)$ blocks with at most $m$ marks each. Assume every nonzero polynomial of plane degree at most $9d$ vanishes on at most $R$ marks.

For *every* center $a$, nonzero polynomial $p$ of bound $d$ and matching at $a$ satisfying $p(z,t)=0$, the number of ordered pairs of blocks occupied by $(z,y)$ is at most $C(k,d)R$.
]
#mapref("GreenDivide.Plan  ·  GreenForms.Row  ·  GreenForms.row_bound")

== Deduction of Theorem 1
Pass to (2). Apply Theorem 3 with the same partition on the two endpoint roles $y,z$. It gives $O_(k,d)(n^2/m)$ distinct keys by summing over the first marks. The constant is independent of $m$, so take $m$ large enough for Lemma 2 with this constant. If the curve bound in Theorem 3 fails, over $n/m$ marks already lie on a nonzero polynomial of degree at most $9d$. The first geometric input, with $beta=1/m$, then gives the conclusion directly. #ending

#mapref("GreenPrivate.one_row  ·  efficient_of_equations  ·  private_core")
== Where the work lies
One might try to ignore marks on the zero set of a partitioning polynomial. That polynomial has growing degree and may contain all the marks. We must control the labels *on* its zero set and the behavior of a moving pair when either mark reaches that set.
#pagebreak()
= 6. Bisection in the plane and on a curve
Consider a finite set $S$ of size $b$. We use polynomial bisection in two settings, the entire plane and a fixed irreducible curve $G=0$ of degree $g>=1$. In the second setting we must avoid divisibility by $G$. No assumption about where $S$ lies is necessary.

For $s$ finite subsets, a real vector space of polynomials of dimension greater than $s$ admits a nonzero element bisecting all $s$ subsets, meaning at most half the marks of each lie on each strict side. To see the finite version directly, for each subset take the sum over its strict majorities of the products of positive parts of the polynomial values on the majority. This continuous function is positive exactly when the positive side contains a strict majority. Subtract the analogous expression for the negative side. The $s$ resulting functions are continuous and odd, so have a common zero on a coefficient sphere of dimension $s$ by Borsuk–Ulam.

== Choosing the space
For the plane, take the square of monomials with exponents below $L$, where $L$ is the least integer above $2 sqrt(s)$. For the curve, choose a coordinate $u$ in which $q=deg_u G>=g/2$ and let $v$ be the other coordinate. Use
$ u^i v^j, quad 0<=i<min(q,L), quad 0<=j<L, $
where $L$ is now an integer just above $2 sqrt(s)+2s/q$. These monomials number more than $s$, and no nonzero linear combination is divisible by $G$ since its $u$-degree is less than $q$. Thus a bisecting polynomial can be taken to have degree
$ O(sqrt(s)) quad "or" quad O(sqrt(s)+s/g), $
respectively. The argument works even if the marked curve is singular or has isolated real points.

#mapref("OMA.odd_zero  ·  GreenDivide.divide  ·  GreenDivide.divide_step")
#boxnote[
The Lean development uses the archived LTS proof of Borsuk–Ulam. Section 19 gives the source and credits. The restriction on $u$-degree lets the same bisection argument work on individual curve components.
]
#pagebreak()
= 7. Iteration and interpolation
Apply §6 to the $s=1,2,4,dots$ strict sign classes produced so far, doubling at each stage. Marks on any zero set are set aside. Stop when the number of prospective classes is the first power of two greater than $b/m$. Empty classes are allowed. A class remaining after $j$ steps contains at most $b/2^j$ marks. Record all its signs as its label.

Let $F$ be the product of the bisectors, or $1$ when none was used. This is nonzero and the labels are locally constant wherever $F!=0$. Summing the degrees gives the following bounds with $r=floor(b/m)+1$.
#block(width:100%,[
#set text(size:12.4pt)
#table(columns:(1.35fr,1.4fr,1fr),stroke:(x,y)=> (bottom:0.5pt+slate),inset:6pt,
 [*Domain*],[*Degree of $F$*],[*Labels*],
 [Plane],[$O(sqrt(r))$],[$O(r)$],
 [Avoiding $G$],[$O(sqrt(r)+r/g)$],[$O(r)$],
)
])
In the second row irreducibility ensures $G$ does not divide the product. We will often use the inequality
$ g deg F = O(g^2+r), #eqn(4) $
which follows from $2g sqrt(r)<=g^2+r$. The Lean implementation rounds the number of stages up to an even integer and uses $4^j$ classes at the end of stage $j$.

#lemma(4,[Removing a finite set])[
For an irreducible plane polynomial $G$ of degree $g$ and any finite set $S$, there exists a polynomial $Q$ vanishing on $S$, with $G$ not dividing $Q$, such that
$ g deg Q=O(g^2+abs(S)+1). $
]
Indeed take $m=1$ above. Since we continued to *more* classes than there are points of $S$, each final strict class has size less than one. So every mark lies on the zero set of the product. #ending

#mapref("GreenDivide.iterate  ·  plane_split  ·  curve_split  ·  punctures")
#pagebreak()
= 8. Labels along the partition curve
Use the plane construction on $A$. Denote the resulting polynomial by $F$, of degree $D=O(sqrt(R))$, and call its zero set the wall. Let $cal(G)$ be the set of its distinct irreducible nonconstant factors, up to scalar multiples. Write $g=deg G$ when summing over them. Thus $sum g<=D$ and $sum g^2<=D^2$.

For each $G$, let $S_G$ be the marks on that factor alone and let $F_G$ be the product of the *other* factors, taken once each. Apply the second construction of §7 to $S_G$ with capacity $m$ and forbidden factor $G$. Denote its polynomial by $U_G$. Form the set
$ E=union_(G in cal(G)) setof(w in RR^2 : G(w)=0 "and" F_(G) (w) U_(G) (w)=0). #eqn(5) $
This set includes all real intersections, even those outside $A$. The factors are coprime to their respective tests. By Bézout and (4),
$ abs(E) &<= sum_G g (D+deg U_G) \
 & = O(D^2+sum_G (abs(S_G)/m+1))=O(R). $
The sets $S_G$ are disjoint, which is essential for the last bound.

== The three kinds of labels
+ Off the wall use the plane sign label.
+ On the wall outside $E$ use the unique factor $G$ and the label from $U_G$.
+ At each point of $E$ use a separate label.

Use distinct tags so labels of different kinds are always different. There are $O(R)$ labels, each taking at most $m$ marks. This gives a label $L(w)$ on the *whole plane*. For $w in.not E$ and $w'$ sufficiently close to $w$,
$ F(w')=0 quad <==> quad F(w)=0 $
implies $L(w')=L(w)$. Indeed at a point of the second kind no other factor and no bisector of that factor can vanish nearby.

#mapref("GreenDivide.Plan.holes_size  ·  fiber  ·  range_size  ·  number_stable")
#pagebreak()
= 9. Two directions on a ray
Fix the center $a$. Abbreviate $rho(z,t)=a+t(z-a)$, so $y=rho(z,t)$. Reversing the pair changes $(z,t)$ to $(y,1/t)$. For a polynomial $p$ of bound $d$ and degree $h$ in $t$, form
$ p^*(y,s)=s^h p(a+s(y-a),1/s). #eqn(6) $
This is a nonzero polynomial of bound at most $3d$. Indeed expanding the powers of $t$ in $p$ gives nonnegative powers of $s$ after multiplication, and substitution of the inverse map recovers $p$ up to a nonzero factor. In particular $p(z,t)=0$ implies $p^*(y,1/t)=0$ for $t!=0$.

#fig(111pt,{
  seg(11pt,87pt,173pt,20pt,c:slate,th:1.55pt)
  spot(11pt,87pt,[$a$])
  spot(92pt,53.5pt,[$y$],c:col)
  spot(173pt,20pt,[$z$],c:blue)
  place(top+left,dx:32pt,dy:18pt,text(size:12pt,fill:accent)[$t=1/2$])
  place(top+left,dx:115pt,dy:67pt,text(size:12pt,fill:accent)[$s=2$])
},[#labelt[Reversal.] Every pair with only the target on the wall will be counted with that mark as its source. We also need (6) to control the number of preimages of exceptional target points.])

We first treat the oriented case, in which $z$ is on the wall or *both* marks are off it. Denote the leading coefficient polynomials of $p$ and $p^*$ by $l$ and $l^*$, respectively. Their degrees are at most $d$ and $3d$. At most $2R$ records are lost on removing
$ l(z)=0 quad "or" quad l^*(y)=0, $
since the records form a matching and we have the curve bound in Theorem 3. If $h=0$ this already covers all records.

For a multiple root, the polynomial $partial_t p$ vanishes as well. Its bound is still $d$ and its degree in $t$ is smaller when $h>0$. We can therefore apply induction to the submatching of such roots, including the leading coefficient tests for the new equation. It remains to handle the simple roots.

#mapref("GreenForms.dual_bound  ·  dual_zero  ·  dual_ne  ·  bounded_rows")
#pagebreak()
= 10. Detecting a zero on a sheet
We need to tell whether a polynomial test $u(z,t)$ vanishes as $(z,t)$ moves among roots of $p$. Simply taking a resultant could give the zero polynomial if $u$ vanishes on one whole sheet. The following construction separates this case.

#lemma(5,[A test on the base])[
Let $p$ have bound $d$, degree $h>0$ in $t$, and leading coefficient $l$. Suppose $u$ has bound $b$. Choose as base either the whole plane or the zero set of an irreducible polynomial $G$. Then there is a nonzero polynomial $H$ in $z$ of degree at most $d(d+1)b$, not divisible by $G$ in the second case, such that the truth of
$ u(z,t)=0 $
is locally constant on the set $p(z,t)=0$, $z$ on the base, $l(z)H(z)!=0$.
]
== A monic polynomial for the test
Work over the ring of real polynomials in $z$. Let $B$ be the $h$ by $h$ matrix with $l$ on the superdiagonal, last row
$ (-p_0,-p_1,dots,-p_(h-1)) $
and zeros elsewhere. At a root the column $v=(1,t,dots,t^(h-1))^t$ satisfies $B v=l t v$. Form
$ M=sum_(i=0)^b u_i l^(b-i) B^i, quad u=sum_(i=0)^b u_i t^i. $
Then $M v=l^b u(z,t) v$ at each root. Since $v$ is nonzero, its eigenvalue obeys
$ W(z,l^b u(z,t))=0, quad W(z,s)=det(s I-M). #eqn(7) $
Each entry of $M$ has degree at most $(d+1)b$ in $z$. Each coefficient of $W$ has degree at most $h(d+1)b$. In particular the cost grows *linearly* with the degree of the test.

#mapref("GreenForms.shift_eigen  ·  scaled_eigen  ·  eliminate")
#pagebreak()
= 11. Removing the trivial powers
Write $W=sum_j W_(j) (z) s^j$. On the plane choose the smallest index $j$ with $W_j$ nonzero. On $G=0$ choose the smallest index with $W_j$ not divisible by $G$. Either index exists since $W$ is monic. Put $H=W_j$. On the chosen base, (7) becomes
$ s^j (H(z)+s Q(z,s))=0 quad "at" quad s=l^b u(z,t). $
Near any point with $s=0$ and $H(z)!=0$ the expression in parentheses stays nonzero. Hence $s$ stays zero there on the set of interest. At a point with $s!=0$, continuity keeps it nonzero. Since $l!=0$, this proves Lemma 5. #ending

#mapref("GreenForms.strip  ·  GreenForms.lock")
== Selecting roots
Fix a real number $M$ larger than the absolute values of all parameters to be counted. On the root set call $(z,t)$ active if
$ l(z)!=0, quad partial_t p(z,t)!=0, quad t!=0, quad l^*(rho(z,t))!=0, quad abs(t)<M. $
The use of the letter $M$ here is independent of the matrix in §10. Apply Lemma 5 to the two tests
$ u_1 &= (partial_t p) t l^*(rho(z,t)) (M^2-t^2), \
   u_2 &= F(rho(z,t)). $
Their bounds are at most $7d+3$ and $2D$. Multiply the two resulting polynomials by one another and by $l$, obtaining $H_0$ of degree $O_(d) (D+1)$. For the curve base assume $G$ does not divide $l$, which holds if even one active root lies over the curve.

Off $H_0=0$ activity is locally constant. Indeed nonvanishing of $u_1$ also separates $abs(t)$ from $M$, and vanishing excludes activity. The second test keeps the wall status of the target constant. Both assertions apply to *all* roots over the base there, including limits of the ones counted.

#mapref("GreenForms.activity_local  ·  GreenForms.barrier")
#pagebreak()
= 12. Counting distinct labels by a maximum
Here is the topological part of the proof. Let $B(z)$ be nonzero. On a base, either the plane or $G=0$, consider real roots $p(z,t)=0$ with $B(z)!=0$. Some roots are accepted. Suppose the following properties hold on this set.

+ Acceptance is locally constant on the root set over the base.
+ Accepted roots have $abs(t)<M$, are simple in $t$, and carry a locally constant label.
+ At each $z$ there are at most $d$ accepted roots.

The label may take values in any set. We will count the distinct labels of a finite sample of accepted roots.

== A compact region for every label
Choose $r$ larger than the squared norms of all sample positions and put
$ S(z)=B(z)^2 (r-z_1^2-z_2^2), quad h=2 deg B+2. #eqn(8) $
For every sufficiently small $e>0$ all sample positions satisfy $S(z)>e$. The closed region $S>=e$ is bounded and stays away from $B=0$. For any sampled label the accepted roots of that label over this region form a nonempty compact set. Indeed any limit is still a root over the base, and the local constancy assumptions keep acceptance and the label. Boundedness in $t$ is part of the assumptions.

Choose such a root maximizing $z_1$. Every sufficiently close position on the base has a nearby root with the same label. To see this, take a small open neighborhood ensuring acceptance and the label on roots. At the maximizing position choose two values of $t$ in it, just to either side of the simple root. They give opposite signs of $p$, and do so still at nearby positions. The intermediate value theorem supplies the desired root.

#boxnote[
Consequently the chosen position is locally rightmost on the part of the base where $S>=e$. All labels use the same polynomial $S$ and the same level $e$.
]
#mapref("GreenTrace.Branch  ·  GreenTrace.Branch.regions  ·  GreenTrace.score")
#pagebreak()
= 13. Paying for the extrema
== The plane
A maximizing position in §12 cannot have $S>e$, for then it could be moved a little to the right. At $S=e$ it must satisfy $partial_2 S=0$. Otherwise, taking upper and lower vertical values with opposite signs of $S-e$ gives positions on the level arbitrarily close and further right, again by the intermediate value theorem.

The polynomial $partial_2 S$ is nonzero. The degree of (8) in $z_2$ is twice that of $B$ plus two, with nonzero leading coefficient. Choose the common level $e$ to avoid any common factor between $S-e$ and $partial_2 S$. Each irreducible factor of the derivative rules out at most one value of $e$, by subtraction. Bézout now bounds the number of positions by $h^2$, even allowing singularities. The number of sampled labels is at most $d h^2$.

#mapref("GreenTrace.small_level  ·  GreenTrace.plane_count")
== An irreducible curve
Suppose $G$ is irreducible of degree $g>=2$, and does not divide $B$. Each maximizing position lies in one of
$ setof(G=S-e=0), quad setof(G=partial_2 G=0). $
Indeed at $S>e$ use the same vertical perturbation for the equation $G=0$. Choose $e$ avoiding the at most one value for which $G$ divides $S-e$. If the curve has a real point, $partial_2 G$ cannot vanish identically, since a univariate polynomial with a real zero has a linear factor. Its degree is smaller than $g$. Thus there are at most $g h+g^2$ positions and at most $d (g h+g^2)$ labels.

If the original sample also includes points on $B=0$, with distinct source positions, we may add $g deg B$ to the answer for those points, regardless of acceptance. This follows from another application of Bézout.
#mapref("GreenTrace.curve_count  ·  GreenTrace.Branch.restricted_bound")
#pagebreak()
= 14. Both marks off the wall
Count the simple roots from §9 with $F(z) F(y)!=0$. In the preceding construction take the plane as base and
$ B=H_0 F, $
where $H_0$ is from §11. Accept an active root with $F(y)!=0$. At an accepted root off $B=0$, both marks lie off the wall, so both labels are locally constant. Acceptance itself is locally constant by §11. At most $d$ roots are accepted over any position because $l(z)!=0$.

== Sample positions on the auxiliary curve
The source may have $H_(0) (z)=0$ even though it is off the wall. We cannot simply charge for all such points. The degree of $H_0$ depends on $D$ and its zero set need not meet $A$ sparsely.

Instead, keep one representative root for each observed label pair. Around a representative, activity and avoidance of the wall are open conditions. Its two labels stay fixed on a small neighborhood. Simplicity in $t$ gives roots in that neighborhood over all sufficiently close source positions, as in §12. A nonzero real polynomial cannot vanish on an open disk. So choose such a position outside $B=0$, and keep the new root as representative.

#fig(120pt,{
  place(top+left,dx:30pt,dy:11pt,ellipse(width:116pt,height:91pt,fill:soft))
  seg(6pt,80pt,171pt,26pt,c:col,th:1.55pt)
  seg(85pt,54.15pt,105pt,76pt,c:accent,th:1.25pt,dash:true)
  spot(85pt,54.15pt,[$z$],c:col,dy:-19pt)
  spot(105pt,76pt,[$z'$],c:accent,dy:4pt)
  place(top+left,dx:10pt,dy:88pt,text(size:11pt,fill:col)[$B=0$])
},[#labelt[Move a witness, keep its label.] The perturbed root need no longer come from the finite marks. This is why the labels and validity tests were defined in the ambient spaces.])

The new sample meets all requirements of §12 and represents all the original pairs. Since $deg B=O_(d) (D+1)$, §13 bounds their number by $O_(d) ((D+1)^2)=O_(d) (R)$.

#mapref("GreenTrace.Branch.open_bound  ·  GreenForms.outside")
#pagebreak()
= 15. When the source is on the wall
Now take the simple roots with $F(z)=0$. Both the source and the target may lie on the wall. We first construct a single forbidden set $S$ of source positions for all components.

Start with $E$ from (5). For every $y in E$, add to $S$ all the $z$ for which $rho(z,t)=y$ at *any* active root, including roots not in the sample. By (6), $1/t$ must be a root of $p^*(y,s)$. Its leading coefficient is nonzero by activity, so there are at most $3d$ choices. Each determines $z=a+(y-a)/t$. We obtain
$ abs(S)<= (3d+1) abs(E)=O_(d) (R). #eqn(9) $
#mapref("GreenForms.returns_bound  ·  GreenForms.preimages")

For each factor $G$ let $S'_G$ be the points of $S$ on $G=0$ alone. The sets $S'_G$ are disjoint. Use Lemma 4 to find $Q_G$ vanishing on $S'_G$ and not divisible by $G$, with
$ g deg Q_G = O(g^2+abs(S'_G)+1). $
If there are no active sample points over $G$, skip that factor. Otherwise form $H_0$ over this curve as in §11 and use
$ B_G = H_0 F_G Q_G . #eqn(10) $
No factor in this product is divisible by $G$.

== Why the pair of labels is constant locally
Over $G=0$ and off $B_G=0$ accept all active roots. The source belongs to no other factor, since $F_G!=0$. It therefore avoids $S$, since $Q_G!=0$. Both marks now avoid $E$. The source stays on the wall along $G=0$ and the target has locally constant wall status by the second test in §11. Apply the stability property of §8 separately to the two projections to obtain local constancy of the pair.

#mapref("GreenForms.wall_protected  ·  GreenForms.make_branch")
#pagebreak()
= 16. The sum and the reversal
On a nonlinear component $G$ put $h_G=2 deg B_G+2$. Counting as in §13, including the sample points on $B_G=0$, costs at most
$ d (g h_G+g^2)+g deg B_G. $
On a linear component there are at most $k$ source marks and the row is a matching. Thus for each component, linear or nonlinear, a bound for the number of occupied label pairs is a constant depending on $k,d$ times
$ g(D+1)+g^2+abs(S'_G)+1. #eqn(11) $
This follows from (10), the bound on $H_0$, the degree bound $D$ for $F_G$ and the estimate for $Q_G$. A source at an intersection can be counted more than once. We only need an upper bound.

Sum (11) over the components. The first two terms cost $O(D^2+D)$. The third costs $O_(d) (R)$ by disjointness and (9). The number of factors is at most $D$. This proves the required $O_(k,d)(R)$ bound for the simple roots over the wall.
#mapref("GreenForms.component  ·  GreenForms.weight_sum  ·  GreenForms.on_wall")

== Completing the proof
The two simple root estimates, the leading coefficient exceptions and the induction of §9 give the oriented estimate under the curve bound up to degree $3d$. There are at most $d$ derivative steps.

On all remaining pairs only the target lies on the wall. Reverse these pairs as in (6). The new matching satisfies a nonzero polynomial of bound $3d$ and has its source on the wall. Apply the oriented estimate with $3d$ in place of $d$. This is where the factor $9$ in Theorem 3 enters. Interchanging the two entries of a label pair preserves the number of distinct pairs. Adding the two estimates proves Theorem 3 and completes the geometric argument. #ending

#mapref("GreenForms.oriented  ·  GreenForms.Row.back  ·  GreenForms.row_bound")
#pagebreak()
= 17. Uniform avoidance at the centers
Here and in §18 we give written consequences of Theorem 1. Consider a sequence of selected families $T$ at fixed $k$, with $n$ tending to infinity, such that every irreducible cubic contains all three marks of only $o(n^2)$ records, uniformly over the cubic. This holds, in particular, if every cubic contains $o(n)$ marks.

For each center $x$ let $b_(d) (x)$ be the largest number of its records on a single nonzero polynomial of bound $d$ in $(z,t)$. Choose the polynomial independently for each center and take the union of the selected records. Theorem 1 gives
$ sum_(x in A) b_(d) (x) = o(n^2) quad "for each fixed" d. #eqn(12) $
The maximum exists because the possible counts form a finite nonempty set. The same estimate holds in any of the three roles after permuting the entries.

== A common polynomial
Suppose $P(x,y,z)$ has bounded degree, and after substitution from (1),
$ Q(x,z,t)=P(x,x+t(z-x),z) $
is not identically zero. Regard $Q$ as a polynomial in $(z,t)$. Choose one coefficient that is a nonzero polynomial in $x$. Its zeros touch only $o(n^2)$ records, by the factor theorem from §2 applied directly to the chosen records, using its version for arbitrary triples. At every other center the specialization is nonzero. Apply (12). This gives a second proof of the additional equation theorem from _An extra equation in the inverse orchard problem_.

#boxnote[
The estimate (12) also controls adaptive choices. After seeing all the earlier marks in a construction, we can ask that the next pair of marks at $x$ satisfy a new nonzero polynomial of bound $d$. At most $b_(d) (x)$ choices work, whatever we have seen.
]
#mapref("GreenRecords.selected_capture  ·  GreenPrivate.private_capture")
#pagebreak()
= 18. Trees of collinear triples
Fix a tree of $s>=1$ triples grown from one root vertex. At each step attach a triple at one old vertex and introduce two new vertices. Specify which occurrence of each vertex is in which role of its ordered record. Count assignments of marks for which all the ordered records belong to $T$. Vertices in different edges need not have distinct images.

Choose two coordinates for the root and three parameters $(z,t)$ for each new edge, ordering the edge so that its old mark is $x$ in (1). All vertex coordinates are polynomials in the resulting $2+3s$ parameters. There are $O_(s,k)(n^(s+1))$ assignments, since the old mark and one new mark leave at most $k$ choices.

#theorem(6,[Generic tree parameters])[
Under the hypothesis of §17, any nonzero polynomial in these $2+3s$ parameters of bounded degree vanishes on only $o(n^(s+1))$ assignments, uniformly in its coefficients.
]
Expand the polynomial in the coordinates of the *last* pair $(z,t)$. For each earlier assignment on which some coefficient is nonzero, at most $b_(d) (x)$ extensions are possible by (12), using the appropriate permutation. For a prescribed value of the attachment mark $x$, there are at most $(k n)^(s-1)$ earlier assignments. Indeed reroot the smaller tree at the attachment vertex. Summation gives $o(n^(s+1))$.

If every coefficient vanishes, choose one nonzero coefficient polynomial and apply induction on the shorter tree. There are $O(n)$ possible extensions of each exceptional assignment. In the base case $s=1$, the coefficient polynomial concerns just the root. The factor theorem bounds the records meeting its zeros by $o(n^2)$. This proves the assertion. #ending

There is a stronger version with a nonzero polynomial in the $3s$ edge parameters chosen separately at each root mark. The same induction applies, choosing the nonzero coefficient separately at each root. The base case is now (12) itself. The assertion concerns the sum over all roots. For a star with its center always in the same role, convexity gives $Omega(n^(s+1))$ assignments in a dense table, so this rules out a positive proportion satisfying the tests.
#pagebreak()
= 19. Verification and sources
#block(width:100%,[
#set text(size:11pt)
#set par(justify:false)
#table(columns:(1.45fr,1.55fr,54pt),stroke:(x,y)=> (bottom:0.5pt+slate),inset:4pt,align:(left,left,right),
 [*Lean file*],[*Main ingredient*],[*Checks*],
 [#lean("SharedPairs")],[Two counts of walks],[14],
 [#lean("Bisection")],[Earlier topological input],[2],
 [#lean("CurvePartition")],[Restricted monomials],[24],
 [#lean("MarkedPartition")],[Stable labels and punctures],[35],
 [#lean("BranchCount")],[Extrema of projected roots],[32],
 [#lean("TestPolynomial")],[Characteristic polynomial],[50],
 [#lean("RadialCount")],[Both orientations],[48],
 [#lean("OneEquation")],[Theorem 1],[7],
)
])
Each extension was replayed with its predecessors in the pinned environment. The $212$ listed dependency checks used only the standard axioms of the project. Run #lean("verify-equation.py") on the pinned checkout to replay the final theorem. The written corollaries in §§17–18 go beyond these checks.

#labelt[Earlier work.] The starting point is #web(green)[Ben Green’s Problem 69] and the #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures version]. The archived #web(webbase)[array argument of CongressionalInsights] and the #web(latinbase)[Latin table extraction] are credited in the earlier Lean files. The two geometric inputs are proved in #lean("OnePivot.lean") and #lean("CubicPieces.lean"), with the four-cycle consequence in #lean("FourCycles.lean"). See the earlier notes in this directory for their proofs in writing.

#labelt[Polynomial bisection.] The general construction goes back to Guth and Katz. For a planar presentation see #web("https://arxiv.org/pdf/1102.5391#page=6")[Kaplan, Matoušek and Sharir, Theorem 2.6]. Our finite bisection and odd-zero input is earlier work from Erdős 95 as reused in the #web(repo+"blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos1087.erdos_1087.R2.H1.lean")[Erdős 1087 proof on the LTS Wiki], including Mario Ullrich’s Borsuk–Ulam formalization. The original source links, acknowledgements and license are carried over in #lean("Bisection.lean").

#labelt[Scope.] This is a sufficient condition for the inverse orchard problem. The step forcing a private equation, or otherwise finding a cubic without that assumption, remains open.
