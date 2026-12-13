#set document(title:"Second-order bounds for several cubics",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ERROR TERMS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let gt="https://arxiv.org/pdf/1208.4714#page=15"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let src=repo+"blob/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean"
#let ggk="https://web.math.princeton.edu/~tg1476/articles/UML.pdf#page=1"
#let bs="https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7"
#let ss="https://people.dmi.uns.ac.rs/~milosst/collinear.pdf"
#let sc="Several-cubics.pdf"
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Second-order bounds for several cubics]
#v(6pt)
#text(fill:muted,size:11pt)[The error at the transition in Green 69 · 13 December 2026]
#v(10pt)

Suppose at least a fraction $delta$ of the ordered pairs in an $n$-point set lie on lines with a third point. Keep the line sizes bounded. The best possible guarantee for the number of points covered by $r$ cubics is
$ alpha_r n + o(n), quad alpha_r=min(r x,sqrt(delta)), $
where $x$ is the sharp proportion for one cubic. How large an error is necessary?

#boxnote[
  #labelt[The change at $delta=1/r^2$.] Below this threshold a bounded error suffices. At and above it, the loss can be at least
  $ n exp(-C sqrt(log n)) $
  for every sufficiently large $n$, even with no four collinear. In particular there is no power saving in the error in this range.
]

Counting the selected triples covered by the cubics gives a different answer. A linear error in their sharp quadratic guarantee suffices at *every* density in $(0,1)$. The same greedy choice attains both guarantees. We also obtain a description of configurations close to equality.

This is a written continuation of #web(sc)[Several cubics in Green 69]. The new arguments are the stability estimate for the two scalar functions, its use with a single greedy sequence and a construction with many triples spread over very small cubic traces. The last of these requires no qualitative inverse theorem.

#pagebreak()
= 1. Three quantities

Let $P$ consist of $n$ distinct points in the real plane with at most $k$ on a line. Select any set $cal(T)$ of at least $delta n^2$ ordered collinear triples of distinct points of $P$. The parameters
$ k>=3, quad r>=1, quad 0<delta<1 $
are fixed and $k,r$ are integers. Constants in asymptotic notation may depend on all three. For #web(green)[Green’s problem 69], take one completion of each rich ordered pair. The results here allow every ordering of each triple and any selection among them.

Choose a family of at most $r$ irreducible plane cubics of degree three. Its traces $X_i$ are the sets of marks of $P$ on the cubics. Require distinct traces. Form the private parts
$ Y_i=X_i without union_(j!=i) X_j . $
Let $T_i$ count those members of $cal(T)$ whose supporting line has *all* its marks in $Y_i$. Set
$ M=card union_i X_i, quad L=sum_i sqrt(T_i), quad B=sum_i T_i. #eq(1) $
A line with three points of an irreducible cubic has no fourth on it lying on that cubic. A pair in $Y_i$ can therefore begin at most one counted triple. In particular
$ T_i<= (card Y_i)^2, quad L<=M. $

Write $M_r,L_r,B_r$ for the individual maxima over these families, and $m_r,l_r,b_r$ for their minima over all admissible configurations and selections. These counts are unnormalized. We treat changes to $M_r$ allowing all nonzero polynomial curves of degree at most three as well.

The same definition works on the real projective plane. The finitely many marks of any construction can be put in a common affine chart by a projectivity.

#pagebreak()
= 2. Statement of the bounds

For $0<t<=1$ put $j=floor(1/t)$ and
$ x(t)=(j+sqrt(j((j+1)t-1)))/(j(j+1)), quad
  alpha_(r) (t)=min(r x(t),sqrt(t)). $
Define $beta_(r) (t)$ to be the minimum of $t$, $r x(t)^2$ and the terms
$ t-(s-r+1)v_(s) (t)^2, quad
  v_(s) (t)=(1-sqrt(((s+1)t-1)/s))/(s+1), #eq(2) $
for integers $r<=s<=2r-2$ with $(s+1)t>=1$. For $r=1$ the last list is empty. Suppress the argument when $t=delta$.

#theorem(1,"Error bounds",[
  For every $delta$ we have
  $ b_r=beta_r n^2+O(n). $
  If $delta<1/r^2$ then
  $ m_r=alpha_r n+O(1), quad l_r=alpha_r n+O(1). $
  If $delta>=1/r^2$ then $alpha_r=sqrt(delta)$ and for a constant $C>0$ and all sufficiently large $n$,
  $ alpha_r n-o(n)<=l_r<=m_r<=alpha_r n-n exp(-C sqrt(log n)). $
])

All the lower bounds hold together for the first $r$ choices of one greedy procedure, discarding common points as in (1). All upper bounds hold even with no four collinear and the full selection. The assertions for $m_r$ persist if all nonzero polynomials of degree at most three are allowed.

For $r=2$, for example, at $delta=1/2$ the error in $m_2$ is larger in magnitude than $n^(0.99)$ for all sufficiently large $n$. Yet $b_2=17n^2/36+O(n)$. Here we used the explicit minimization for two cubics in #web(sc+"#page=4")[the companion note].

#pagebreak()
= 3. Stability and inputs

#theorem(2,"Bounded changes",[
  Fix $D>=0$. Suppose either $B_r<=beta_r n^2+D n$ at any density, or $L_r<=alpha_r n+D$ at $delta<1/r^2$. Then, up to changing $O_(D) (1)$ marks, $P$ is a union of $O_(D) (1)$ finite cosets
  $ Z_i=z_i+H_i, quad 3z_i in H_i $
  on distinct smooth or acnodal cubics, with a flex as origin. All but $O_(D) (n)$ of the ordered distinct collinear triples internal to these cosets are selected.

  This also holds under the corresponding upper bound on $M_r$ in place of $L_r$, and for the values $B,L,M$ from the greedy procedure.
])

The leading proportions in this conclusion are the optimizers of the scalar inequalities below. We will also describe the alternatives above the transition for the point count. There, the part away from one cubic may be much less constrained.

#labelt[Inputs.] We use the greedy and coset arguments of #web(nt+"#page=48")[Nempnett Thrubwell, §14 and Appendix A]. For $r=1$ the bounded error and stability are close variants of the results there. The qualitative input is the full-line version of the inverse theorem proved in Lean by #web(src+"#L62937-L62951")[CongressionalInsights]. See #web(sc+"#page=5")[Several cubics, §4] for the derivation and the exact code checked locally.

For the bounded error we include the projection argument of #web(nt+"#page=50")[Thrubwell, Lemma A.2], which uses the uniform theorems of #web(ggk)[Gao, Ge and Kühne] and #web(bs)[Beukers and Smyth]. This suffices without the three-factor uniform theorem used to obtain the exact additive constant in #web("Nine-points.pdf")[Nine shared points]. The present error and stability results are written proofs.

#pagebreak()
= 4. A scalar inequality with a varying budget

Fix $r$ and use one of the following two pairs of functions.
$ G(t)=alpha_(r) (t)^2, quad
  W(a)=(sum_(i<=r)a_i)^2, #eq(3) $
$ G(t)=beta_(r) (t), quad
  W(a)=sum_(i<=r)a_i^2. #eq(4) $
Here $a$ is a nonincreasing finite or countable list of nonnegative numbers. Use zero padding whenever necessary. Write $q=sum_i a_i$ and $E=sum_i a_i^2$. Assume $0<q<=1$ and put $g(t)=G(t)/t$.

#lemma(3,"Budget inequality",[
  We have $0<E<=q^2$ and
  $ W(a)>=q^2 G(E/q^2)=E g(E/q^2). #eq(5) $
])

For a finite list, divide by $q$ and apply the sharp scalar bounds of #web(sc+"#page=8")[Several cubics, §§7–12] at $t=E/q^2$. These are the inequalities from which the two Lean conclusions #web("SharpProfile.lean")[for points] and #web("TripleProfile.lean")[for triples] are deduced. The minimum formula (2) is equivalent to the piecewise list there. Indeed $t=j x(t)^2+(1-j x(t))^2$ with $0<=1-j x(t)<=x(t)$. Thus $r x(t)^2<=t$ if $r<=j$ and $r x(t)^2>=t$ otherwise.

For $t=1$ there can be only one positive entry and both functions equal one. For infinite lists let the length of the truncation tend to infinity and use continuity, checked next. #ending

The varying budget $q$ is essential for the error analysis. It measures the number of available points lost to exceptional sets and to missing triples.

#pagebreak()
= 5. The two sides of the derivative

For (3) assume henceforth $delta<1/r^2$ unless stated otherwise. For (4) allow any $0<delta<1$.

#lemma(4,"A strict gain",[
  The functions $g,G$ are continuous and nondecreasing on $(0,1]$. We have $G(delta)<delta$, and for some $c,C>0$ and all sufficiently small $h>0$,
  $ g(delta+h)>=g(delta)+c h, quad
    G(delta-h)>=G(delta)-C h. #eq(6) $
])

Indeed on each interval $1/(j+1)<=t<=1/j$ the inverse $x(t)$ increases from $1/(j+1)$ to $1/j$. The adjacent formulas agree at the endpoints. Write
$ w(t)=x(t)^2/t=1/(j+(1/x(t)-j)^2). $
It is strictly increasing with positive derivative in the interior, finite left derivative at the right endpoint and infinite right derivative at the left endpoint. The last assertion follows directly from the square root in $x(t)$.

For (3), $g(t)=min(1,r^2 w(t))$, with the branches meeting at $1/r^2$. For (4), $g$ is the minimum of $1,r w$ and finitely many functions
$ 1-(s-r+1)(v_(s) (t)^2)/t . $
These increase strictly with positive derivative in the interior since $v_(s) (t)$ decreases strictly to zero. At each new left endpoint $t=1/(s+1)$ the entering function equals $r w(t)$ and has infinite right derivative. This preserves continuity and monotonicity.

The constant one cannot minimize (4) at $t<1$. If $t<1/r$ then $r x(t)^2<t$. If $t>=1/r$, then $r>=2$ and $s=r$ gives a smaller term. This proves strictness. All candidates active to the left have finite left derivative at $delta$. Those minimizing immediately to the right have strictly positive lower right slope. Taking their finite minimum proves (6). #ending

#pagebreak()
= 6. The greedy sequence

Start with $cal(T)$ and choose an irreducible cubic $E_i$ that captures as many remaining triples as possible, requiring the entire set of marks of $P$ on each line to lie on that cubic. Remove these triples and continue, always keeping $P$ fixed. Stop if none can be captured. Write $t_i$ for the number removed at step $i$ and $d_i$ for the size of the trace $X_i=P ∩ E_i$. Pad by zeros. The traces selected are distinct and
$ t_1>=t_2>=dots, quad t_i<=d_i^2, quad
  sum_(i<=J) d_i<=n+9 binom(J,2). #eq(7) $
The last bound follows from Bézout. The choice exists since only finitely many traces can occur.

For every $eta>0$ the number of triples left after $J=J(k,eta)$ steps is at most $eta n^2$ for all large $n$. Indeed there are at most $k n^2$ to begin with. As long as at least $eta n^2$ remain, the full-line input of §3 captures at least $c(k,eta)n^2$ with $c(k,eta)>0$.

For the first $r$ choices the passage to private parts loses at most $27r^2 n$ triples. Each trace loses at most $9r$ points. A fixed mark appears in at most $3n$ ordered triples on the full lines of that trace by uniqueness of the third point. Every full line with a selected triple has just three marks, so these account for all losses. In particular
$ B>=sum_(i<=r)t_i-27 r^2 n, quad
  L>=sum_(i<=r)sqrt(t_i)-O_(r) (sqrt(n)). #eq(8) $
If $t_r>=c n^2$ for a fixed positive $c$, the loss in $L$ is $O_(r,c) (1)$ by rationalizing each difference of square roots.

#pagebreak()
= 7. Equality in the limit

Pass to a subsequence as $n -> infinity$ on which $sqrt(t_i)/n -> a_i$ for every $i$ and $card cal(T)/n^2 -> E$. By (7) and the uniform tail estimate
$ q=sum_i a_i<=1, quad sum_i a_i^2=E>=delta . $
For (3) write $V=L^2/n^2$ from the first $r$ choices. For (4) write $V=B/n^2$. By (8) and (5),
$ liminf V>=W(a)>=E g(E/q^2)>=G(delta). #eq(9) $
This proves the leading lower bounds even in (3) at $delta>=1/r^2$, since $g$ remains nondecreasing there.

In the ranges of Lemma 4, suppose along the sequence that
$ V<=G(delta)+D'/n #eq(10) $
for a fixed constant $D'>=0$. This includes every possible counterexample to the bounded-error lower estimates. It also covers the hypotheses of Theorem 2 after increasing $D'$.

We must have $E=delta$ and $q=1$. Indeed the first follows from positivity and monotonicity of $g$ in (9). The second follows from the strict increase immediately to the right in (6). Also $W(a)=G(delta)<delta$, so more than $r$ terms are positive.

#boxnote[
  #labelt[Only finitely many sizes.] If infinitely many terms were positive we could replace two sufficiently small positive tail terms by their sum, still smaller than $a_r$. This preserves the first $r$ terms and the budget, while strictly increasing the square sum. Inequality (5) for the new list contradicts $W(a)=G(delta)$.
]

Let $J$ be the number of positive entries. It is fixed along this subsequence. For each of the first $J$ traces, $d_i/n -> a_i$ by (7), since their lower bounds sum to one in the limit. The union misses only $o(n)$ marks.

#pagebreak()
= 8. Finite cosets

On each of the $J$ cubics we now have $t_i=d_i^2-o(n^2)$. A singular point cannot be one of three distinct collinear points on an irreducible cubic, by intersection multiplicity. On the smooth real locus take the group law with a flex as origin. Three distinct points are collinear exactly when their sum is zero. We use the group description in #web(gt)[Green and Tao, §2].

Let $S$ be the smooth marks on one such cubic and $N=card S$. All but $o(N^2)$ ordered pairs $u,v$ in $S$ satisfy $-u-v in S$. We recall #web(nt+"#page=49")[Thrubwell’s stability argument].

By averaging, a subset $U$ of size $(1-o(1))N$ has
$ card(S ∩ (-u-S))=(1-o(1))N $
uniformly for $u in U$. Composing two such reflections gives $card(S ∩ (S+d))=(1-o(1))N$ for every $d in H=U-U$. Thus $card(U ∩ (U+d))>card(U)/2$. For $d,e in H$, the two translates $U+d,U+e$ meet in $U$, whence $d-e in H$. So $H$ is a subgroup. Summing the intersection counts gives $card H<=(1+o(1))N$. A coset $Z=z+H$ containing $U$ differs from $S$ by $o(N)$ points. At least one zero-sum triple survives in $U$, giving $3z in H$.

Denote the cosets obtained by $Z_i$. All their points are torsion. Only smooth cubics and cubics with an isolated real node, called acnodal cubics, admit such large finite groups. Their complex smooth loci are respectively elliptic curves and copies of $bb(G)_m$. The latter compactify to $bb(P)^1$ with zero and infinity lying over the node.

The next step controls the number of selected triples involving more than one of these cosets, including those with an extra mark on their supporting line.

#pagebreak()
= 9. Two projections

Here we give the estimate from #web(nt+"#page=50")[Thrubwell, Lemma A.2] used below. The uniformity allows the cubics to vary.

#lemma(5,"Pairs on a pencil",[
  Let $E,F$ be smooth or acnodal cubics and let $A,B$ be finite cosets of torsion points on their smooth real groups, each of size at most $N$. Count pairs $a in A,b in B$ with $a,b,p$ distinct and collinear. When $E=F$ require $p$ off the cubic.

  Outside a bounded number of centers $p$, the count is $O(1)$ if the two types agree and $O(N^(2/3))$ otherwise. The constants are absolute.
])

Exclude singular centers and, for distinct cubics, their intersection. On the smooth projective models let $f,g$ be projection from $p$ to the pencil of lines. The degrees are three, or two when removing a simple base point. On a torus model the values at zero and infinity are equal. The correspondence
$ f(a)=g(b) #eq(11) $
has at most three components, each projecting onto each factor with degree at most three.

First suppose both groups are elliptic. The product polarization from degree-one divisors gives each component degree at most six. Apply #web(ggk)[Gao, Ge and Kühne, Theorem 1.1] over $CC$ to the torsion subgroup of rank zero. There are only $O(1)$ torsion pairs outside translates of positive-dimensional abelian subvarieties contained in (11).

For two tori the equation has bidegree at most $(3,3)$. By #web(bs)[Beukers and Smyth, §4.1] each irreducible factor has a bounded number of cyclotomic points or defines a translate of a subtorus. Its Newton polygon has bounded area. In both cases we have only the translates left to consider.

#pagebreak()
= 10. The exceptional centers

The two projections of a positive-dimensional translate in (11) are isogenies up to translation, with trivially intersecting kernels. A nonidentity element of one kernel would induce a nonidentity translation preserving the opposite map. Such a translation has finite order by finiteness of the fibers.

An elliptic quotient by a translation of order at least two is elliptic and any further map to the line has degree at least two. The composite degree is too large. For the torus the map would factor through $z |-> z^d$ with $d>=2$ and then a fractional linear map. This would give different values at zero and infinity.

Thus both isogenies are isomorphisms in characteristic zero. The translate is the graph of an isomorphism $phi$ with $f=g compose phi$. In particular the degrees agree and $p$ is off both cubics. This isomorphism comes from a projectivity, as follows.

+ For smooth cubics the pencil has no base points. Pulling back $cal(O)(1)$ from the pencil identifies the plane hyperplane bundles, and both plane embeddings use the full space of sections.
+ For acnodal cubics identify the two normalizations by $phi$, preserving the pair ${0,infinity}$. Put $p=[0:0:1]$. The first two binary cubics of each parametrization can be taken equal since the coprime pairs define the same map. Evaluation at zero and infinity is proportional on each three-dimensional span of the three forms. The common pair specifies the proportionality and the relation cuts out exactly that span. Thus the spans coincide.

Only boundedly many projectivities take $E$ to $F$. For smooth cubics the nine complex flexes contain a projective frame, since three noncollinear flexes have at most six flexes on their three sides. For acnodal cubics the three complex flexes determine the automorphism on the normalization. In either case restriction to the curve determines a projectivity. The identity on one curve gives only the excluded diagonal. Each other projectivity gives at most one center, since all the lines joining corresponding distinct points cannot coincide.

#pagebreak()
= 11. Different types of cubic

Suppose now that $E$ is elliptic and the other model has coordinate $z$ on $bb(P)^1$. Write $Y$ for the projective correspondence (11) and
$ U={a:f(a)=g(0)}, quad 1<=card U<=3 . $
If $d in.not U-U$ and $lambda!=0$, then
$ (a,z) |-> (a+d,lambda z) $
takes only $O(1)$ points of $Y$ back into $Y$. Indeed every component contains a point over $z=0$, so no component maps into $Y$. On the normalization of each component the maps $f(a+d)$ and $g(lambda z)$ have degree at most nine each. Pulling back the diagonal bounds their number of coincidences by eighteen.

Each real component of the smooth group is a circle. The finite cosets have equally spaced indices on each component they meet. Cut the real pencil at one point and the real source circles at preimages of that point and at their critical points. There are only $O(1)$ cuts by the degree bounds and Riemann–Hurwitz, and only $O(1)$ pairs involving cuts. On each pair of remaining arcs, the solutions of (11) occur in the same or opposite orders in the two indices, by strict monotonicity of the projections.

List the solutions on such a pair of arcs in the first order. From each solution except the last ten choose a step to one of the next ten whose first displacement lies outside $U-U$. This is possible since the ten first coordinates differ and there are at most nine forbidden values.

The sum of absolute index gaps is $O(N)$ in both coordinates because each successive gap is used at most ten times. At most $O(N/K)$ steps have a gap greater than $K$. All other steps use $O(K^2)$ translations in the two groups since signed index differences determine displacements. Each occurs only $O(1)$ times by the first paragraph. Taking $K=ceil(N^(1/3))$ proves Lemma 5. #ending

#pagebreak()
= 12. Losing the exceptional points

For each of our $J$ cosets take
$ A_i=(P ∩ Z_i) without union_(j!=i) E_j, quad
  m_i=card A_i, quad b=n-sum_i m_i . $
Call points of the $A_i$ good, the remaining $b=o(n)$ points exceptional. Let $u_i$ count selected triples on lines having all their marks in $A_i$. In particular $0<=u_i<=m_i^2$.

#lemma(6,"Counting loss",[
  We have $u_i<=t_i$ and
  $ sum_(i<=J)u_i>=delta n^2-O(n+b n^(2/3)+b^2). #eq(12) $
])

Every record in $u_i$ survives until the $i$th step, since its points lie on no other $E_j$. For (12), first count collinear triples failing to have all three entries in one $A_i$.

+ With three good points, two come from the same type of cubic. If these two are on the same cubic the third point lies off that cubic. Apply Lemma 5 to the pair with the third as center. This costs $O(n)$ in total, since each exceptional center of the lemma belongs to only $O_(k) (n)$ triples.
+ With two good points use the remaining point as center. This costs $O(n+b n^(2/3))$. If the two are from one group and the center is on the same cubic, it is smooth and in that coset by closure under $p,q |-> -p-q$. Thus it must be among the boundedly many removed intersections, also costing $O(n)$.
+ With at least two exceptional points count their pairs, at cost $O_(k) (b^2)$.

A triple in one $A_i$ may still have another mark on its line. This gives a triple of the preceding kinds using the extra mark and two of the original points. Each such line accounts for only $O_(k) (1)$ triples, proving (12). #ending

#pagebreak()
= 13. Recovering the budget

For the fixed $J$ define
$ q'=sum_(i<=J) sqrt(u_i)/n, quad E'=sum_(i<=J) u_i/n^2, quad
  tau=1-q'>=b/n. $
We have $q'->1$. Indeed $m_i/n -> a_i$ and $sum_i m_i^2/n^2 -> delta$. By (12) and $u_i<=m_i^2$, each $u_i/n^2 -> a_i^2$. The lost energy is bounded by
$ E'>=delta-H, quad H=C(1/n+(b/n)n^(-1/3)+(b/n)^2). #eq(13) $

Apply (5) to the sorted list of $sqrt(u_i)/n$. Its first $r$ entries are bounded term by term by the first $r$ of $sqrt(t_i)/n$, since $u_i<=t_i$ and the latter list is already sorted. Since $a_r>0$, (8) gives
$ V>=E' g(E'/(q')^2)-O(1/n). #eq(14) $

Suppose $n tau$ is unbounded, taking a subsequence on which it tends to infinity. Then $H=o(tau)$ and
$ E'/(q')^2>=(delta-H)/(1-tau)^2 >=delta+delta tau $
eventually. By monotonicity and the first estimate in (6),
$ E' g(E'/(q')^2)>=(delta-H)(g(delta)+c delta tau)
  >=G(delta)+c' tau $
for a fixed $c'>0$. This contradicts (10) and (14). Consequently
$ n tau= b+sum_i (m_i-sqrt(u_i))=O(1). #eq(15) $

In particular $H=O(1/n)$. By (14), monotonicity of $g$, and the second estimate of (6), we get
$ V>=G(E')-O(1/n)>=G(delta)-O(1/n). #eq(16) $
This argument works at reciprocal densities even when an ordinary two-sided derivative bound would fail.

#pagebreak()
= 14. Completing the lower bounds

For (4) multiply (16) by $n^2$. For (3) take the nonnegative square root, using $alpha_r>0$, and multiply by $n$. The resulting bounds have respective errors $O(n)$ and $O(1)$.

For the structure conclusion, each $m_i^2-u_i$ is $O(n)$ by (15). Put $h_i=card Z_i-m_i=o(n)$. Every point of $Z_i without A_i$ is the negative sum of at least $card Z_i-2h_i$ ordered pairs of $A_i$. These pairs cannot initiate a triple counted by $u_i$, and pairs for different missing points are disjoint. Thus
$ h_(i) (card Z_i-2h_i)<=m_i^2-u_i=O(n). $
Each $card Z_i/n -> a_i>0$, giving $h_i=O(1)$. Now (15) also gives $b=O(1)$. This proves the claimed bound on the number of mark changes. There are at most $(card Z_i)^2-u_i=O(n)$ missing internal triples per coset by the same estimates.

#labelt[Uniformity.] The argument has been on subsequences. If a lower bound with a constant error in (16) after multiplication by $n$ failed, we could choose a sequence with $n(G(delta)-V)->infinity$. It satisfies (10) and the subsequence just obtained contradicts that divergence. The same applies to the least simultaneous constant for Theorem 2, bounding the number of cosets, the edits and the number of missing triples divided by $n$. For bounded $n$ all such quantities can be bounded trivially, allowing the empty union.

Thus the lower estimates hold for every greedy sequence, independent of tie choices. In particular at the fixed $r$ the same first $r$ choices work for both bounds. At and above the point transition use (9) in place of (16) for $L$. This proves Theorem 2 and the lower bounds of Theorem 1. #ending

#pagebreak()
= 15. What changes at the transition

Take $delta>=1/r^2$ and now suppose
$ M_r<=sqrt(delta)n+o(n). $
This range requires $r>=2$. Take limits as in §7 and put $S=sum_(i<=r)a_i$, $t=a_r$. Then $S=sqrt(delta)$ and $E=delta$ by (8)–(9). For any sorted list of budget $q$ we have
$ E<=F(S,t)-(1-q)t, #eq(17) $
$ F(S,t)=(S-(r-1)t)^2+(r-1)t^2+(1-S)t. $
Indeed above the floor $t$ in the first $r$ entries, the sum of squares of the excesses is at most the square of their sum. Each further square is bounded by $t$ times the entry. This proves (17).

The function $F$ is strictly convex in $t$ between $0$ and $S/r$, with endpoint values $S^2$ and $S/r$. Since $S>=1/r$, equality forces $t=0$ or else $S=1/r$ and $t=S/r$.

+ If $t=0$ then $E=S^2$ forces just one positive entry $a_1=sqrt(delta)$. The first cubic has $(sqrt(delta)+o(1))n$ marks since $M_r$ bounds its size. By §8 this trace differs in $o(n)$ points from one closed coset. Every other cubic has $o(n)$ marks uniformly, or its union with the first would violate the assumed bound. All but $o(n^2)$ selected triples are on full lines of the first cubic.
+ If $t=S/r$, we are at $delta=1/r^2$. Equality in (17) requires $q=1$ and each tail entry either $t$ or zero. Hence the positive entries are exactly $r^2$ copies of $1/r^2$. The marks are then within $o(n)$ changes of the corresponding union of cosets, by §§7–8.

These are subsequential alternatives. At the transition there is a stronger restriction on the second one.

#pagebreak()
= 16. The balanced alternative

Assume in the second case of §15 that
$ M_r<=n/r+D $
for a fixed $D$. We show that this forces $M_r>=n/r-O_(D) (1)$ along this subsequence, with only boundedly many edits and *every* coset size $n/r^2+O_(D) (1)$.

Use §§12–13 with $J=r^2$ and the sorted list of $sqrt(u_i)/n$, writing $S',t'$ for its first $r$ sum and its $r$th entry. We have $t'->1/r^2$. Every subset of at most $r$ of the good groups is covered by its cubics. Consequently
$ S'<=M_r/n<=1/r+D/n. $
Using (17) directly and the endpoint maximum for $F$, we get
$ delta-H<= E'<=max((S')^2,S'/r)-tau t'
  <=delta+O_(D) (1/n)-tau t'. $
If $n tau$ were unbounded, (13) would give $H=o(tau)$ on a subsequence and contradict $t'->1/r^2$. Thus (15) holds again, giving $H=O_(D) (1/n)$ and the same bounds on missing points as in §14.

The $r^2$ disjoint good groups now have total $n-O_(D) (1)$. Their first $r$ sizes in decreasing order sum to at most $n/r+D$, since their union can be covered. If the largest size is $m$, the next $r-1$ sum to at least
$ (r-1)/(r^2-1)(n-m-O_(D) (1)) $
by averaging. Hence $m<=n/r^2+O_(D) (1)$. The total gives the matching lower bound on each size.

#boxnote[
  #labelt[Consequence.] A sequence on which $sqrt(delta)n-M_r -> infinity$ must be in the first case of §15, even at equality $delta=1/r^2$. Only the single large coset and a dispersed remainder can produce such losses.
]

#pagebreak()
= 17. Realizing the bounded errors

Consider a fixed finite list of positive sizes $a_i$ with sum one and square sum $delta$. Examples attaining the upper bounds use these lists, omitting zero entries.

+ For $m_r,l_r$ below $1/r^2$ take $j$ copies of $x=x(delta)$ and one entry $1-j x$. This also realizes the term $r x^2$ of $beta_r$ when that term minimizes. In the latter case $r<=j$, since $beta_r<delta$.
+ For a minimizing term (2) take one entry $1-s v_(s) (delta)$ and $s$ copies of $v_(s) (delta)$. The first is at least as large as the others, and their square sum is $delta$ by the formula for $v_s$.

We need groups of sizes $a_i n+O(1)$ meeting the density *exactly as an inequality*. We give the construction of #web(nt+"#page=53")[Thrubwell, Appendix A.3] for these general lists. Each component is a cyclic subgroup on an acnodal cubic. With order $m$ it has
$ m^2-3m+2 gcd(m,3) #eq(18) $
ordered distinct collinear triples by inclusion-exclusion for the three possible equalities among zero sums. One may use the explicit model in #web("Nine-points.pdf#page=18")[Nine shared points, §17].

If the sizes differ, round to integer orders of total $n$ and transfer a sufficiently large constant number of points from a smallest to a largest part. Rounding costs $O(n)$ in the square sum. Each unit transferred increases the sum by $2n(max_i a_i-min_i a_i)+O(1)$ for a bounded number of transfers. Hence we can arrange a square sum at least $delta n^2+3n$.

Place the groups in general projective position with distinct points, no mixed triples and no mark of one on another cubic. Each unwanted incidence excludes a proper algebraic set, since a single component can be moved away from the others.

#pagebreak()
= 18. When all the sizes agree

If there are $h$ equal groups then $h>=2$ and $delta=1/h$. Take integer orders $m_i=n/h+O_(h) (1)$ with sum $n+3(h-1)$. Choose one collinear triple in each group and identify these triples by independent projectivities.

Make the common line temporarily the line at infinity. Vary the copies by independent translations. This avoids all other collisions of marked points, incidences of a finite mark with another chosen cubic and collinearities involving finite points from two or more copies. Indeed each such condition is proper by translating one finite point independently of the others, or, for a line through one shared point, changing the direction of the joining line.

The common line has only its three marks. Every other line meeting the union in a triple has all its marks on one component. There are exactly $n$ points, no four collinear. By (18) the number of ordered triples is
$ sum_i (m_i^2-3m_i+2 gcd(m_i,3))-6(h-1) $
$ =n^2/h+(3(h-2)n)/h+sum_i (m_i-bar(m))^2+O_(h) (1), $
where $bar(m)=(n+3(h-1))/h$. This suffices for $h>=3$. For $h=2$ choose the two orders to differ by ten or eleven. The bounded term is at least $9/2-9+4-6=-13/2$ and the squared deviations contribute at least fifty.

In both cases of §§17–18 any polynomial curve of degree at most three other than the chosen cubics meets their union in at most $9h$ points, where $h$ denotes the list length, by Bézout. Thus at most $r$ cubics cover at most the sum of the $r$ largest sizes times $n$, plus $O(1)$. They carry at most the sum of those $r$ squares times $n^2$, plus $O(n)$. This proves all upper bounds in the bounded-error ranges.

#pagebreak()
= 19. Many triples on small cubic traces

We need a different example for the remaining upper bound. The construction uses the idea of a high-dimensional grid and projection as in #web(ss)[Solymosi and Stojaković, _Many collinear k-tuples with no k + 1 collinear points_]. We keep track of the sizes of intersections with cubics as well.

#lemma(7,"A dispersed set",[
  For every sufficiently large integer $N$, there are at most $N$ real planar points with no four collinear and at least
  $ N^2 exp(-C sqrt(log N)) $
  unordered collinear triples. No nonzero polynomial curve of degree at most three contains more than $C sqrt(log N)$ of these points. The constant $C$ is absolute.
])

Put $d=ceil(sqrt(log N))$ and $q=floor((N/3)^(1/d))$. Use the three layers of heights zero, one and two in $RR^(d+1)$, with the first $d$ coordinates in the box ${1,dots,q}^d$. For at least $q^(2d)/2^d$ ordered pairs $x,z$ in the box, their coordinates have matching parities. This follows by Cauchy over the $2^d$ parity classes. The midpoint $y=(x+z)/2$ is again in the box. We have three distinct collinear points
$ (x,0), quad (y,1), quad (z,2). $

Pigeonhole the three squared norms of $x,y,z$, each with at most $d q^2$ possibilities. Restrict each layer to its resulting sphere. We retain at least
$ R=q^(2d)/(2^d(d q^2)^3) #eq(19) $
triples and have at most $3 q^d<=N$ points. No two triples in this count are the same unordered set since the heights distinguish all roles. A line inside a layer meets its sphere in at most two points. Any other line either misses all layers or meets each at most once.

#pagebreak()
= 20. Projection and sampling

Choose a real affine map from $RR^(d+1)$ to the plane. Generically it preserves distinctness and all noncollinear triples among these finitely many points. We can impose a further condition.

#thm[
  The images of every ten affinely independent points of the set lie on no nonzero polynomial curve of degree at most three.
]

For a given ten, the determinant of their evaluations at the ten monomials of degree at most three is polynomial in the map. We can prescribe all ten images by affine independence. To see the determinant is nonzero for some prescription, use the integer grid $i,j>=0$, $i+j<=3$. A polynomial vanishing there has four zeros on $j=0$ so is divisible by the second coordinate. Dividing and using $j=1,2,3$ in succession proves it is zero. This proves the generic condition.

Thus any subset that will lie on a cubic comes from an affine flat of dimension at most eight, spanned by at most nine of the points. There are at most $9N^9$ such nonempty flats. Each contains at most $q^8$ of our points. Indeed a suitable choice of at most eight coordinate projections is injective on the flat, and each coordinate takes at most $q$ possible values for large $N$.

Keep each point independently with probability $p=q^(-10)$. The probability that some such flat retains at least $20d$ points is at most
$ 9N^9(q^8 p)^(20d)=9N^9 q^(-40d) . $
Here we used a union bound over the choices of points in the flat. Since $q^d asymp N$ and $log q asymp sqrt(log N)$, this is less than $p^3/2$ for all large $N$. The comparability follows from $d/(N/3)^(1/d)->0$, so rounding the side length has only a bounded multiplicative cost.

The expected number of surviving triples is $p^3$ times their original number. On failure it is at most the original number. Some successful sampling therefore leaves at least $p^3 R/2$ triples. By (19) this proves Lemma 7. #ending

#pagebreak()
= 21. Combining the two parts

Take $delta>=1/r^2$ and let $w=sqrt(delta)<1$. Use Lemma 7 with $N=floor((1-w)n)$. This gives at least $n^2 exp(-C_0 sqrt(log n))$ ordered triples for some $C_0$ and all sufficiently large $n$. Choose $C_1>C_0$ and let
$ D_n=n exp(-C_1 sqrt(log n)), quad m=floor(w n-D_n). $
Place a cyclic group of order $m$ on an acnodal cubic. Combine it with a generic projective copy of the dispersed example, so there are no mixed triples or collisions. Each unwanted triple excludes a proper condition, since a point or a line of one part can be moved away from a fixed line or point of the other.

The two parts have at most $n$ marks. Add the balance in general position without creating new triples or putting ten of the added points on any cubic. Inductively avoid the lines through already placed pairs. For each subset of at most nine earlier added points also avoid the zero locus of one nonzero polynomial of degree at most three through that subset, which exists by dimension. This keeps the evaluation functionals of every ten added points linearly independent.

By (18) the large group alone contributes at least
$ m^2-3m>=delta n^2-O(n D_n). $
The contribution of the dispersed example exceeds this deficit for all large $n$ because $C_1>C_0$. There are no four collinear. Any $r$ cubics together, even allowing reducible curves, contain at most
$ m+O_(r) (sqrt(log n))+9r<=w n-D_n/2 $
marks. Increasing $C_1$ absorbs the factor of two. This completes the proof of Theorem 1. #ending

The construction works with no choices of completion to resolve. Each rich ordered pair has exactly one third mark on its line. Thus the loss holds for the original rich-pair condition itself.
