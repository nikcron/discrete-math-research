#set document(title:"Integer rounding in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[SHARP ROUNDING]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let hly="https://arxiv.org/pdf/2609.17233v4#page=2"
#let gh="https://link.springer.com/article/10.1007/s00222-026-01443-3"
#let root=repo+"blob/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean"
#let nine="Nine-points.pdf"
#let rates="Second-order.pdf"
#let grid="Grid-pencils.pdf"
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Integer rounding in Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[Two large cubics at a fixed rich-pair density · 13 December 2026]
#v(10pt)

Let $m(n)$ be the minimum possible largest number of marks on a cubic in a real $n$-point set with a fixed line cap and at least $delta n^2$ rich ordered pairs. Suppose $1/2<delta<1$. Write
$ delta=x^2+(1-x)^2, quad 1/2<x<1, quad D=(18x-15)/(4x-2). $

#boxnote[
  #labelt[The rounding law.] Suppose the fixed line cap is at least four. For every rational $x$ outside a finite exceptional set, for all sufficiently large $n$,
  $ m(n)=ceil(x n+D). $
  For every irrational $x$ the formula holds on a set of sizes of natural density one. The error $m(n)-x n$ is uniformly distributed on $[D,D+1]$ in the limit.
]

These statements cover the original rich-pair condition of #web(green)[Green’s problem 69] and arbitrary selections of ordered triples. The finite exceptional set in the rational statement is independent of the fixed line cap. The proof does not identify this set. For line cap three the lower bound still holds with the same exclusions, and there is a uniform estimate on the lower limit in terms of the denominator of $x$.

The proof combines suppression of mixed triples by a common divisor, a separate estimate for exceptional centers, and a nine-intersection construction with arbitrary group orders. It builds on #web(nine)[Nine shared points] and #web(grid)[Two cubic groups of prescribed sizes].

#pagebreak()
= 1. Conventions and conclusions

Let $P$ consist of $n$ distinct points in the real plane with at most $k$ on a line for a fixed integer $k>=3$. We give the results with either of two density conditions.

+ At least $delta n^2$ ordered pairs of distinct points of $P$ have a third point on their line.
+ At least $delta n^2$ ordered triples of distinct collinear points have been selected from $P$.

Every instance of the first gives the second by choosing one completion per pair. For the second, a pair may occur with several different completions. Let $M$ be the maximum number of marks on a zero set of a nonzero polynomial of degree at most three, and $m(n)$ its minimum over the given class. Every result for $m(n)$ will also hold if we instead use only irreducible cubics of degree three.

Throughout set $y=1-x$, so $delta=x^2+y^2$ and
$ D=(3-18y)/(2(x-y))=3/2-(6y)/(x-y). $
Define the least integer excess at size $n$ by
$ d_n=ceil(x n+D)-x n. $

#theorem(1,"Rational fractions",[
  There is an absolute integer $T$ such that if $x=p/t$ is in lowest terms, $t>T$, then eventually
  $ m(n)>=ceil(x n+D). #eq(1) $
  For $k>=4$ equality holds for all sufficiently large $n$. For $k=3$ we have
  $ ceil(t D)/t <= liminf_(n->infinity) (m(n)-x n) <= D+162/t. #eq(2) $
])

All size thresholds may depend on $x,k$. The assertion is for each fixed $x$. Neither an effective threshold on $n$ nor a list of the possible exceptional rational fractions is given.

#pagebreak()
= 2. Irrational fractions

#theorem(2,"The distribution of the error",[
  Suppose $x$ is irrational and $k>=4$. Then
  $ m(n)=ceil(x n+D) $
  except on a set of sizes of natural density zero. On the full sequence we have
  $ D-o(1)<=m(n)-x n<= D+1+O_(x) (1/n). $
  Both endpoints are attained as limits along subsequences, and the distributions of $m(n)-x n$ over the first $N$ admissible sizes tend to the uniform probability measure on $[D,D+1]$.

  If $x$ is badly approximable then at most $O_(x,k) (sqrt(N))$ sizes up to $N$ can fail the rounding formula.
])

Here badly approximable means $abs(x-a/b)>=c_x/b^2$ for all rationals $a/b$ with $b>0$, for a constant $c_x>0$. This includes quadratic irrationals. For $k=3$ we still have the lower estimate of Theorem 2 and the lower limit $D$ by #web(nine+"#page=2")[Nine shared points, Theorem 1].

We also consider the second density condition with a smaller objective. For each configuration with selected family $cal(T)$ let
$ W=max_E sqrt(card(cal(T) ∩ E^3)), $
where $E$ runs through irreducible real plane cubics. Every counted triple has all three entries on $E$. Additional marks of the ambient set on its line are allowed. Write $w_(*) (n)$ for the minimum of $W$.

#theorem(3,"Selecting triples",[
  For irrational $x$ and $k>=4$, on a set of sizes of natural density one,
  $ w_(*) (n)=x n+D-3/2+(y/x)(d_n-D)+o(1). #eq(3) $
  The limiting distribution of $w_(*) (n)-x n$ is uniform on the interval with left endpoint $D-3/2$ and length $y/x$.
])

#pagebreak()
= 3. Mathematical inputs

#labelt[Capturing selected triples.] The qualitative statement used here follows from the full-line theorem of #web(root+"#L62937-L62951")[CongressionalInsights] in a locally replayed Lean proof of Green 69. Its derivation is in #web("Several-cubics.pdf#page=5")[Several cubics, §4]. The new results here are written proofs.

#labelt[Stability.] We use the greedy and finite-coset arguments of #web(nt+"#page=48")[Thrubwell, §14 and Appendix A], in the form of #web(rates+"#page=4")[Second-order bounds, Theorem 2]. The same appendix gives a bound for pairs seen from a fixed center outside finitely many exceptional centers, restated with proof in #web(rates+"#page=10")[that note, §§9–11].

#labelt[Uniform torsion covers.] For counts of mixed triples we use the bounded-degree consequence of #web(hly)[Han, Luo and Yu, Theorem 1.1] proved in #web(nine+"#page=9")[Nine shared points, §8]. This is a recent preprint used as an external theorem. Its uniformity in the curves is essential to the lower argument given here.

#labelt[Constructions.] The case $k>=4$ uses #web(grid)[Two cubic groups of prescribed sizes, Theorem 1]. Its line cap uses #web(gh)[Gao and Habegger’s relative Manin–Mumford theorem]. For $k>=6$ its elementary real construction suffices with a small change in the counting bound explained in §9. At cap three we use the more restrictive but explicit family in #web(nine+"#page=17")[Nine shared points, Theorem 6].

#boxnote[
  #labelt[Where the rational issue enters.] Two finite cosets whose size ratio agrees exactly with $x/y$ can have a common divisor of order $n$. Even after the geometric reduction to two cubics, mixed triples could then affect the coefficient of $n$ in the count. We will use the integrality of the point changes to show that this possibility causes no loss for all sufficiently large denominators.
]

#pagebreak()
= 4. Reduction to two finite cosets

Take any sequence with $n->infinity$ and $W<=x n+O(1)$. This assumption holds in particular if $M<=x n+O(1)$, by the pair bound on an irreducible cubic. The number of selected triples is at least $delta n^2$.

The greedy procedure chooses a cubic capturing a maximum number of the remaining triples on full lines, that is, with every ambient mark of the line on that cubic. It removes those records, leaving the ambient set fixed. The first square root of the count is at most $W$. Therefore #web(rates+"#page=4")[Second-order bounds, Theorem 2] applies with one chosen cubic. In its proof the limiting sizes $a_i$, obtained from the square roots of the greedy counts divided by $n$, have
$ sum_i a_i=1, quad sum_i a_i^2=delta, quad a_1=x. $
They are nonincreasing and nonnegative. The remaining entries have sum $y$ and square sum $y^2$. Thus only $a_2=y$ is positive among them.

Consequently, passing to subsequences if needed, we have two distinct smooth or acnodal cubics $E,F$ and finite cosets $Z_E,Z_F$ on their smooth groups. Each coset $z+H$ has $3z in H$ with a flex as origin, so is closed under $u,v |-> -u-v$ and consists of torsion points. Let
$ a=card Z_E, quad b=card Z_F, quad g=gcd(a,b), $
$ A=P ∩ Z_E, quad B=P ∩ Z_F, quad m=card A, quad l=card B, $
$ h=a-m, quad j=b-l, quad s=card(A ∩ B), quad
 r=card(P without (A ∪ B)). $
We have $h,j,r=O(1)$, $s<=9$, and
$ m+l=n+s-r, quad m/n->x, quad l/n->y. #eq(4) $

These follow also from the disjoint good groups in the proof of that theorem, since passing to $A,B$ restores at most nine marks on each cubic. We will need the full sets $A,B$ to account for the intersection term.

#pagebreak()
= 5. An absolute coefficient

Let $U$ count all ordered distinct collinear triples internal to neither $A$ nor $B$, including unselected ones.

#lemma(4,"Mixed triples",[
  Along the sequences in §4,
  $ U<=C g+o(n) #eq(5) $
  for an absolute constant $C$. The small error may depend on $k$ and the bounded numbers of edits. The coefficient of $g$ is independent of them.
])

For triples entirely in $A ∪ B$, apply #web(nine+"#page=12")[Nine shared points, Lemma 5 and §12]. This costs $O(g)$ with absolute constant. Briefly, a noninternal triple has up to permutations two points in one group and one in the other. The third cannot be on the first cubic by closure and the singular intersection bound. If both first points are on the second cubic there are only boundedly many possibilities by Bézout. Otherwise we may arrange that the first and third entries avoid the opposite cubics.

The cited lemma covers the torsion locus of the three-factor collinearity equation by a bounded number of cosets. Intersecting each with the finite cosets gives a translate of a finite subgroup. On translates contributing admissible triples, the kernels of projection to the first and third coordinates have bounded sizes $u,v$, respectively, by the two projection bounds of #web(nine+"#page=10")[that note, §§9–11]. Thus the subgroup order divides both $u a$ and $v b$, and hence divides $u v g$.

Triples with at least two of the $r$ outsiders cost $O_(k) (r^2)$. With one outsider as center and two points of a single group, the bound is absolute for each center off its cubic by the same projection argument. A center on that cubic is impossible by closure. It remains to count one point of each group seen from one outsider. Bounding this by $O(g)$ for each outsider separately would leave a coefficient depending on $r$. We avoid that dependence next.

#pagebreak()
= 6. The cost of the missing marks

By #web(rates+"#page=10")[the projection estimate] all but an absolute number of centers cost $O(n^(2/3))$ each for a pair in $A times B$. Their total is $o(n)$ since $r$ is bounded. For each of the absolutely bounded exceptional centers use the two-factor torsion cover. Fixing either point determines a line since the center is outside both cosets. This leaves at most three points in the other coset, so both kernel sizes in the same divisibility argument are at most three. The cost is at most an absolute multiple of $g$. This proves (5). #ending

Write
$ m=x n+d, quad l=y n+s-r-d . $
Initially $d=o(n)$. We have
$ delta n^2 <= min(W^2,m^2)+l^2+U. $
If $d>=0$, use $W^2<=x^2 n^2+O(n)$ and expand $l^2$. The result is $2y n d<=O(n)+O(d^2)$, giving $d=O(1)$. For $d<0$ use $m^2$, which gives $2(x-y)n abs(d)<=O(n)+O(d^2)$ and the same conclusion.

A full finite coset of size $a$ has $a^2-3a+O(1)$ ordered distinct triples by inclusion-exclusion. Each removed mark costs $3a+O(1)$, since doubling on these groups has fibers of size at most four. The overlap for two deletions is bounded by the uniqueness of a completion of a pair. With boundedly many deletions the number in $A$ is therefore
$ a^2-3a-3h a+O(1)=m^2-(3+h)m+O(1), $
and similarly for $B$. Adding these bounds and (5), using (4), and subtracting $delta n^2$ yields
$ 2(x-y)(d-D)>=2y(9-s+r)+x h+y j-C g/n-o(1). #eq(6) $
Here we used $2(x-y)D=3-18y$. In particular the number nine is paid for only if common points actually belong to both finite cosets.

#pagebreak()
= 7. Rational ratios

Suppose $x=p/t$ in lowest terms, $q=t-p$, so $p>q>=1$ and $gcd(p,q)=1$. All values $d$ lie in $(1/t)ZZ$.

If $q a!=p b$, then
$ g<=abs(q a-p b)=O(1), $
using $a=x n+O(1)$ and $b=y n+O(1)$. Thus (6) gives $d>=D-o(1)$, and discreteness gives $d>=D$ eventually along any such subsequence.

The only other possibility is $a=p g$, $b=q g$. Call this exact proportionality. In that case $g/n->1/t$, and since $a+b=n+s-r+h+j$,
$ d=x(s-r)-y h+x j. #eq(7) $

#lemma(5,"Finitely many possible fractions",[
  Only finitely many reduced fractions $x$ can admit a sequence as in §4 with exact proportionality and $d<=D$. This remains true taking the union over all fixed line caps.
])

For any one fraction with such a sequence, pass to a subsequence fixing the bounded integers $s,r,h,j$. By (7) the value $d$ is then fixed. Let $n$ tend to infinity in (6) and multiply by $t$. We obtain
$ 2(p-q)(D-d)+2q(9-s+r)+p h+q j<=C. #eq(8) $
Every term on the left is nonnegative. It is important that the right side is the same absolute constant for all the fractions, by Lemma 4. In particular (8) holds after taking the limit at a fixed fraction and fixed line cap. There is no need to take any uniform limit in the original inverse theorem.

If there were infinitely many such fractions we could now let $t$ tend to infinity among them. This is a separate limit of integer inequalities.

#pagebreak()
= 8. The two integer alternatives

Suppose then that $t -> infinity$ in (8). Since $p>t/2$ we have $h=0$ eventually. If $q$ is unbounded, take a subsequence with $q -> infinity$. Then $s=9,r=j=0$ eventually, so $d=9x$ by (7). This is impossible since $D<3/2$.

Otherwise take $q$ fixed along a subsequence. The integers $s,r,j$ are bounded by (8) and can likewise be fixed. Then $x->1$, so by (7)
$ d -> s-r+j in ZZ, quad D->3/2. $
But (8) gives $0<=D-d<=C/(2(p-q)) ->0$. This is again impossible. Lemma 5 follows. #ending

#labelt[Lower conclusion.] If the lower bound (1) fails infinitely often, take those examples, choosing one completion per pair for the rich-pair problem. They satisfy §4 since $W<=M<ceil(x n+D)$. The number of marks on the first cubic is at least $m=x n+d$, hence $d<D$. The nonproportional case of §7 is impossible. By Lemma 5 this leaves only a finite set of possible rational $x$, independent of $k$.

For all other rational $x$, the integer lower bound (1) holds for all large $n$. Because $x=p/t$ is reduced, the values of $x n$ modulo one run through the multiples of $1/t$ in each full period. Thus
$ min_(n in ZZ) (ceil(x n+D)-x n)=ceil(t D)/t. $
This proves the lower half of (2).

The proof also gives an absolute constant $C'$ such that (1) holds whenever $t>C'$. Indeed take the largest denominator in the finite set or zero for an empty set. This statement has the same ineffective nature as Lemma 4.

#pagebreak()
= 9. Attaining the integer bound

Let $k>=4$. Choose integers $m=x n+d$ and $l=n+9-m$ with $d$ bounded. The construction of #web(grid+"#page=2")[Two cubic groups, Theorem 1] gives a set with $M=m$ for all large $n$. Its rich-pair count satisfies
$ R(P)-delta n^2
  = 2(x-y)(d-D)n + d^2+(9-d)^2-75+c, #eq(9) $
where $c=2 gcd(m,3)+2 gcd(l,3)>=4$. This follows by expanding the two squares of the group orders. If $k>=6$ we can alternatively use just §§2–8 of the construction. Adding the two internal counts and subtracting at most $72$ for pairs of common points gives (9) as a lower bound with $-99$ in place of $-75$.

For arbitrary $x$, take
$ m=ceil(x n+D+50/((x-y)n)). #eq(10) $
Then (9) is nonnegative, giving the upper estimate of Theorem 2.

Now fix a rational $x=p/t$ and take $m=ceil(x n+D)$, so $d=d_n$. If $d_n>D$ then $d_n-D$ is bounded below by a positive constant depending on $x$, since the allowed values form a finite list. Thus (9) is again nonnegative for all sufficiently large $n$ in these residue classes.

It remains to consider equality. Then $t D$ is an integer. Put $Delta=p-q$, so $t=Delta+2q$ and
$ t D=3Delta/2-3q-(12q^2)/Delta. $
It follows that $Delta$ divides $24q^2$ and hence divides $24$. Among such parameters, as $t$ tends to infinity we have $q -> infinity$ and
$ D=3/2-(6q)/Delta -> -infinity. $
Thus for all sufficiently large denominators the constant term at $d=D$ is positive, even with $-99$. Enlarging $T$ in Theorem 1 by an absolute amount if necessary proves equality for $k>=4$.

#pagebreak()
= 10. Irrational ratios

For irrational $x$ we have $g=o(n)$ along every sequence in §4. Otherwise $a/g,b/g$ would both remain bounded along a subsequence and $a/b$ could not tend to $x/y$ irrational. By (6),
$ d>=D-o(1). #eq(11) $
This holds uniformly in all examples with a fixed constant in the upper bound on $W$ from §4, by contradiction along sequences. In particular it applies to minimizers of $M$ by (10), and $M>=m=x n+d$. This proves the claimed lower estimate for $k>=4$. For $k=3$ a violation of the lower estimate would itself imply the needed upper hypothesis on $W$.

Let $theta_n=x n+D$. By (10) and (11) a failure of $m(n)=ceil(theta_n)$ for $k>=4$ requires the distance from $theta_n$ to the nearest integer to tend to zero along the failing sizes. The sequence $theta_n$ is equidistributed modulo one. For instance, for every nonzero integer $h$ the averages of $exp(2pi i h theta_n)$ tend to zero by the finite geometric sum. Approximation by trigonometric polynomials gives equidistribution.

For any $epsilon in (0,1/2)$ the upper density of the failing sizes is therefore at most $2epsilon$. Letting $epsilon$ decrease to zero proves the density assertion. Off this exceptional set the error is just
$ d_n=D+ceil(theta_n)-theta_n, $
which is uniformly distributed in the limit on $[D,D+1]$. Changing a sequence on a set of density zero leaves the limiting distribution unchanged. In particular both endpoints are approached along subsequences, and (10)–(11) exclude any further accumulation values.

#boxnote[
  #labelt[An example.] At density $2/3$, $x=(1+1/sqrt(3))/2$. This gives the rounded answer for a density-one set of sizes at every fixed cap of at least four. The finite examples on #web("Sixty-nine.pdf")[69] and #web(nine+"#page=17")[126 points] work already at cap three.
]

#pagebreak()
= 11. Counting rounding exceptions

Suppose now that $x$ is badly approximable. For the near-minimal sequences of §4, (4) and $d=O(1)$ give
$ a/(a+b)=x+O(1/n). $
The reduced denominator on the left is $(a+b)/g$. Bad approximability implies $g=O(sqrt(n))$.

The $o(n)$ in (5) could be as large as $O(n^(2/3))$ in the proof given there. For this application use the direct estimate
$ U=O_(k) ((1+r)g+r^2) $
of #web(nine+"#page=13")[Nine shared points, §12], applying the kernel bound for *each* outsider. The constants may now depend on $x,k$ since the fraction is fixed. With all edits bounded, the counting expansion of §6 therefore gives
$ d>=D-O_(x,k) (n^(-1/2)). $
Together with (10), rounding can fail only when
$ "dist"(x n+D,ZZ)<=C_(x,k)/sqrt(n). $

In a block $H<=n<2H$ any two of the fractional parts have circular distance at least $c_x/H$, by the same bad approximation property applied at their index difference. At most $O_(x,k) (sqrt(H))$ of them therefore meet this test. Summing over dyadic blocks up to $N$ proves the final assertion of Theorem 2. #ending

Quadratic irrationals obey the required bad approximation bound directly. A quadratic polynomial with integral coefficients vanishing at $x$ has nonzero value of absolute size at least $1/b^2$ at any rational $a/b$. Factoring the polynomial gives the bound when $a/b$ is close to $x$, and the other rationals cause no difficulty.

The estimate concerns how often rounding can be ambiguous. It does not assert that every size in the indicated short intervals is an exception.

#pagebreak()
= 12. Prescribing the number of triples

For the selected-triple problem take $x$ irrational, $k>=4$. The construction (10) with all triples gives $w_(*) (n)<=x n+O(1)$. Thus apply §§4–6 to minimizers. In particular (11) applies to the actual integer $m=card A$, so
$ d>=d_n $
off a set of sizes of density zero by the same equidistribution argument. Here $m$ need not be the optimal point count $m(n)$.

All selected triples in $A$ number at most $W^2$. The remaining ones are either internal to $B$ or counted by $U=o(n)$. Using the count from §6,
$ W^2>=delta n^2-l^2+(3+j)l-o(n). $
This and the upper bound give $W=x n+O(1)$. Expanding and dividing by $2x n$ gives
$ W-x n >= y/x (d+r-s+(3+j)/2)-o(1)
   >= y/x (d_n-15/2)-o(1) $
away from the exceptional sizes.

Conversely, in the construction of §9 with $d=d_n$, whenever (9) is nonnegative, select all triples off the first cubic, meaning all triples with at least one entry outside it. Then select just enough additional triples on the first cubic to reach $ceil(delta n^2)$. This is possible for large $n$. The count off the first is $l^2-3l+O(1)$ by (2) of #web(grid+"#page=2")[the construction], whereas the target is $delta n^2+O(1)$. Since $x>y$ the first cubic has the largest selected count, all others besides the second containing at most eighteen points. Thus
$ W^2=delta n^2-l^2+3l+O(1). $
This gives the matching upper formula on a density-one set. Since $(y/x)(D-15/2)=D-3/2$, the claim (3) and its distribution now follow from §10. #ending

#pagebreak()
= 13. Avoiding four collinear points

For cap three use the following #web(nine+"#page=17")[explicit construction]. If $u,v$ are positive integers and
$ gcd(u,J v)=1, quad J=2 dot 3 dot 5 dot 7 dot 53, $
there are groups of orders $9u,12v$ with nine common marks, no four collinear and rich-pair count
$ m^2+l^2-3n-75, quad n=m+l-9, $
where $m,l$ are the orders in either orientation, $m$ the larger. Thus it suffices to realize $d>D$ arbitrarily often with $t(d-D)$ bounded absolutely.

Let $x=p/t$ and $q=t-p$ as in §7. We have
$ t d=q m-p l+9p. $
Consider the two possible common divisors
$ g_1=gcd(9q,12p), quad g_2=gcd(9p,12q). $
Their minimum is at most nine. Indeed on dividing both by three we get two coprime divisors of twelve. A prime different from two and three could not divide either by coprimality of $p,q$. For two, the exponent is at most two and positive for at most one divisor. For three the corresponding bound is one, also for at most one divisor. Their product is therefore at most twelve.

Choose the orientation with smaller common divisor $g_0$ and write
$ t d=9p+g_(0) (A u-B v) $
with $A,B$ coprime integers of the same sign. For the first orientation use $A=9q/g_0$, $B=12p/g_0$. For the other use $A=-9p/g_0$, $B=-12q/g_0$.

Choose an integer $c$ with
$ t D < 9p+g_0 c <= t D+18g_0, quad gcd(c,J)=1. #eq(12) $
This is possible since every block of eighteen consecutive integers contains six prime to six. Of the odd numbers in a block at most two are multiples of five, at most two are multiples of seven, and at most one is a multiple of 53.

#pagebreak()
= 14. A primitive progression

Because $A,B$ are coprime there is an integral solution $A u_0-B v_0=c$. All solutions have the form
$ u=u_0+B z, quad v=v_0+A z, quad z in ZZ. $
For each prime dividing $J$ we require $u$ nonzero modulo that prime. If the prime divides $B$ this follows already from (12). Otherwise one residue class for $z$ is forbidden.

Any prime dividing both $u$ and $v$ divides $c$. Since $c!=0$ there are only finitely many such candidate primes. For each of them at most one residue class makes both $u$ and $v$ zero, since $A,B$ are coprime. These primes are disjoint from the prime divisors of $J$. By the Chinese remainder theorem we obtain an arithmetic progression for $z$ avoiding every forbidden class.

The common sign of $A,B$ permits both $u,v$ to tend to positive infinity on this progression. The value of $d$ is constant, and $m=x n+d$ eventually exceeds $l=y n+9-d$. The rich-pair count exceeds $delta n^2$ for all large sizes on the progression, since its excess is
$ 2(x-y)(d-D)n+d^2+(9-d)^2-75 $
with $d>D$. The largest cubic size is $m$, so (12) proves the upper bound $D+162/t$ in (2). This completes Theorem 1. #ending

#boxnote[
  #labelt[Scope.] At line cap three the arithmetic upper bound holds for every rational $x$ in the range. Inequality (12) is only a convenient choice. Any integer $c$ permitting the progression and a positive excess can be used, including $9p+g_0 c=t D$ if the constant term suffices. No exact general rounding law at cap three is claimed.
]

The constant $162$ is a uniform bound obtained from elementary congruences. It is not expected to be sharp.
