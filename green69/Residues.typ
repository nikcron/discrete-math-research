#set document(title:"The rounding error in every residue class",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[RATIONAL RESIDUES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let sev="Seventeen.pdf"
#let ff="Four-five.pdf"
#let eig="Eight-terms.pdf"
#let mix="Sharp-mixing.pdf"
#let roundnote="Rounding.pdf"
#let gr="Grid-pencils.pdf"
#let tie="Five-lines.pdf"
#let rat="Rational-limit.pdf"
#let proof="Recurrent.lean"
#let calc="check-residues.py"
#let card=math.op("card")
#format[The rounding error in every \ residue class]
#v(6pt)
#text(fill:muted,size:11pt)[Rational densities in Green 69 · 14 December 2026]
#v(9pt)

Fix $1/2<x<1$ and put $delta=x^2+(1-x)^2$. Take $n$ points in the real plane with at most $k$ on any line and at least $delta n^2$ rich ordered pairs. A pair of different marks is rich if their line contains a third mark. How few marks can the most populated cubic have?

#boxnote[
  #labelt[The largest possible drop is two.] For fixed $k>=4$ the baseline answer is
  $ ceil(x n+D), quad D=3/2-6(1-x)/(2x-1). $
  A saving of two marks occurs infinitely often exactly when $x=4/5$. It requires $n equiv 2 mod 5$. Every other saving at sufficiently large sizes is at most one mark.
]

For rational $x$ we give the exact lower limit of the error in each residue class of $n$ modulo the denominator of $x$. This determines which sizes modulo the denominator can have infinitely many savings. It also distinguishes a discrepancy that occurs infinitely often but never gives the lower limit in its class.

Lean verifies the arithmetic passage from geometric bounds and constructions to the lower limits. The geometry is a written argument. The constructions include a configuration of 257 points where the largest cubic has 204 marks, two below the baseline.

#pagebreak()
= 1. The table

Let $m_(k) (n)$ denote the minimum in the question on the first page. As in #web(green)[Green 69] a cubic may be the zero set of any nonzero polynomial of total degree at most three. For every sufficiently large size the admissible sets are nonempty, for example by taking one closed cubic group. For an individual configuration write $m$ for its largest cubic size.

Write $x=p/t$ in lowest terms, $t=p+q$, $p>q>=1$. Use the integer discrepancy
$ z=t m-p n. #eqn(1) $
A saving is equivalent to $z<t D$.

#theorem(1,"Strict savings",[
For fixed $k>=4$ the values $z<t D$ occurring at arbitrarily large sizes are precisely those in the following table, with $q=1$. Both table columns are exhaustive.
])

#align(center)[#table(columns:3,align:center,inset:(x:11pt,y:5pt),stroke:0.45pt+slate,
  table.header([$p$],[$k=4,5$],[$k>=6$]),
  [$3$],[—],[$-9,-8,-7$],
  [$4$],[$-8,-7,-5,-4,-3$],[$-8,-7,-5,-4,-3$],
  [$5$],[—],[$-5,-1$],
  [$6$],[—],[$-1,0,1$],
  [$7$],[—],[$0$],
  [$8$],[$0$],[$0$],
  [$10$],[—],[$9$],
  [$12,13,14,16,20$],[$p$],[$p$],
  [$15,17,18,19,22$],[—],[$p$])]

Every sufficiently large configuration giving a strict saving has a discrepancy in the table. The first column of answers has eleven entries when expanded, and the second has twenty-six. The joint restriction $q=1$ implies
$ n equiv z mod t. #eqn(2) $

#mapref("GreenMixing.Screen.spectrum   ·   survivors   ·   realization")

#pagebreak()
= 2. Lower limits

For $0<=b<t$ put
$ z_(0) (b)=t ceil(p b/t+D)-p b. $
It is the least integer at least $t D$ and congruent to $-p b$ modulo $t$. From the appropriate column of §1 retain those entries in the row for $p$ which are congruent to $b$ modulo $t$. If $q!=1$ or the row is empty, retain none. Let $Z(b)$ be the minimum of $z_(0) (b)$ and the retained entries.

#theorem(2,"Error in a fixed residue",[
For $n=t i+b$ we have
$ liminf_(i->infinity)(m_(k) (t i+b)-x(t i+b))=Z(b)/t. #eqn(3) $
The right side is an eventual lower bound and equality occurs infinitely often. Except possibly when $x=13/14$ and $b=0$, a class with no retained entry has $m_(k) (n)=ceil(x n+D)$ at every sufficiently large size in that class.
])

#labelt[Example.] At $x=4/5$ the five lower limits are
#align(center)[#table(columns:6,align:center,inset:(x:9pt,y:8pt),stroke:0.45pt+slate,
  [$b$],[0],[1],[2],[3],[4],
  [$z_(0) (b)$],[0],[1],[2],[$-2$],[$-1$],
  [$Z(b)/5$],[$-1$],[$-4/5$],[$-8/5$],[$-7/5$],[$-1/5$])]
Both $-8$ and $-3$ occur as integer discrepancies in class two. The smaller gives the lower limit and saves two marks. At $x=13/14$ the saving is in class thirteen. The equality question at the baseline is in class zero and needs a different construction.

At cap three there is a separate restriction on the orders of the two groups. See #web(rat)[_The rational lower limit_] for that problem.

#mapref("GreenMixing.Screen.baseline   ·   answer   ·   rational_residue")

#pagebreak()
= 3. Geometric inputs

We use the two-group reduction of #web(sev+"#page=3")[_Seventeen exceptional fractions_, §§2–4]. We recall what it says and the sources of the inputs, since the argument below needs to keep the exact integer discrepancy.

+ The inverse theorem in Lean is due to #web(repo+"pull/286368")[CongressionalInsights] with the previous work credited in the #web("Revision.md")[revision guide]. The refinements use #web("Several-cubics.pdf")[_Several cubics_], the stability proof of #web("Second-order.pdf")[_Second-order bounds_] and the near-closure argument of #web("https://hexagonmath.org/pdf/2612.01655v1#page=49")[N. Thrubwell, §14].
+ The mixed-incidence bounds are #web(mix)[_Sharp bounds for mixed triples_]. They need only an error $o(n)$ in this application. One may use the polylogarithmic version described there and in #web("Circle-grids.pdf#page=23")[_Counting grids_, §22].
+ The cap-four constructions with nine shared marks use #web(gr)[_Two cubic groups of prescribed sizes_], which invokes the relative Manin–Mumford theorem of #web("https://link.springer.com/article/10.1007/s00222-026-01443-3")[Gao and Habegger]. The companion #web(tie)[_Five mixed lines_] uses only the classical theorem for the infinite subsequence in the last tie.

Suppose there is a sequence of strict savings at sizes tending to infinity. After passage to a subsequence the marks consist of retained parts $A,B$ of closed cosets on two distinct smooth or acnodal cubics $E,F$, and $r$ marks outside the retained union. Closure means that the third intersection on a chord, including a tangent, belongs to the same coset. The deletions $h,j$ on the two sides and $r$ are bounded.

We have $card A=x n+O(1)$ and $card B=(1-x)n+O(1)$. Write $s=card(A ∩ B)<=9$, $l=s-r$, and $w$ for the number of marks on $E$ outside $A$. All of $h,j,r,s,w$ may be fixed. The number $w$ is bounded by $9+r$.

#pagebreak()
= 4. The maximum and the two budgets

By Bézout any other cubic meets the marked set in at most $18+r$ points, and $F$ has only $(1-x)n+O(1)$. Thus $m=card A+w$ for large sizes. This equality is important for (1).

The coset orders must be $p g,q g$ for a common $g$. Otherwise their greatest common divisor is bounded by the absolute value of their nonzero cross difference, hence is bounded. The mixed contribution is then $o(n)$ and the two internal counts already force $card A-x n>=D-o(1)$ as in #web(sev+"#page=4")[_Seventeen fractions_, §3]. A strict saving lies at fixed positive distance below $D$ by rationality.

Put $M=l+h+j$. We have
$ n=t g-M, quad m=p g-h+w, quad z=p M-t h+t w. #eqn(4) $
The internal ordered pair counts sum to
$ (p^2+q^2)g^2-3(t+p h+q j)g+O(1). $
Indeed each deletion in a closed group of order $a$ costs $3a+O(1)$, with bounded interactions. The required coefficient of additional rich ordered pairs in units of $g$ is
$ L=3(t+p h+q j)-2(p^2+q^2)M/t. #eqn(5) $

The two budget tests from #web(mix+"#page=3")[_Sharp bounds_, Theorems 1 and 2] are
$ L<=36, quad w=0 ==> L<=cases(24 & p,q " odd",27 & "otherwise")+3 bold(1)_(l<=0). $
With $z<t D$ these give $q=1$ and seventeen possible values of $p$ by #web(sev+"#page=6")[_Seventeen fractions_, §§5–6]. For $k<=5$ we can restrict to the seven numerators of #web(ff+"#page=2")[_Four or five points per line_, Theorem 1], using the exact eighteen-pair loss at $7/8$. The remaining issue is which values of $z$ occur.

#pagebreak()
= 5. An improvement for odd numerators

#lemma(3,"Odd ratio",[
  For $q=1$ and odd $p$, we have $L<=33$, even with $w>0$.
])

Here we use the classification of fixed centers and moving lines in #web(mix+"#page=5")[_Sharp bounds_, §§4–21]. Write $o,c,e$ for the numbers of exterior centers with a match, common smooth centers admitting graphs, and marked common nodes with a graph, respectively. Their total contribution is at most $6(o+e+2c)$. These coefficients count *ordered* pairs.

+ For smooth cubics or distinct nodes without motion, $e=0$ and $o+2c<=4$ by #web(ff+"#page=6")[_Four or five_, §5]. Smooth moving families give at most 24 including centers, by #web(mix+"#page=21")[_Sharp bounds_, §§20–21]. A mixed smooth and nodal pair gives no positive coefficient.
+ At a common node with different tangent pairs, $e=0$. Without motion use $o+2c<=4$ from #web(ff+"#page=9")[_Four or five_, §8]. With motion $o+c<=1$ by §§9–10 there. Those matrix calculations do not use the line cap. The moving part adds at most nine.
+ When the tangent pairs agree, use #web(ff+"#page=12")[_Four or five_, §11]. For $beta!=0$ there is no moving contribution and $c,o,e<=1$. For $beta=0$ and $abs(gamma)!=1$ only the node can contribute among the fixed centers, and motion adds at most twelve.
+ On the shared conic, $c=0$, $o<=3$ and $e<=1$. Since both $p,q$ are odd, motion adds at most nine by #web(mix+"#page=21")[_Sharp bounds_, §20]. This gives $24+9=33$. #ending

The improvement is needed at $p=5$. The old bound would have kept $h=j=0,l=-2,w=1$, giving $z=-4$ and $L=106/3$.

#pagebreak()
= 6. Exhausting the possibilities

For each remaining $p$, use $q=1$ and loop over $h,j>=0$, $l<=9$, $w>=0$ subject to
$ 2(9-l)+p h+j<36, quad z<t D. $
Indeed (4) and (5) give
$ L=2(9-l)+p h+j+2(p-1)(D+w-z/t). $
Thus the first inequality follows from the second and $L<=36$. The first bounds $h,j,l$ from both sides. With these fixed, (4) and $z<t D$ give the upper bound on $w$.

Apply §4 and Lemma 3. Already this gives just the values in §1. The #web(calc)[fraction calculation] also applies the detailed alternatives for caps four and five from #web(ff+"#page=14")[_Four or five_, Lemmas 2 and 3]. See the #web("residues-check.log")[table of residues, numerators and savings]. In the #web(proof)[Lean calculation] the unrestricted seventeen cases are treated first. The cap restriction on $p$ alone then suffices.

#labelt[Why the exclusion is eventual.] If configurations outside the proposed table gave strict savings at unbounded sizes, choose a sequence with size tending to infinity. The geometric reduction bounds all the integer parameters required in §3. After passing to a subsequence the discrepancy is fixed as well. The preceding tests give a contradiction. This proves necessity in Theorem 1 with a threshold depending only on the fixed fraction and cap.

For existence, most entries follow from constructions already needed for the lists of fractions. The next two sections give the changes that account for all additional entries.

#mapref("GreenMixing.Screen.possible   ·   classified   ·   lower_slot")

#pagebreak()
= 7. Nine further choices

The constructions of #web(sev+"#page=12")[_Seventeen fractions_, §§9–15] and #web(ff+"#page=16")[_Four or five_, §§15–18] give one value per row. In particular at $p=3$ we have $z=-9$ by #web("Six-lines.pdf")[_An infinite rounding exception_, Theorem 1]. Its coefficient is tight, and the constant is verified in #web("SixLines.lean")[Lean].

Here are the additional values. Each uses $s=3$, $j=0$, $r=3-l$ and three exterior centers. The coefficient $B$ of additional ordered pairs is a lower bound up to $O(1)$ in the count, as proved in §8.
#align(center)[#table(columns:7,inset:(x:11pt,y:9pt),align:center,stroke:0.45pt+slate,
  table.header([$p$],[$z$],[$h$],[$l$],[$w$],[$B$],[$B-L$]),
  [3],[$-8$],[0],[$-4$],[1],[33],[1],
  [3],[$-7$],[1],[$-2$],[0],[27],[1],
  [4],[$-8$],[0],[$-2$],[0],[30],[$7/5$],
  [4],[$-7$],[0],[$-3$],[1],[36],[$3/5$],
  [4],[$-5$],[1],[$-1$],[0],[30],[3],
  [4],[$-3$],[0],[$-2$],[1],[36],[$37/5$],
  [5],[$-1$],[1],[0],[0],[27],[$8/3$],
  [6],[$-1$],[1],[0],[0],[30],[$11/7$],
  [6],[1],[0],[$-1$],[1],[36],[$11/7$])]

Use the two real nodal cubics in the normalized coordinates of #web(eig+"#page=3")[_Eight terms_, §2],
$ P(x)=[x:x^2:x^3+gamma], quad Q(y)=[y:y^2:gamma y^3+1]. $
Take $x in mu_(p g)$ and $y in mu_g$, with $mu_a$ the complex $a$th roots of unity. Keep the three centers $W_c=[1:c:0]$, $c^3=-1$. For $p=4$ use $gamma$ of order six and $g=3N$ with $N$ tending to infinity through primes greater than five. For all other rows use $gamma=-1$ and $g equiv 12 mod 24$.

#mapref("GreenMixing.Screen.edits   ·   edit_bounds   ·   validPlan")

#pagebreak()
= 8. Adding the node

Delete one exclusive mark on $E$ if $h=1$. Mark the common node $[0:0:1]$ if $w=1$. Add $-l-w$ further points, each avoiding both cubics and every line determined by two marks already placed. There are finitely many conditions at each step. The nodal curves and all the specified points are real in the real form of the cited constructions. Choose an affine chart containing the resulting marks.

Before these edits the line cap is four for $p=4$ by #web(ff+"#page=17")[_Four or five_, §16], and six otherwise by #web(sev+"#page=10")[_Seventeen fractions_, §9]. A line through the node has at most one smooth mark on each curve and at most one center. The line cap therefore survives all edits. The maximum on a cubic is $p g-h+w$ for large $g$, since any different cubic has at most $9+g+r$ marks.

The counts from #web(ff+"#page=18")[_Four or five_, §17] and #web(sev+"#page=11")[_Seventeen fractions_, §10] supply a coefficient of 30 for even $p$, 27 for odd $p$. Deleting a point removes at most a bounded number of counted mixed contributions. The point occurs for a bounded number of conic parameters and at most once in the matched pairs for each center. Its loss of internal pairs is already in (5).

With the node marked we obtain an additional
$ 6g-O(1) $
ordered pairs. For $y in mu_g$ take $x=y$. The two distinct exclusive marks and the node are collinear. Omit the three shared parameters, the possible deletion and rays through a center. These rays miss all the previous contributions, which use lines off the node. This proves the claimed $B$.

In every row the excess in rich ordered pairs over $delta n^2$ is at least $(B-L)g-O(1)$, eventually positive. The sizes and discrepancies follow from (4). This finishes Theorem 1. #ending

#pagebreak()
= 9. Attaining the baseline

At a residue with no entry in §1, Theorem 1 gives the eventual lower bound $m_(k) (n)>=ceil(x n+D)$. Take $m=ceil(x n+D)$, $d_n=m-x n$, $l'=n+9-m$. The nine-point construction in #web(gr+"#page=2")[_Two cubic groups_, Theorem 1] has maximum cubic size $m$ and line cap four for all sufficiently large $n$. Subtraction of the required ordered pair count gives
$ 2(2x-1)(d_n-D)n+d_n^2+(9-d_n)^2-75+c, $
where $c=2 gcd(m,3)+2 gcd(l',3)>=4$.

If $d_n>D$ the first term dominates for large sizes. At equality $t D$ is integral. Write $Delta=p-q$. Since
$ t D=3 Delta/2-3q-(12q^2)/Delta, $
we have $Delta divides 24$ by coprimality. The odd divisors give half-integers in this display, as do the divisors eight and twenty-four since $q$ is then odd. For $Delta in {2,4,6,12}$ we have $D<=1/2$ except at $p=13,q=1$. Thus outside that case the constant at equality is at least
$ 2D^2-18D+10>=3/2. $

#labelt[The last tie.] At $p=13,q=1$ we have $D=1$. Equality requires $n=14u$ and the desired maximum is $13u+1$. The preceding count is short by two or six pairs. For $u equiv 83 mod 260$ use #web(tie+"#page=5")[_Five mixed lines_, §4]. Four tangent lines together supply 24 more ordered pairs for the same orders $13u+1$ and $u+8$. This proves attainment at infinitely many sizes. The shorter proof in §§7–8 there already suffices without the full classification of mixed lines.

#mapref("GreenMixing.Screen.grid   ·   five_lines   ·   grid_sizes")

#pagebreak()
= 10. The largest saving

The discrepancy in (1) always lies in the lattice $-p b+t ZZ$ for $n equiv b mod t$. Theorem 1 gives the lower bound in (3) at all sufficiently large sizes, since $z_(0) (b)$ is the least value of this lattice outside the strict savings. For a smaller value retained in §2, (2) forces every example with the indicated discrepancy into the right class. Thus the least value is attained infinitely often, using §9 for the baseline. This proves Theorem 2. #ending

#theorem(4,"A uniform bound on the number of marks saved",[
For every fixed $1/2<x<1$ and $k>=4$, at every sufficiently large size,
$ ceil(x n+D)-2 <= m_(k) (n) <= ceil(x n+D)+1. $
The left inequality can be strengthened by one except for $x=4/5$ with $n equiv 2 mod 5$. At that fraction there are arbitrarily large sizes attaining the lower endpoint. For rational $x$ the upper bound strengthens by one except possibly for $x=13/14$ in class zero.
])

For rational $x$ the lower bound follows by checking $z+t$ and $z+2t$ against $t D$ for the entries in §1. Only $p=4$, $z=-8$ has $z+t<t D$. At this entry $z+2t=2$ so the construction is two marks below the baseline. For irrational $x$, #web(roundnote+"#page=3")[_Integer rounding_, Theorem 2] gives $m_(k) (n)>=x n+D-o(1)$, enough for the stronger lower bound.

For the upper bound take one extra point on the larger cubic and one fewer on the smaller side of the construction in §9, so the positive linear term dominates even at irrational $x$. For rational $x$, §9 already gives the stronger assertion away from the last tie. #ending

#mapref("GreenMixing.Screen.limits_of_drop   ·   overall   ·   double_drop   ·   thirteen")

#pagebreak()
= 11. A 257-point example

Take $p=4$, $g=51$ and $gamma=exp(2pi i/6)$ in §7. Use the full groups of sizes 204 and 51, the three centers, no node and two generic points. With the three shared marks this gives $n=257$. The larger cubic contains 204 marks. Every other cubic contains at most $9+51+5=65$ by Bézout. The baseline is $ceil(4 dot 257/5-1/2)=206$.

#boxnote[
  #labelt[Line histogram.] There are 10,438 ordinary lines, 7,294 three-point lines and 96 four-point lines. All pairs are accounted for since
  $ 2 dot 10438+6 dot 7294+12 dot 96=257 dot 256. $
  The number of rich ordered pairs is
  $ 44916=(17/25)257^2+67/25. $
]

Here are exact examples for all nine rows of §7. Each $g$ is chosen from the sequence specified there. The last column is the excess over the real threshold, before rounding.
#align(center)[#table(columns:7,inset:(x:9pt,y:10pt),align:center,stroke:0.45pt+slate,
  table.header([$p$],[$z$],[$g$],[$n$],[$m$],[Rich pairs],[Excess]),
  [3],[$-8$],[132],[532],[397],[176898],[8],
  [3],[$-7$],[108],[433],[323],[117198],[$139/8$],
  [4],[$-8$],[51],[257],[204],[44916],[$67/25$],
  [4],[$-7$],[123],[618],[493],[259710],[$42/25$],
  [4],[$-5$],[21],[105],[83],[7500],[3],
  [4],[$-3$],[21],[107],[85],[7872],[$2167/25$],
  [5],[$-1$],[36],[215],[179],[33390],[$95/18$],
  [6],[$-1$],[60],[419],[359],[132582],[$761/49$],
  [6],[1],[36],[253],[217],[48390],[$2777/49$])]

These examples certify upper bounds at the particular sizes shown. The eventual lower bound does not specify a threshold for those sizes.

#pagebreak()
= 12. How to reproduce the computations

Run #lean("python3 -I check-residues.py") in the directory containing the note. The #web(calc)[program] calls three other programs in that directory. All arithmetic uses integers or rational numbers.

#labelt[The table.] Begin with the earlier denominator exclusion in #web(sev+"#page=8")[_Seventeen fractions_, §7]. Keep all integer candidates passing (4) and (5) with the earlier budgets. Test the entire range $0<=w<D-p M/t+h$, and apply Lemma 3 and the two small-cap alternatives as appropriate. Compare the resulting values of $z$ with §1. The #web("residues-check.log")[log] gives each exceptional residue followed by the chosen numerator and the number of marks saved.

#labelt[The configurations.] At a deletion remove the mark of $P$ with parameter $exp(2pi i/(p g))$. For each row, use the affine coordinates
$ (V/U,W/U)=(x,x^2+gamma/x) quad "or" quad (y,gamma y^2+1/y), $
with the node at vertical infinity. The centers are $(c,0)$. A generic extra mark is treated symbolically since it adds only ordinary lines.

As in #web(ff+"#page=21")[_Four or five_, §20], the #web("check-small-caps.py")[line routine] groups rays by exact reduction modulo a prime. It checks every coincidence in the original cyclotomic ring. A genuine incidence cannot be lost under reduction and a spurious one would stop the test. The histogram initially omits the node. When it is included, each nonempty vertical fiber with $j$ marks gains one. For $j=1$ it gives a new ordinary line. The final count checks the partition of all pairs, the cap, the discrepancy and the density.

#labelt[Separate finite result.] The 24-point example used in the proof of the last tie has a full Lean proof of its line bound, rich count and maximum cubic size. See #web(tie+"#page=6")[_Five mixed lines_, §§5 and 15].

#pagebreak()
= 13. Scope of the formal result

The following three files separate the geometric hypotheses from the arithmetic.
+ #web(proof)[Recurrent] proves that any strict drop passing the geometric tests has $q=1$ and lies in the correct column. It checks the construction parameters for each survivor, handles the lattice in (1), and proves an eventual lower bound and repeated attainment from the bounds and the supply of examples.
+ #web("Residues.lean")[Residues] verifies the arithmetic of that supply. Its theorem #lean("GreenMixing.Screen.rational_residue") proves (3) assuming #lean("Geometry"). The residue $b$ is fixed, and the value of the input function at $i$ is the proposed minimum for size $t i+b$.
+ #web("TwoMarks.lean")[TwoMarks] checks the unique possible two-mark drop and evaluates the answers for the two special residues at $4/5$ and $13/14$.

The geometric inputs have three parts. The first is the eventual implication in §§3–6. The second says that large full orders in the nine-point constructions are available with a penalty of at most 71 relative to $m^2+(l')^2-3n$, improved to 47 for the orders in #web(tie+"#page=4")[_Five mixed lines_, Theorem 2] with $l'$ odd. The third is the existence of the stated families at unbounded group orders with their linear coefficients and a bounded error, including the constant at $p=3$. The algebra of turning these bounds into integer statements is in Lean. The arguments producing the inputs remain written proofs.

#boxnote[
  #labelt[Replay.] From the research archive use #lean("python3 -I verify.py PATH Residues TwoMarks"). See the #web("../verification/README.md")[pinned environment], the #web("../verification/residues.log")[main check], and the #web("../verification/two-marks.log")[saving check]. The #web("../AUTHORS.md")[credits] include the sources for the original qualitative proof.
]
