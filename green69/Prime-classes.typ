#set document(title:"Arithmetic height without exponent loss",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[PRIME CLASSES]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let fei="https://arxiv.org/pdf/2611.38354v1#page=5"
#let cs="https://arxiv.org/abs/1003.2978"
#format[Arithmetic height without \ exponent loss]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Let $n$ points lie in an $N times N$ integer grid, with at most $k$ on any line. We bound the number of ordered collinear triples of distinct points by
$ C_k N n exp(-c_k (log N)^(1/4)). $
For rational points of projective height below $H$ we obtain the same estimate with $H^2$ in place of $N$. The argument in Lean gives the exponent $1/5$ in both cases.
]
#fig(122pt,{
  for (j,labels) in ((0,(0,0,0,0,0,0,0,0)),(1,(0,0,1,1,2,2,3,3)),(2,(0,1,0,1,2,2,0,2))){
    for i in range(8){
      let x=30pt+19pt*i
      let y=16pt+42pt*j
      let color=(accent,col,blue,muted).at(labels.at(i))
      if j < 2 {seg(x,y+5pt,x,y+37pt,c:slate)}
      spot(x,y,[],c:color)
    }
  }
  for (j,t) in ($d$,$d p$,$d q$).enumerate(){
    place(top+left,dx:1pt,dy:8pt+42pt*j,text(size:12.3pt,fill:ink,t))
  }
},[#labelt[Refining classes.] Each column represents one mark. At a given modulus, marks of the same colour agree. Columns five and six agree at both refinements. We charge a pair to just one prime when sampling, then bound its multiplicity when we add the costs.])
== The advance
A random determinant detects shared large primes. Pairs with many intermediate prime factors need more care. We run the determinant argument *inside each residue class* and control the total cost of the new classes, including very large ones. This lets us keep the exponent furnished by the additive-energy estimate throughout the proof.
#pagebreak()
= 1. The transfer theorem
We keep the notation of the companion _Arithmetic height in the inverse orchard problem_ (file #lean("Lattice-grid.pdf")). All logarithms are natural unless a base is indicated. Write $T(A)$ for the number of ordered collinear triples of distinct points of $A$. Say that $A$ has cap $k$ if each line contains at most $k$ points of $A$.
#block(width:100%,[
#set text(size:12.4pt)
#set par(justify:false)
#table(columns:(1fr,48pt,44pt),stroke:(x,y)=> (bottom:0.5pt+slate),inset:5pt,align:(left,center,center),
  [*Representatives*],[$B$],[$M$],
  [Integer points in ${0,dots,N-1}^2$],[$N$],[$N$],
  [Rational points $(a/c,b/c)$ with integers $a,b,c$, $c!=0$ and $max(abs(a),abs(b),abs(c))<H$],[$H$],[$H^2$],
)
])
#theorem(1,[Transfer of the exponent])[
Fix $k>=1$ and $0<theta<=1$. Suppose every planar set $P$ of $n>=2$ points with cap $k$ has additive energy
$ E(P)<= C n^3 exp(-c (log n)^theta) #eqn(1) $
for some $C,c>0$ independent of $P$. Then any $n$ marks $A$ with cap $k$ in either row, $B>=2$, satisfy
$ T(A) <= C' M n exp(-c' (log B)^theta), #eqn(2) $
where $C',c'>0$ depend only on $k,theta,C,c$.
]
In (1), $E(P)$ counts ordered quadruples $x-y=x'-y'$. The companion establishes (1) with $theta=1/5$ by a direct sampling argument and with $theta=1/4$ using #web(fei)[Fei, Corollary 1.9]. Both choices therefore give unconditional conclusions. For $theta=1$ the theorem is conditional and would transfer a polynomial saving.

For the #web(green)[inverse orchard problem], at least $delta n^2$ rich ordered pairs force $M/n >= (delta/C') exp(c'(log B)^theta)$ in every such drawing. The points can have different denominators. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
#pagebreak()
= 2. A statement on pairs alone
Work first with the grid or with nonnegative rational representatives. In both cases choose primitive homogeneous representatives
$ X=(a,b,c), quad 0<=a,b<B, quad 0<c<B $
with $c=1$ throughout for the grid. For distinct marks $X,Y$ let $g(X,Y)$ be the positive gcd of the three coordinates of $X times Y$. We call it the content. For a grid pair this is the gcd of the two coordinate differences. We have $g(X,Y)< M$. Put $g(X,X)=0$.

#theorem(2,[Large content])[
For each $0<theta<=1$ and $lambda>0$, set
$ Q = exp(lambda (log B)^theta). $
Then for some $c_0,C_0>0$ depending only on $k,theta,lambda$, the number of ordered distinct pairs with $g(X,Y)>Q$ is at most
$ C_0 M n exp(-c_0 (log B)^theta). #eqn(3) $
]
This estimate uses no bound for additive energy. In particular for every fixed $epsilon>0$ the pairs with $g>B^epsilon$ admit a polynomial saving. There is no assumption that the pair belongs to a collinear triple.

== The three ranges
We will first take $Q=U^2048$, where $U=2^J$ and $U^5000<=B$. A cutoff $W$ will be a fixed power of a logarithm of $B$. Each large content has at least one of the following properties.
+ A prime factor is at least $U^1024$.
+ A divisor of size at least $U^1024$ uses only primes at most $W$.
+ A divisor of size at least $U^1024$ uses only primes strictly between $W$ and $U^1024$.

Indeed, in the absence of the first case, split into the entire small-prime part and its complementary factor. The third range is the main issue here.

#pagebreak()
= 3. Congruence classes of marks
For $d>=1$ define $X equiv_d Y$ by $d divides g(X,Y)$. In the grid this means equality of both coordinates modulo $d$. In both settings this is an equivalence relation, and
$ abs(C) <= 2 k (floor(M/d)+1) #eqn(4) $
for any one class $C$ in any subset of the marks. A class of size at least two satisfies
$ d abs(C) <= D, quad D=4 k M. #eqn(5) $
We recall the proof since the same bound at composite moduli will be essential.

#labelt[Proof.] For primitive $Y$, choose integers $r_i$ with $sum_i r_i Y_i=1$. The minor congruences imply
$ X_j equiv (sum_i r_i X_i) Y_j mod d $
for each coordinate of $X$. Any two marks equivalent to $Y$ thus have pairwise minors divisible by $d$. This proves transitivity. For a nonsingleton class we have $d<M$ from any distinct pair.

In the grid the first coordinate of each member has a fixed residue modulo $d$. Each individual coordinate value occurs at most $k$ times.

In the rational case, split the first coordinates $a/c$ at one, keeping $a/c$ for values in $[0,1]$ and taking $c/a$ for values greater than one. In either part separately, distinct values in $[0,1]$ differ by at least $d/B^2$. Their difference has numerator a nonzero multiple of $d$ before reduction, while the denominator is at most $B^2$. Thus each part has at most $floor(M/d)+1$ values. Again each occurs at most $k$ times within its part. This gives (4), hence (5). #ending
#mapref("GreenHeight.proportional  ·  related  ·  Chart.near")
In particular $n<=D$, and every set of marks retained at any stage still obeys (4) and (5). A class modulo $d$ may refine into classes modulo $d p$ even when $p$ already divides $d$.

#pagebreak()
= 4. A determinant for selected pairs
Let $S$ be any subset of $s>=1$ marks. Select some ordered pairs of distinct marks in $S$. To each selected pair assign a single prime $p$ dividing its content. We allow a different choice in the reverse direction. Suppose that for each fixed $p$ each mark has at most $F$ partners assigned that prime, counting partners in either order. The number of selected ordered pairs will be denoted by $I$.

#lemma(3,[Sampling])[
For an integer $h>=2$, put
$ m=h^2, quad R=ceil(log_2 m)+ceil(2h log_2 (B+1)). $
There exists $Z=O_k (h^3 M B^(-1/3))$, independent of the assignment and of $S$, such that
$ I <= 2 s (m Z + m^4 F) + 4 s^2 R /m . #eqn(6) $
]
#labelt[Proof.] Sample $m$ elements of $S$ independently and uniformly with replacement. Form the square matrix with rows
$ (a^i b^j c^(2h-i-j))_(0<=i,j<h) $
at the sampled lifts. Let $Delta$ be its integer determinant.

== Hyperplanes of rows
Every proper linear hyperplane contains rows from at most $Z$ marks. Indeed, fixing $c$ leaves a nonzero polynomial in $a,b$ of degree at most $2h$, since the monomials have distinct exponent pairs. The cap persists under scaling within that slice. By Lemma 8 of the companion there are $O(h k + h^3 B^(2/3))$ possible marks on this curve. We have one slice in the grid and at most $B$ in the rational case.

If the determinant vanishes some row belongs to the span of the other $m-1$ rows. Conditional on the others, this event has probability at most $Z/s$ for each row. Thus its union has probability at most $m Z/s$.
#mapref("GreenGrid.curve_count  ·  singular_bound  ·  GreenHeight.Chart.thin")
#pagebreak()
== Labels of sample pairs
The absolute determinant is bounded by $m! B^(2h m)$. Every assigned prime seen among pairs of sampled positions divides $Delta$. In fact the two corresponding lifts are proportional modulo that prime and the row entries are homogeneous of one degree. Thus a nonsingular sample sees at most $m R$ distinct labels.

Consider two different unordered pairs of distinct positions, with one ordering specified for each pair. The probability that both ordered pairs have the same assigned prime is at most $F/s$. Reveal the marks of the first pair and determine the prime, if any. In the second pair leave a position outside the first unexposed. After exposing the other mark, its list of partners for that prime has length at most $F$. This reasoning also covers overlapping pairs.

#fig(94pt,{
  for (x,y) in ((13pt,43pt),(80pt,16pt),(80pt,72pt),(154pt,43pt)){
    spot(x,y,[],c:ink)
  }
  seg(13pt,43pt,80pt,16pt,c:accent,th:1.55pt)
  seg(80pt,16pt,154pt,43pt,c:col,th:1.55pt,dash:true)
  spot(154pt,43pt,[$?$],c:col,dx:1pt,dy:6pt)
},[#labelt[A fresh position.] Even if two pairs share a position, the second has an independent mark left to expose. The dashed segment can repeat the green label for at most $F$ choices of that mark.])
A union bound over the ordered pairs of positions costs at most $m^4 F/s$. Outside the collision and singularity events, every label accounts for at most two ordered pairs of positions. On either event the total number of selected pairs is at most $m^2$. Taking expectations gives
$ m(m-1) I/s^2 <= 2 m R + m^2 (m Z + m^4 F)/s. $
Since $m(m-1)>=m^2/2$, this proves (6). #ending
#mapref("GreenGrid.sampling  ·  GreenHeight.det_factor  ·  colors_le")
#pagebreak()
= 5. Sampling inside a class
Take an integer $J>=1$, set $U=2^J$ and assume $U^5000<=B$. Use
$ L=2^1024+ceil(log_2 (M+1)), quad W=(2L)^1024. $
Every content on distinct marks has at most $L$ distinct prime factors. For $v$ with $L<=v<=U$, consider a set of $s$ marks with
$ D <= U^1026 s. #eqn(7) $
The lower bound on $v$ will be large enough for fixed numerical factors. It also controls the bit cost of a determinant.

#lemma(4,[Few selected pairs])[
Suppose the number of partners per mark at any single prime, in the sense of Lemma 3, is at most $s/v^200$. Then
$ I <= s^2/v^16. #eqn(8) $
Here we take $v$ integral. The estimate holds for large enough $U$ at each fixed $k$.
]
#labelt[Proof.] Take $h=v^20$, $m=v^40$. By (7) and the assumption on $B$ we have
$ m Z/s lt.double_k v^100 U^1026 B^(-1/3)
  <= U^(1126-5000/3) <= U^(-500). $
The other costs are
$ m^4 F/s <= v^(-40), quad R/m <= 4 v^(-19), $
since $log_2 (B+1)<=L<=v$ and $ceil(log_2 m)<=2h$. Substitution in (6) gives (8). #ending

#boxnote[
The cutoff in (7) allows a severe loss in the number of marks. We will apply the lemma after several restrictions to residue classes. If the set left is too small to satisfy (7), the trivial pair count will already suffice.
]
#pagebreak()
= 6. The cost of the new classes
Let $S$ satisfy (7), with $s=abs(S)$. Suppose all its marks agree modulo $d$. For each $i=0,dots,J-1$ write $v=2^i$, and consider the primes
$ v^1024 <= p < (2v)^1024. #eqn(9) $
Use the interval only if $v>=L$. These intervals include every prime strictly between $W$ and $U^1024$, since $p>(2L)^1024$ implies $v>L$ in (9).

For each prime of this interval take all classes in $S$ modulo $d p$ that contain at least two marks. Write $cal(C)$ for the resulting collection. We count a set once per prime giving rise to it. In this section all sums are over that one interval.

#lemma(5,[Power sum])[
For each interval in use,
$ sum_(C in cal(C)) abs(C)^(3/2) <= 2 v^506 s^(3/2). #eqn(10) $
]
#labelt[Proof.] There are at most $(2v)^1024<=v^1025$ primes in the interval. For each fixed prime the classes are disjoint, giving
$ sum_C abs(C) <= v^1025 s. #eqn(11) $
For any subcollection $cal(F)$ let $I(cal(F))$ count the ordered distinct pairs in at least one of its classes. A fixed pair can occur at most once per prime and only for primes dividing its content. Thus
$ sum_(C in cal(F)) abs(C)^2 <= 2 sum_(C in cal(F)) abs(C) (abs(C)-1)
  <= 2 L I(cal(F)). #eqn(12) $
The omission of singletons makes the first inequality valid. Multiplicities of a prime in the content have no effect on (12). A repeated prime may be selected again at a later stage, with a different value of $d$.
#mapref("GreenContent.Space.first  ·  visits  ·  second")
#pagebreak()
== Small classes
Let $cal(F)$ consist of the classes with $abs(C)<=s/v^200$. Assign to each ordered distinct pair counted in $I(cal(F))$ the prime of one class witnessing its membership. Each mark has at most $s/v^200$ possible partners per prime since all such partners must lie in the same class. The prime divides the content, even when it already divides $d$.

Apply (8), then (12), to get
$ sum_(C in cal(F)) abs(C)^2 <= 2 L s^2/v^16 <= s^2/v^14 . $
Cauchy–Schwarz and (11) give
$ (sum_(C in cal(F)) abs(C)^(3/2))^2
  <= (sum_(C in cal(F)) abs(C))(sum_(C in cal(F)) abs(C)^2)
  <= v^1011 s^3 . $
This part of the sum is at most $v^506 s^(3/2)$.
#mapref("GreenContent.Space.thin  ·  light  ·  light_cost")

== Large classes
For the remaining classes use the second moment (12) directly, with $I<=s^2$. Their total contribution to the left side of (10) is at most
$ v^100/sqrt(s) sum_C abs(C)^2 <= 2 L v^100 s^(3/2)
  <= v^506 s^(3/2). $
Adding the estimates proves Lemma 5. #ending

#boxnote[
Sampling the large classes together with the small ones would leave the repeated-label probability uncontrolled. The estimate for the large classes spends the factor $v^100$ to avoid sampling them.
]
#mapref("GreenContent.Space.heavy_cost  ·  cost  ·  grid_local  ·  ray_local")
#pagebreak()
= 7. A bound that persists on restriction
Write $R_r=2^(1024r)$ for integers $r>=0$. Call a positive integer admissible if all its prime factors belong to intervals (9) in use. In particular one is admissible. For a set $S$ of $s$ marks agreeing modulo $d$ let $E(S,d,r)$ count its ordered distinct pairs with
$ d f divides g(X,Y) quad "for some admissible" f>=R_r . $
#lemma(6,[Induction])[
Whenever $r=0$ or $d R_r <= R_J$, one has
$ 2^r sqrt(d) E(S,d,r) <= sqrt(D) s^(3/2). #eqn(13) $
]
#labelt[Proof.] The case $r=0$ follows from $E<=s^2$ and (5) if $s>=2$. For $s<=1$ there is nothing to count. At any positive $r$ the trivial bound also works if
$ 2^(2r) d s <= D. $
Otherwise $r<=J$, $d<=U^1024$ and
$ D < 2^(2r) d s <= U^1026 s, $
so the sampling requirement (7) holds.

== Spending one factor
Take a pair counted at $r>0$ with witnessing integer $f$. Choose any prime $p divides f$ and let $i$ be its index in (9). The pair belongs to a nonsingleton class $C$ modulo $d p$. Set
$ r' = max(0,r-i-1). $
The integer $f/p$ is admissible and at least $R_(r')$, since $p < R_(i+1)$. Therefore the pair is counted by $E(C,d p,r')$. When $r'>0$ we have
$ d p R_(r') <= d R_(i+1) R_(r') = d R_r <= R_J. $
This justifies the induction hypothesis for the class. In the case $r'=0$ it applies without a bound on $d p$.
#mapref("GreenContent.middle.step  ·  Space.cover  ·  Space.zero")
#pagebreak()
== Summing over the interval
With $v=2^i$ we have $sqrt(p)>=v^512$ and $2^r<=2v dot 2^(r')$. By induction, for each class with its particular prime,
$ 2^r sqrt(d) E(C,d p,r')
  <= (2v)/v^512 sqrt(D) abs(C)^(3/2). $
By (10), summing over the entire interval costs at most
$ 4/v^5 sqrt(D) s^(3/2) <= 1/(2v) sqrt(D) s^(3/2), $
because $v>=2$. A pair might be counted in several classes. We need only the upper bound. Summing over intervals uses
$ sum_(i=0)^(J-1) 2^(-i-1) <= 1. $
This proves (13). #ending
#mapref("GreenContent.raise_price  ·  Space.one_bin  ·  Space.medium")

#fig(118pt,{
  for i in range(7){
    let x = 10pt+24pt*i
    let h = 88pt*calc.pow(2,-i)
    place(top+left,dx:x,dy:96pt - h,rect(fill:if i < 2 {accent} else {muted},width:16pt,height:h))
    place(top+left,dx:x+5pt,dy:101pt,text(font:sans,size:9pt,fill:muted,str(i)))
  }
  seg(7pt,97pt,175pt,97pt,c:slate)
},[#labelt[Cost by index.] The upper bounds $2^(-i-1)$ have total at most one even when all intervals are included. In fact only indices with $2^i>=L$ are used.])

== Application to the original set
Initially take $d=1$, $S=A$, $r=J$. Since $n<=D$, (13) gives
$ E(A,1,J) <= U^(-1) sqrt(D) n^(3/2) <= D n/U. #eqn(14) $
This covers every pair in the third range of §2. The gain comes from the full size of $f$. It is immaterial how many of its factors are distinct.
#mapref("GreenContent.Space.middle_bound  ·  grid_medium  ·  ray_medium")
#pagebreak()
= 8. The two outer ranges
For $g=g(X,Y)$ let $g_W$ denote its largest divisor supported on primes up to $W$. Write $G_s$ for the number of ordered distinct pairs with $g_W >= U^1024$ and $G_p$ for the number with a prime divisor at least $U^1024$.

== A single very large prime
We have $G_p lt.double_k M n/U$. Indeed, if $n<=D/U$, this follows from $G_p<=n^2$. Otherwise select one such prime per pair. By (4) the number of partners at each prime is at most
$ 2 k(M/U^1024 + 1) <= D/U^1024 <= n/U^200 . $
The condition (7) holds. If $U>=L$, Lemma 4 at $v=U$ gives the claim, even with a stronger power. In the application below $U>=L$ for all sufficiently large $B$.

== The small primes
For every integer $d>=1$ there are at most $D n/d$ ordered distinct pairs with $d divides g$, by (5). For $0<eta<=1/2$ define $w=eta log W$. We claim
$ G_s <= D n exp(8 w e^w - 1024 eta log U). #eqn(15) $
To see this, take the multiplicative function $J_eta$ given by
$ J_eta (p^l)=p^(l eta)-p^((l-1)eta), quad l>=1 . $
Its divisor sum at a positive integer $a$ is $a^eta$. Summing first over divisors yields
$ sum_(X!=Y) g_W^eta <= D n product_(p<=W)(1+(p^eta-1)/(p-p^eta)). $
All terms are nonnegative, so extending the geometric series for each prime gives an upper bound. In particular there is no condition on the part of $g$ outside these primes.
#mapref("GreenSmooth.product_estimate  ·  GreenContent.grow_weight")

#pagebreak()
== The Euler product
Since $p>=2$, we have $p^eta <=sqrt(p)<=3p/4$. The numerator satisfies
$ p^eta-1 <= eta (log p) p^eta <= eta e^w log p. $
Using $log(1+t)<=t$ yields
$ log product_(p<=W) (1+(p^eta-1)/(p-p^eta))
  <= 4 eta e^w sum_(p<=W) log(p)/p <= 8 w e^w. $
Here the last prime sum is bounded by $2 log W$, from
$ sum_(p<=W) W/(2p) log p <=
  sum_(p<=W) floor(W/p) log p <= log(W!) <= W log W . $
We take $W$ integral. On every pair counted by $G_s$ the summand $g_W^eta$ is at least $U^(1024 eta)$. This proves (15).
#mapref("GreenSmooth.log_estimate  ·  GreenContent.factor_charge  ·  euler")

== Why a fixed moment is possible
The new choice $W=(2L)^1024$ is at most a fixed power of $log B$ for large $B$. Therefore $W^eta$ can be made smaller than *any prescribed positive power* of $log B$ by taking a sufficiently small fixed $eta$. In the companion, the cutoff needed to control repeated labels was exponential in a power of $log B$. Its small-prime argument required that $eta$ decrease with $B$.

#boxnote[
The price of the middle primes is handled entirely by the induction. In that induction the maximum number of partners for a single prime is controlled by choosing small classes, independently of the size of the modulus of the parent class.
]
#mapref("GreenContent.fixed_moment  ·  divisor_tail  ·  smooth_count")
#pagebreak()
= 9. Proof of the pair theorem
Let $Y=(log B)^theta$ and $Q=exp(lambda Y)$. Fix a sufficiently small $b>0$ depending on $lambda$, with
$ 2048 b <= lambda, quad 5000 b <= 1. $
Take $J=floor(b Y/log 2)$ and $U=2^J$. For sufficiently large $B$ we have $J>=1$,
$ b Y/2 <= log U <= b Y, quad U^5000<=B, quad U^2048<=Q. $
In addition $L=O(log B)$ and $U>=L$, for fixed $theta>0$.

== The small-prime cost
Take $eta=theta/4096$. With $W=(2L)^1024$ as above,
$ e^w = W^eta = (2L)^(theta/4), quad w = O_theta (log log B). $
In particular $w e^w=o(Y)$. By (15), for large enough $B$,
$ G_s <= D n exp(-256 eta b Y). $
The exponent is negative even for very small fixed $theta$.

== Combining the three estimates
By (14), §8 and the split in §2, the number of ordered distinct pairs with content above $Q$ is at most
$ G_s + G_p + E(A,1,J)
  lt.double_k M n (exp(-256 eta b Y)+ exp(-b Y/2)). $
Increasing the implicit constant covers the bounded range of $B$ as well, since $n<=D$. This proves Theorem 2. #ending

#mapref("GreenContent.factor_split  ·  large_factor  ·  three_cost")
All bounds up to this point use only properties of pairs. For example, on a cap in the integer grid, for every fixed $epsilon>0$ all but $O_(k,epsilon)(N^(1-c) n)$ distinct ordered pairs have at most $N^epsilon$ equal primitive steps along their joining segment, for some $c=c(k,epsilon)>0$.
#pagebreak()
= 10. From pair contents to triples
For clarity we include the transfer steps from the companion. Continue with the nonnegative representatives. A triple of distinct collinear marks gives an equation
$ alpha X + beta Y + gamma Z=0 $
with coprime integer coefficients taken together, all nonzero. Indeed the matrix of the three columns has rank two over the rationals. A vanishing coefficient would force equality of two original marks. Wedging the equation with $Y$ and with $Z$ shows that $alpha$ divides each coordinate of $beta Y times Z$ and of $gamma Y times Z$. An integer linear combination of the three coefficients equals one, so
$ abs(alpha) divides g(Y,Z) $
and the cyclic variants also hold. Therefore on a triple whose three contents do not exceed $Q$, all three coefficients have magnitude at most $Q$.

== Putting the lifts back in the plane
Use the linear projection
$ pi(a,b,c)=(a+u c,b+v c). $
For generic real $u,v$ it is injective on the lifts, and the set $P$ of projected points has cap $k$. To verify this consider the signed double area of a projected triangle with lifts $X,Y,Z$. It is an affine function of $u,v$ whose three coefficients are the signed minors of the columns $X-Z,Y-Z$. Avoid the zero sets of all such functions that are not identically zero, for triangles of lifts and for pairs of lifts together with the origin. There are finitely many sets to avoid.

Two different lifts are linearly independent. The tests with the origin imply injectivity. Collinearity of three projected lifts implies all three minors vanish. In particular the lifts are linearly dependent, giving collinearity in the original chart. This transfers the cap, and linear projection preserves every equation with its original three coefficients.
#mapref("GreenHeight.has_relation  ·  cop.divides  ·  generic.cap")
#pagebreak()
== Counting one equation
Write $r(v)$ for the number of ordered pairs in $P$ with difference $v$. Then $sum_v r(v)^2=E(P)$. For fixed nonzero $alpha,beta,gamma$, Cauchy–Schwarz over $z$ bounds the square of the number of solutions of
$ alpha x+beta y+gamma z=0, quad x,y,z in P $
by
$ n sum_v r(v) r(-alpha/beta v) <= n E(P). $
Indeed, two solutions with a common $z$ satisfy $y-y'=-(alpha/beta)(x-x')$, and the first pair $x,y$ determines $z$. The last inequality uses Cauchy–Schwarz again and the bijection on difference vectors given by a nonzero scalar. The sums have finite support.

#boxnote[
Let $G(Q)$ count distinct ordered pairs with content above $Q$. Any fixed pair accounts for at most $6k$ ordered triples, allowing all placements of the third point. Thus
$ T(A) <= (2 floor(Q)+1)^3 sqrt(n E(P)) + 6 k G(Q). #eqn(16) $
]
#mapref("GreenHeight.small_mass  ·  generic.split")

== Finishing the transfer in a positive chart
If $n<sqrt(B)$ then $T(A)<=k n^2<=k M n B^(-1/2)$, sufficient for (2). Otherwise $log n>=1/2 log B$. By (1),
$ sqrt(n E(P)) <= sqrt(C) n^2 exp(-c 2^(-1-theta) (log B)^theta). $
Choose $Q=exp(lambda (log B)^theta)$ with $3 lambda < c 2^(-2-theta)$. The coefficient count in (16) is at most $27 Q^3$. Since $n<=4k M$, the first term has the form claimed in (2). Theorem 2 gives the estimate for the second term.
#pagebreak()
= 11. Signed representatives
For an arbitrary rational representative with height below $H$, let $x=(x_1,x_2)$ be its affine point and $m=abs(x_1)+abs(x_2)$. Call $i in {0,dots,6}$ good at $x$ when
$ 60 abs(ell_i (x))>=m, quad ell_i (x)=1+i x_1+i^2 x_2. $
The form is nonzero at every good point.

== A common chart for each triple
At most two indices fail at any one point. If distinct $i,j$ fail, subtracting yields
$ 60 abs(x_1+(i+j)x_2) < 2m. $
If $i,j,l$ all fail, applying this to $(i,j)$ and $(j,l)$ yields $60 abs(x_2)<4m$. Since $i+j<=12$, the preceding display gives $60 abs(x_1)<50m$, a contradiction after addition. Hence every triple has at least one index good at all three points.

On the set where index $i$ is good, apply the map
$ x arrow.r (60,60) + x/ell_i (x). $
This is an injective projective change preserving collinearity in both directions. Its homogeneous denominator is $c+i a+i^2 b$ of magnitude below $43H$. The new numerators have magnitude below $2600H$. Both new affine coordinates are nonnegative by the defining inequality. Flip signs if necessary and divide out common factors.

Apply the already proved positive case with $B=2600H$ to each of these seven charts and sum. There are at most $n$ points per chart, and every original triple is accounted for. Thus the loss in front of (2) is at most $7 dot 2600^2$, which proves Theorem 1. #ending

#mapref("GreenHeight.together  ·  to_positive  ·  GreenContent.rational_triples")
The transfer also applies after an arbitrary projective change of the original set that leaves the marks finite. This constrains the least height among such drawings.
#pagebreak()
= 12. Exact finite parameters
We record how the checked proof balances all constants. Use base two for the discrete indices. Fix an integer $k>=1$ and define
$ a_k=520(1024(250131+ceil(log_2 k)))^5+640001 . $
The Lean threshold for a gain of $2^j$ is
$ B >= 2^(a_k j^5), quad j>=1. #eqn(17) $
Choose the greatest $j$ satisfying (17) if any exists. This also proves the result for all smaller indices. In the following formulas put
$ J=128j, quad U=2^J, quad Q=U^2048=2^(262144j), $
$ L=2^1024+2a_k (j+1)^5, quad D_0=2(2^1024+2a_k). $
We have $B>=U^5000$ and $ceil(log_2 (M+1))<=L$. These choices of $L$ and $D_0$ are upper bounds for the bit length and its coefficient.

== Small-prime parameters
With $W=(2L)^1024$, take $eta=1/32768$ and $w=eta log W$. Put $x=e^(2w)$, so that
$ (x^2)^8=2L<=D_0 (j+1)^5<=(D_0 (j+1))^8. $
It follows that $x^2<=D_0 (j+1)$. The inequality $(j+1-4x)^2>=0$ gives $8x<=j+1+16D_0$. Since $w e^w<=x$ and $1024 eta log U=4j log 2$, we obtain
$ 2^j exp(8 w e^w -1024 eta log U) <= exp(1+16D_0). $
We can thus pay for the small-prime contribution with a constant depending only on $k$.
#mapref("GreenContent.square_x  ·  x_charge  ·  smooth_scale  ·  bits_height")
#pagebreak()
== Large and intermediate primes
For the single large prime the formal proof reuses the companion estimate with the more permissive threshold $p>2^(100j)$, which includes $p>=U^1024$. In this bound the density scale is $M n$, so it also works when $U<L$.

In the interval sampling bound we avoid asymptotic constants. Put $r=U^1500$, $h=v^20$, $m=h^2$ and $e=M/B$. The curve count from the companion can be taken to be
$ Z=e dot 2h [2k + 4(2(floor(B/r)+2) dot 2h +(2h)^2) + (2r)^2(2h)^2]. $
When $2<=v<=U$ and $B>=U^5000$, direct substitution gives
$ U^1120 Z <= 164 k M, quad U^1100 Z <= k M. $
This proves $v^20 m Z<=s$ under (7). Together with $v^20 m^4 F<=s$ and $v^19 R<=4m$ this proves (8) whenever $v>=L$ and an interval is used. Combining (14), the large-prime estimate and the previous page gives
$ 2^j G(Q) <= b_k k M n, $
$ b_k=412+8a_k+4 ceil(exp(1+16D_0)). $
#mapref("GreenContent.rows_price  ·  sample_bound  ·  grid_rate  ·  ray_rate")

== Short coefficients
When $2^j n<=B$ use the trivial triple estimate. Otherwise (17) ensures that the direct energy argument in the companion yields
$ 2^(5000 dot 1024j) E(P) <= n^3 . $
This pays for the $O(Q^3)$ short coefficient choices in (16), including the requested gain of $2^j$. The Lean grid case uses the ratio-list bound of the companion, which is covered by the same margin.
#mapref("GreenContent.energy  ·  menu  ·  ray_short")
#pagebreak()
= 13. The real inequality in Lean
Define the positive constants
$ c_k=27k^3+k^2+k+b_k k^4, quad c'_k=7 dot 2600^2 c_k. $
Take $c_*=c_k$ in the grid and $c_*=c'_k$ in the signed rational case. For any selected set of ordered collinear triples of distinct marks, write $t$ for its size. The exact conclusion in the files is
#boxnote[
$ t <= 2 c_* M n exp(-1/2 ((log B)/a_k)^(1/5)), quad B>=1. #eqn(18) $
]
The same bound holds for rich ordered pairs. A chosen third point for each such pair gives an injection into the ordered triples.

== Passing from a dyadic gain to a real exponent
The preceding calculation gives $2^j t<=c_* M n$ for every $j$ satisfying (17). At $j=0$ the same assertion follows from the trivial triple bound and $n<=k M$ for the grid, $n<=7 dot 2600^2 k M$ for the signed rational case.

Consequently we can take the largest integer $j>=0$ with $2^(a_k j^5)<=B$. Taking logarithms at the next index gives
$ ((log B)/a_k)^(1/5) <= j+1. $
As $log 2>=1/2$, the exponential of half this root is at most $2^(j+1)$. This proves (18).
#mapref("GreenContent.root_le  ·  exp_bound_all  ·  grid_decay  ·  rational_decay")

These explicit constants were chosen to simplify verification. Their numerical sizes make (18) useful primarily as an asymptotic guarantee. The argument for $theta=1/4$ on paper improves the exponent and makes no attempt at explicit constants.
#pagebreak()
= 14. Proof files and scope
The five additional files below use the original problem, the earlier arithmetic arguments and the preceding Green 69 files on the same project pin. The assembly order, borrowed lemmas and their source credits are listed in #lean("Layers-wiki.md").

#block(width:100%,[
#set text(size:11pt)
#set par(justify:false)
#table(columns:(120pt,1fr,53pt),inset:5pt,stroke:(x,y)=>(bottom:0.45pt+slate),align:(left,left,right),
  [*File*],[*Main use*],[*Checks*],
  [#lean("PrimeClasses.lean")],[Bounds for classes of small and large size],[21],
  [#lean("PrimeDescent.lean")],[The induction with a summable cost per interval],[26],
  [#lean("InsideClasses.lean")],[Uniform sampling on large subsets in both charts],[22],
  [#lean("SmoothDivisor.lean")],[Fixed moment and division into three cases],[22],
  [#lean("FifthRoot.lean")],[Explicit estimates for triples and rich pairs],[34],
  [*Total*],[],[*125*])
])
== Inputs for the stronger exponent
The direct additive proof in §§5–7 of the companion uses the sampling idea of #web(cs)[Croot and Sisask] and simultaneous collisions at dyadic dilates. It supplies the exponent in (18). The written improvement in §8 of the companion uses #web(fei)[Yumou Fei, Corollary 1.9] for a cyclic model of a subset of small doubling. The transfer argument here uses just the resulting energy estimate.

The arbitrary-$theta$ transfer theorem, in particular the application with $theta=1/4$, is a written proof. The Lean files prove (18) directly, including the signed rational case. There is no assumption of a common denominator in either proof.

All 125 declarations were checked locally with Lean 4.33.1 on the project pin using only the three standard axioms. The #wiki("c659638c17836eda364b")[last Wiki section] links back through the proof. Wiki status is unverified. For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights].
