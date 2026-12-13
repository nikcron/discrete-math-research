#set document(title:"The order-thirteen grid in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[THE ORDER-THIRTEEN GRID]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let fs="https://www.numdam.org/item/10.5802/jtnb.894.pdf#page=3"
#let silver="https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf"
#let to="Tangent-orders.pdf"
#let up="Universal-pair.pdf"
#let fl="Flexible-nine.pdf"
#let re="Reflected.pdf"
#let src="TangentOrders.lean"
#let data="check-thirteen-data.py"
#let iv="check-thirteen.py"
#let sl=math.op("SL")
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[The order-thirteen grid in Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[A criterion for nine common marks · 13 December 2026]
#v(10pt)

Two distinct smooth real plane cubics can share nine points. Suppose each carries a finite subgroup of marked points, including all nine, and no line contains four marks. Which pairs of group orders are possible?

#boxnote[
  #labelt[Criterion.] For all sufficiently large orders $m,l$ the answer is given by the following four alternatives, up to exchange.

  #align(center)[#table(columns:2,align:center,inset:(x:20pt,y:4pt),stroke:0.4pt+slate,
    table.header([*First order*],[*Second order*]),
    [$9 divides m$],[$3 divides l$],
    [$10 divides m$],[$10 divides l$],
    [$10 divides m$],[$11 divides l$],
    [$m equiv 10 mod 20$],[$13 divides l$])]
  Necessity holds at every size and extends to closed cosets on smooth or acnodal cubics.
]

The last row comes from a rigid pair of cubics. Their coordinates are forced up to projective transformation and a choice of real embedding of $QQ(sqrt(17))$. The tangent on one curve passes through a point of order two on the other. This forces the extra congruence in the table.

We prove sufficiency in the last row for every pair of orders in that row. The same two curves work for all the pairs. The proof uses Galois action on torsion and an exact calculation with 249 points. The other three rows use the companion constructions.

#pagebreak()
= 1. Statement and inputs

Use the group law on the smooth real locus of a plane cubic with a real flex as zero. Here an acnodal cubic is irreducible with an isolated real node. A closed coset is $z+H$ for a finite subgroup $H$ and $3z in H$. This makes the coset closed under $P,Q |-> -P-Q$, including the case $P=Q$.

#theorem(1,"Orders of closed cosets",[
  Suppose two such cosets on distinct smooth or acnodal cubics in the real projective plane share nine marks. Suppose no four points of the union are collinear. Their orders $m,l$ satisfy one row of the first-page table in some orientation.

  Conversely, for $min(m,l)$ sufficiently large, every pair in the table occurs with two smooth cubics and cyclic subgroups. In fact no triple of distinct collinear marks contains both a mark exclusive to one curve and a mark exclusive to the other.
])

A triple of the kind excluded in the last sentence is called mixed. Absence of mixed triples implies the line cap of three, by Bézout. A projective transformation puts any finite configuration in an affine chart.

For the converse, the first row is #web(fl+"#page=2")[Flexible orders, Theorem 1], the second is #web(re+"#page=2")[Reflected cubics, Theorem 1] and the third is #web(up+"#page=2")[A universal pair, Theorem 1]. Only the first uses a lower threshold for the orders. In it the second curve is allowed to vary. Each other row uses one fixed pair.

The proof of necessity begins with #web(to+"#page=4")[Tangent orders, §§3–9]. We recall how the group conditions and the affine normalization arise. The stronger finite and coordinate conclusions used below have a #web(src)[Lean proof] assuming exactly those inputs.

#pagebreak()
= 2. A stronger finite alternative

Label the nine marks by $0,dots,8$. The labels on each cubic are distinct, sum to zero and have all differences killed by its group order. Indeed the nine marks give the intersection divisor. No four labels on one side agree after tripling, since the real three-torsion group has size three.

The same triples of distinct labels have zero sum on both curves. Call a directed pair $i arrow.r j$ an arrow on one list if twice label $i$ plus label $j$ is zero there. This is a tangent at $i$. For a pair absent from every triple there must be an arrow on one of the lists in one of the two directions. Otherwise the two completions must coincide to avoid four collinear points, and that would give a shared triple.

#lemma(2,"The remaining grid",[
  If none of the first three rows applies in either orientation, one can exchange the lists and relabel so that $10 divides m$, $13 divides l$, the triples include
  #align(center)[#text(font:"DejaVu Sans Mono",size:11.2pt)[024  068  123  167  256  346  358  457]]
  and we have the arrows
  $ E: 0 arrow.r 1, quad 1 arrow.r 8, quad quad
    F: 0 arrow.r 3, quad 1 arrow.r 5 . #eq(1) $
])

In the proof by 23 lists and 557 leaves in #web(to+"#page=6")[Tangent orders, §§5–7], retain the witnesses for the order-thirteen leaves. The same tests of integer combinations certify the displayed relations in the indicated labelings. The one other exceptional pattern is excluded by the real determinants in §9 of that note. See the #web("tangent-audit.log")[audit] for the definitions and the precise theorem. #ending

#mapref("GreenNine.tangent_pattern   ·   GreenNine.classified   ·   GreenNine.model13")

#pagebreak()
= 3. Affine parameters

By #web(to+"#page=9")[Tangent orders, §8], label 6 is a common flex $O$. With this flex as origin, both cosets are subgroups. Negation on the two curves is induced by a single projectivity, since it exchanges the same four pairs and the shared points contain a projective frame.

Off the fixed axis, choose coordinates making $O$ the affine origin and making labels $2,3$ the points $A=(1,0), C=(0,1)$, respectively. Their negatives are labels $5,4$. The other two pairs have coordinates
$ P_7=(b,-1-b), quad P_8=(d,1+d), quad P_1=-P_7, quad P_0=-P_8. $
We have $b d (b+1)(d+1)(2b d+b+d)!=0$ from the four distinct directions at $O$.

In these coordinates the equation of either cubic has the form
$ h(U^3-U)+k(V^3-V)+a U^2 V+c U V^2=0. #eq(2) $
Indeed the equation is odd by invariance and smoothness at the origin. For each curve form a four by four matrix in the columns $h,k,a,c$. Take the values of (2) at $P_7,P_8$ followed by its directional derivatives at $P_i$ along $P_j-P_i$ for the two arrows of (1). Its determinant vanishes.

Expanding, the determinants on $E,F$ are respectively
$ 16b d^2 (b+1)^2 (d+1)(b d+b-1)(2b d+b+d)^2, $
$ -16 b d(b+1)(d+1) B(b,d), $
where
$ B(b,d) &= b^3 d^3+b^3 d^2+2b^2 d^3-2b^2 d^2-4b^2 d \
         &quad -b^2+b d^3-3b d^2-2b d-d^2. $

#mapref("GreenNine.mat10   ·   GreenNine.mat13   ·   GreenNine.det10   ·   GreenNine.det13")

#pagebreak()
= 4. The two forced cubics

We obtain $b=1/(d+1)$ and $B(b,d)=0$. Substituting for $b$ gives
$ B(1/(d+1),d)=-(2d^2+5d+1)/(d+1). $
Thus
$ 2d^2+5d+1=0, quad d=(-5 plus.minus sqrt(17))/4, quad b=d+3/2. #eq(3) $

In each matrix replace the last row by $(0,1,0,0)$ to prescribe $k$. The two new determinants reduce modulo (3) to $-d-1/2$ and $6d+1$. Both are nonzero. A nonzero solution of the original equations must therefore have $k!=0$, which we normalize to one. The unique solutions for the other three coefficients are
$ E: quad (h,a,c)=((5d+11)/2,7d+18,(13d+23)/2), $
$ F: quad (h,a,c)=((13d+27)/8,(7d+21)/4,(21d+35)/8). #eq(4) $

These formulas follow by substitution into the first three rows and uniqueness. They fix both cubics, even though we started with arbitrary smooth or acnodal cubics and arbitrary closed cosets.

#mapref("GreenNine.unique13   ·   GreenNine.scale10   ·   GreenNine.scale13   ·   GreenNine.grid13_only")

#boxnote[
  #labelt[Scope of the formal computation.] The hypotheses are #lean("Rules"), the group and incidence conditions of §2, and #lean("Charts"), the existence of the normalized charts in §3 for every grid labeling. Their derivation is geometric. The Lean proof from these hypotheses includes all branches, polynomial identities, nonsingularity of the two systems with prescribed scale and the forced equations. Run #lean("python3 -I verify-tangent.py PATH") with the pinned Formal Conjectures checkout as #lean("PATH"). It checks 114 declarations and replays the kernel.
]

#pagebreak()
= 5. The monic models

Let $K=QQ(d)$. Use homogeneous coordinates $[U:V:W]$ and write
$ L=h U+V, quad c_3=h-a h+c h^2-h^3, $
$ c_2=a-2c h+3h^2, quad c_1=c-3h. $
The coordinates $X=c_3 U/L$, $Y=c_3 W/L$ give the equation
$ Y^2=X^3+c_2 X^2+c_1 c_3 X+c_3^2, #eq(5) $
with $[U:V:W]=[X:c_3-h X:Y]$. We have $c_3=(217+95d)/4$ on $E$ and $c_3=-(1289+559d)/256$ on $F$. Both are nonzero.

The polynomial discriminants $D$ on the right of (5) are
$ D_E=(300686193+131835015d)/32, $
$ D_F=-(35117293085+15397054075d)/67108864. $
Their respective norms are $2^12 dot 3^4$ and $25/64$. From their traces and the positive norms, $D_E>0$ and $D_F<0$ in both embeddings. Thus the curves are smooth. The real group of $F$ is a circle. That of $E$ has two components, with the identity component over the unbounded interval in $X$ and including the point at infinity.

With $O$ as zero, the point $A$ has orders ten and thirteen on $E,F$ respectively. The two cycles generated by $A$ share exactly the nine grid points of §3. Here are all their matching indices.
#align(center)[#table(columns:10,align:center,inset:(x:7pt,y:4pt),stroke:0.4pt+slate,
  [$E$],[0],[1],[2],[3],[4],[6],[7],[8],[9],
  [$F$],[0],[1],[4],[5],[6],[7],[8],[9],[12])]

These finite assertions use only the chord law over $K$. See the #web(data)[exact calculation], which calls the #web("check-templates.py")[quadratic-field group calculation]. All intersections are accounted for by Bézout.

#pagebreak()
= 6. The forced fourth point

Write $v=-2d-2$. The point $R=[1:v:0]$ belongs to $E$ and lies on the tangent to $F$ at $A$. Indeed the first test is $h+a v+c v^2+v^3=0$ on $E$, and the second is $2h+(a-1)v=0$ on $F$. Both follow from (3).

On $E$, the point $R$ has order two by (5), and
$ X_A=11+5d < 16+7d=X_R. $
The inequality holds for either root since $5+2d>0$. Thus $A$ lies strictly to the left of a real root and must be outside the identity component. Its multiple $T=5A$ is an involution outside that component.

Suppose that four divides $m$. The subgroup on $E$ contains $A$, so its intersection with the identity component has size $m/2$, which is even. This gives another nonzero involution, distinct from $T$. Two distinct involutions generate all of $E[2]$. In particular $R$ belongs to the subgroup.

The line through $A,R$ now contains
$ A, quad R, quad -(A+R) " on " E, quad quad -2A " on " F. $
The first three are distinct by the orders of $A$ and $R$. The last is index eleven on $F$, absent from the table in §5 and therefore off $E$. This contradicts the line cap. Since $10 divides m$ we have proved $m equiv 10 mod 20$, completing necessity in Theorem 1. #ending

#mapref("GreenNine.axis13_facts   ·   GreenNine.force_axis   ·   GreenNine.axis_triple")

The first lemma checks the equations and strict order of the abscissae. The next two give the finite group argument assuming the index, the four involutions including zero, and the orders and memberships used here. The real components and the passage to the projective line are written arguments.

#pagebreak()
= 7. A single pair for every allowed order

For sufficiency fix $d=(-5+sqrt(17))/4$. Use the curves (4), with $T=5A$ on $E$ as before. Let $E^0$ be the real identity circle of $E$. Write $C[u]$ for the kernel of multiplication by $u$ on a group $C$. Define
$ H_m=⟨T⟩+E^0[m/2], quad K_l=F(RR)[l], $
for $m equiv 10 mod 20$ and $13 divides l$. The first sum is direct, and $m/2$ is odd, so both groups are cyclic of the specified orders. Since $A-T=-4A$ has order five in $E^0$, $A$ belongs to $H_m$. It also belongs to $K_l$ on $F$. Thus the nine points in §5 are common to these groups.

#theorem(3,"Uniform exclusion",[
  The union of the $H_m$ on $E$ and all real torsion points of $F$ contains no mixed triple.
])

This gives the last row of Theorem 1. The restriction on $H_m$ enters twice. It rules out the fourth point from §6, and it makes every two-primary part on $E$ either $O$ or $T$. Both are rational over $K$.

Assume there is a mixed triple. Choose a pair $P,Q$ on one curve, denoted by $C$, and the singleton $w$ off that curve on the other one. At least one of $P,Q$ is exclusive to $C$. Over $K$ the triple consists of algebraic points since all three are torsion. We work with the induced Galois action on a finite level containing them, enlarged as needed.

Each prime part of the points of the pair belongs to a cyclic group, including when $C=E$. Indeed all the finitely many $H_m$ in question lie in one such group by taking the least common multiple of the orders. Hence the smaller primary part is a multiple of the larger one. We will use this relation also for the possibly nonreal Galois images.

#pagebreak()
= 8. The orbit test

For $C$ in §7 the $j$ invariant is nonzero, as computed below. We use two consequences of #web(up+"#page=3")[A universal pair, §§2–3]. An action confined to one curve and one prime power will be called separate if it fixes the other primary modules at the chosen levels. It suffices that it fix the other entries of the triple.

+ Suppose a primary part has order $s=ell^a>2$, maximal on its side. A separate action transitive on all primitive vectors of the rank-two module $C[s]$ is impossible.
+ A separate shear whose powers move that part by successive multiples of a vector of order at least seven is also impossible.

For a singleton, both conclusions follow from the bound of three intersections with the fixed line. For the pair, project $C$ from $w$ and take the residual curve $Y$ of pairs with equal projections, removing the diagonal. It is irreducible of self-intersection six, and meets each translate of the diagonal in six points counted with multiplicity. A translation preserving $Y$ has the form $(u,u)$ with $3u=0$. Hence a translation orbit of length at least seven in $Y$ is impossible, by comparing $Y$ with its translate.

In the transitive case write the pairs as $(P_0+Z,Q_0+b Z)$ for all primitive $Z$ of order $s$. For any primitive $u$, at least
$ (ell^2-2)ell^(2a-2) >= 7 $
of these vectors stay primitive after adding $u$. This would force $(u,b u)$ to stabilize $Y$, so $s=3$ and $b equiv 1 mod 3$. But the eight pairs then belong to a translate of the diagonal, also impossible.

The cited argument uses only the complex curve for this last step. Its irreducibility follows because a reducible residual correspondence would give a deck transformation of order three. With $j!=0$ it would have to be a translation, which cannot give a degree-three quotient to the projective line.

#pagebreak()
= 9. Good and bad reduction

From (5) and $j=256(c_2^2-3c_1 c_3)^3/D$ one obtains
$ j_E=141420761/9216, quad j_F=-60698457/40960. $
The prime two splits in $K$, and at either place the valuations are $-10,-13$ respectively. At odd primes the displayed monic equations are integral. The primes three and five are inert. By the norms of the discriminants in §5 the only odd bad primes are
$ E: quad p=3, quad v(D_E)=2, quad
  F: quad p=5, quad v(D_F)=1. $
At the indicated places $c_2^2-3c_1 c_3$ is a unit. Thus there is multiplicative reduction and the other curve has good reduction.

Use the #web(silver+"#page=456")[Tate description] and the #web(silver+"#page=217")[good reduction criterion] as in #web(up+"#page=8")[A universal pair, §7]. At a multiplicative place of residue characteristic $p$, put $e=-v(j)$. On a torsion level $N$ prime to $p$, inertia in a suitable basis contains all the maps
$ z |-> z+c det(z,v)v, quad c in e(ZZ\/N), #eq(6) $
for one primitive direction $v$. Here primitiveness means extending to a basis. Indeed the Tate parameter has valuation $e$. Over the maximal unramified extension its unit factor has an $N$th root, and a uniformizer gives the full shear on adjoining an $N$th root. The other curve’s prime-to-$p$ torsion is fixed. With several prime powers in $N$, one can set the coefficient to zero on all but one by the Chinese remainder theorem.

At a place over two the two curves acquire Tate descriptions after a compositum of extensions of degrees at most two. The valuations $10,13$ are then multiplied by the ramification index, a power of two. We will only need transvections at odd primes here.

#pagebreak()
= 10. Large residual representations

#lemma(4,"Irreducibility",[
  The action over $K$ on the $ell$-torsion of $E$ is irreducible except at $ell=2,5$. For $F$ it is irreducible except at $ell=13$. There is no stable cyclic subgroup of order $25$ on $E$ or of order $169$ on $F$.
])

For $ell>=19$ use #web(fs)[Freitas and Siksek, Theorem 1]. The field is totally real and Galois, and $ell$ is unramified. Both curves have good reduction above $ell$. The unit $epsilon=4+sqrt(17)$ has norm $-1$ and
$ abs("Norm"(epsilon^12-1))=82540140800=2^8 dot 5^2 dot 13^2 dot 17 dot 67^2. $
The integer $B$ of the theorem divides this number. In degree two the nonconstant signatures give the norms for a fundamental unit and its conjugate, and taking a power of that unit up to sign gives a multiple after the subtraction. Thus we can use the theorem except possibly at $ell=67$.

Use the good primes $(p,d mod p)$ given by $(13,8)$ and $(17,3)$. They are principal, generated by $2+sqrt(17)$ and $sqrt(17)$ respectively, taking $sqrt(17)=4d+5$. Reducibility would imply that $ell$ divides both resultants
$ "Res"(X^2-t X+p,X^12-1), $
where $t$ is the corresponding Frobenius trace. For $E$ the traces are $-6,-2$ and the gcd is $41600$. For $F$ they are $1,-8$ and the gcd is $83200$. Neither gcd has a prime divisor at least 19.

The remaining tests in §11 use only Frobenius characteristic polynomials at individual good primes. All computations here and there are included in the #web(data)[arithmetic check].

#pagebreak()
= 11. The remaining residual tests

For each prime $ell$ in the second column use the indicated good reduction of norm $p$ and trace $t$. The polynomial $X^2-t X+p$ has no root modulo $ell$, and $ell!=p$, proving irreducibility.

#align(center)[#table(columns:4,align:center,inset:(x:11pt,y:4pt),stroke:0.4pt+slate,
  table.header([Curve],[$ell$],[$(p,d mod p)$],[$t$]),
  [$E$],[3, 7, 11, 67],[(13, 8)],[$-6$],
  [$E$],[13],[(19, 2)],[0],
  [$E$],[17],[(43, 25)],[4],
  [$F$],[2, 7],[(13, 8)],[1],
  [$F$],[3, 11, 67],[(17, 3)],[$-8$],
  [$F$],[5, 17],[(19, 2)],[7])]

The points in §5 give rational torsion at the three exceptional primes on the respective curves. To test lifting a stable line to a stable cyclic subgroup of order $ell^2$, use the next two reductions.

#align(center)[#table(columns:5,align:center,inset:(x:9pt,y:4pt),stroke:0.4pt+slate,
  table.header([Curve],[$ell$],[$(p,d mod p)$],[$t$],[$p+1-t$]),
  [$E$],[5],[(101, 13)],[$-18$],[120],
  [$F$],[13],[(53, 4)],[$-11$],[65])]

In both cases $p equiv 1 mod ell$ and $p+1-t$ is divisible by $ell$ just once. The only possible eigenvalue modulo $ell$ is one. Since the derivative of the polynomial there vanishes modulo $ell$, no lift is a root modulo $ell^2$. A generator of a stable cyclic subgroup would be a primitive eigenvector and hence supply a root. This proves Lemma 4. #ending

#boxnote[
  #labelt[Reproduction.] The #web("thirteen-data.log")[output] gives the individual resultants. Point counts include the point at infinity. For the resultant one computes the power sum of the two eigenvalues by the order-two recurrence. No numerical approximation to $d$ enters any of these checks.
]

#pagebreak()
= 12. Separating large primes

At a prime $ell>=5$ where the residual representation is irreducible, the individual action contains $sl_(2) (ZZ\/(ell^a))$ at each finite level. Indeed we have a transvection by §9, meaning a unit coefficient in (6). For $E$ use three. For $F$ use five, except that at $ell=5$ use the place over two, since $13$ times a power of two is prime to five. By irreducibility there is a conjugate direction independent modulo $ell$. In this basis powers give all elementary upper and lower unipotents, which generate the special linear group.

In fact the action of this special linear group can be taken separately on the factor in question, as in #web(up+"#page=9")[A universal pair, §§8–9]. We specify why the argument applies here.

+ On taking the commutator of the joint image, each such factor has full special linear projection, by perfectness. If both representations at the same $ell$ are irreducible, inertia at three supplies a transvection on $E$ fixing $F$ at $ell$. A commutator with a lift of the diagonal with entries $2,1/2$ in a basis adapted to the transvection again gives a transvection. Conjugation gives the full first special linear group fixing the second, hence the direct product in this projection.
+ All reducible residual factors and all factors at two and three are solvable. At a different prime $p>=5$ the only possible nonabelian simple composition factor is the projective special linear group over the field of $p$ elements. Their orders distinguish the primes. Thus the perfect block at $ell$ and the image on the remaining factors have no common nontrivial quotient. The joint image of the commutator group splits across this partition.

The special linear group acts transitively on primitive vectors, so §8 excludes every one of these primary parts. The only remaining primes are $2,3,5$ on $E$ and $2,3,13$ on $F$.

#pagebreak()
= 13. Removing the factors at three

We keep only the finite levels still needed for the alleged triple. The action on $E[5^a]$ has order dividing $4 dot 5^N$ for some $N$. Indeed the reduction kernel is a five-group and there is a fixed nonzero vector modulo five, so the residual order divides twenty.

#labelt[First remove three on $F$.] Inertia at five supplies a transvection on the three-primary part of $F$, fixing its other remaining levels by the Chinese remainder theorem. It acts trivially on prime-to-five torsion of $E$ by good reduction. Raise it to the power $4 dot 5^N$ to kill the action on the five-primary part of $E$. This preserves the unit coefficient at three.

Every conjugate still fixes all other modules under consideration. Irreducibility at three therefore gives two independent transvections and a separate special linear group just as in §12, without needing perfectness. This is impossible by §8 for any positive exponent.

#labelt[Then remove three on $E$.] At a place above two pass to the extension where both curves have Tate descriptions. The valuation of the parameter for $E$ is $10$ times a power of two, prime to three. Apply (6) to obtain the transvection at three. The effect at five on $E$ and at thirteen on $F$ can be killed by raising to a product of powers of those primes, since inertia acts by shears on their prime-to-two levels.

On the two-primary modules the local actions are two-groups. In fact the roots of unity form a stable line in the Tate description, so the residual action is upper triangular modulo two and the reduction kernel is a two-group. A further power of two therefore gives a separate transvection at three. Irreducibility and §8 apply again.

No assertion of independence of the two original representations at three was required. The order of these two steps allows the second action to move the already absent three-primary part on $F$.

#pagebreak()
= 14. Bounding the exceptional powers

The remaining five-primary part of $E$ admits a separate transvection from inertia at three by §9. All remaining levels are prime to three. The thirteen-primary part of $F$ admits a separate transvection from inertia at five after using the Chinese remainder theorem and raising to $4 dot 5^N$ as in §13.

In each case suppose the largest primary order is $ell^a$, $a>=2$. There must be two conjugate transvection directions with determinant nonzero modulo $ell^2$. Otherwise the span of the first modulo $ell^2$ would give a stable cyclic subgroup forbidden by Lemma 4. For a primitive vector $Z$ of that maximum order, one of the directions has $det(Z,v)$ nonzero modulo $ell^2$. Otherwise both directions would be proportional to $Z$ there. Powers of (6) move $Z$ by a vector of order at least $ell^(a-1)$. By §8 this is at most six. Thus the respective orders divide $25$ and $13$.

For the two-primary part of $F$ again use inertia at five, killing the thirteen-primary action and raising to $4 dot 5^N$ to kill the action on $E[5^a]$. The coefficient in (6) now has valuation two at levels $2^a$ with $a>=3$. Irreducibility modulo two gives two directions independent modulo two, and hence a direction with $det(Z,v)$ odd. For $a>=5$ the orbit step has order $2^(a-2)>=8$, impossible. The two-primary part on $E$ already lies in $⟨T⟩$ by §7.

We have thus reduced the search for a mixed triple to the two groups
$ H_50=⟨T⟩+E^0[25], quad K_208=F(RR)[208]. #eq(7) $
The nine points in §5 are common. A finite check in these groups will settle the question simultaneously for every allowed order.

#pagebreak()
= 15. Two division points

The #web(iv)[interval computation] for (7) uses the outward-rounded operations of #web("check-divisions.py")[the earlier division check]. All endpoints are integer multiples of $10^(-110)$. Square roots use integer floor square roots followed by a one-unit enlargement on the upper side. The input intervals have rational endpoints given by the listed centers plus and minus two units in the last listed decimal place.

In (5) take the negative ordinate branch and choose the abscissae of $Q_E,Q_F$ close to $765.538638$ and $2917.171092$ respectively. We verify
$ [5]Q_E=[8]A " on " E, quad [16]Q_F=[9]A " on " F. $
The target points have coordinates
$ (39+17d,-178-78d), quad ((149+67d)/16,(-339-149d)/8) $
by the calculation over $K$. With $a_2=c_2$, $a_4=c_1 c_3$, add points $(x,y),(u,v)$ by taking
$ t=(y-v)/(x-u) quad "or" quad t=(3x^2+2a_2 x+a_4)/(2y) $
for a double, then $X'=t^2-a_2-x-u$, $Y'=t(x-X')-y$. Double each half-index for even multiples. For odd multiples after the first, add the generator to the preceding multiple.

At the two endpoints of each interval, the difference between the computed abscissa of the indicated multiple and the target abscissa has opposite strict signs. The computed ordinate has the sign of the target throughout the interval. Positivity of the initial radicand and nonvanishing of every divisor are checked throughout. This proves the two equations by continuity.

The target orders five and thirteen imply $[25]Q_E=O$ and $[208]Q_F=O$. The first twelve and first 104 positive multiples respectively have strictly decreasing abscissae and nonzero ordinates, except for the last ordinate on $F$. Including the negatives proves the exact orders and lists both cyclic groups. The odd-order group on $E$ lies in its identity circle.

#pagebreak()
= 16. The last 8159 lines

On $E$ append the translate by $T$ of the first cyclic group. The coordinates of $T$ are $(-17-7d,0)$ in (5). To identify the nine common points use
$ A=[10]Q_E+T " on " E, quad A=[48]Q_F " on " F. $
These follow immediately from the equations in §15 and the orders in §5. Thus index $i$ in the ten-cycle has first index $10i mod 25$ with translate determined by the parity of $i$. Index $j$ in the thirteen-cycle has index $48j mod 208$.

We now have $50+208-9=249$ points. Return to the plane of (2) using §5, take one copy of each common point and use the chart
$ x=(U+13V)/(11U+7V+W), quad y=V/(11U+7V+W). $
Every denominator avoids zero and the abscissa intervals are disjoint.

At each of the $41$ points exclusive to $E$ compute the $248$ intervals of slopes to the other points. Each of the $199$ slopes to points exclusive to $F$ has an interval disjoint from all others at that center. To check this, sort by lower endpoint and maintain the maximum previous upper endpoint, both overall and among slopes to the $199$ points. For a designated slope require the lower endpoint to exceed the first maximum. For another slope require it to exceed the second.

This proves that all $41 dot 199=8159$ joining lines contain no third mark. It completes Theorem 3 and hence Theorem 1. #ending

#boxnote[
  #labelt[Reproduction.] In the directory containing the note run #lean("python3 -I check-thirteen-data.py") and #lean("python3 -I check-thirteen.py"). They use only Python’s standard library and three companion scripts. The #web("thirteen-check.log")[output] gives the finite counts. The Galois reduction from arbitrary orders to this check is a written argument.
]
