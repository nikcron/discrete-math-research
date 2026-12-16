#set document(title:"Finite examples with many rich pairs and small cubic supports",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[FINITE ORCHARDS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let chk="verify-orchards.py"
#let cpp="orchards.cpp"
#let data="orchards.json"
#let allc="largest-cubics.json"
#let records="orchard-check.log"
#let paper69="Sixty-nine.pdf"
#format[Finite examples with many rich \ pairs and small cubic supports]
#v(6pt)
#text(fill:muted,size:11pt)[A catalogue for Green 69 · December 2026]
#v(9pt)

#boxnote[
Sixty-nine integer planar points determine 3,294 rich ordered pairs. No line contains more than four points. A largest cubic contains just thirteen. Up to proportionality there are exactly thirty-five such cubics, all smooth. Twenty-five have connected real projective locus and ten have two real components.
]

Lean verifies the size, line cap, pair count and the bounds $13<=M<=30$ on the largest support. The exact maximum and classification use a separate finite computation. We give the coordinates, integer equations and an independent procedure to check them.

The example differs from the #web(paper69)[earlier one] of the same size, with 3,210 rich ordered pairs, no four collinear and fifty-four on a cubic. Both illustrate just how far one size can be from eventual behavior. Neither contradicts the asymptotic statement of #web(green)[Green's Problem 69].

A smaller configuration has fifteen integer marks, no four collinear, 162 rich ordered pairs and largest cubic size ten. Its maximum is also verified in Lean by a four-row linear certificate. Sections 3 and 4 explain the formal bounds for the two configurations.

#pagebreak()
= 1. Counting lines and polynomials

For a finite real point set write $n$ for its size, $k$ for the largest number on a line and $t_j$ for the number of lines containing exactly $j>=2$ marks. We count ordered pairs whose line contains another mark. For $k<=4$ the number is
$ R=n(n-1)-2t_2=6t_3+12t_4. $
Write $M$ for the maximum number on a nonzero polynomial of total degree at most three. In homogeneous coordinates use the ten entries of
$ V(X,Y,Z)=(X^3,Y^3,Z^3,X^2Y,X^2Z,X Y^2,Y^2 Z,X Z^2,Y Z^2,X Y Z). $
Thus any nonzero vector perpendicular to the corresponding rows gives a cubic. We include reducible cubics, and homogenize polynomials of lower degree. The counts and $M$ are invariant under a common projectivity followed by the choice of a chart avoiding all the marks.

== Examples at fixed size
The following rows illustrate different tradeoffs. All are attained by integer planar sets. Each maximum refers to the displayed configuration, with no assertion of optimality over configurations.
#align(center)[
#table(columns:7,align:right,stroke:none,inset:(x:7pt,y:3pt),
table.hline(),
[$n$],[$k$],[$t_2$],[$t_3$],[$t_4$],[$R$],[$M$],table.hline(),
[15],[3],[24],[27],[0],[162],[10],
[15],[3],[21],[28],[0],[168],[11],
[17],[4],[37],[29],[2],[198],[10],
[60],[4],[531],[277],[68],[2478],[13],
[60],[4],[507],[283],[69],[2526],[14],
[69],[4],[699],[379],[85],[3294],[13],
[73],[4],[810],[392],[107],[3636],[14],
[80],[4],[1057],[471],[115],[4206],[13],
[83],[4],[1231],[408],[158],[4344],[14],table.hline())
]
For example, at $n=69$ the density $R/n^2$ is greater than $17/25$ while $M/n<1/5$. At $n=80$ the density exceeds $13/20$ and $M/n<1/6$. At $n=83$ the density exceeds $5/8$ and $M/n<17/100$.

#pagebreak()
= 2. The sixty-nine points

Here are the homogeneous triples for the opening example, in the order used in the #web(data)[data file]. Signs and individual nonzero scales are immaterial.
#align(center)[
#set text(size:12.4pt)
#table(columns:5,align:center,stroke:none,inset:(x:5pt,y:3.2pt),
[$(5,-2,-3)$],[$(4,-4,1)$],[$(5,3,-2)$],[$(3,2,1)$],[$(3,-1,1)$],
[$(2,3,0)$],[$(4,-5,-3)$],[$(1,-4,-4)$],[$(0,1,4)$],[$(2,0,-1)$],
[$(6,-3,-2)$],[$(3,0,-1)$],[$(1,1,4)$],[$(5,-2,2)$],[$(6,5,-1)$],
[$(1,2,-4)$],[$(0,1,-2)$],[$(4,1,2)$],[$(1,-6,0)$],[$(2,-2,-3)$],
[$(1,4,-3)$],[$(3,4,-3)$],[$(3,4,2)$],[$(5,-3,-2)$],[$(3,0,-2)$],
[$(5,0,-2)$],[$(2,4,-3)$],[$(3,-4,1)$],[$(2,1,-3)$],[$(5,1,2)$],
[$(7,-1,-1)$],[$(1,2,1)$],[$(2,-3,0)$],[$(6,2,-1)$],[$(7,1,-5)$],
[$(8,2,-1)$],[$(3,1,-3)$],[$(0,5,1)$],[$(4,-2,-3)$],[$(4,-3,-2)$],
[$(7,-3,-2)$],[$(5,6,-2)$],[$(1,-4,1)$],[$(3,-2,-3)$],[$(0,2,1)$],
[$(2,-5,-3)$],[$(7,2,-1)$],[$(4,3,-2)$],[$(1,5,1)$],[$(1,3,0)$],
[$(2,-4,1)$],[$(2,-1,-4)$],[$(4,1,-3)$],[$(3,5,1)$],[$(3,1,2)$],
[$(4,4,-3)$],[$(4,-1,1)$],[$(2,5,1)$],[$(1,-1,-4)$],[$(3,6,-2)$],
[$(3,-5,-3)$],[$(6,-1,-1)$],[$(1,-1,1)$],[$(1,1,-3)$],[$(6,3,-2)$],
[$(1,-2,-2)$],[$(2,3,-1)$],[$(3,3,-2)$],[$(4,7,2)$],
)
]

Take the affine coordinates
$ x=(720720 X)/(Y-3 Z), quad y=(720720 Z)/(Y-3 Z). $
Each denominator is nonzero and divides 720720. One maximizing cubic has the following coefficient vector in the order of Section 1.
$ (-35,-648,-71,75,-45,434,758,-57,135,102) $
It vanishes exactly at the following thirteen indices, starting with index zero.
$ 0,4,8,17,28,31,34,36,43,46,51,58,63. $
Each of the 699 ordinary lines gives one unordered pair. Together with 379 triples and 85 quadruples this accounts for all $2346$ unordered pairs. The counts come from primitive integer cross products, with the first nonzero coordinate positive.

#pagebreak()
= 3. Fifteen marks and four checks

The fifteen marks in the first row of the table are
$ (3,-12),(-9,-24),(3,12),(1,6),(11,16), \
  (21,-24),(9,-6),(9,24),(-1,4),(0,0), \
  (6,6),(9,9),(3,18),(-15,0),(-21,24). $
One polynomial through ten of them is
$ -474 x+204 y-28 x^2+156 x y-53 y^2-2x^3-5x y^2+2y^3 . $
Here we can exclude every larger support with very little data. Let $A$ be the fifteen-by-ten matrix of evaluations of the affine monomials of degree at most three. It has full column rank, as certified by an inverse up to nonzero diagonal factors on the first ten rows.

#boxnote[
Use a four-by-fifteen integer matrix $H$ with $H A=0$ and all $binom(15,4)=1365$ four-column minors nonzero. Any nonzero evaluation vector has at least five nonzero coordinates. Otherwise its support lies in four columns of $H$, giving a nontrivial dependence of those columns.
]

The #web("FifteenData.lean")[data module] gives the matrices, transposing the check matrix for convenient indexing. The #web("GaleFour.lean")[general lemma] and #web("Fifteen.lean")[application] verify this argument over the reals in Lean, including the reduction of an arbitrary cubic to ten coefficients, the attaining equation and the incidence counts.

The separate finite enumeration gives 95 maximizing cubics up to scaling, every one irreducible. This last assertion is computational.

#pagebreak()
= 4. A certificate in degree ten

Consider the 69 affine marks of Section 2. Let $A$ be the integer evaluation matrix of the 66 monomials of total degree at most ten. Work first modulo 41. Matrices $B,H$ with 66 and three rows respectively satisfy
$ B A=I, quad H A=0 . $
We split 68 of the evaluation indices into seventeen disjoint groups of four. Any three columns of $H$ in one group are independent. Let $J$ be any such triple of indices and $E_J$ the three corresponding columns of the identity matrix of size 69.

The square matrix $[A quad E_J]$ is invertible modulo 41. Indeed, apply $H$ to a relation among the columns to kill the first part and force the last three coefficients to vanish. Applying $B$ then kills the remaining coefficients. Its integer determinant is nonzero, proving invertibility over the reals as well.

#theorem(1,"A smaller calculation",[
No cubic contains 31 of these marks.
])

#labelt[Proof.] Suppose a nonzero polynomial $p$ of total degree at most three vanishes on 31 chosen marks. Some group of four meets those marks in at most one place, since $2 dot 17 > 31$. Choose $J$ in the other places of that group. The number of indices outside both sets is $69-31-3=35$.

There is a nonzero polynomial $q$ of degree at most seven through these 35 marks since the polynomial space has dimension 36. Now $p q$ is nonzero of degree at most ten and its evaluation vector vanishes outside $J$. This contradicts invertibility of $[A quad E_J]$. #ending

The #web("OrchardProof.lean")[Lean proof] uses the #web("OrchardData.lean")[integer coordinates], #web("OrchardPlane.lean")[incidence checks], #web("OrchardMatrix.lean")[matrices], #web("ThreeChecks.lean")[determinant transfer] and #web("Interpolation.lean")[dimension calculation]. The last adapts work by #web("https://github.com/lefttosolve2/open-math-agents/pull/286368")[\@CongressionalInsights]. See the #web("../verification/orchards.log")[kernel report].

For speed, #web("PackedDot.lean")[a dot product] uses base $2^23$. The two lists of 69 residues in $[0,40]$ are stored in opposite orders. In their product, the digit of index 68 is the dot product, as $69^2 dot 40^2<2^23$ rules out carries.

#mapref("SmallOrchard.Sixty.sixty_nine   ·   13 ≤ M ≤ 30")

#pagebreak()
= 5. A finite cover of real solutions

We now determine every maximizing cubic. Use homogeneous integer triples and the ten columns of Section 1. In what follows $L$ is the proposed maximum, for which a nonzero attaining equation is supplied. For each configuration $10<=L<n$.

Any set of marks lying on a real cubic has evaluation rank at most nine. All its ten-by-ten minors vanish as integers. Therefore it lies on a cubic over $FF_p$ after reduction, for $p=1000003$. This reasoning also applies to irrational cubic coefficients. All nonzero residues are invertible, which the program checks directly.

#boxnote[
It suffices to list subsets containing every possible finite-field support of size at least $L$. In all the supplied cases the listed sets have exactly $L$ entries. Exact elimination over the rationals then decides whether each set is a real support.
]

The input to the enumeration is a list of ten-dimensional rows $v_i$. A support is the set of row indices lying in a hyperplane through zero. We use the word for the points *on* a cubic, reversing the convention for the nonzero entries of a codeword.

== Two reductions
+ A small family of blocks of indices guarantees that any $L$-set meets some block in at least eight indices. For $L>=13$ we use blocks of about half the set.
+ After quotienting by the span of eight independent rows, counting the points of all hyperplanes through those rows becomes a count of directions in a two-dimensional vector space.

The first reduction concerns indices. The second concerns rank. Eight selected indices need not give eight independent rows, so there is also a step for lower rank in Section 7.

#pagebreak()
= 6. The block cover

For $L>=15$ take the even and odd indices. For $L=14$ and $L=13$ use the low two and three bits respectively, viewed as colors in $FF_2^s$. For every nonzero linear functional on these bits take both level sets as blocks. This gives six and fourteen blocks respectively. At smaller sizes we simply take one full block.

#lemma(2,"Eight indices",[
A set of at least $L$ indices contains at least eight in one of the indicated blocks.
])

#labelt[Proof.] Reduce to exactly $L$ indices. The assertion for $L>=15$ follows by pigeonholing. In the two remaining cases let $c_x$ count the selected indices of color $x$. Put
$ b_y=sum_x (-1)^(x dot y) c_x . $
The zero coefficient is $L$. If no block has eight marks, each nonzero coefficient vanishes at $L=14$ and has absolute value one at $L=13$. Orthogonality gives
$ 2^s sum_x c_x^2=sum_y b_y^2 . $
Indeed the contributions with unequal colors cancel in pairs when summing over $y$.

At $L=14$ we would have $sum c_x^2=49$ for four integers with sum fourteen. Their smallest sum of squares is fifty, attained by $3,3,4,4$. At $L=13$ we would have $sum c_x^2=(169+7)/8=22$. The smallest possibility for eight integers of sum thirteen is 23, attained with five twos and three ones. Both minima follow by balancing any pair differing by at least two. #ending

The use of several balanced cuts at these two thresholds avoids having to test all independent seven-tuples in a half against every possible eighth row.

#pagebreak()
= 7. Pencils of hyperplanes

For each block enumerate independent lists of rows from it in increasing index order. Maintain the images of *all* rows in the quotient by the chosen span. An additional independent row is a nonzero image $z$. Choose a coordinate $c$ with $z_c!=0$. Subtract $(v_c/z_c)z$ from each current $v$ and drop coordinate $c$. This is an exact quotient operation with kernel the line of $z$.

At rank eight, a hyperplane through the span is specified by one direction in the two-dimensional quotient. All zero rows belong to every such hyperplane. Group the remaining rows by $y/x$, using a separate value at $x=0$. Record every group which together with the zero rows has at least $L$ members. If all rows are zero, record the entire set.

== The lower-rank step
If the current span already contains eight indices of the block before rank eight, stop extending *within* the block. Record the entire set of zero rows if large enough. Enumerate arbitrary independent extensions using the full list of marks, again in increasing order for these additional choices. Record the zero rows at each smaller rank if large enough, and apply the direction count on reaching rank eight.

#lemma(3,"Completeness",[
Every finite-field support with at least $L$ members is contained in some recorded set.
])

#labelt[Proof.] Fix such a support and its block from Lemma 2. Follow an increasing basis of the support rows inside the block. The search either reaches rank eight or has already captured the required eight block indices in its span. In the latter case continue with a basis extension inside the entire support. If that stops at smaller rank the zero rows include the support. Otherwise a single direction with the zero rows covers it, or there are only zero rows. #ending

#pagebreak()
= 8. Exact recovery and factorization

If the enumerated sets all have size $L$, no real support can be larger. Use fraction-free elimination on each candidate. Rank ten discards it. Rank nine gives a primitive integral vector of coefficients, unique up to sign. A smaller rank is impossible here. If the nullspace has dimension at least two we could prescribe one more zero at any remaining mark.

We normalize each coefficient list by taking its first nonzero entry positive. Substitution back into all rows checks that the zeros are precisely the specified indices. Duplicate lists cannot occur for distinct supports.

#lemma(4,"A test for a line factor",[
At a proper maximum, a reducible homogeneous cubic must have a real line factor containing two of the supporting marks.
])

#labelt[Proof.] A real factorization in degree three has a real linear factor. Write the other factor as a conic, allowing it to be reducible. If at most one mark of the support lies off the conic, replace the line by one through that mark and a mark outside the support. When no mark lies off the conic use any line through a new mark. This contradicts maximality. #ending

For each pair of distinct rows of projective *coordinates* $p,q$ in the support, test the polynomial at $p+q$ and $p-q$. Together with $p,q$ these are four distinct projective points of the line. Four zeros force the binary cubic restriction to vanish identically, giving a real line factor. Lemma 4 proves the converse for the search over all pairs.

This test includes the possibility of a line at infinity. In particular any maximizing equation classed as irreducible remains a cubic of degree three after passing to an affine chart.

#pagebreak()
= 9. What the enumeration found

For $n=69$ the fourteen blocks lead to $294337760$ rank-eight direction counts, with multiplicity. The union contains exactly 35 candidate supports of size thirteen and none larger. The 35 rational tests all succeed and the line-factor test is negative in every case.

A second example with 68 marks has the same maximum, 3,210 rich ordered pairs and 32 maximizing cubics, all irreducible. It is the subset obtained by removing the last mark $(4,7,2)$. The larger example with 73 points gives 3,636 rich ordered pairs at maximum fourteen.

At sizes 78, 79 and 80 we achieve maximum thirteen with 4,002, 4,104 and 4,206 rich ordered pairs respectively. All the maximizing curves are smooth. At size 80 the 21 maximizing cubics include 18 with one real component and three with two.

== Two results for sixty points
Sixty marks admitting 2,478 rich ordered pairs have maximum thirteen. Here there are exactly 22 maximizing cubics. Every one is irreducible. Their equations are recorded separately as an additional comparison in the #web(data)[data file].

Another sixty marks with more than seventy percent of $60^2$ rich ordered pairs have maximum fourteen. The increase to 2,526 pairs comes with just one maximizing cubic, again irreducible.

== Comparison with the asymptotic question
For line cap four and density $17/25$, the 73-point example requires any threshold for an eventual guarantee strictly greater than fourteen to exceed 73. In particular any eventual guarantee of $ceil(4n/5-1/2)-2$ needs a threshold larger than 73. The lower bound on such a threshold makes no assumption that this particular eventual formula holds. For the proposed asymptotic results see #web("Residues.pdf")[_The rounding error in every residue class_].

#pagebreak()
= 10. Smoothness by projection

Here and below we study the *real projective locus*. An affine chart can cut a component in several places. The #web("check-cubic-types.py")[short check] reads the maximizing equations, verifies their hashes and supports, and tests for a line factor as above. For each of the remaining equations $F$ we can choose a supporting mark $p$ with nonzero gradient. We describe how we check smoothness even over $CC$.

Take a basis $u,v,p$. Write $d$ for a nonzero vector in the plane spanned by $u,v$ and expand
$ F(d+t p)=A(d)t^2+B(d)t+C(d). $
The coefficients have degrees one, two and three respectively. The leading coefficient is the differential of $F$ at $p$ on $d$, so $A$ is a nonzero linear form. The binary quartic
$ D(d)=B(d)^2-4 A(d) C(d) $
controls the projection of the cubic from $p$. We use integer arithmetic throughout. Evaluation at $t=0,1,-1$ gives all three coefficients.

#lemma(5,"Quartic test",[
If $D$ has four simple projective roots over $CC$, then $F$ is smooth.
])

#labelt[Proof.] A singular point other than $p$ has a representative $d+t p$ with $d$ in some local direction chart $d=d_0+x d_1$. Put $h(x,t)=F(d+t p)$. At this point $h,h_x,h_t$ all vanish. The identity
$ D(d)=h_t^2-4 A(d) h $
gives a repeated root on differentiating in $x$. This is impossible. #ending

Choose $u$ so $D(u)!=0$, trying the first five shifts $u_0+j v$ from the original basis. All tests succeed. Then $f(x)=D(x u+v)$ has degree four. We recover it by interpolation at $0,1,-1,2$ and the leading coefficient, checking also at $3$.

#pagebreak()
= 11. Counting the components

Write $a$ for the leading coefficient of $f$. The discriminant $Delta$ is the Sylvester determinant of $f,f'$ divided by $a$. The check uses integer elimination with exact divisions. It also compares with the expanded expression. In the coefficient order $f=a x^4+b x^3+c x^2+d x+e$, put
$ I=12a e-3b d+c^2, quad J=72a c e+9b c d-27a d^2-27b^2 e-2c^3. $
Then $27 Delta=4I^3-J^2$. Every tested discriminant is nonzero. Its sign is negative for two real roots and positive for zero or four, by the product of squared root differences. Each conjugate pair contributes one negative factor and the other nonreal differences pair off.

#theorem(6,"Real components",[
For the irreducible maximizing cubics in the catalogue the number of real projective components is one at $Delta<0$ and two at $Delta>0$.
])

#labelt[Proof.] Each real projective direction $[d]$ gives a line through $p$. After removal of one copy of $p$ the residual points $[r d+t p]$ on it are given by
$ A(d)t^2+B(d)t r+C(d)r^2=0. $
This quadratic never vanishes identically since the line is not a component. Every point other than $p$ occurs once, and $p$ occurs just at the tangent direction $A=0$. Thus the compact space of residual points with their directions maps homeomorphically onto the cubic, by a continuous bijection.

Use unit representatives $d$ on the direction circle, identifying opposite representatives. For $D>0$ the two roots can be labelled continuously by the sign of $2 A t/r + B$, using $-B-2 C r/t$ near $r=0$. The formulas agree where both apply, square to $D$, and keep their values under $(d,t) mapsto (-d,-t)$. At a simple zero of $D$ the two choices meet. There are no real choices for $D<0$.

Thus a closed positive arc between two zeros gives one circle. Two or four simple real zeros give one or two such arcs. With no zeros the quartic is positive at the tangent direction, and the two choices give disjoint copies of the full projective direction circle. #ending

#pagebreak()
= 12. Reproduction

The #web(data)[coordinate data] give $n,k,R,M$, the input points, a maximizing coefficient vector and the counts $t_2,t_3,t_4$. The #web(allc)[complete equations] use the same order of records and monomials. Each entry consists of $n,k,R,M$ and the sorted list of all maximizing coefficient vectors.

From the directory containing the paper, with Python 3.10 or later and a C++17 compiler, run
#block(fill:soft,inset:9pt,width:100%,[
#lean("python3 -I verify-orchards.py --size 15") \
#lean("python3 -I verify-orchards.py --size 69 --equations") \
#lean("python3 -I verify-orchards.py --all") \
#lean("python3 -I check-cubic-types.py")
])

The #web(chk)[driver] first checks distinctness, the full line distribution and the attaining equation for every record. It compiles the #web(cpp)[finite-field counter] in temporary storage and uses it for the selected sizes. The complete enumeration takes substantial time. The final command runs quickly using the saved equations and compares with the counts and hashes in the report. The #web(records)[report] gives each rank-eight count and the SHA-256 digest of the normalized list of all maximizing cubics. The digest is taken on compact JSON with no trailing newline.

The enumerator uses signed 64-bit arithmetic for products. The largest initial product before reduction is at most $(p-1)^3<10^18+10^14$, below the signed limit. The quotient steps use nonnegative residues and products of at most two residues, adding $p^2$ before subtraction. The largest block has at most 128 rows by the explicit input check. Coordinate arithmetic, recovery and substitution in Python use unbounded integers.

The #web("exchange.cpp")[optional search code] tries one-point exchanges in a box of primitive integer triples. Its score is $R/6$. For a legal addition this increases by one per line through the new mark already containing two or three marks. The computations certify the displayed configurations. We did not search exhaustively over configurations.

#let dataTable(a,body)={
  align(center)[
    #set text(size:12.1pt)
    #table(columns:11,align:right,stroke:none,inset:(x:7.6pt,y:5.3pt),
      fill:(x,y)=>if y==0 {soft} else if calc.rem(y,2)==0 {rgb("f5f8f8")},
      table.hline(stroke:accent+0.9pt),
      [$n$],[$k$],[$t_2$],[$t_3$],[$t_4$],[$R$],[$M$],[$c$],[$l$],[$u$],[$v$],
      table.hline(stroke:slate+0.5pt),
      ..body,table.hline(stroke:accent+0.9pt))
  ]
  text(font:sans,size:9pt,fill:muted)[Rows #a–#(a+18) of 57. See the #web(allc)[equations] and #web("cubic-types.log")[component counts] in the same order.]
}

#pagebreak()
= Catalogue 1 · 14 to 19 marks

The last four columns give the number $c$ of maximizing cubics, the number $l$ with a line factor, and the numbers $u,v$ of smooth cubics with one and two real projective components respectively. Thus $c=l+u+v$.

#dataTable(1,(
  [14],[4],[13],[16],[5],[156],[11],[5],[4],[0],[1],
  [14],[4],[10],[17],[5],[162],[12],[1],[0],[0],[1],
  [15],[3],[24],[27],[0],[162],[10],[95],[0],[33],[62],
  [15],[3],[21],[28],[0],[168],[11],[18],[0],[5],[13],
  [15],[4],[21],[18],[5],[168],[10],[109],[70],[18],[21],
  [15],[4],[18],[13],[8],[174],[11],[4],[3],[0],[1],
  [15],[4],[12],[13],[9],[186],[12],[2],[1],[0],[1],
  [16],[4],[27],[19],[6],[186],[10],[234],[157],[39],[38],
  [16],[4],[21],[23],[5],[198],[11],[12],[5],[1],[6],
  [16],[4],[18],[20],[7],[204],[12],[2],[2],[0],[0],
  [17],[3],[34],[34],[0],[204],[11],[12],[0],[5],[7],
  [17],[3],[28],[36],[0],[216],[12],[4],[0],[4],[0],
  [17],[4],[37],[29],[2],[198],[10],[204],[77],[63],[64],
  [17],[4],[19],[31],[4],[234],[12],[5],[0],[4],[1],
  [18],[4],[27],[26],[8],[252],[11],[47],[22],[11],[14],
  [18],[4],[24],[33],[5],[258],[12],[7],[1],[4],[2],
  [18],[4],[21],[28],[8],[264],[13],[1],[0],[1],[0],
  [19],[4],[42],[29],[7],[258],[11],[39],[26],[7],[6],
  [19],[4],[27],[28],[10],[288],[12],[6],[1],[3],[2],
))

At $n=15$, the set with 162 rich ordered pairs has 95 maximizing cubics, all smooth. At $n=16$, the first example instead has 157 maximizing cubics with line factors and 77 smooth ones.

#pagebreak()
= Catalogue 2 · 19 to 64 marks

The last four columns give the number $c$ of maximizing cubics, the number $l$ with a line factor, and the numbers $u,v$ of smooth cubics with one and two real projective components respectively. Thus $c=l+u+v$.

#dataTable(20,(
  [19],[4],[21],[30],[10],[300],[13],[1],[0],[1],[0],
  [20],[4],[49],[25],[11],[282],[12],[8],[6],[1],[1],
  [21],[4],[57],[25],[13],[306],[12],[12],[7],[2],[3],
  [22],[4],[66],[31],[12],[330],[12],[23],[22],[0],[1],
  [24],[4],[45],[37],[20],[462],[14],[1],[0],[0],[1],
  [28],[4],[72],[58],[22],[612],[14],[1],[0],[1],[0],
  [32],[4],[118],[76],[25],[756],[15],[1],[0],[1],[0],
  [36],[4],[180],[78],[36],[900],[14],[2],[0],[0],[2],
  [40],[4],[231],[111],[36],[1098],[14],[3],[0],[3],[0],
  [44],[4],[286],[130],[45],[1320],[14],[2],[0],[1],[1],
  [48],[4],[303],[167],[54],[1650],[14],[1],[0],[1],[0],
  [50],[4],[361],[228],[30],[1728],[13],[7],[0],[4],[3],
  [52],[4],[393],[185],[63],[1866],[14],[2],[0],[2],[0],
  [54],[4],[423],[232],[52],[2016],[13],[8],[0],[8],[0],
  [56],[4],[433],[235],[67],[2214],[14],[4],[0],[4],[0],
  [60],[4],[531],[277],[68],[2478],[13],[22],[0],[15],[7],
  [60],[4],[507],[283],[69],[2526],[14],[1],[0],[1],[0],
  [62],[4],[556],[309],[68],[2670],[14],[6],[0],[4],[2],
  [64],[4],[585],[311],[83],[2862],[14],[1],[0],[1],[0],
))

The two sets with $n=60$ illustrate the difference between attaining a maximum on many different cubics and having just one maximizing equation. The latter set has the higher rich-pair count.

#pagebreak()
= Catalogue 3 · 65 to 83 marks

The last four columns give the number $c$ of maximizing cubics, the number $l$ with a line factor, and the numbers $u,v$ of smooth cubics with one and two real projective components respectively. Thus $c=l+u+v$.

#dataTable(39,(
  [65],[4],[610],[328],[81],[2940],[14],[1],[0],[0],[1],
  [66],[4],[633],[330],[87],[3024],[14],[2],[0],[1],[1],
  [67],[4],[660],[333],[92],[3102],[14],[3],[0],[2],[1],
  [68],[4],[673],[373],[81],[3210],[13],[32],[0],[24],[8],
  [69],[4],[699],[379],[85],[3294],[13],[35],[0],[25],[10],
  [70],[4],[723],[388],[88],[3384],[14],[1],[0],[1],[0],
  [71],[4],[748],[377],[101],[3474],[15],[1],[0],[1],[0],
  [72],[4],[777],[389],[102],[3558],[14],[1],[0],[1],[0],
  [73],[4],[810],[392],[107],[3636],[14],[1],[0],[1],[0],
  [74],[4],[844],[393],[113],[3714],[14],[2],[0],[1],[1],
  [75],[4],[864],[413],[112],[3822],[15],[1],[0],[1],[0],
  [76],[4],[900],[414],[118],[3900],[15],[1],[0],[1],[0],
  [77],[4],[961],[401],[127],[3930],[14],[2],[0],[1],[1],
  [78],[4],[1002],[449],[109],[4002],[13],[18],[0],[16],[2],
  [79],[4],[1029],[460],[112],[4104],[13],[21],[0],[18],[3],
  [80],[4],[1057],[471],[115],[4206],[13],[21],[0],[18],[3],
  [81],[4],[1146],[428],[135],[4188],[14],[3],[0],[2],[1],
  [82],[4],[1197],[428],[140],[4248],[14],[3],[0],[2],[1],
  [83],[4],[1231],[408],[158],[4344],[14],[3],[0],[3],[0],
))

The 57 entries together give 1,065 maximizing equations counted separately per configuration. Of these, 404 have line factors and 661 are smooth. Across all blocks there were 7,106,270,326 rank-eight direction counts, with multiplicity.
