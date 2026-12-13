#set document(title:"69 points for Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[AN EXACT EXAMPLE]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let proof="SixtyNine.lean"
#let nine="Nine-points.pdf"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let ctext(x)=text(font:sans,size:9pt,weight:"bold",fill:ink,x)
#let wheel(n,shared)={
  let pt(k)={
    let t=360deg*k/n
    (99pt+84pt*calc.sin(t),98pt-84pt*calc.cos(t))
  }
  box(width:198pt,height:195pt,{
    place(top+left,dx:15pt,dy:14pt,circle(radius:84pt,stroke:0.6pt+slate))
    for k in range(1,int(n/2)){
      let (x,y)=pt(k)
      let (u,v)=pt(n - k)
      seg(x,y,u,v,c:if k in shared{col}else{if n==54{accent}else{blue}},th:if k in shared{1.25pt}else{0.6pt})
    }
    for k in range(n){
      let (x,y)=pt(k)
      let z=if k in shared{2.8pt}else{2.2pt}
      let c=if k in shared{col}else{if n==54{accent}else{blue}}
      place(top+left,dx:x - z,dy:y - z,circle(radius:z,fill:c))
    }
    place(top+left,dx:93.7pt,dy:8.7pt,circle(radius:5.3pt,stroke:1pt+ink))
  })
}
#format[69 points for Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[A finite obstruction at density two-thirds · 13 December 2026]
#v(9pt)

There exists a set of *69 real planar points* with no four on a line and exactly *3,210 rich ordered pairs*. A rich pair consists of distinct points whose line has another point of the set. Exactly *54 points* can be captured by a single nonzero polynomial of total degree at most three.

#align(center)[
  #grid(columns:(1fr,1fr),gutter:6pt,
    [#wheel(54,range(0,54,step:6)) \ #ctext[26 pairs on the first cubic]],
    [#wheel(24,(0,2,6,8,10,14,16,18,22)) \ #ctext[11 pairs on the second cubic]])
]
#block(inset:(x:7pt))[
  #set text(size:10.4pt,fill:muted,font:sans)
  #set par(justify:false,leading:0.62em)
  The same point is circled at the top of both cyclic orders. Each chord joins two others that complete a triple with this point. Red marks belong to both groups. Four pairs occur twice, leaving 33 different lines through the point. These are incidence diagrams, with positions given by group labels.
]

#boxnote[
  #labelt[A finite loss.] At density $2/3$, the limiting fraction predicts $69(1+1/sqrt(3))/2$, just over 54. The guarantee with that exact fraction fails. This is compatible with #web(green)[Green’s problem], which asks for some positive fraction.
]

The entire example is checked in #web(proof)[Lean]. The proof uses integer arithmetic and a norm estimate for algebraic integers. No qualitative solution of the open problem is needed.

#pagebreak()
= 1. Why the number 54 matters

For $delta>1/2$ write $delta=x^2+(1-x)^2$ with $x>1/2$. Suppose a fixed upper bound on the number of collinear points is given. The leading fraction of the points forced onto one cubic by $delta n^2$ rich ordered pairs is $x$, asymptotically. This is a consequence of the qualitative capture theorem and the partition argument of #web(nt+"#page=48")[Thrubwell, §14]. See also #web(nine)[Nine shared points, §§5–6].

The finite question is whether one can guarantee $x n$ exactly. The examples of #web(nt+"#page=53")[Thrubwell, Appendix A.4] require an additive loss at rich-pair densities up to one-half. Here the density is higher.

#thm[
  #labelt[Theorem.] At $delta=2/3$ and line cap three the proposed exact guarantee fails for $n=69$. More precisely
  $ 3210 > (2/3) 69^2 = 3174, quad
    54 < (69+23sqrt(3))/2 . $
  The first integer is the actual rich-pair count. The second is the maximum over all cubic curves, including reducible curves and polynomials of lower degree.
]
#mapref("Orchard69.sixty_nine   ·   Orchard69.finite_loss")

We present the finite verification here. For arbitrarily large examples and a sharp lower limit for the additive error, see #web(nine)[the companion paper]. Its construction uses a coprimality criterion which does not apply to the particular group orders 54 and 24. The direct calculation in this note accounts for the extra incidences that could otherwise arise.

#pagebreak()
= 2. Two cyclic orders

The #web("69-points.json")[data] use integer labels $0,...,68$ in increasing order of the sum of the two affine coordinates. Here are two cyclic orders on subsets of those labels. The first entry in either list is at position zero.

#block(fill:soft,inset:10pt,[
  #set text(font:"DejaVu Sans Mono",size:9.6pt)
  #set par(justify:false,leading:0.6em)
  #labelt[54 marks] \
  32  36  40  48  50  52  55  56  58  59  62  63  64  67  68   0   2   3 \
   6  16  28  34  38  42  44  46  47  45  43  41  39  37  35  33  31  29 \
  27  25  23  21  19  17  15  13  11  10  12  14  18  20  22  24  26  30
  #v(7pt)
  #labelt[24 marks] \
  32   5  18   7   9   8  15   4  27  66  39  53 \
  49  51  44  54   6  57  64  61  60  65  55   1
])

For either list, take all triples at three different positions summing to zero modulo the length. The union of these two collections gives exactly the collinear triples. The test in §9 verifies this description independently of any assertion about the group law on a cubic.

A list of size $m$ divisible by three gives $(m^2-3m+6)/6$ unordered triples. Indeed it gives $m^2$ ordered zero sums before the three pair equalities are removed. Each equality occurs $m$ times. Any two equalities force all entries equal, with three possibilities. Thus the lists give 460 and 85 unordered triples. They have 10 in common, leaving 535 different triples.

Any pair belongs to at most one triple, including pairs of shared points. Thus there are $6 dot 535 = 3210$ rich ordered pairs. Lean checks the rich-pair count and the line cap directly through the geometry of the slope lists.

#pagebreak()
= 3. Recovering the coordinates

The exact input is the table of 69 triples of linear forms in §11 of #web(proof)[the Lean file]. Here is how to read it. Use the three real algebraic integers $a,b,w$ specified by
$ a^3-3a=1, quad b^3-3b=a, $
$ w^4+(2a^2-4a-4)w^3+(6a^2-9a-12)w^2 $
$ quad +(48-12a^2)w+102+12a-33a^2=0, $
with approximate values $1.87938524$, $1.98647672$ and $-1.03338200$, respectively.

More precisely, put $Q=2^8192$. The three integers in §7 of the file, denoted here by $A,B,W$, specify intervals
$ abs(Q a-A)<=1, quad abs(Q b-B)<=2, quad abs(Q w-W)<=512. $
The intermediate value theorem gives roots in those intervals, successively. For the last polynomial, at either endpoint it suffices to substitute the two endpoints for $a^2$ and $a$ independently and check the signs at all corners. This is valid since the $a$ interval is positive and the expression is affine in these two inputs.

A pair $(z,i)$ in any coordinate list means $z$ times the monomial indexed by $i$. Use the indexing
$ i=3j+k, quad a^k t_j, quad 0<=k<=2, $
$ (t_0,t_1,t_2,t_3,t_4,t_5)=(1,b,b^2,w,w^2,w^3). $
Sum each of the three lists, giving $U,V,L$. The affine mark is $(U/L,V/L)$. All the denominators are positive.
#mapref("Orchard69.get_roots   ·   Orchard69.basis_valid   ·   Orchard69.sites")

#pagebreak()
= 4. Where the table comes from

The two projective equations are
$ X^3-9X Y^2-c(X^2+3Y^2)Z+4/3(c-1)Z^3=0 $
for $c=1$ and $c=(7-a^2)/3$, with $(X,Y,Z)=(L-2U,U,V)$. This is the pencil in #web(nine)[Nine shared points, §17], after rescaling the second projective coordinate.

To generate the first 54 marks, start with $C_0=2$, $C_1=b$ and $C_(j+1)=b C_j-C_(j-1)$, with $C_(-j)=C_j$. These are twice the cosines at multiples of $pi/27$. Take $0<=j<54$. Use $[0:1:0]$ for $j=27$, and elsewhere
$ X=3(2+C_j), quad Y=C_(j-18)-C_(j+18), quad Z=X(C_j-1). $
The nine points with $j equiv 3 mod 6$ are shared.

For the other 15, one can start with the following three affine points in the chart $Z=1$ and use the symmetries
$ (X,Y) |-> ((-X-3Y)/2,(X-Y)/2), quad (X,Y) |-> (X,-Y). $
The first point is $[(-2a^2+2a+6)/3:0:1]$. For the next point take $X=w/3$ and choose the negative $Y$ on the second cubic. For the last take the residual intersection of its line to the shared point
$ [(a^2-2a-2)/3:(2-a^2)/3:1] $
with that cubic. The three orbits add 3, 6 and 6 marks.

This describes the discovery of the table. The proof checks its entries directly. The second cubic is used in the separate incidence audit, while the Lean proof needs only the first one.

#pagebreak()
= 5. A gap around zero

The numbers $a,b,w$ generate a number field of degree at most $3 dot 3 dot 4=36$ over the rationals. Each root satisfies a monic polynomial over the algebraic integers generated in previous steps, so every integer expression in the table is integral.

All conjugates of $a,b,w$ have absolute values at most $4,4,2048$, respectively. For instance, for $abs(a)<=4$ and $abs(w)>2048$ the leading term $w^4$ exceeds in modulus the sum of the moduli of the other terms, by bounding their four coefficients by 52, 144, 240 and 678.

#boxnote[
  #labelt[Separation.] If an algebraic integer $z$ in this field has every conjugate of absolute value at most $H>=1$, then
  $ z!=0 quad ==> quad 1<=abs(z) H^35 . $
  Indeed the absolute value of the field norm of a nonzero algebraic integer is at least one.
]

The Lean proof invokes Mathlib’s bound using the house, the maximum absolute value over complex embeddings. Thus one fixed dyadic precision suffices for every determinant in the calculation. This avoids separate minimal-polynomial calculations for tens of thousands of expressions.

The actual test in Lean uses
$ H=2^220, quad Q=2^8192, quad 2 H^36 < Q. $
The certified expressions are linear, quadratic or cubic in the homogeneous coordinates. Their sizes include the cost of all coefficients and of error propagation.
#mapref("Orchard69.Height.gap   ·   Orchard69.number_bounds   ·   Orchard69.budget_room")

#pagebreak()
= 6. The integer test

For a real quantity $z$ record an integer $m$, a level $d>=0$ and a bound $B$ such that $z$ is integral with all conjugates bounded by $B$, and
$ abs(Q^(d+1) z-m)<=Q^d B. $
The initial level is zero. At a fixed level addition and subtraction add bounds. Scaling by an integer scales the bound by its absolute value.

Multiplication of two records at levels $d,e$ uses the product of the recorded integers, level $d+e+1$ and bound $3 B C$ for input bounds $B,C$. To see this, write $m n$ as the product of the exact scaled inputs plus the two linear errors and their product. Each of these three errors is at most $Q^(d+e+1) B C$ in absolute value. A level-one record can be returned to level zero by integer division by $Q$, increasing its bound by one.

This gives all eighteen entries of the monomial list a common bound $2^48$. In each input coordinate the sum of absolute coefficients is at most $2^16$. Thus $2^64$ is enough for each coordinate, and the final signs can be checked with $B=H$.

#thm[
  When $abs(m)>Q^d H$, the sign of $z$ is the sign of $m$. Otherwise $Q abs(z)<=2H$, so $z=0$ by §5.
]
#mapref("Orchard69.Est.eq_zero   ·   Orchard69.det_valid   ·   Orchard69.curve_valid")

Each call to the decision procedure here is evaluated by Lean’s kernel. The theorem does not depend on floating-point computation or compiled native evaluation.

#pagebreak()
= 7. A short proof that no fourth point occurs

Write $P_i=(x_i,y_i)$ and $v_i=x_i+y_i$. The tests verify $v_0<dots<v_(68)$, so all denominators below are nonzero. For each fixed $i$ define
$ s_(i j)=(y_j-y_i)/(v_j-v_i), quad j!=i. $
Two of these numbers are equal if and only if the corresponding two points are collinear with $P_i$. Subtracting them gives a homogeneous determinant divided by the product of the three positive chart denominators and two signed differences of $v$ values. Thus its sign follows from the integer calculation of §6.

For each $i$, the certificate gives an ordered list of blocks $(j,k)$. A repeated index means a singleton. Check the following facts.

+ Every index is in range and differs from the pivot $i$.
+ Slopes agree inside each two-entry block.
+ The first entries of consecutive blocks have strictly increasing slopes.
+ Counting a singleton once and every other block twice gives 68.

No two blocks share an index since their slopes differ. Consequently all other points occur exactly once in this list. Every line through the pivot contains at most two of them. The number of rich ordered pairs starting at this pivot is twice the number of nonsingleton blocks. Summation gives 3,210.

#mapref("Orchard69.correct_chain   ·   Orchard69.Diagram.at_most_three")
#mapref("Orchard69.Diagram.rich_total   ·   Orchard69.exact_rows")

This use of the slope order avoids a full search over quadruples of marks. Once the list is given, only linearly many comparisons per pivot are needed.

#pagebreak()
= 8. Why no cubic captures 55 points

In the chosen affine chart the 54-point cubic is the graph
$ y=G(x)/S(x), quad S(x)=1-4x+7x^2, quad G(x)=1-6x+3x^2+10x^3. $
Here $S(x)>0$ for every real $x$. Substitution of $(X,Y,Z)=(1-2x,x,y)$ into the first projective equation gives exactly $G(x)-S(x)y=0$. The integer tests show that 54 of the 69 points satisfy it.

If a nonzero polynomial $p$ of total degree at most three vanishes at 55 of the points, then at least $55+54-69=40$ are on the graph as well. They have distinct first coordinates. Consider
$ h(t)=S(t)^3 p(t,G(t)/S(t)). $
This is a polynomial of degree at most nine. It has at least forty roots, so it vanishes identically.

For completeness the remaining algebra can be done without a general intersection theorem. Write $p$ in the basis
$ 1,x,y,x^2,x y,y^2,x^3,x^2 y,x y^2,y^3. $
The nine equations $h(t)=0$ for $t=-4,-3,...,4$ imply that the coefficient vector is proportional to
$ (1,-6,-1,3,4,0,10,-7,0,0). $
The linear deductions are included in the Lean proof. Thus $p$ is a nonzero multiple of the graph equation. It can cover only the same 54 points, a contradiction.

#mapref("Orchard69.cross_zero   ·   Orchard69.cubic_rigidity")
#mapref("Orchard69.Diagram.trace_count   ·   Orchard69.Diagram.trace_maximal")

#pagebreak()
= 9. Two checks of the example

#labelt[Lean.] The #web(proof)[primary file] imports Mathlib and the original statement module from Formal Conjectures. The final statement uses Green’s predicates for the line cap, the rich-pair count and containment in a cubic. Its proof is independent of every open proposition in that module.

The #web("verify-example.py")[replay script] checks the digest and project pin, compiles the file in a fresh directory, checks the axiom lists of twenty declarations and replays the module using Lean’s kernel. The #web("example-audit.log")[audit log] includes the final statements and their dependencies. The only axioms used are the standard three allowed in the project.

#labelt[Direct enumeration.] A separate #web("check-points.py")[Python program] reads only the root intervals and coordinate table from the Lean file. It bounds coordinates by dyadic intervals at 160 bits, checks the two cubic memberships and tests all $binom(69,3)=52394$ determinants. For every interval containing zero, it reduces the polynomial exactly using the three monic equations in §3.

This second calculation uses neither the separation estimate nor the lists of ordered slopes. It finds *535 zeros* and *51,859 nonzero determinants*. No unordered pair occurs twice in the zero list. All entries coincide with the two cyclic rules of §2. The #web("point-check.log")[enumeration log] records the totals.

#boxnote[
  #labelt[Reproduction.] From this directory use Python 3.10 or later. Give the first script the path to a built checkout on the project pin.
  #v(5pt)
  #lean("python3 -I verify-example.py /path/to/formal-conjectures") \
  #lean("python3 -I check-points.py")
]
The optional argument to the second script is a destination for the incidence data and rounded coordinates. The supplied #web("69-points.json")[data file] uses the same indices as §2. Its coordinates are for display. The defining integer expressions are in the primary file.
