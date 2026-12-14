#set document(title:"Twelve points on a cubic",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[CUBIC SUPPORT]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let chk="check-ternary.py"
#format[Twelve points on a cubic]
#v(6pt)
#text(fill:muted,size:11pt)[Signed vectors and the inverse orchard problem · 14 December 2026]
#v(9pt)

#web(green)[Green's Problem 69] concerns sets of $n$ real points with a fixed line cap and quadratically many pairs whose line contains another mark. How many such ordered pairs are possible if we allow just twelve marks on each cubic, however large $n$ becomes?

#boxnote[
  #labelt[With no four collinear,] we obtain integer planar sets with at most twelve on any cubic and more than $n^1.84046$ rich ordered pairs for every sufficiently large $n$.
]

The sets come from one weight in the signed ternary cube. For the entire projective cube in dimension $d-1>=3$, we get exact counts
$ n=(3^d-1)/2, quad R=(7^d-3 dot 3^d+2)/2 $
and an exact maximum of twelve on a cubic. Here lines with four marks occur. In both results we allow reducible cubics and polynomials of lower degree.

The geometric step is a projection lemma that also applies to sets without any underlying grid. We give a written proof throughout. The #web(chk)[integer calculation] checks the exponent, the small plane used in the proof and several counts. These results have not been formalized in Lean.

#pagebreak()
= 1. Projecting finite sets

Work over the reals. Rank refers to the dimension of a vector span in homogeneous coordinates. Thus lines have rank two and planes rank three. A flat of a set consists of *all* its points in a given projective subspace. We take the subspace spanned by the flat when referring to its rank.

A set in the projective plane is on a cubic if a nonzero homogeneous polynomial of degree three vanishes throughout it. On choosing an affine chart this is precisely the condition of lying on a nonzero polynomial of total degree at most three. We use the analogous convention for conics.

#lemma(1,"Choice of map",[
For a finite set $X$ in real projective space one can choose a linear map to three homogeneous coordinates which preserves distinctness and the collinearity or noncollinearity of every triple, and has the following property.

If the image of $T subset.eq X$ lies on a cubic, its images under *all* linear maps to three coordinates lie on cubics, with zero images ignored. The same holds for conics.
])

#labelt[Proof.] For each subset use the evaluation matrix of the ten degree-three monomials, and likewise the six degree-two monomials. Each maximal square minor is a polynomial in the entries of the map. Choose the map outside the zero sets of every such minor that is not identically zero. Include minors for distinctness and noncollinearity, and choose a last coordinate nonzero at all marks. The forbidden union is finite and proper. A zero vector contributes a zero row. #ending

We call such a map generic for the set. Rational maps suffice since the allowed choices contain a real open set. For rational input we can therefore clear denominators after dehomogenizing, giving integer planar points by a common dilation.

#pagebreak()
= 2. A test for affine conics

#lemma(2,"Affine images",[
Suppose a finite real affine set $U$ has at most $k$ points on each line, $k>=3$, and every affine map into the plane sends it into a conic. If $|U|>2k$, then $U$ lies in an affine plane on an irreducible conic and no three of its points are collinear.
])

#labelt[Proof.] Three collinear points would force a line component in a generic image. Noncollinearity of triples is preserved there, so all remaining points would be collinear, giving at most $2k$ in total. The planar conclusion follows at once in affine dimension two. Suppose the dimension is higher.

There is an affine plane $A$ containing exactly three points. Indeed, project from one mark to the space of directions. The images of all others are distinct and noncollinear as a set. An ordinary line in that space gives the desired plane.

For completeness, the ordinary line theorem here follows by projecting a finite noncollinear set generically to the real plane. Minimize positive distance from a point to a determined line. If that line has three marks, two are on the same closed side of the perpendicular foot along it. The distance from the nearer of these two to the line from the farther one to the original point is strictly smaller, by comparing the two bases in the triangle area formula.

== Collapsing a plane
Use as first affine coordinate a functional vanishing on $A$ and nonzero on the other marks. Use a generic second coordinate. The three marks force a line component. If two remaining points have different first coordinates, these two and any third remaining point can be made noncollinear. Indeed the affine functionals on three noncollinear points realize arbitrary values. This would contradict the other line component.

#pagebreak()
= 3. Parallel planes and cubics

Consequently every functional vanishing on $A$ is constant on the remaining points, first for generic choices and hence for all. The remaining set $B$ lies in a plane parallel to $A$ and has at least four points.

Choose $u,v$ in $B$ so that two of the other points of $B$ determine a line not parallel to $u v$. If $|B|>=5$ any pair works. For four points, at least one of the three pairings has this property. In fact, if two pairings give parallel lines the four points form a parallelogram and the diagonals intersect.

The plane through $u,v$ and one of the three original marks meets each parallel plane in a line parallel to $u v$. It contains exactly two marks in $B$ and at most two in $A$. Use it in the collapse argument on the preceding page. The two chosen remaining points of $B$ can have different first coordinates and there is a third remaining point in $A$. This is a contradiction. #ending

#lemma(3,"Complement of a flat",[
Let $T$ have line cap $k>=3$ and have a generic image on a cubic. For a proper flat $F$ of $T$ with at least four points, either $|T without F|<=2k$ or $T without F$ lies in a plane on an irreducible conic.
])

#labelt[Proof.] Choose a homogeneous coordinate $ell$ vanishing on $F$ and nonzero elsewhere on $T$. Normalize all remaining vectors to $ell=1$. With two generic other coordinates the four marks on $ell=0$ force a line component by Lemma 1. The normalized remainder therefore maps to a conic. The minors for this assertion vanish identically, giving the hypothesis of Lemma 2 for every affine map on $ell=1$. #ending

#pagebreak()
= 4. A general restriction

#theorem(4,"A plane or small rank",[
Let $T$ have a generic image on a cubic and at most $k>=3$ on each line. If $|T|>max(12,2k+3)$, then either
+ some plane contains all but at most $2k$ marks, or
+ $T$ has rank four with no four coplanar.
])

#labelt[Proof.] If four are coplanar, Lemma 3 proves the first assertion by taking all marks of that plane. Otherwise suppose the rank is at least five. No three are collinear. Each proper flat containing four points has at most six outside it by Lemma 3 with $k=3$, since a plane has at most three marks.

Fix a plane $P$ through three marks. Partition the others according to the rank-four space they span with $P$. There are at least two classes. Each class has at least $|T|-9>=4$ members. There cannot be three classes since two would give more than six points outside the third space.

Choose two marks from $P$ and one from each of the two classes. Their span $Q$ has rank four and misses the third mark of $P$. Indeed the two representatives are independent modulo the vector space of $P$. The space $Q$ meets each of the two original spaces in a plane, which already contains three of the chosen marks. Thus $Q$ contains exactly four marks, leaving at least nine outside. This is impossible. #ending

== A refinement
When the complement in Lemma 3 has more than $2k$ points, its conic projects to an irreducible conic with at least seven marks. A cubic through them contains it by Bézout's theorem. For generic maps each outside point misses this conic, since its image can vary freely with the map on the plane fixed. All marks outside that plane are therefore collinear.

#pagebreak()
= 5. Thirteen directions in a plane

Write $T_d$ for nonzero signed ternary vectors in $RR^d$, modulo simultaneous change of sign. Here the allowed entries are $0,1,-1$. A rank-$r$ flat injects into $T_r$ by retaining $r$ independent coordinate functions on the span. This identification preserves all incidences within the flat. In particular every line has at most four marks.

#lemma(5,"The small plane",[
Any seven marks of $T_3$ contain four on a line or at least two distinct real three-point lines.
])

#labelt[Proof.] Assume no four are collinear. Reduction modulo three identifies the thirteen marks with the projective plane over $FF_3$. Nine of its lines, given by a zero coordinate or two coordinates equal up to sign, are real four-point lines. The other four lines have normals with all entries nonzero. Each contains three real collinear marks of weight two and one exceptional mark of weight three, where weight counts nonzero entries. The four exceptional marks are distinct.

Write $t_i$ for the number of modular lines containing $i$ selected points. Counting incidences and pairs gives
$ t_1=3t_3+8t_4-14. $
A full modular line contributes a real triple, so assume $t_4<=1$.

If $t_4=0$ then $t_3>=5$. Failure of the lemma requires all four exceptional marks to occur in triples that are collinear only modulo three. But then each of the other three selected marks completes a real triple with two weight-three marks, using an equality of two coordinates up to sign. No two such triples can share a line.

If $t_4=1$ then $t_3>=2$. Normalize the full modular line to $x+y+z=0$, with exceptional mark $(1,1,1)$. If no further real triple occurs, two more exceptional marks are selected. Each may be written with one different sign from $(1,1,1)$. Their difference gives one of the selected weight-two marks on the full line, another real triple. #ending

#pagebreak()
= 6. The maximum is twelve

#theorem(6,"Cubic support",[
For every $d>=4$, the largest number of marks on a cubic in a generic image of $T_d$ is exactly twelve.
])

#labelt[Proof.] Suppose a subset $T$ of size at least thirteen maps to a cubic. If it contains a four-point line, the rest map to a conic. Three of the rest collinear would leave at most four more on the other line. If there are no three collinear, Lemma 2 forces the rest into a plane, using an affine chart and Lemma 1. This contradicts Lemma 5.

Thus there are no four collinear. The set cannot itself be planar since it would contain all of $T_3$ in independent coordinates.

Suppose first there is a three-point line $L$. Partition the other points by the plane they span with $L$. Lemma 3 shows that each plane leaves at most six outside. Indeed, a larger complement would lie on a conic without collinear triples, impossible by Lemma 5. Each class therefore has at least four points. There must be exactly two classes since any two contribute at least eight points.

In the first plane there is another three-point line by Lemma 5. Join that line to one mark from the second class to make a new plane. It meets either of the original planes in a line, so contains between four and six marks. This leaves at least seven outside, a contradiction.

Finally suppose there are no three collinear. No plane contains four since a plane then has at most six by Lemma 5 and its complement at most six. Theorem 4 forces rank four. Two independent coordinates $f,g$ on this span give four proper planes
$ f=0, quad g=0, quad f=g, quad f=-g $
covering all marks, each with at most three. This proves the bound.

For equality use the lines spanned by $(e_1,e_2)$, $(e_3,e_4)$ and $(e_1+e_3,e_2+e_4)$. Their four-point sets are disjoint. #ending

#pagebreak()
= 7. The rich pairs

Take two nonproportional signed vectors $x,y$. The nonzero rows of the two-column matrix they form have up to sign the types
$ A=(1,0), quad B=(0,1), quad C=(1,1), quad D=(1,-1). $
The line contains a further mark precisely when some $alpha x+beta y$ is ternary with both coefficients nonzero.

*Two types.* Any two types are independent, so prescribing either of the two row values freely in the alphabet gives a four-point line. Equivalently these lines consist of $u,v,u+v,u-v$ for signed vectors $u,v$ of disjoint nonempty support.

*Three or four types.* If $C,D$ and at least one of $A,B$ are present, no further mark is possible. For instance $alpha=plus.minus 1$ and $alpha plus.minus beta$ both in the alphabet would force $beta=0$. With $A,B$ and just one of $C,D$ we get exactly one further mark from a sum or difference.

There are $7^d-3 dot 3^d+2$ ordered signed independent pairs whose sum is ternary, removing the three cases $x=0$, $y=0$, $x=-y$. The same count holds for differences. Their overlap consists of disjoint supports. The only omitted rich pairs have types $C,D$ alone, hence equal support with two different relative signs. These are as numerous as the overlap by the bijection $(u,v) mapsto (u+v,u-v)$.

After dividing by four for signs, and by eight for the ordered disjoint-support representations of a four-point line, respectively, we get
$ R=(7^d-3 dot 3^d+2)/2, quad t_4=(5^d-2 dot 3^d+1)/8 . $
For instance at $d=4$ the forty marks give 1,080 rich ordered pairs from 64 three-point and 58 four-point lines.

#pagebreak()
= 8. Removing the four-point lines

Restrict $T_d$ to weight $w$, even and positive, with $3w<=2d$. Four-point lines have weights $a,b,a+b,a+b$ for positive $a,b$, so contribute no triples. Each remaining rich pair has a unique choice of sign of $y$ for a fixed representative $x$ such that $x+y$ is a mark of the same weight. The overlap of supports must have size $w/2$, and the signs there must be opposite. Thus the number of marks $n$ and rich neighbors per mark $D$ are
$ n=binom(d,w)2^(w-1), quad D=binom(w,w/2)binom(d-w,w/2)2^(w/2) . $

#theorem(7,"No four collinear",[
For every sufficiently large $N$ there are $N$ integer planar points with no four on a line, with at most twelve on any cubic, and with more than $N^1.84046$ rich ordered pairs.
])

#labelt[Proof.] Set $d=14j,w=6j$. Stirling's formula gives
$ log n=j log A+O(log j), quad log D=j log B+O(log j), \
  A=7^14/(2^10 3^6), quad B=2^33/(3^3 5^5). $
The inequality $B^50000>A^42023$ follows by integer multiplication. Hence $1+(log B)/(log A)>1.84046$.

Use the largest $j$ for which $n<=N$. Successive $n$ have bounded ratio by the binomial formula, so $n D>N^1.84046$ eventually. Use Theorem 6 and add rational points successively in general position. More explicitly, avoid every existing determined line. For each old subset allowing some nonzero cubic, avoid the zero set of one such cubic. Each new mark on a cubic consumes an independent condition, so a subset with new marks has size at most nine if the old conditions were independent. In general see the next page. #ending

#pagebreak()
= 9. Padding and checks

For clarity, let $E$ be the original finite point set and $M$ its largest cubic size. Assume the ten cubic monomials have rank ten on $E$. Each old subset $S$ of rank $r<=9$ can be enlarged by $9-r$ old points, keeping it on some cubic, by extending a row basis of its evaluation matrix. Thus
$ |S|+9-r<=M . $
At each addition described in Section 8, take the old subsets to be subsets of *all* points chosen so far, including previous additions. For any final subset on a cubic with original part $S$, the new rows have successively raised the rank by one. There are at most $9-r$ of them. This proves that the maximum does not increase. In Theorem 7 full rank follows from $n>12$. A final common dilation makes all coordinates integral.

== Reproducibility

The #web(chk)[accompanying calculation] uses the three-dimensional sign alphabet, ordinary integer cross products and an exact power comparison. It is a check on the small counts and exponents. The bounds for arbitrary dimension follow from the written arguments. In particular no tests on random projections enter the proof.

The construction gives a lower bound for a finite extremal question. It leaves open here whether one can get a number of rich pairs of order $N^(2-o(1))$ with the same absolute cap of twelve on cubic support. A companion note uses spherical layers to reach that growth rate with a slowly increasing cap.
