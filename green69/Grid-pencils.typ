#set document(title:"Two cubic groups of prescribed sizes",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[NINE BASE POINTS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let gao="https://link.springer.com/article/10.1007/s00222-026-01443-3"
#let eper="https://math.bme.hu/~eperm/ellipticfibration.pdf#page=19"
#let hain="https://sites.math.duke.edu/~hain/teaching/mth790/hain_final_rev_2021.pdf#page=5"
#let nine="Nine-points.pdf"
#let sl=math.op("SL")
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Two cubic groups of prescribed sizes]
#v(6pt)
#text(fill:muted,size:11pt)[A construction for Green 69 · 13 December 2026]
#v(10pt)

Finite subgroups on real plane cubics furnish sets with nearly every pair on a line containing a third point. Two groups let us tune the density of these pairs. The two cubics can share at most nine points. Can we attain nine while specifying *both* group orders?

#boxnote[
  #labelt[Yes, for all sufficiently large orders.] Given arbitrary large integers $m,l$ there are distinct smooth real plane cubics and cyclic subgroups of their real identity components, of orders $m,l$, with exactly nine common points. Their union has exactly twelve lines of four points and no line with more.
]

The construction has three steps.

+ On each curve take the nine sums $i A+j C$, $i,j in {-1,0,1}$. A projective normalization leaves just two parameters.
+ Vary the two curves. An exact Taylor calculation and the implicit function theorem show that four normalized group coordinates can be prescribed in an open box. This gives both group orders, and already suffices with a line cap of six.
+ Apply #web(gao)[Gao and Habegger’s relative Manin–Mumford theorem] to the family, and compute the monodromy in a cubic pencil. This excludes every unintended mixed collinearity for suitable choices.

No qualitative inverse theorem for the orchard problem is used. This is a written proof with a separate reproducible rational calculation.

#pagebreak()
= 1. The finite statement

Work in the real projective plane and choose a real flex on each smooth cubic as origin. Use the usual group law, so that three points counted with multiplicity on a line sum to zero. See #web(gt)[Green and Tao, §2]. For a finite set $P$ let $R(P)$ count ordered pairs of distinct points whose line has a third point of $P$. Let $T(P)$ count all ordered triples of distinct collinear points.

#theorem(1,"Prescribed sizes",[
  For all sufficiently large integers $m,l$, there are two distinct smooth plane cubics $E,F$ with cyclic subgroups $H,K$ of their real identity components of orders $m,l$, respectively, sharing exactly nine points. Put
  $ P=H ∪ K, quad n=m+l-9, quad
    c=2 gcd(m,3)+2 gcd(l,3). $
  There are exactly twelve lines with four marks of $P$, and none with more. Furthermore
  $ R(P)=m^2+l^2-3n-75+c, #eq(1) $
  $ T(P)=m^2+l^2-3n+69+c. #eq(2) $
  The largest number of marks on the zero set of a nonzero polynomial of degree at most three is $max(m,l)$ in any common affine chart.
])

Here the lower threshold on each of $m,l$ is absolute. There is no condition on their common divisor, residue classes or relative sizes.

The order restrictions of the earlier #web(nine+"#page=17")[construction using one acnodal cubic] arose in excluding every four-point line. That construction remains useful when the line cap in #web(green)[Green’s problem] is three. Here the incidence pattern forces four-point lines, and the freedom in the two orders will let us work at every large $n$.

#pagebreak()
= 2. A grid in an elliptic group

Let $E$ be a smooth plane cubic with flex $O$. Take two points $A,C$ and consider
$ S={i A+j C : i,j in {-1,0,1}}. $
Assume these nine points are distinct and in the open sets specified below. Negation acts by a projectivity, with a fixed line and the isolated fixed point $O$. Indeed the Weierstrass embedding has this property, and the plane embedding is the complete linear system of $3O$. On the complement of the fixed line, take $O$ as the affine origin. Negation acts by central inversion.

Suppose $A,C$ are in this chart and linearly independent. Apply the unique linear change taking them to $(1,0),(0,1)$, respectively. If the remaining points are finite then
$ A+C=(b,-1-b), quad A-C=(d,1+d). #eq(3) $
Indeed $A+C$ lies on the line through $-A,-C$, and $A-C$ on that through $-A,C$. These constraints are group sums, while the displayed coordinates are in the affine plane.

The pair $(b,d)$ determines the positions of all nine points. Call it the shape. In arbitrary affine coordinates $v$ with the normalization of negation just described, it is
$ (b,d)=( (det(v(A+C),v(C)))/(det(v(A),v(C))),
          (det(v(A-C),v(C)))/(det(v(A),v(C))) ). #eq(4) $

If two curves give the same shape, put both in the normalized coordinates. The nine points now coincide. Provided the cubics are different, Bézout shows these are all their intersections and the intersections are transverse.

We will see that the two group coordinates on each curve can be prescribed locally, even while the shapes are kept equal.

#pagebreak()
= 3. A circle through a degeneration

Use the real family
$ E_lambda : quad X^3-3X Y^2-(X^2+Y^2)Z+lambda Z^3=0 . #eq(5) $
The point $O=[0:1:0]$ has tangent $3X+Z=0$, on which the left side becomes $(4-27lambda)X^3$. For $lambda$ close to zero this is a flex. The only possible singular parameters are $0,4/27$. The first two partial derivatives exclude $Z=0$ at a singularity. For $Z=1$ they give either $Y=0$ and $X=0,2/3$, or $X=-1/3$ and $Y^2=1/3$. The third partial gives the asserted parameters. At zero there is an isolated real node $[0:0:1]$.

Write
$ P_(lambda) (u)=[-sin u:cos u:Z_(lambda) (u)], quad
  Z_(lambda) (u)=sin(3u)+lambda Z_(lambda) (u)^3, #eq(6) $
taking the analytic branch near $sin(3u)$ for all real $u$, by compactness and the implicit function theorem. It changes sign when $u$ is increased by $pi$, so the point has period $pi$. For small nonzero $lambda$, (6) parametrizes the entire identity component. Indeed the pair $[X:Y]$ is already an injective local parameter on this circle. Its image is both open and closed in that component and contains the origin. Negation is the reflection of $Y$, equivalent to $u |-> -u$, since the two points lie on one line through $O$.

In the chart $Y!=0$ use
$ v=(X/Y,Z/Y). $
The flex is the affine origin and group negation is central inversion, as required in §2. The parameter $u$ is uniform for the group law at the nodal limit, but changes for smooth members. The change to second order will be needed.

#pagebreak()
= 4. The uniform angle

A nonzero invariant differential on (5), evaluated along (6), is
$ (X dif Y-Y dif X)/(X^2+Y^2-3lambda Z^2)
  = (dif u)/(1-3lambda Z_(lambda) (u)^2). #eq(7) $
Indeed the denominator on the left is the negative $Z$-partial of the cubic. Cyclically permuting the variables gives the same differential on the curve by Euler’s identity and the vanishing of the differential of the defining equation. This shows regularity using the nonvanishing gradient. Translation preserves holomorphic differentials on an elliptic curve, for instance by #web(hain)[complex uniformization].

Integrate the right side from zero to $u$ and multiply by a constant to give integral $pi$ over a period. Denote the resulting angle by $a$. It identifies the identity component as a group with $RR\/(pi ZZ)$, since translation preserves the differential. It continues analytically to $lambda=0$ by (6)–(7).

Put $s=sin(3u)$. The expansions before normalization are
$ Z_(lambda) (u)=s+lambda s^3+3lambda^2 s^5+O(lambda^3), $
$ 1/(1-3lambda Z_(lambda) (u)^2)=1+3lambda s^2+15lambda^2 s^4+O(lambda^3). $
The mean of the last expression is $1+3lambda/2+45lambda^2/8+O(lambda^3)$. Dividing by the mean and integrating gives
$ a=u-lambda/4 sin(6u)
  +lambda^(2) (-7/8 sin(6u)+5/32 sin(12u))+O(lambda^3). $
Inverting this relation,
$ u=a+lambda/4 sin(6a)
  +lambda^(2) (7/8 sin(6a)+1/32 sin(12a))+O(lambda^3). #eq(8) $

All expansions are analytic near the inputs used below. In particular derivatives in the angular variables may be taken coefficient by coefficient.

#pagebreak()
= 5. The shape map

Use angles $a,c$ for $A,C$ and put $z=(x,y)=(tan a,tan c)$. Denote by $v_(lambda) (a)$ the vector of §3 evaluated at $u$ from (8). Let
$ F_(lambda) (z)=(b,d) $
be the shape from (4) computed using $v_(lambda) (a)$, $v_(lambda) (c)$ and $v_(lambda) (a plus.minus c)$. Use the analytic continuation at zero. Our base input is
$ z_0=(1/2,1/3). $
We have $a+c=pi/4$ and $tan(a-c)=1/7$. The four positive angles are distinct and in $(0,pi/2)$. At zero the determinant of the two normalizing vectors is $-1/15$, so all these operations are defined in a neighborhood.

Write
$ F_(lambda) (z)=F_(0) (z)+lambda V(z)+lambda^2 W(z)+O(lambda^3), $
and abbreviate the values at $z_0$ by $F_0,V,W$. Denote the two by two Jacobian matrices at $z_0$ of the first two coefficient functions by $Q,R$, respectively.

#lemma(2,"Two independent directions",[
  The following exact rational values hold.
  $ det Q=-20736/6125, quad
    det(V,2W-R Q^(-1)V)=-106748928/341796875 . #eq(9) $
])

Although the group coordinates involve elliptic integrals, all Taylor coefficients in this lemma are rational. The second determinant measures how the direction of change in shape varies when we move to another member with the same shape. A nonzero value is what allows us to choose the two pairs of angles independently.

We give calculation details next so that (9) is reproducible without elliptic function software.

#pagebreak()
= 6. Computing the determinants

For any of $t=tan a,tan c,tan(a plus.minus c)$ put
$ r=3t-t^3, quad h=1-3t^2, quad
  S=(2r h)/(1+t^2)^3, quad K=(h^2-r^2)/(1+t^2)^3. $
Then $S,K$ are sine and cosine of six times the angle. Work modulo $lambda^3$. By (8) and the tangent addition law,
$ D=lambda S/4+lambda^(2) (7S/8+S K/16), quad
  T=(t+D)/(1-t D). $
The first vector coordinate is $-T$. For the second start with
$ H_0=(3T-T^3)/(1+T^2), quad
  H_(i+1)=H_0+lambda (H_i^3)/(1+T^2). $
The answer is $H_2$, by (6) divided by $cos u$. Insert these vectors in (4), using $tan(a plus.minus c)=(x plus.minus y)/(1 minus.plus x y)$.

The resulting values at $z_0$ are as follows. The two columns of either derivative are obtained by adding a formal $e$ with $e^2=0$ to $x$ and $y$ in turn and reading the coefficient of $e$.
$ (F_0,V,W)=mat(8,144/25,16848/625; -8/35,432/21875,1382832/13671875), $
$ Q=mat(-192/5,324/5;1536/1225,-2484/1225), quad
  R=mat(-1344/125,8424/125;60864/765625,55512/765625). $
In particular $Q^(-1)V=(957/250,884/375)^t$. Taking determinants gives (9). #ending

The accompanying #web("check-grid.py")[calculation] implements precisely these steps in $QQ[lambda,e]\/(lambda^3,e^2)$. It uses only Python’s standard library. See the #web("grid-check.log")[exact output].

#pagebreak()
= 7. Prescribing all four angles

For small $mu$, solve
$ F_(mu) (z'(mu))=F_(0) (z_0), quad z'(0)=z_0. $
This is possible since $Q$ is invertible. Differentiating gives
$ z'(mu)=z_0-mu Q^(-1)V+O(mu^2). $
The prime in $z'$ labels the second input. Evaluate the *partial* derivative in the curve parameter at this moving input. By §5,
$ (partial_mu F_(mu)) (z'(mu))
   =V+mu(2W-R Q^(-1)V)+O(mu^2). $
Thus for sufficiently small nonzero $mu$, this vector and $V$ are independent by (9).

In the equation
$ F_(lambda) (z)=F_(mu) (z') #eq(10) $
the derivative in $(lambda,mu)$ is therefore invertible at the solution just obtained. We may first move off the singular curve by fixing $mu$ and $z=z_0$, taking $lambda$ small and nonzero and adjusting $z'$ by the implicit function theorem. Indeed the derivative of $F_(mu)$ in its input is close to $Q$. The independence persists.

The normalized cubics at the resulting solution are distinct. The inputs $z,z'$ are unequal since $Q^(-1)V!=0$ and we made the second perturbation sufficiently small. If the cubics agreed, the normalized points $O,A,C$ on them would be identical. Their two uniform group angles would agree up to a common sign, since these are the only continuous automorphisms of the circle group. Our angles are close to the same positive base angles and the inputs differ. This is impossible.

We can now solve (10) for $(lambda,mu)$ for every $(z,z')$ in a neighborhood. In particular there is a product of four open intervals of angles in which all choices give two distinct smooth cubics sharing the marked grid.

#pagebreak()
= 8. The algebraic pencil

We describe the parameters of the normalized grid over $CC$. Denote the two affine coordinates by $U,V$. For a fixed general shape $(b,d)$ the cubics have equations
$ h U(U^2-1)+k V(V^2-1)+a U^2 V+c U V^2=0. #eq(11) $
Indeed the equation is odd under central inversion, since its linear part at $O$ is nonzero and the polynomial is irreducible. It vanishes at $(1,0),(0,1)$, giving the displayed form. Requiring it to contain the two points in (3) determines $a,c$ linearly in $h,k$. Both points have nonzero coordinates and their directions from $O$ are distinct. These open conditions hold at the shape $(8,-8/35)$ in §6.

The parameter $t=[h:k]$ runs over a projective line, with singular members removed. Every smooth member has flex $O$, since on its tangent the homogeneous cubic term gives triple contact. The lines through $O$ show that negation is central inversion, so (3) holds in the group of every member. Two distinct members, one smooth, have no common component. Thus the pencil has exactly the nine simple base points $S$ whenever it has a smooth member and these points are distinct.

Write $B$ for the smooth irreducible four-dimensional parameter space of shapes and two distinct smooth members $t,t'$ after all these open conditions. It is an open subset of $bb(A)^2 times bb(P)^1 times bb(P)^1$. Let $E,F$ denote the two elliptic curves over $B$, and use $A,C$ for the sections of $E$ and $A',C'$ for their counterparts on $F$.

#boxnote[
  #labelt[Passage back to the real problem.] The map of §7 from the four angles to $B(RR)$ is continuous and injective on a sufficiently small box. Indeed the two normalized curves with the prescribed $O,A,C$ determine their angles up to signs, which have been fixed locally. Invariance of domain makes the image open. Hence any nonempty Zariski open condition on $B$ may be imposed after shrinking to a suitable subbox.
]

#pagebreak()
= 9. Generic curves and a nodal member

We give details about the single-curve family of triples $(b,d,t)$. It describes the general complex elliptic curve with origin and two marked points. To see this, embed the curve by the complete linear system of three times the origin. Negation acts linearly in the chart of §2. Normalizing the two marked points as there gives (11), and the normalized parameters are unique. Conversely (11) supplies all the data. The open conditions are nonempty by §7.

The pencil of a general shape has a simple irreducible nodal member. At the shape in §6 the member from (5) at zero is irreducible, since the coefficients of its linear polynomial in $Z$ are coprime. It has one ordinary node off the nine base points. The group relations used for (3) hold by continuity. Any independent pencil member misses the node, since it already meets that irreducible cubic at nine other points.

Thus the derivative of the pencil equation in $t$ is nonzero at the node in local coordinates. The two by two Hessian at the node is invertible. Applying the implicit function theorem to the equation and its two first spatial derivatives shows that the simple nodal member persists under perturbation of shape. The property is constructible, by the algebraic incidence conditions, so it holds on a nonempty Zariski open subset. Here one may exclude reducible members, worse singularities and any additional singular point in specifying the one member.

In particular the $j$-invariant is nonconstant in $t$, having a pole at the simple nodal fiber. Equivalently a simple nodal fiber has infinite local monodromy, as used in §11, whereas an isotrivial elliptic family has finite monodromy. It follows that the $j$-invariants of $E,F$ are algebraically independent over $CC$ at the generic point of $B$, since the two pencil parameters vary independently.

Consequently over the algebraic closure of the function field the two curves are nonisogenous, each with endomorphism ring $ZZ$. Indeed a fixed degree of isogeny gives only finitely many quotient curves for a fixed source, and complex multiplication gives a constant $j$-invariant.

#pagebreak()
= 10. Continuing the division points

For an integer $N>=2$ put $D=(ZZ\/(N ZZ))^2$. On one smooth member consider its $N$-torsion and the two sets of solutions
$ [N]P=A, quad [N]Q=C. $
Choose oriented lattice coordinates and one starting solution for each equation. Continuation along loops in the family permutes these data. Its possible actions form a subgroup of
$ (D times D) ⋊ sl_(2) (ZZ\/(N ZZ)). #eq(12) $
The linear part acts simultaneously on both copies of $D$. The two translations record the two independent choices of lifts.

#lemma(3,"Monodromy",[
  For a general fixed shape the action obtained by varying $t$ alone over its punctured projective line is the full group (12).
])

First allow all three parameters. Use the analytic uniformization of a marked elliptic curve by a lattice $ZZ+ZZ tau$ for $"Im" tau>0$ with two marked lifts $a,c in CC$. See #web(hain)[Hain, _Lectures on moduli spaces of elliptic curves_]. The data of §9 give normalized parameters as holomorphic maps on the open set where the normalization is defined, for instance using the Weierstrass functions for the plane embedding.

The inverse image of any further nonempty Zariski open restriction on the parameters remains path connected. We have removed only a proper complex analytic set from the connected space $bb(H) times CC^2$, using the meromorphic expressions for the normalized parameters. Equivalently, paths can be perturbed away from the complex subvarieties.

Join a general marked lattice to the same one with one lift changed by a lattice generator. Normalization identifies the endpoints. Continuing the two lifts divided by $N$ gives the corresponding translation in just one factor of (12). Both generators and both factors are available.

#pagebreak()
= 11. Restricting to one pencil

Similarly join the initial marked lattice to a description of the same marked curve obtained by a change of oriented basis. The initial and final normalized curves are identified by the lattice isomorphism, since a projectivity taking $O,A,C$ and the inversion axis to their normalized positions is unique. Thus every integral change of oriented basis is obtained on homology. These changes map onto $sl_(2) (ZZ\/(N ZZ))$ by elementary row operations over the prime-power rings and the Chinese remainder theorem. Together with the translations this gives (12) in the full family.

Shrink the shape space so that the distinct singular pencil parameters vary locally as a fixed number of distinct branches. This is possible by taking the square-free part of the discriminant over the shape function field and avoiding its exceptional parameters. The smooth family of parameter lines is then a locally trivial topological bundle of punctured spheres over shape space, by moving the punctures in disjoint disks. Hence the image of the fundamental group of a fiber is normal in the full fundamental group. Let $J$ be its image in (12).

A small loop about the irreducible nodal member of §9 projects to a primitive transvection on first homology. This is the type $I_1$ monodromy formula, see #web(eper)[Eper, §3, p. 19]. In local coordinates the smoothing is $u v=t-t_0$ up to analytic change of parameter. Gluing the two boundaries of the smoothing annulus after one circuit gives one Dehn twist. The pinched circle is nonseparating since the singular curve is irreducible, so the transvection is primitive.

By normality the projection of $J$ contains the reductions of both elementary integral transvections, hence the whole linear group. For an element projecting to $M$, its commutator with translation by $v$ gives translation by $(M-I)v$ in $J$. Taking the two elementary transvections and vectors supported on one factor at a time gives every translation. This proves Lemma 3. #ending

#pagebreak()
= 12. Lines that remain fixed

#lemma(4,"A fixed line",[
  Fix a general shape. On a fixed projective line $L$ containing at most one base point, suppose a moving nonbase intersection $p$ with the pencil satisfies
  $ [N]p=i A+j C #eq(13) $
  identically on a local branch, for integers $N>=1,i,j$. Then $L$ contains no base point, and the three generic intersections are the three nonidentity points of order two.
])

Restrict the pencil to $L$. After removing a common linear factor for each base point on $L$, the pencil parameter is a rational function on $L$ of degree
$ e=3-card(S ∩ L) in {2,3}. $
Each common factor has multiplicity one by transversality. The rational map is nonconstant since otherwise a member would contain $L$ and the residual intersections of another member would force three base points there. Its inverse branches are permuted transitively, since a line minus finitely many points is connected. Removing the critical values and further finitely many values does not change the image in (12), since loops can avoid those values.

Thus all $e$ moving intersections form one orbit on solutions of (13). If at least one coefficient is indivisible by $N$, Lemma 3 gives translations by all of $i D+j D$, of size at least four, impossible. Otherwise subtract the integral section $(i/N)A+(j/N)C$. What remains is a torsion point. An exact order $h$ has orbit size
$ h^2 product_("prime " p divides h) (1-1/p^2) $
by transitivity on primitive vectors, using the elementary operations of §11. This is one at $h=1$, three at $h=2$ and at least eight thereafter. This argument includes the trivial $N=1$ case.

Hence $e=3$ and the residual triple is a translate of the three nonzero points of order two. Its sum is zero, so the section used for translation is killed by three. Such a section must vanish. Indeed no nonzero integral combination of $A,C$ is identically zero on the general pencil, as can also be seen from Lemma 3 by taking divisions by a prime not dividing both coefficients. This proves the claim. #ending

#pagebreak()
= 13. Torsion in the whole family

We use the following theorem of #web(gao)[Gao and Habegger, _The relative Manin–Mumford conjecture_, Theorem 1]. For an abelian scheme of relative dimension $g$ over a smooth irreducible quasi-projective base in characteristic zero, suppose $X$ is a closed irreducible subvariety and the union of its integral multiples is Zariski dense in the scheme. If the fiberwise torsion points of $X$ are Zariski dense in $X$, then $dim X>=g$. We use this over $CC$.

#lemma(5,"Excluding extra lines",[
  Outside a proper algebraic subset of $B$, take any cyclic groups on $E,F$ containing the respective $A,C$ and $A',C'$, of finite orders. A line containing a point exclusive to the first group and one exclusive to the second can contain a third mark of their union only if it passes through two points of $S$.
])

Suppose otherwise. After possibly exchanging the cubics, there is a Zariski dense set of parameters allowing a line through distinct marks
$ p,q in E, quad w in F, quad p in.not F, quad w in.not E, $
meeting at most one point of $S$. We permit $q in S$. The seven points
$ (A,C,p,q; A',C',w) in E^4 times_B F^3 $
are torsion in their respective groups. Take the Zariski closure of all such tuples arising from the specified cyclic groups and an irreducible component $X$ dominating $B$. The closure is taken in the abelian scheme over $B$. These tuples are dense in $X$ after excluding the other components. The incidence condition is closed and the distinctness and exclusion conditions hold generically on $X$.

We analyze the integral relations among the seven coordinates at the geometric generic point of $X$. The next step uses dimension to distinguish relations which hold identically in a family from coincidences at an individual parameter.

#pagebreak()
= 14. Dimension and dependence

The marked pair on each curve is independent modulo torsion at the generic point by §9. Extend these two pairs to maximal independent lists among the seven coordinates, separately on each curve, using rational linear independence after tensoring the groups by $QQ$. Suppose we have added $r$ coordinates in all. Each of the remaining coordinates satisfies a division equation, expressing a nonzero multiple of it as an integral combination of retained coordinates of the same curve.

Project $X$ to the product of the $4+r$ retained factors over $B$ and denote the image by $Y$. It is closed by properness, and its fiberwise torsion is dense. At its geometric generic point the tuple generates a Zariski dense cyclic subgroup of its ambient fiber.

Indeed the Zariski closure of that subgroup is an algebraic subgroup. If proper, take a multiple of the tuple in its identity component, and a minimal collection of factors on which the projection of that component is proper. With one factor the projected component is zero. Otherwise deleting any one factor maps the projected component onto the remaining product with finite kernel, by dimension. An isogeny has an inverse up to multiplication by an integer. Therefore a multiple of the deleted coordinate is a sum of homomorphic images of the others. By §9 these homomorphisms are zero between unlike factors, and integral multiplications between like factors. This contradicts independence.

The integral multiples of $Y$ thus have dense union in the product over $B$, as is seen by base change to the geometric generic point just used. The relative theorem yields
$ dim Y>=4+r. $
But the four marked sections are fixed over $B$ of dimension four, so equality holds. The other coordinates of $X$ are finite choices given these by their division equations. Hence also $dim X=4+r$.

It follows that over the generic parameters the remaining collinearity condition holds throughout an entire component of the division equations. More explicitly, on the three coordinates $p,q,w$ these equations cut out a finite union of translates of dimension $r$, because each dependent coordinate is determined up to a finite kernel by the free ones. A component of the geometric generic fiber of $X$ of full dimension is one such translate.

#pagebreak()
= 15. No free coordinate

In the translate obtained above, a free $w$ could vary with $p,q$ fixed since the equations separate the two nonisogenous curves. That would put $F$ on a line. Likewise $p,q$ cannot vary independently. If exactly one of $p,q$ varies, the other and $w$ would place it on a fixed line, again impossible.

The remaining case with $r>0$ is a one-dimensional translate in $E times E$ with both projections nonconstant, and $w$ fixed off $E$. Projection $f$ from $w$ on the pencil of lines is a morphism on $E$ of degree three. The translate satisfies
$ f(p)=f(q). $
Each projection of the translate is an isogeny up to translation. The kernels intersect trivially. A nontrivial kernel of either would induce invariance of $f$ by a nonidentity translation on the other coordinate. Then $f$ would factor through an elliptic quotient of degree at least two, followed by a map of degree at least two to the projective line.

Thus both projections are isomorphisms. The translate is the graph of an automorphism preserving $f$. Its order divides three by the fixed-field theorem. Since the elliptic curve has endomorphism ring $ZZ$, the automorphism is a translation followed by the identity or by negation. An automorphism of order three could only be a translation, which we have excluded. The identity would give $p=q$. This proves $r=0$.

This degree-three argument is related to the fixed-center argument of #web(nt+"#page=50")[Thrubwell, Lemma A.2]. Here the curve is generic and the dimension argument produces a whole translate. We use no uniform bound on the number of torsion pairs.

Consequently $p,q$ each satisfy an equation of the form (13), and $w$ such an equation in $A',C'$. The integer coefficients and positive denominators may differ among the three equations.

#pagebreak()
= 16. Separating the pencil parameters

Work locally over a general complex open set of $B$. The moving points can be followed as holomorphic branches. For example, the division equations are finite étale in the three coordinates and $X$ has the full base dimension. We may choose a branch in $X$ and a small product of parameter disks where all generic exclusions hold.

Fix the shape in this product and vary $t,t'$ independently. The division equations for $p,q$ then depend on $t$ alone. The local branches cannot vary with $t'$ since a connected disk cannot vary continuously among a fixed finite set. Similarly $w$ varies with $t'$ alone. It is nonconstant, since a fixed point of all these pencil members would be a base point, contrary to $w in.not E$.

#boxnote[
  #labelt[The line is fixed.] For each $t$, the line through $p(t),q(t)$ must contain the entire varying set of $w(t')$. Two distinct values of $w$ determine that line. Therefore both $p,q$ lie on a single line $L$ independent of $t$.
]

The point $p$ is not a base point and the line has at most one base point by construction. Apply Lemma 4. The three intersections with the first cubic must be its three nonidentity points of order two. In particular $p$ and $q$ are distinct nonzero points of order two.

We have shown this for a general shape in the product of disks, so the closed equations $[2]p=[2]q=O$ hold throughout $X$. But on a dense set in $X$ the two distinct points belong to the same finite cyclic subgroup. Such a group has at most one nonidentity point of order two. This contradiction proves Lemma 5. #ending

The use of cyclic groups here is deliberate. Over the complex numbers the fixed line of negation does carry the nonidentity two-torsion of every smooth pencil member.

#pagebreak()
= 17. Choosing the groups

Take the real box of §7, shrunk as in §8 so that Lemma 5 applies. We can also exclude every relation
$ i A+j C=O, quad abs(i),abs(j)<=3, quad (i,j)!=(0,0), $
and its counterpart on $F$. Only finitely many proper conditions are involved, or equivalently finitely many linear congruences in the two pairs of angles.

For all sufficiently large $m,l$ take two angles in $(pi/m) ZZ$ in the first two intervals and two in $(pi/l) ZZ$ in the other two. The construction provides smooth cubics $E,F$ with these marked pairs. Take for $H$ and $K$ the full cyclic groups of the indicated orders on the respective identity circles. They share the nine points of $S$ and no others. Their union has $n=m+l-9$ points.

Within $S$ collinear triples are exactly the triples of distinct index vectors in ${-1,0,1}^2$ summing to zero. Indeed any other relation would violate the exclusion just imposed. There are exactly eight such unordered triples. If one coordinate is identically zero the other uses all three values, giving two triples. Otherwise each coordinate is a permutation of the three values, giving six triples when ordered by the first coordinate.

These eight lines account for $24$ of the $36$ pairs of base points. Each of the remaining twelve pairs has a distinct third point in each group. The third cannot be one of the endpoints, since among the nine index vectors $2u+v=0$ is impossible for distinct $u,v$. It cannot belong to $S$, by the pair choice. The two third points are therefore distinct and exclusive to their groups.

Each of these twelve lines has exactly four marks. Any triple involving a point exclusive to each of $H,K$ is on one of these lines by Lemma 5. All other lines have at most three marks by the intersection bound on one cubic. In particular there are no five collinear marks.

#pagebreak()
= 18. Counting ordered pairs and triples

The number of ordered distinct triples in a cyclic group of order $m$ on a cubic is
$ m^2-3m+2 gcd(m,3). $
For each ordered pair the formal third point is determined by the zero-sum relation. Use inclusion-exclusion for the three possible pair equalities. There are $m$ solutions for each equality and $gcd(m,3)$ for all three entries to coincide. This is also the number of ordered rich pairs within the group since their completion is unique.

Sum the two group counts. The eight base triples have each been counted twice in the ordered triple count, an excess of $48$. On each four-point line the groups already contribute two of the four unordered triples. Thus we must add $12 dot 12=144$ ordered triples. The result is
$ T(P)=m^2+l^2-3(m+l)+c-48+144, $
which is (2). Every line with exactly three marks contributes equally to $R$ and $T$, and each four-point line contributes $12$ more to $T$ than to $R$. Hence $R(P)=T(P)-144$, giving (1).

Both cubics are irreducible. Any nonzero polynomial curve of degree at most three other than the two cubics meets each in at most nine points, by homogenizing and applying Bézout. It therefore contains at most eighteen marks, a bound smaller than either group order for large orders. This proves Theorem 1. #ending

#boxnote[
  #labelt[Independence of the two ingredients.] The calculation in §6 alone, with the local argument in §7, gives nine common points for every pair of sufficiently large orders, with a possible line cap of six. The relative theorem and the continuation argument bring the cap to four and give the exact counts. They are used only for that refinement.
]

A common affine chart is always available, so both conclusions apply to real planar configurations. See #web("Rounding.pdf")[the companion note on integer rounding] for the use of these groups at prescribed density.
