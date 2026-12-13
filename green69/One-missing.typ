#set document(title:"Nine intersections with one point removed",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[ONE POINT REMOVED]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let grid="Grid-pencils.pdf"
#let flex="Flexible-nine.pdf"
#let thirt="Thirteen.pdf"
#let gh="https://link.springer.com/article/10.1007/s00222-026-01443-3"
#let eper="https://math.bme.hu/~eperm/ellipticfibration.pdf#page=19"
#let hain="https://sites.math.duke.edu/~hain/teaching/mth790/hain_final_rev_2021.pdf#page=5"
#let sl=math.op("SL")
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Nine intersections with one point removed]
#v(6pt)
#text(fill:muted,size:11pt)[A pencil through nine points of a ten-cycle · 13 December 2026]
#v(10pt)

Two finite elliptic groups in the real projective plane can have nine common marks and no four collinear. Their orders are then constrained by #web(thirt)[a short table]. For example, neither order can be a large prime. How much does that change if we delete a single point?

#boxnote[
  #labelt[One arbitrary order.] For every sufficiently large integer $m$ and every positive multiple $b$ of ten, two smooth real cubics carry cyclic groups of orders $m,b$ with exactly nine common points. Delete the point of order two from the second group. All nine common points remain. Among the resulting $m+b-10$ marks there are no four collinear.
]

We begin with a fixed pattern on a group of order ten and vary two parameters to prescribe two angles on the opposite curve. A relative Manin–Mumford argument and two monodromy actions leave just five lines that could cause an unwanted triple. Each line cuts out two moving intersections. An explicit discriminant shows that the two intersections interchange about a smooth fiber, excluding all five lines.

This is a written proof with two exact calculations. The last sections count the rich ordered pairs and apply the construction to an infinite sequence of rational fractions in #web(green)[Green 69].

#pagebreak()
= 1. A uniform choice of the two curves

Use the usual chord group law on a smooth plane cubic with flex $O$ as origin. Its real identity component is a circle. For either of two such cubics call a point exclusive if it is off the other cubic. A mixed triple consists of three distinct collinear points, including one exclusive to each side.

#theorem(1,"Deleting an involution",[
  For each sufficiently large positive integer $m$ there exist distinct smooth real cubics $E,F$ with common flex $O$, and a point $A$ of order ten on the identity circle of $E$. Put $T=5A$ and
  $ S=⟨A⟩ without {T}. $
  Then $S=E ∩ F$, and $S$ lies in the group of order $m$ on the identity circle of $F$. There is no mixed triple of torsion points of the two real identity circles after $T$ is omitted.
])

In particular choose the group of order $b$ on the first circle with $10 divides b$ and omit $T$. Together with the group of order $m$ on the second circle it gives $m+b-10$ points. A line with at least four must include both kinds of exclusive marks since it meets either cubic in at most three points. This proves the assertion on the opening page.

The same pair of curves works for every such $b$ at a given $m$. Our proof gives no effective lower threshold for $m$.

#labelt[Method.] We use the angle calculation of #web(grid)[Two cubic groups] with new inputs. For continuation we use the marked-curve argument of #web(flex)[Flexible orders]. In that argument a point of order nine is marked. Here the even order leaves an orbit of two points that requires a different geometric test.

#pagebreak()
= 2. A ten-cycle and its pencil

Over $CC$ embed a marked elliptic curve $(E,O,A)$ by the complete system $3O$, with $A$ of exact order ten. Put $C=3A$. Since the nonzero residues of absolute value at most four are $plus.minus 1, plus.minus 3, plus.minus (1+3), plus.minus (1-3)$, we have
$ S={i A+j C : i,j in {-1,0,1}}. $
Negation is induced by a projectivity, with a fixed line through the three nonidentity involutions, and isolated fixed point $O$. This follows in Weierstrass coordinates. All of $S$ lies off the fixed line.

In the resulting affine chart use origin $O$ and coordinates $U,V$ with $A=(1,0)$ and $C=(0,1)$. The directions of the four opposite pairs are distinct by the line intersection bound. The chord law gives
$ A+C=(b_0,-1-b_0), quad A-C=(d_0,1+d_0). $
The other points are determined by central inversion. These data give the pencil
$ h U(U^2-1)+k V(V^2-1)+a U^2 V+c U V^2=0. #eq(1) $
Indeed the equation of $E$ has this form by oddness and its specified marks. The two displayed points determine $a,c$ linearly in $h,k$ since each has nonzero coordinates and their directions differ. Use parameter $t=[h:k]$.

Every smooth member has flex $O$ by the absence of quadratic terms there, and negation acts by central inversion. On a second such member $F$ denote the marks by $A',C'$. Thus $S$ has the same grid description with primes by the chord law. For $E!=F$ the nine simple intersections exhaust Bézout’s bound.

#pagebreak()
= 3. Real parameters

Use the real family
$ E_lambda: quad X^3-3X Y^2-(X^2+Y^2)Z+lambda Z^3=0, $
$ O=[0:1:0], quad
  P_(lambda) (u)=[-sin u:cos u:Z_(lambda) (u)], $
$ Z_(lambda) (u)=sin(3u)+lambda Z_(lambda) (u)^3. #eq(2) $
Take the analytic branch near $sin(3u)$ for $lambda$ close to zero. At zero the cubic has one ordinary node, off this circle. For small nonzero $lambda$ we obtain the real identity circle of a smooth cubic, parametrized modulo $pi$. The chart $Y!=0$ has coordinates $(X/Y,Z/Y)$, on which negation acts by central inversion.

As proved in #web(grid+"#page=4")[Two cubic groups, §§3–4], integrating
$ (dif u)/(1-3lambda Z_(lambda) (u)^2) $
from zero and rescaling the period to $pi$ gives the additive group angle. Its inverse, giving the raw angle from the additive one $alpha$, has expansion
$ u=alpha+lambda/4 sin(6alpha) +
  lambda^2 (7/8 sin(6alpha)+1/32 sin(12alpha))+O(lambda^3). $

For additive angles $alpha,gamma$ of $A,C$ write $z=(tan alpha,tan gamma)$ and denote the corresponding two shape coordinates $(b_0,d_0)$ of §2 by $f_(lambda) (z)$. Use (2) to extend this function analytically at zero. For our first member use
$ alpha=pi/10, quad gamma=3pi/10, quad z=z_0. $
In particular this data set respects $C=3A$. All nine limit marks are distinct, smooth and in the required chart. The marks extend analytically in the parameter by (2) and the angle integral, including for complex $lambda$ sufficiently close to zero.

#pagebreak()
= 4. Two independent angles

Write $f_(lambda) (z)=f_(0) (z)+lambda V(z)+lambda^2 W(z)+O(lambda^3)$. Use $V,W$ for their values at $z_0$, and $Q,R$ for the Jacobian matrices at $z_0$ of $f_0,V$ respectively. Put $x=tan(pi/10)$, so $5x^4-10x^2+1=0$. We have
$ det Q=25/8 (1-x^2), quad
  det(V,2W-R Q^(-1)V)=25/32 (1-x^2). #eq(3) $

Here are calculation details. For each of the angles $alpha,gamma,alpha plus.minus gamma$ take the affine vector of §3. The first shape coordinate is the determinant of the third vector (sum angle) and the second vector, divided by the determinant of the first and second. For the other coordinate use the difference angle in the numerator. Expand by the rational recipe in #web(grid+"#page=7")[Two cubic groups, §6], at
$ z_0=(x,(3x-x^3)/(1-3x^2)). $
In particular,
$ V=vec(-5+5x^2/2,5x^2/2), quad
  Q^(-1)V=vec(x,(9x-5x^3)/2), $
$ 2W-R Q^(-1)V=1/32 vec(-1145+575x^2,-5+575x^2). $
The #web("check-ten.py")[exact calculation] evaluates the jets modulo $lambda^3$ with a second variable of square zero for the two derivatives in turn. See the #web("ten-check.log")[coefficient list] in the basis $1,x,x^2,x^3$.

Both determinants in (3) are nonzero. The first lets us solve for a second pair of angles giving a prescribed shape. The second shows that the two curve parameters suffice to vary these angles independently.

#pagebreak()
= 5. An open set of choices

Near $mu=0$ solve
$ f_(mu) (z'(mu))=f_(0) (z_0), quad z'(0)=z_0. $
The prime denotes the input on the second cubic. By (3) and differentiation, $z'(mu)=z_0-mu Q^(-1)V+O(mu^2)$. The partial derivative with respect to the second curve parameter at this moving input is
$ (partial_mu f_(mu)) (z'(mu))
   =V+mu (2W-R Q^(-1)V)+O(mu^2). $
Thus for sufficiently small nonzero $mu$ it is independent of $V$.

In the equation
$ f_(lambda) (z_0)=f_(mu) (z') #eq(4) $
the derivative in $(lambda,mu)$ is therefore invertible at this solution. Fix such a $mu$ and move $lambda$ slightly off zero, adjusting $z'$ by the implicit function theorem, since the derivative in $z'$ is close to $Q$. The two inputs $z_0,z'$ are distinct since $Q^(-1)V!=0$ and we may take the last perturbation arbitrarily small. Therefore the normalized curves are distinct. If identical, the normalized marks agree and their two additive angles agree up to a common sign, the only ambiguity on identifying a circle group with $RR\/(pi ZZ)$. We work near positive angles with signs fixed.

Invertibility persists, so we can now solve (4) for $(lambda,mu)$ for every second pair of additive angles in a small open box. This gives two smooth cubics as in §2, with their nine marks on the two identity circles.

#boxnote[
  #labelt[Independence.] On this box no fixed nonzero integral linear combination of $A',C'$ is identically killed by a fixed positive integer. The two angles vary independently in an open rectangle.
]

#pagebreak()
= 6. The algebraic family

The normalized smooth curves of §2 form an irreducible parameter curve $Y$ over $CC$. Indeed the multiplication equations for $A,C$ and the open exact-order and chart conditions describe these data algebraically. The $j$ map has finite nonempty fibers by the uniqueness of the normalized embedding and the finite choice of a point of order ten.

For irreducibility, take lattices $ZZ+ZZ tau$ in the upper half-plane and the point $1/10$. Every marked curve occurs since a primitive class modulo ten can be made the first basis vector modulo ten by an oriented basis change. Normalization gives a holomorphic parametrization, for instance in the Weierstrass embedding, so its image has irreducible Zariski closure. There is no nontrivial automorphism of the marked curve, since it must fix the projective frame $plus.minus A,plus.minus C$ pointwise.

Work over the smooth locus of $Y$. Let $B$ be the surface of such first curves and distinct smooth second members $F$ of (1). We may delete finitely many first parameters to make $B -> Y$ a locally trivial bundle on complex points with fiber a punctured sphere. Indeed take the square-free part of the polynomial of excluded parameters in the pencil over the function field. Away from finitely many exceptions its roots vary locally in disjoint disks. We can avoid all deletions for small nonzero $lambda$ since $j(E_lambda)$ has a pole at zero.

The box in §5 maps continuously and injectively into the real surface $B(RR)$, since the marked second curve determines the angles up to the sign already fixed. Its image is open by invariance of domain. Thus any nonempty Zariski open condition can be imposed after shrinking to a suitable subbox. Here a proper algebraic subset cannot contain a real open set, by analytic continuation in the local coordinates of a smooth real point.

#pagebreak()
= 7. A second varying curve

The generic first and second curves over $B$ have algebraically independent $j$-invariants over $CC$. For the second one we need to see that $j$ varies in a general pencil with the first parameter fixed.

At the limiting shape of §3 the cubic $E_0$ is irreducible with an ordinary node. Indeed its two coefficients as a polynomial of degree one in $Z$ are coprime. An independent pencil member misses the node by Bézout since there are already nine smooth common points. Thus the derivative of the pencil equation in its parameter is nonzero at the node. Together with the invertible spatial Hessian this gives the persistence of a simply nodal member at all nearby shapes. Apply the implicit function theorem to the cubic and its two spatial derivatives at the node. Reducibility and additional singularities are excluded nearby by irreducibility, compactness and local uniqueness.

This nodal member gives a pole of $j$, hence $j$ varies in the pencil. This holds for infinitely many first curves, so gives nonconstancy over the function field of $Y$. Since the first $j$ also varies, the two are independent.

Consequently over the algebraic closure of the function field of $B$ the curves are nonisogenous with endomorphism rings $ZZ$. In fact a fixed isogeny degree out of the first curve gives only finitely many possible quotient curves, and complex multiplication would give a constant $j$-invariant. These facts persist after algebraically closed extension. By §5 the sections $A',C'$ on $F$ are independent modulo torsion.

#thm[
  #labelt[Target on the box.] We will show that parameters in §5 with $A',C'$ torsion that admit a mixed triple of real identity-circle torsion points avoiding $T$ are contained in a proper algebraic subset of $B$. Here the triple consists of three distinct points and its entries have arbitrary finite orders.
]

#pagebreak()
= 8. Dimension at a dense set of torsion points

Suppose the parameters of §7 were Zariski dense. Write the mixed triple as $p,q,w$, where $p$ is exclusive to $E$ and $w$ to $F$. Assign $q$ to one of the curves containing it and pass to a choice occurring on a dense set. Consider
$ (A',C',p,q,w) $
in the corresponding product of five elliptic schemes over $B$. Take an irreducible component $X$ of the closure of these tuples dominating $B$. Actual tuples are dense in it after omitting the other components. Thus the collinearity identity holds, with generic distinctness and the stated exclusions.

At the geometric generic point of $X$ extend $A',C'$ to maximal lists independent modulo torsion on each curve separately. Let $r$ be the number of added entries. Project $X$ to these $2+r$ factors, with image $Z$. It is closed by properness. The integral multiples of $Z$ have dense union in the product. Indeed at the geometric generic point the tuple generates a dense cyclic subgroup of its ambient fiber by the endomorphism and independence assertions.

To see the last step, suppose the connected component of the subgroup closure is proper. Choose a minimal list of factors with proper image. In one factor this gives torsion. Otherwise projection of that image away from one factor is an isogeny by minimality and dimension. Taking an inverse up to multiplication expresses a nonzero multiple of the deleted entry in terms of the others by homomorphisms, after killing the finite group of components. This contradicts independence by §7.

The #web(gh)[relative Manin–Mumford theorem of Gao and Habegger, Theorem 1] now gives $dim Z>=2+r$ since fiberwise torsion is dense in $Z$. The reverse inequality holds since $B$ has dimension two and $A',C'$ are sections. Each omitted entry satisfies a division equation in the retained entries on its own side. Hence $dim X=dim Z=2+r$.

#pagebreak()
= 9. Division equations

At the geometric generic base point, the division equations in §8 for $p,q,w$ cut out a finite union of translates of dimension $r$. Indeed each free entry varies on its elliptic curve and each omitted one is determined up to a finite kernel. By dimension one whole translate satisfies the collinearity condition with the generic exclusions of §8. The equations separate the two sides.

No one point can vary while the others are fixed, since a line cannot contain a cubic. The only possible positive dimension is therefore one, with two entries on one curve varying together and a fixed center off that curve.

Projection of the curve from this center gives a degree-three morphism $f$ to the projective line which agrees on the two entries. Both projections of the translate to the curve are isogenies up to translation. A nontrivial kernel would induce a nonidentity translation preserving $f$ on the other coordinate. Then $f$ would factor through an elliptic quotient of degree at least two followed by a map of degree at least two to the line.

Thus both projections are isomorphisms. The translate is the graph of an automorphism preserving $f$. Its order divides three by the fixed-field theorem. Since the endomorphism ring is $ZZ$, order three would again give a translation. The identity gives a repeated point, also impossible.

We have proved $r=0$. Clearing denominators and torsion terms, the identities on $X$ are therefore of the forms
$ [N]p=O, quad [N]w=i A'+j C', #eq(5) $
and for $q$ either $[N]q=O$ on $E$ or $[N]q=i' A'+j' C'$ on $F$, for fixed integers with $N>0$. We can multiply all equations by a common factor so that $20 divides N$.

#pagebreak()
= 10. Two transvections

The solutions of (5) with the equation for $q$ form a finite étale cover of $B$. The component $X$ has the full dimension and is therefore a component of this cover. Its collinearity identity continues around every loop. Choose an actual tuple in the box on this component. Use an oriented homology basis $e_1,e_2$ on the first cubic, where $e_1$ comes from the real identity circle and $A=e_1/10$ in rational homology modulo the integral lattice.

#lemma(2,"Independent action",[
  The action of loops in $B$ includes both transformations
  $ T_(v) (z)=z+det(z,v)v, quad v=e_1, e_1+10 e_2 #eq(6) $
  on the first torsion group, each fixing all the second division data.
])

Here are details, following #web(flex+"#page=12")[Flexible orders, §§11–12]. Use the small punctured $lambda$ disk of §3. Choose a fixed parameter of the second pencil giving a smooth curve at the limit and throughout the disk, possible by §5. From our actual tuple we can first move within the punctured sphere at fixed $E$ to this parameter, then return by the reverse path after the circuit.

The marked points in §3 extend analytically over the disk. Their multiplication equations persist off zero by analytic continuation. The second curve is smooth across zero, so its division points in (5) have trivial monodromy. The first curve has a simple nodal degeneration, since the parameter derivative at the node is nonzero. Its monodromy is a primitive transvection, by the #web(eper)[type $I_1$ formula]. The cycle (2) with real $u$ persists for small complex $lambda$. Thus the primitive real-circle class $e_1$ is fixed, identifying the direction of the transvection up to sign. Reversing the loop if necessary gives the first action in (6).

#pagebreak()
= 11. The second direction and the line

The monodromy on $E$ over $Y$ contains every matrix in $sl_(2) (ZZ)$ fixing the class $e_1/10$. Indeed in the lattice description of §6 such a basis change gives the same marked curve. Connect the two lattice descriptions by a path in the upper half-plane avoiding the discrete preimages of omitted parameters. Normalization identifies the endpoints uniquely, so this gives the required loop up to reversal. See #web(hain)[Hain on complex uniformization] for lattice conventions.

In particular use the matrix with columns $(1,10)^t,(0,1)^t$. The loop lifts to a loop in $B$, closing inside the connected fiber if needed. Conjugate the circuit of §10 by that lift. This changes its direction to $e_1+10e_2$ and preserves the identity action on the second division data. This proves Lemma 2. #ending

#lemma(3,"Orbit on a line",[
  All images of $p$ under the actions (6) and their compositions belong to the line $L$ through $p,q,w$. This holds also for nearby second parameters with the first parameter fixed.
])

If $q$ is on $F$, then $q,w$ are fixed and distinct. The assertion follows by continuation of (5) and the collinearity identity. For nearby second parameters one can transport the loops along a short path in that fiber and back.

If $q$ is on $E$, vary the second pencil parameter $t$ in a small disk keeping $E$ fixed. The points $p,q$ remain fixed, but $w(t)$ is nonconstant since otherwise it is a base point, contrary to exclusivity. The transported loops transform $p,q$ in the same way throughout the disk. Their images are distinct by invertibility, and the line through their images contains all $w(t)$ by the identity on the component. Thus it is the original line $L$. #ending

#pagebreak()
= 12. Five possible lines

Write $p=alpha e_1$ with $alpha in QQ$ modulo one. Since $p$ is exclusive to $E$ and different from $T$, it does not belong to $⟨A⟩$. Put $v=e_1+10 e_2$. Powers of $T_v$ put the points
$ p+j (10alpha)v quad (j in ZZ) $
on $L$. By Bézout the order of $10alpha$ modulo one is two or three.

In the latter case the three points are $p, p+v/3,p+2v/3$. Applying $T_(e_1)$ to the middle one gives $p+(v-10e_1)/3$. This is a fourth point, since $v$ and $v-10e_1$ are independent modulo three. This is impossible.

For order two we obtain the points $p,p+T$, with $[10]p=T$. The third intersection of $L$ with $E$ is
$ K=-2p-T in ⟨2A⟩ subset.eq S, $
by the group law. Indeed writing $alpha=i/20$ for odd $i$ gives $K=-(i+5)A$. All three intersections are distinct. There are five possible lines because $p$ and $p+T$ give the same one.

#boxnote[
  #labelt[Residual intersections.] In either case of Lemma 3 the line is now independent of the second pencil parameter near the chosen tuple, as it contains the two fixed distinct points $p,p+T$. It contains exactly one base point $K$. Removing $K$ from its intersection with $F$ gives a binary quadratic on $L$, one of whose roots is $w(t)$ by exclusivity. Thus one of these two roots satisfies (5) identically on a local disk.
]

We show that this local identity is impossible, by specializing the first curve to the nodal limit and calculating how the two roots move.

#pagebreak()
= 13. Calculation at the node

Change homogeneous coordinates at $lambda=0$ from those of (2) to $[Y+i X:Y-i X:2i Z]$, using $i^2=-1$ here. Reusing the letters $X,Y,Z$ for the new coordinates, we have
$ P(u)=[u:u^2:u^3-1], quad E_0: X^3-Y^3+X Y Z=0, $
where the new parameter $u$ is the exponential of $2i$ times the limiting group angle. Multiplication of parameters is the group law. In particular $S$ consists of the tenth roots of unity except $-1$. The pencil is
$ G_a=a(X^3-Y^3+X Y Z)+(X-Y)(X Y+Z^2)+2X Y Z+Z^3. $
Indeed $G_(a) (P(u))=(u^10-1)/(u+1)$. These are all the members except $E_0$. To see this, restriction of any cubic through the nine points gives a polynomial of degree at most nine vanishing at them. Thus the restrictions span one dimension, and the kernel consists of multiples of $E_0$.

For $p=P(tau)$ with $tau^10=-1$, we have $p+T=P(-tau)$ and $K=P(k)$ with $k=-1/tau^2$, $k^5=1$. The joining line has equation
$ Z=-X/k+k Y. $
Set $X=1$, $Y=r$ on that line. The restriction
$ k^3 G_(a) (1,r,-1/k+k r)/(r-k) $
is a quadratic in $r$, understood homogeneously. Its discriminant is
$ cases(
 -(2a-1)(2a+1) & "if" k=1,
 -4(a^2+1) & "if" k^5=1 "and" k!=1.
 ) #eq(7) $
The #web("check-ten-branches.py")[polynomial calculation] verifies (7) by reduction modulo $k-1$ and $k^4+k^3+k^2+k+1$ after removing the factor $r-k$.

#pagebreak()
= 14. The smooth collision

Every zero of the relevant discriminant in (7) is simple and gives a smooth cubic. To check smoothness, set $s=X+Y$ and $d=X-Y$. Then $4G_a=s^2 L+D$, where
$ L=(3a+1)d+(a+2)Z, $
$ D=(a-1)d^3-(a+2)d^2 Z+4d Z^2+4Z^3. $
The binary cubic discriminant is $16(a-37)(a^2-a-1)$ and
$ D(-(a+2),3a+1)=-4(a^2-11a-1)(a^2-a-1). $
Both are nonzero at $a=plus.minus 1/2, plus.minus i$. Thus $D$ has simple roots and none on $L=0$. This gives smoothness by differentiation in $s$, with the point $[s:d:Z]=[1:0:0]$ smooth since $L!=0$ as a form.

Each of the finitely many $p$ of §12 and its translate by $T$ extends analytically to the limit by the fixed-angle construction in §3. The pencil, the line and the residual quadratic vary analytically in local coordinates. Thus a simple zero of the binary discriminant at a smooth member persists for each line at all sufficiently small nonzero $lambda$. We take the original box in §5 within this range.

Now fix such an $E$. In the second pencil move from a nearby parameter with distinct roots to a small loop about this zero and back, avoiding the finitely many excluded or critical parameters. By the quadratic formula the two roots interchange. The solution $w(t)$ of (5) matching a root locally must follow its continuation. But the division equation on $F$ is finite étale across the zero since the cubic is smooth there. Its monodromy about this loop is trivial. This contradicts interchange of the two distinct roots.

#pagebreak()
= 15. Choosing the groups

This contradiction proves the assertion at the end of §7. Shrink the open angle box in §5 to avoid the proper algebraic subset containing every bad parameter. For every sufficiently large integer $m$ the two open intervals admit a pair of angles in $(pi/m) ZZ$. Both $A',C'$ belong to the group of order $m$ on the second circle, so all of $S$ belongs to that group. Since $A',C'$ are torsion, the exclusion applies. This proves Theorem 1. #ending

#labelt[Why delete the involution?] On $E$ the four distinct pairs of marks of $S$ summing to $T$ lie on lines through $T$. To see the count, among ten possible first entries the two forbidden ones are $O,T$ and there is no solution of $2P=T$ in the ten-cycle. On $F$ every such pair has a third point in the group. The third cannot be one of the pair after shrinking the box away from the finitely many tangency relations
$ 2(i A'+j C')+(i' A'+j' C')=O $
for distinct grid indices. None holds identically since a nonzero index doubled cannot be the negative of a grid index. The third point is outside $S$ since on $E$ the third point is $T$. Hence each such line would have four marks if $T$ were retained.

#boxnote[
  #labelt[Reproduction.] The #web("check-ten.py")[shape calculation] uses the jets in #web("check-grid.py")[the grid calculation] over a quartic field. The independent #web("check-ten-branches.py")[branch calculation] uses integer polynomials and cyclic reduction of the powers of $k$. Run both with Python 3 and the option #lean("-I"). See the #web("ten-check.log")[shape output] and #web("ten-branches.log")[discriminant output].
]

#pagebreak()
= 16. The exact count

Write $l=b-1$, $n=m+l-9$. Let $R$ be the number of ordered pairs of distinct marks whose line contains another mark. Since the cap is three, $R$ is also the number of ordered collinear triples of distinct points.

For a cyclic group of order $v$ on a cubic its internal count is $v^2-3v+2 gcd(v,3)$, by inclusion-exclusion on the three pairwise equalities for zero sums. In the group of order $b$ let $e$ be the number of solutions of $2P=T$. It is two if $4 divides b$ and zero otherwise. The deletion of $T$ removes exactly $3(b-2-e)$ ordered triples. Indeed fix its position, then choose a point different from $O,T$ and from the $e$ solutions to give the other two positions. The internal count on $E$ is now
$ l^2-4l+1+2 gcd(b,3)+3e . $

The common set $S$ has $48$ ordered triples by the same calculation with $b=10$. Subtract these once and use absence of mixed triples. The result is
$ R=m^2+l^2-3n-l-74+c+3e, #eq(8) $
$ c=2 gcd(m,3)+2 gcd(b,3). $
An arbitrary other cubic contains at most eighteen points by Bézout. Thus if $max(m,l)>18$ this maximum is exactly the largest size on any polynomial curve of degree at most three. A common affine chart is available.

#labelt[Comparison to complete groups.] Despite the deletion the order of the loss in rich pairs depends only on the size of the edited group. With the same sizes $m,l$ the constructions in the last three rows of #web(thirt)[the order criterion], when available, have $R=m^2+l^2-3n-75+2 gcd(m,3)+2 gcd(l,3)$. The difference is $l+O(1)$.

#pagebreak()
= 17. A rational family

Fix $1/2<x<1$ and write $y=1-x$, $delta=x^2+y^2$,
$ H=y/(2(x-y)), quad D=3/2-12H. $
For $m=x n+d$, $l=y n+9-d$, formula (8) gives
$ R-delta n^2 &= 2(x-y)(d-D-H)n \
   &quad+d^2+(9-d)^2-(9-d)-74+c+3e. $
Thus on bounded intervals of $d$ separated from and above $D+H$ the density requirement $R>=delta n^2$ holds for all large sizes supplied by Theorem 1.

Take $x=p/(p+1)$ with $p$ a positive multiple of $286$, $t=p+1$. Then
$ t D=3(p-1)/2-3-12/(p-1), quad t H=1/2+1/(p-1). $
Since $p$ is even and $p>=286$, $z=ceil(t D)$ satisfies
$ z-t D=1/2+12/(p-1)>t H. $
For arbitrarily large positive multiples $b$ of ten choose
$ m=p b-10p+z. $
Then $n=m+b-10$ gives $m-x n=z/t$. The threshold in the preceding paragraph holds with strict room and $m>l$ eventually.

#thm[
  #labelt[Consequence.] If $m_(3) (n)$ is the least possible largest cubic size with at least $delta n^2$ rich ordered pairs and line cap three, then
  $ liminf_(n->infinity)(m_(3) (n)-x n)=ceil(t D)/t $
  for these fractions. The lower bound is the written result of #web("Cap-three.pdf")[The rational lower bound at cap three] with its external inputs. The upper bound just proved is independent of those inputs.
]
