#set document(title:"Flexible orders with no four collinear",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[FLEXIBLE ORDERS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let nine="Nine-points.pdf"
#let roundnote="Rounding.pdf"
#let tangent="Tangent-orders.pdf"
#let gh="https://link.springer.com/article/10.1007/s00222-026-01443-3"
#let eper="https://math.bme.hu/~eperm/ellipticfibration.pdf#page=19"
#let hain="https://sites.math.duke.edu/~hain/teaching/mth790/hain_final_rev_2021.pdf#page=5"
#let sl=math.op("SL")
#let card=math.op("card")
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#format[Flexible orders with no four collinear]
#v(6pt)
#text(fill:muted,size:11pt)[A pencil through a group of order nine · 13 December 2026]
#v(10pt)

Two finite groups on distinct plane cubics can share at most nine points. If we insist that no four of their union are collinear, a finite classification gives strong restrictions on the group orders. The first possible pattern is that one order is divisible by nine and the other by three.

#boxnote[
  #labelt[Every large pair of orders in that pattern works.] Take $9 divides m$ and $3 divides l$, with $l$ sufficiently large. There exist two smooth real cubics with cyclic subgroups of orders $m,l$ sharing nine points and with no four collinear in their union. There is no coprimality condition.
]

We fix the first curve and its subgroup of order nine, then vary the second curve through these nine points. For almost all members on which the common points are torsion, any collinear triple of torsion points of the real identity circles belongs entirely to one curve. Here “almost all” means outside a finite set of pencil parameters on the interval used below.

The main inputs are #web(gh)[Gao and Habegger’s relative Manin–Mumford theorem] and continuation of torsion points around a nodal fiber. An orbit of just three points explains why the restriction to cyclic groups in the real identity circles is useful.

This is a written proof. Its application sharpens the rational estimate in #web(roundnote)[Integer rounding in Green 69].

#pagebreak()
= 1. Statement

Use the usual group law on a smooth plane cubic with a real flex as origin. Its real identity component is a circle. A point within one of two cubics but outside the other will be called exclusive to the first, and likewise on the other side. A mixed triple means a triple of distinct collinear marks with at least one exclusive point of each kind.

#theorem(1,"A fixed first curve",[
  There is a smooth real plane cubic $E$ with a cyclic group $S$ of order nine on its identity circle, and a real interval in the pencil of cubics through $S$, with the following properties.

  + Every interval member $F$ is smooth and distinct from $E$. Use a common origin, a flex of both cubics. All points of $S$ are on the identity circle of $F$.
  + Among members with $S$ consisting of torsion points on $F$, at most finitely many admit a mixed triple of torsion points in the union of the two identity circles.
  + For every sufficiently large multiple $l$ of three, the interval contains a nonexceptional member with $S$ in its group of order $l$.
])

In the second assertion the exceptional set is finite within the set of members on which $S$ is torsion. We make no assertion about the other members.

Take the cyclic group of order $m$ on the first circle with $9 divides m$. It contains $S$. Take the indicated order-$l$ group on the second. There are exactly nine common points by Bézout. Four collinear marks would contain a mixed triple. Thus the union has
$ n=m+l-9 $
marks and no four collinear, for *every* such $m$, with the same second curve for a given $l$. A projectivity places the union in a common affine chart.

#pagebreak()
= 2. A normalized family

Let $E$ be a complex elliptic curve in its plane embedding by $3O$. Mark $A$ of order nine, let $C=3A$, and put
$ S=⟨A⟩={i A+j C : i,j in {-1,0,1}}. $
As in #web(grid+"#page=3")[Two cubic groups, §2], use the affine chart off the fixed line of negation. Its origin is $O$. Normalize $A,C$ to $(1,0),(0,1)$. The nine points are all finite, since $S$ has odd order. The vectors of $A,C$ are independent, since otherwise a line would contain $O,plus.minus A,plus.minus C$.

Write
$ A+C=(b,-1-b), quad A-C=(d,1+d). $
The other points are obtained by central inversion. The directions of all four opposite pairs are distinct. Through these nine points we have the pencil
$ h U(U^2-1)+k V(V^2-1)+a U^2 V+c U V^2=0 #eq(1) $
in affine coordinates $U,V$. The coefficients $a,c$ are determined linearly by $h,k$ using the two displayed points. Indeed both coordinates of each are nonzero and the directions differ. The parameter is $t=[h:k]$. Every smooth member has flex $O$ and negation is central inversion, by its tangent at the origin and the lines through the origin. Distinct members with one smooth intersect simply at $S$.

Write $A',C'$ for the same two marked points viewed on another smooth member $F$. The nine points on $F$ are still $i A'+j C'$ with the same labels by the chord law. Importantly, the relation $C=3A$ on $E$ need not persist on $F$. The relation $3C'=0$ does persist, as we show next.

#pagebreak()
= 3. Three common involutions

Each of the three points $O,plus.minus C$ on $E$ belongs to four triples in $S$ that pair up all eight other points. In fact for such a point $u$ the involution
$ P |-> 2u-P $
on $S$ has $u$ as its only fixed point. Each pair of other points sums to $2u=-u$ on $E$. Collinearity transfers to $F$.

On $F$ the sum of all nine points is zero by the four opposite pairs and $O$. On the other hand, adding the four pairs associated to $u$ and then $u$ itself gives $-3u$ in the group of $F$. Thus $O,plus.minus C'$ are all killed by three.

The two involutions associated to one of these three points on $E,F$ are induced by the *same* plane projectivity. Each involution is negation in the embedding with that point as flex origin. It acts on the nine points by the four transpositions just described. The projectivities coincide on a projective frame, for example $plus.minus A,plus.minus C$, hence agree everywhere.

#lemma(2,"The common axis",[
  For each $u in {O,C,-C}$, the three translates by $u$ of the nonidentity points of order two on $E$ lie on a line $L_u$. On $F$ the line meets its three translates at the corresponding flex. If both triples of flexes are on their respective real identity circles, the line contains at most one point of each identity circle.
])

Indeed a nonidentity projective involution in the plane over $CC$ has an isolated fixed point and a fixed line, from its two eigenspaces. For this involution the isolated fixed point is $u$, as every opposite pair is on a line through $u$ and a generic such line is invariant. The other three fixed points of each elliptic involution must lie on its fixed line. On a real circle group just one of the three nonidentity two-torsion points is present. Translation by $u$ preserves each identity circle. #ending

#pagebreak()
= 4. A real interval of pencil members

We need a first curve close to a real nodal degeneration. Take
$ E_lambda: quad X^3-3X Y^2-(X^2+Y^2)Z+lambda Z^3=0, $
with $O=[0:1:0]$. For small nonzero $lambda$ this is smooth. The member at zero has one isolated real node $[0:0:1]$, and the derivative in $lambda$ is nonzero there. Near zero we have
$ P_(lambda) (u)=[-sin u:cos u:Z_(lambda) (u)], $
$ Z_(lambda) (u)=sin(3u)+lambda Z_(lambda) (u)^3 $
on the branch near $sin(3u)$, with $u$ taken modulo $pi$. On the smooth members this parametrizes the entire real identity circle. The uniform additive group angle on the circle has expansion
$ alpha_(lambda) (u)=u-lambda/4 sin(6u)+O(lambda^2). #eq(2) $
See #web(grid+"#page=4")[Two cubic groups, §§3–4] for the derivation by normalizing the invariant differential. Equivalently, integrate $1/(1-3lambda Z_(lambda) (u)^2)$ from zero and rescale to period $pi$.

Mark $A$ at uniform angle $pi/9$, so $C=3A$ has angle $pi/3$. The points $O,plus.minus C$ are the three points on $Z=0$, since the equation and the differential are invariant under rotation by $2pi/3$ in $X,Y$. The labeled points continue analytically to $lambda=0$ by (2). All nine limit points are smooth and have raw angles $i pi/9$ for $0<=i<9$.

At this limit, the six marks off $Z=0$ have $abs(sin(3u))=sqrt(3)/2$. For a second small parameter $nu$, the ratio
$ (Z_(nu) (u))/(sin(3u)) $
is the same at all six angles because the defining branch is odd in $sin(3u)$.

#pagebreak()
= 5. Varying the marked angle

At $lambda=0$ rescale the $Z$ coordinate of the member $E_nu$ by the reciprocal of the common ratio in §4. It now contains the same nine points as the limit curve. It is a member of their pencil after normalization. Indeed it has the same negation, given by reflection in $Y$, and an odd equation in the chart centered at $O$. The uniform angle of the mark $A'$ on this new member is
$ pi/9-nu/4 sin(2pi/3)+O(nu^2). $
Its derivative in $nu$ is nonzero at zero and throughout a sufficiently small interval about zero.

Choose a small nonzero $nu$ in this interval. At this smooth second member the uniform angle of $A'$ has nonzero derivative with respect to the pencil parameter $t$. This follows by the chain rule, since we have just varied it with nonzero derivative along a path in that pencil. All points of $S$ lie on the real identity circle.

These properties persist for the pencil through $S$ on $E_lambda$ when $lambda$ is sufficiently small and nonzero. The normalized shape varies analytically, the second member stays smooth nearby, and the labeled sections stay on the identity component. On a small real interval of $t$ the group angle of $A'$ varies over an open interval. Here the local dependence of the angle is obtained by integrating the invariant differential along the smoothly varying circle, using a local lift and a consistent orientation.

#boxnote[
  #labelt[Two consequences.] For this fixed first curve the section $A'$ of the pencil is nontorsion over the function field, since an identity $[N]A'=O$ would force its angle to be locally constant. Also, for each sufficiently large multiple $l$ of three, the interval supplies an order-$l$ group containing $A'$ and $C'$, even after removing a fixed finite set of parameters.
]

For the second assertion, choose an angle in $(pi/l)ZZ$ in the image interval away from the finite excluded images. Since $C'$ has order three, it belongs to the same cyclic subgroup of the identity circle. This subgroup contains all of $S$.

#pagebreak()
= 6. The parameter curve

Let $Y$ be the algebraic parameter curve of normalized smooth cubics $E$ as in §2 with a marked point $A$ of order nine and $C=3A$. It is defined over $overline(QQ)$, using (1) with its two displayed coordinate conditions and the multiplication equations on the smooth family. We restrict to the open set where the normalization is defined.

Here are useful details about this description. A complex elliptic curve with origin and a point of exact order nine gives the normalized data by the complete embedding of $3O$. Conversely the data determine the marked elliptic curve. The only possible change between two embeddings preserving the marked curve is a projectivity, which is uniquely determined by the four marks $plus.minus A,plus.minus C$ in the normalization. An automorphism of the marked elliptic curve is therefore trivial.

The $j$ map has finite nonempty fibers, since each complex elliptic curve has finitely many points of order nine. The parameter curve is irreducible. Indeed we can write the lattice as $ZZ+ZZ tau$ with $tau$ in the upper half-plane and take $A$ to be the class of $1/9$ after choosing an oriented basis. Primitive vectors modulo nine form one orbit under integral changes of basis. The resulting holomorphic parametrization by the upper half-plane is surjective, by complex uniformization and the normalized Weierstrass embedding. Its image has irreducible Zariski closure. We may restrict further to the smooth locus of $Y$.

Denote by $B$ the surface of such parameters $e in Y$ and a second smooth pencil member $F$ of parameter $t$, distinct from the first curve. This is a Zariski open subset of $Y times bb(P)^1$, defined over $overline(QQ)$. After deleting finitely many $e$, the distinct excluded parameters in a fiber vary locally as a fixed number of distinct branches. Take the square-free part of the pencil discriminant over the function field and include the first member among the exclusions. Thus the map on complex points $B -> Y$ is a locally trivial bundle of punctured spheres.

#pagebreak()
= 7. A generic real choice

Fix $lambda$ real and sufficiently close to zero as in §5, with $j(E_lambda)$ transcendental. The first curve now determines a point $e$ of $Y$ generic over $overline(QQ)$, meaning that no proper closed subset defined over that field contains it. This choice is possible since the degeneration at zero is simply nodal and $j$ has a pole there. It avoids in particular all the finite exclusions in §6.

The pencil of second curves over our fixed $e$ also has nonconstant $j$. For clarity, at the limiting shape of §4 the nodal member is a simple degeneration within its own pencil. An independent member misses its node by Bézout since there are already nine smooth common points. Thus the derivative in the pencil parameter is nonzero at the node. Its spatial Hessian is nonsingular. The three equations consisting of the cubic and its two spatial derivatives can be solved for node and parameter at all sufficiently close shapes, by the implicit function theorem. Irreducibility and absence of other singularities persist near this member. This gives a simple nodal member and hence a pole of $j$ in our pencil.

Let $T$ be the punctured parameter line at the chosen $e$. Over $T$ the first elliptic curve $E$ is constant and $F$ varies. Over the algebraic closure of the function field they are nonisogenous, since any fixed isogeny degree out of $E$ gives only finitely many quotient curves. Both endomorphism rings are $ZZ$, since complex multiplication would give an algebraic $j$-invariant. This remains true under algebraically closed field extension.

We now keep $e$ fixed for the application of relative Manin–Mumford. In §§10–12 we will exploit its genericity and vary it once again. It matters that only one independently moving marked section, $A'$ on $F$, is required to be torsion at this stage.

#pagebreak()
= 8. Relative Manin–Mumford

Suppose infinitely many parameters in the real interval of §5 have $A'$ torsion and admit a mixed triple of torsion points of the two real identity circles. Denote the points by $p,q,w$, where $p$ is exclusive to $E$ and $w$ exclusive to $F$. Pass to one choice of side for $q$ occurring infinitely often. It may also be a shared point.

Consider the tuple
$ (A',p,q,w) $
in the product over $T$ of the indicated four elliptic curves. Its entries are torsion at all these parameters. Take an irreducible component $X$ of the Zariski closure of the tuples which dominates $T$. Actual tuples are dense in it after excluding the other components. The coordinates $p,q,w$ are generically distinct, with the same exclusions, and collinear.

By §5, $A'$ is nontorsion over the function field of $T$, so remains nontorsion over that of $X$. At the geometric generic point of $X$, extend this one entry to maximal lists independent modulo torsion, treating coordinates on $E$ and on $F$ separately. Let $r$ be the number of retained entries besides $A'$. Project $X$ to the product of those $1+r$ factors, with image $Z$. The image is closed by properness.

#labelt[Dimension.] The integral multiples of $Z$ have dense union in the product. Indeed at the geometric generic point its tuple generates a Zariski dense cyclic subgroup of its ambient fiber by independence and the endomorphism statements of §7. To see this, if the connected closure after taking a multiple is proper, project to a minimal list of factors with proper image. Deleting one factor then gives an isogeny from that image onto the others, yielding an integer dependence via an inverse up to multiplication. A one-factor proper connected image already gives torsion.

Thus #web(gh)[Gao and Habegger, Theorem 1] applies over the smooth irreducible base $T$ to this abelian scheme of relative dimension $1+r$. Since fiberwise torsion is dense in $Z$, it gives $dim Z>=1+r$.

#pagebreak()
= 9. A finite set of division equations

Since $A'$ is a section over the one-dimensional base, the dimension in §8 is at most $1+r$, hence equality holds. Each dropped entry satisfies a division equation, expressing a nonzero multiple of it as a fixed integral combination of the retained entries on the same side. These equations make the map to $Z$ finite. Over the geometric generic base point they cut out a finite union of translates of dimension $r$ in the three coordinates $p,q,w$. Consequently the collinearity identity holds on a whole such translate with the generic exclusions of §8. This is the same dimension argument as in #web(grid+"#page=15")[Two cubic groups, §14].

If one coordinate varied with the two others fixed, the whole curve of that coordinate would have to lie on a line. As the equations separate the two sides, the only other possibility with $r>0$ is a one-dimensional translate in the two coordinates on one side, both varying. The center on the opposite curve is exclusive.

Projection of the first curve of this pair from the center gives a degree-three map to a line. Both projections of the translate to the curve are isogenies up to translation. A nontrivial kernel would induce a nonidentity translation preserving the degree-three map. This would give a factorization through an elliptic quotient of degree at least two followed by a map of degree at least two to the line. Hence both kernels are trivial and the translate is the graph of an automorphism preserving the map. Its order divides three. Since the endomorphism ring is $ZZ$, order three would again give a translation. The identity gives only a repeated point.

We conclude that $r=0$. Clearing all denominators and torsion terms, for some fixed positive integer $N$ we have identities on $X$ of the following forms.
$ [N]p=O, quad [N]w=i A', #eq(3) $
$ [N]q=O quad "on" E, quad "or" quad [N]q=j A' quad "on" F . $
Only one choice for $q$ is used. The integers $i,j$ and $N$ are fixed for the infinitely many actual tuples on this component.

#pagebreak()
= 10. Letting the first curve vary again

Over the surface $B$ of §6 impose precisely the division equations (3) on the three marks. Their solution space is a finite étale cover of $B$ defined over $overline(QQ)$, since multiplication by $N$ is finite étale on an elliptic scheme in characteristic zero. In defining the cover we impose no collinearity yet.

#lemma(3,"Continuation of the incidence",[
  Some component of this cover contains an actual bad tuple on our fixed real first curve, and on that component the three marks are identically collinear in the determinant sense.
])

Take an irreducible component over $overline(QQ)$ containing infinitely many of the actual tuples in §9, at infinitely many distinct values of $t$. Their images in $B$ are Zariski dense *over $overline(QQ)$*. Indeed a closed subset defined over this field containing them would contain the entire fiber above $e$, by infinitude. Since $e$ is generic over that field, it would be all of $B$. Equivalently a nonzero polynomial in $t$ with regular coefficients on an affine open of $Y$ cannot vanish at infinitely many such values unless every coefficient vanishes at $e$ and hence identically.

The covering component has dimension two, and the map is finite. Thus the tuples are dense over $overline(QQ)$ on this component as well. Collinearity is a closed equation over that field. The identity therefore holds on the component, also after extension to $CC$. #ending

Choose one actual tuple on this component with two distinct exclusive marks $p,w$. We may continue the three division points along any loop in $B$ based at its parameters. The continued tuple is automatically collinear by the lemma. The cover is finite étale over a smooth base, so distinct components are disjoint.

The important consequence of the lemma is permission to move $E$ while keeping the equations satisfied. The selected torsion parameter $t$ itself need not remain on a locus of torsion of $A'$ as we continue around a loop.

#pagebreak()
= 11. Two loops acting only on the first curve

Use a positively oriented basis $e_1,e_2$ of the integral homology of our first curve. Take $e_1$ to be the class of its real identity circle oriented so that $A=e_1/9$ under the lattice description of torsion. This is a primitive class, since the identity circle is a connected real subtorus of the complex torus. Identify torsion with rational homology modulo integral homology.

#lemma(4,"Two transvections",[
  The action of loops in $B$ on the data in (3) includes the following two actions on the $E$-torsion, each fixing all the division points on $F$,
  $ T_(v) (z)=z+det(z,v)v, quad v=e_1, e_1+9e_2. #eq(4) $
])

Use the small punctured $lambda$ disk from §§4–5. The nine marks on the first curve extend analytically to the central nodal member. In particular this follows for $A$ by solving (2) at the fixed uniform angle $pi/9$, and for all the marks by the same construction at their respective angles. These analytic branches continue to satisfy the multiplication equations off zero by analytic continuation from the real interval. The normalization is regular at the limit.

Choose a fixed second pencil parameter giving a smooth curve over the entire small disk, including the center, as in §5. The second curve and its marked sections extend over the disk. Its $N$-torsion and solutions of (3) on that side have trivial monodromy about zero, because their covers extend as finite étale covers of the disk.

On the first curve a circuit about zero has the monodromy of a simple irreducible node, a primitive transvection on integral homology. See the #web(eper)[type $I_1$ formula] or the annulus argument in #web(grid+"#page=12")[Two cubic groups, §11]. The real circle persists as a continuous cycle by the formula for $P_(lambda) (u)$ with real $u$ and complex $lambda$. It is fixed by that transvection. Thus the primitive direction is $e_1$ up to sign. Reverse the circuit if needed to get (4).

#pagebreak()
= 12. Changing the vanishing direction

In §11 we used a fixed nearby parameter for $F$. From the chosen actual tuple we can first move $F$ to that parameter within the punctured sphere above our fixed $e$, and return along the reverse path. This leaves the action on the first curve unchanged and still gives the identity permutation on all second-curve division data. The punctured $lambda$ disk can be taken sufficiently small to avoid the finitely many base exclusions in §6, since the nonconstant parameter map extends to the normalized nodal limit in the projective parameter space.

The monodromy on the first curve over the marked parameter curve $Y$ contains every matrix in $sl_(2) (ZZ)$ fixing the class of $e_1/9$. In the uniformization of §6, a basis change of this kind gives a second description of the same marked curve. Connect the two lattice descriptions by a path of marked lattices. The path can avoid all omitted parameters since their preimages in the upper half-plane are discrete. By uniqueness of the normalized marking the resulting path in $Y$ is a loop, and its action on homology realizes the basis change, up to reversing the path. This is the usual lattice description of the monodromy for a marked point. See #web(hain)[Hain on complex uniformization] for the lattice conventions.

In particular we can use
$ M=mat(1,0;9,1). $
The bundle in §6 has connected fibers, so any such loop lifts to a loop in $B$, closing a lifted path within its final fiber if necessary. Conjugate the circuit of §11 by such a loop. The action on the second data remains the identity, and on the first curve the direction of the transvection becomes $M e_1=e_1+9e_2$. This proves Lemma 4. #ending

#boxnote[
  #labelt[Why the conjugate is needed.] The original circuit fixes every point of the real identity circle. The conjugate can move a real torsion mark while leaving the second curve’s division points unchanged at the base parameters.
]

#pagebreak()
= 13. A line containing an orbit

Return to the chosen tuple of §10. Let $L$ be the line through $p,q,w$. We claim that every image of $p$ under the two transformations in (4) and their compositions lies on $L$.

If $q$ is on the second side, both $q,w$ are fixed and distinct, so the claim follows directly from Lemma 3.

Suppose $q$ is on the first side. Vary $t$ in a small disk keeping $e$ fixed. The branch of (3) has $p,q$ constant, whereas $w(t)$ is nonconstant. Otherwise $w$ would be a common point of every pencil member and therefore lie on $E$, contrary to exclusivity at our tuple. In particular $w(t)$ gives at least two distinct points of $L$.

Transport any of the loops of Lemma 4 to each nearby parameter by the short path in this disk and its reverse. The action on $p,q$ is the same at every parameter, since $E$ has remained fixed on that short path. The continuation fixes $w(t)$, since the original action on all such division data was trivial. Hence by Lemma 3 the line through the two transformed points contains the entire varying set of $w(t)$. The transformed points are distinct by invertibility on the first torsion group. Their line must therefore equal $L$.

This proves the claim in both cases. We use here that the collinearity identity holds on a whole component over $B$. The nearby values of $w(t)$ need only be division points of the moving section, with no restriction to a real circle or a finite subgroup during continuation.

#thm[
  Write $p=alpha e_1$ modulo the integral lattice, with $alpha in QQ$ since the original $p$ is torsion in the real identity circle of $E$. We have $9alpha in.not ZZ$ since $p$ is outside $S$. For $v=e_1+9e_2$, powers of $T_v$ give precisely the marks
  $ p+j (9alpha)v quad (j in ZZ). $
  Thus the order of $9alpha$ modulo one is either two or three, by Bézout.
]

#pagebreak()
= 14. The orbit of size three

If $9alpha$ has order three, the three distinct collinear points in §13 sum to $3p$ in $E$. This is impossible, since collinear points sum to zero while $p$ is outside the identity subgroup of order nine.

If $9alpha$ has order two, write
$ p=u+e_1/2, quad u in S. $
Both transformations in (4) fix $u$. Applying the second to $p$, then also using the first, gives on $L$ the three points
$ u+e_1/2, quad u+e_2/2, quad u+(e_1+e_2)/2. $
The sum is $3u$, which must vanish. Therefore $u in {O,C,-C}$. The line $L$ is the common fixed line $L_u$ of Lemma 2.

But the original triple was made of three distinct points in the union of the two real identity circles. Lemma 2 allows only one mark from each circle on $L_u$. This is the final contradiction.

It follows that there are at most finitely many parameters in the real interval with torsion $A'$ and any mixed triple of the specified kind. By §5 every sufficiently large multiple of three supplies the required second group. This proves Theorem 1. #ending

#boxnote[
  #labelt[Uniformity in the first order.] The exceptional set does not depend on $m$. In §8 we allowed any torsion points of the first real identity circle and made no choice of their orders. This is what permits an arbitrary multiple of nine in Theorem 1.
]

The theorem gives neither an effective threshold on $l$ nor explicit coordinates for the generic first cubic. The earlier #web(nine+"#page=17")[explicit family] remains available with extra arithmetic restrictions. The present argument uses the published relative theorem over the complex numbers, and does not use a uniform bound for torsion intersections in varying semiabelian varieties.

#pagebreak()
= 15. Counting the pairs

Let the two group orders be $m,l$ in either orientation, with one a multiple of nine and the other a sufficiently large multiple of three. There are exactly
$ m^2-3m+6, quad l^2-3l+6 $
ordered distinct collinear triples internal to the groups, by inclusion-exclusion among the pair equalities of zero sums. We have counted the triples of the order-nine subgroup twice. Their number is $9^2-3 dot 9+6=60$. There are no other triples to consider.

With $n=m+l-9$ and no four collinear, a rich ordered pair has exactly one third point. Thus the number of such pairs is
$ R(P)=m^2+l^2-3n-75 . #eq(5) $
Since any other cubic meets each chosen component in at most nine points, the maximum cubic size is $max(m,l)$ once the latter exceeds eighteen. The same applies to the zero sets of arbitrary nonzero polynomials of degree at most three.

#labelt[Application to Green 69.] Fix
$ 1/2<x<1, quad y=1-x, quad delta=x^2+y^2, quad
  D=(3-18y)/(2(x-y)). $
For $m=x n+d$ and $l=y n+9-d$, substituting into (5) gives
$ R(P)-delta n^2=2(x-y)(d-D)n+d^2+(9-d)^2-75. #eq(6) $
Every fixed interval of $d$ values separated from and above $D$ therefore meets the density condition for all sufficiently large $n$. On any such bounded interval $m>l$ eventually.

This proves the assertion used in #web(tangent+"#page=18")[Tangent orders, §17] about a positive proportion of sizes with the same guarantee at line caps three and four. It also removes a large progression cost for rational $x$.

#pagebreak()
= 16. Rational fractions at cap three

Let $x=p/t$ in lowest terms, $q=t-p$. Write $m_(3) (n)$ for the minimum possible largest cubic size at line cap three and rich-pair density at least $delta$. Use either all nonzero polynomial curves of degree at most three or only irreducible cubics of degree three.

#theorem(5,"A three-step bound",[
  For any such rational $x$ we have
  $ liminf_(n->infinity)(m_(3) (n)-x n)<=D+3/t. $
  For all sufficiently large denominators the lower limit belongs to the interval
  $ [ceil(t D)/t, (3 ceil(t D/3))/t]. #eq(7) $
  It is an integral multiple of $1/t$, so at most three possibilities remain. If $ceil(t D)$ is divisible by three, the interval has just one point.
])

Indeed $t d=q m-p l+9p$. If $p$ is prime to three, take $m=9u$, $l=3v$. The common divisor of $9q,3p$ is three. If three divides $p$, interchange the divisibilities by taking $m=3u$, $l=9v$. Now the common divisor of $3q,9p$ is three. In either case every integer multiple of three occurs as $t d$ with $u,v$ arbitrarily large positive integers, by adding positive multiples of a solution to the homogeneous equation.

Take the first such integer strictly above $t D$. This gives the first assertion by (6). For (7), the lower bound is #web(roundnote+"#page=2")[Integer rounding, Theorem 1]. If $t D$ is itself divisible by three, we may take $d=D$ for large denominators. Indeed with $Delta=p-q$ we have
$ t D=3Delta/2-3q-(12q^2)/Delta. $
Its integrality implies $Delta divides 24$, so as $t$ grows in this case $D=3/2-6q/Delta$ tends to minus infinity. The constant term of (6) is then positive. This proves (7). #ending
