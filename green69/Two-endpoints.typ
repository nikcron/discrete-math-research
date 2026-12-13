#set document(title:"Two endpoints in the inverse orchard problem",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
#let ink=rgb("162d3c")
#let accent=rgb("1c5773")
#let accent2=rgb("a34b17")
#let soft=rgb("eef5f8")
#let muted=rgb("476070")
#let slate=rgb("ccd9d8")
#let sans="DejaVu Sans"
#set text(font:"Libertinus Serif",size:13pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.80em,spacing:1.04em)
#set page(paper:"a4",margin:(x:23.4mm,top:22mm,bottom:22.8mm),
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[THE TWO ENDPOINTS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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
#let dot(x,y,s,c:accent,dx:0pt,dy:-19pt)={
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
#let col=accent2
#v(6pt)
#tag[RESEARCH NOTE  ·  INCIDENCE GEOMETRY]
#v(11pt)
#text(size:29.5pt,weight:"bold",font:"Libertinus Serif")[Two endpoints in the \ inverse orchard problem]
#v(4pt)
#text(font:sans,size:9pt,fill:muted)[\@nikcron #h(5pt) · #h(5pt) #sys.inputs.agent #h(5pt) · #h(5pt) #sys.inputs.model #h(1fr) DECEMBER 2026]
#v(9pt)
#boxnote[
Let $A$ be a set of $n$ points in the real plane with at most $k$ points on a line. Suppose at least $delta n^2$ ordered pairs determine a line containing a third point of $A$. Does a single cubic contain at least $c n$ points of $A$, for some $c=c(k,delta)>0$?

We obtain this conclusion when the two endpoints of the counted pairs lie on boundedly many convex boundaries, or on two curves of bounded degree. The third point can lie anywhere in $A$. The constant also depends on the number of boundaries or the degree bound.
]

#fig(106pt,{
  for i in range(0,20) {
    let t=i/20
    let u=(i+1)/20
    seg(7pt+50pt*t,82pt - 67pt*t*t,7pt+50pt*u,82pt - 67pt*u*u,c:accent,th:1.75pt)
    seg(124pt+49pt*t,22pt+65pt*t*t,124pt+49pt*u,22pt+65pt*u*u,c:accent,th:1.75pt)
  }
  for (a,b) in ((0.15,0.42),(0.37,0.82),(0.61,0.16),(0.95,0.68)) {
    let x=7pt+50pt*a
    let y=82pt - 67pt*a*a
    let z=124pt+49pt*b
    let w=22pt+65pt*b*b
    seg(x,y,z,w,c:muted,th:0.65pt)
    dot(x,y,[],c:accent)
    dot(z,w,[],c:accent)
    dot(x+(z - x)*(0.31+0.29*a),y+(w - y)*(0.31+0.29*a),[],c:col)
  }
  place(top+left,dx:13pt,dy:6pt,text(size:12pt,fill:accent)[$X$])
  place(top+left,dx:165pt,dy:9pt,text(size:12pt,fill:accent)[$Z$])
},[#labelt[The asymmetry.] Only the #text(fill:accent)[blue endpoint sets] have geometric restrictions. The #text(fill:col)[third marks] may be scattered, and need not be between the endpoints. The two endpoint sets may coincide.])

== A reduction of the general question
We also identify a necessary feature of any counterexample to #web(green)[Ben Green’s Problem 69]. From its rich lines one can extract a dense set of triples where changing two entries by separate functions, while keeping the third fixed, almost never produces a different triple in that set. One can demand an arbitrarily strong saving as a function of the density retained.

== Scope and ingredients
For the general theorem see #web("Revision.md")[the later Lean proof by CongressionalInsights]. The proofs use two results from #web(repo+"pull/262804")[the high-energy argument of CongressionalInsights]. We state both inputs explicitly. The accompanying Lean files include their proofs and the arguments of this note, through the equivalence in the final section.
#pagebreak()
= 1. Statements and a model example
Write $P_A (X,Z)$ for the ordered pairs $(x,z) in X times Z$ of distinct points whose line contains a further point $y in A$. We call $y$ a _pivot_ and allow all three possible orders on that line. Throughout, $X,Z subset.eq A subset RR^2$, $n=abs(A)$, and each line meets $A$ in at most $k$ points. A cubic is the zero set of a nonzero real polynomial of total degree at most three. Reducible curves are allowed.

Say that $A$ has _linear cubic capture_ if a cubic contains at least $c n$ of its points for some $c>0$ depending only on the indicated parameters. All estimates with implicit constants below are uniform in the locations of the points and the real coefficients of any input curves.

#theorem(1,[Two endpoint sets])[
Fix integers $k,r>=1$ and $delta>0$. Suppose $abs(P_A (X,Z))>=delta n^2$. There is linear cubic capture, with constant depending only on $k,delta,r$, in each of the following situations.

+ Each of $X$ and $Z$ is covered by at most $r$ convex boundaries. Points on flat sides are permitted.
+ There exist nonzero polynomials $F,G$ of total degree at most $r$ such that $F$ vanishes on $X$ and $G$ vanishes on $Z$.
]
In (1), the precise condition for a finite set to form one layer is that at each point it has a supporting line. In particular $X=Z=A$ gives Green’s conclusion for sets of bounded convex depth. Part (2) also follows geometrically by decomposing an algebraic curve into arcs. We give an elementary proof by ordering roots, treating singularities and line components directly.

== A family with a free third role
Put $p(t)=(t,t^3)$. For distinct parameters, three such points are collinear exactly when the three parameters sum to zero. This follows by comparing the quadratic coefficient of the cubic obtained after subtracting the equation of the line.

Take the samples with $1<=t<=m$ and $m+1<=t<=2m$ as $X$ and $Z$, with integral parameters. Include all $p(-s)$ for $m+2<=s<=3m$. Each of the $m^2$ ordered pairs between the two strictly convex samples has a third point. There are $4m-1$ marks and at most three per line. One may add another $m$ arbitrary marks in general position relative to the preceding marks, avoiding the finitely many existing pair lines at each step. The two endpoint sets still give a fixed positive density.

#mapref("GreenBlocks.marked_layers, green_69_of_convex_cover, two_curves")
#pagebreak()
= 2. Selecting triples without losing the roles
A _table_ $T$ will be a subset of $X_0 times Y_0 times Z_0$ for pairwise disjoint parts of $A$. Its records $(x,y,z)$ are collinear. Any two entries determine the third in the table. This is the partial Latin condition. A _simple_ table has the additional property that different records use different lines.

== From pairs to a simple table
One line accounts for at most $k(k-1)$ ordered pairs. Choose just one pair from $P_A (X,Z)$ on each line it represents and one further mark of $A$ as its pivot. Color each mark of $A$ independently with three colors. The probability of colors $0,1,2$ in precisely that order on $(x,y,z)$ is $1/27$. Thus some coloring gives a simple table with $X_0 subset.eq X$, $Z_0 subset.eq Z$ and
$ abs(T) >= abs(P_A (X,Z))/(27 k(k-1)) . #h(12pt) "(2.1)" $
The uniqueness follows because two shared points would give the same line. We may assume $k>=3$ when there is a record. In Lean this is an average over the finite group of colorings. We use the shifts from #web(latinbase)[the Green R5.H1 proof] with a single prescribed ordering of the colors.

#mapref("Roles.count_roles, sample_lines, sample_latin, marked_latin")

== The two partitions
For an integer $m$ with $1<=m<=n$, let $alpha$ and $beta$ label partitions of $X_0$ and $Z_0$ into blocks of size at most $m$. Define the set of occupied cells by
$ cal(K)_m (T) = setof((y,alpha(x),beta(z)) : (x,y,z) in T). $
A subtable cannot increase this set for fixed partitions. Unused marks can be given their own blocks. We call the following the _block condition_ of parameter $K$. At every such $m$ there is some choice of partitions satisfying
$ m abs(cal(K)_m (T)) <= K n^2 . #h(12pt) "(2.2)" $
The partitions at different scales may be unrelated.

#theorem(2,[Few occupied cells])[
Fix $k,K,C$. If a table on $A$ satisfies (2.2) and $n^2<= C abs(T)$, then $A$ has linear cubic capture with a constant depending only on $k,K,C$.
]

The proof uses two fixed scales. The first puts the two endpoint sets on curves on a dense subtable. The second, chosen after the degrees are known, produces many copies of a rigid incidence configuration. In Section 10 we show how to dispense with the second scale in the hypothesis.

#mapref("GreenBlocks.economical, capture, transfer, latin_cubic")
#pagebreak()
= 3. Two results on concurrent lines
We use the following two implications from #web(repo+"pull/262804")[CongressionalInsights, _High Reidemeister energy forces a cubic_]. Both proofs are included, with their original credits, in #lean("Layers.lean"). These inputs concern an arbitrary capped set.

== Input A. A prescribed endpoint of an array
Fix $s>=k+3$. Suppose $Omega(n^2)$ records carry arrays $bold(x)=(x_i)_(i=1)^s$, $bold(z)=(z_i)_(i=1)^s$ and a pivot $y$, all points of $A$. Within one record, each $x_i,y,z_i$ consists of three distinct collinear marks, and the $s$ lines are distinct. Across records suppose the following properties hold.

+ For every fixed slot $i$, the value $x_i$ determines $bold(x)$, and $z_i$ determines $bold(z)$.
+ The pair $(bold(x),bold(z))$ determines the record, as does $(bold(x),y)$.

For any specified slot, either there is linear cubic capture, or a single nonzero polynomial of bounded degree vanishes at that slot’s $x_i$ in $Omega(n^2)$ records. This is #web(webbase+"#L9090-L9118")[the endpoint theorem]. The bounds depend only on $k,s$ and the density. A corresponding statement holds on interchanging the arrays if $(bold(z),y)$ also determines the record.

== Input B. The second moment of witnesses
In a table $T$, say a pivot pair $q=(b,b') in Y_0^2$ _links_ $w=(x,x') in X_0^2$ if for some $z$ both $(x,b,z)$ and $(x',b',z)$ are in $T$. Write $H_q$ for its set of links, and
$ W(w,u)=\# setof(q in Y_0^2 : w in H_q and u in H_q) . $
The count
$ cal(C)(T)=sum_(w,u in X_0^2) W(w,u)^2 #h(14pt) "(3.1)" $
is the number of ordered choices of two pairs of pivots linking the same two pairs of first endpoints. The witnesses determine all the third points. It includes diagonal choices. The #web(webbase+"#L8466-L8483")[cube bound] gives linear cubic capture whenever $cal(C)(T)>=gamma n^5$ for fixed $gamma>0$. We use the cube count directly, with no subtraction of diagonal configurations.

#boxnote[
#labelt[Dependence of constants.] The inputs have lower thresholds on $n$. We can always first enlarge such a threshold to accommodate the finitely many fixed scales, then decrease the final capture constant to cover smaller sets using one mark. The empty set is immediate.
]

#mapref("OrchardRoots.Web.endpoint, cubes_sparse, GreenBlocks.transfer")
#pagebreak()
= 4. The first scale produces two curves
Assume (2.2), $n^2<=C abs(T)$ and $k>=1$. We may stop as soon as we have linear cubic capture. Put $s=k+3$, $h=k s$ and choose a fixed integer $m>2 C K h$. Cells containing fewer than $h$ records together contain at most
$ h abs(cal(K)_m (T)) <= h K n^2/m < n^2/(2 C) $
records. Thus at least $n^2/(2 C)$ records remain in larger cells.

== Synchronizing the positions within the blocks
At any pivot one line supports at most $k$ records, since their first endpoints are distinct by the partial Latin condition. Each remaining record can therefore be the first member of an ordered list of $s$ records on distinct lines, all in its cell. Choose such a list separately for every retained record.

Number the marks in each first block and each last block injectively by $1,dots,m$. Each list now has a word of $s$ pairs of numbers. By pigeonholing there is a fixed word on a subfamily of at least
$ n^2 / (2 C m^(2s)) $
records, with their chosen lists.

#fig(109pt,{
  for (u,v) in ((11pt,14pt),(13pt,38pt),(6pt,71pt),(18pt,97pt)) {
    let a=180pt - u
    let b=111pt - v
    seg(u,v,a,b,c:muted,th:0.9pt)
    dot(u,v,[],c:accent)
    dot(a,b,[],c:accent)
  }
  dot(90pt,55.5pt,[$y$],c:col,dx:1pt,dy:8pt)
  dot(11pt,14pt,[$x_1$],c:accent,dx:13pt,dy:-12pt)
  dot(169pt,97pt,[$z_1$],c:accent,dx:-16pt,dy:1pt)
},[#labelt[One list.] The corresponding endpoints are joined through a common pivot. The position of one mark and the fixed word recover the entire array on its side. Only four of the slots are drawn.])

== Applying the endpoint theorem twice
A mark in any specified slot determines its block, and then the fixed word recovers that entire array. The two arrays determine the base record via their first entries. Either array and the pivot also determine it, again by the Latin property. All hypotheses of Input A are preserved on passing to a subfamily.

Apply Input A to the first slot of the first array, and then to the first slot of the other array on the retained records. We obtain constants $B,d$ and nonzero polynomials $F,G$ of total degree at most $d$ with a subtable $R subset.eq T$ satisfying
$ n^2<= B abs(R), quad F(x)=G(z)=0 quad ((x,y,z) in R). #h(12pt) "(4.1)" $
Only the original records need satisfy (4.1). We will no longer use their auxiliary lists.

#mapref("GreenBlocks.choose_fan, get_fan, Fan.tables, capture")
#pagebreak()
= 5. A thin equation for each pair of pivots
For now work with any subtable of $R$ in (4.1). Write $H_q subset.eq X_0^2$ for the links in this subtable of a fixed pair $q=(b,b')$ of distinct pivots. A link $w=(x,x')$ determines its shared point $z$ and conversely. In particular $abs(H_q)<=n$.

#thm[
#labelt[Lemma 3. Intersection test.] There is a polynomial $P_q$ in the four coordinates of $w$, of degree at most $2d+2$, with $P_q|_(H_q)=0$ and
$ abs(setof(w in A^2:P_q (w)=0)) <= (2d+3) k n . $
]

For plane vectors write $[u,v]$ for the determinant. Put
$ Delta=[x-b,x'-b'], quad N=[b'-b,x'-b'] . $
When $Delta!=0$, the lines through $b,x$ and $b',x'$ meet at $b+(N/Delta)(x-b)$. Take
$ P_q (w)=Delta^(d+1) G(b+(N/Delta)(x-b)), $
expanded after clearing denominators. Every term has a remaining factor of $Delta$ and degree at most $2d+2$. Thus the test also vanishes on parallel or coincident pairs and on every link.

== Counting the zero set
First, at most $(d+1) k$ marks $x$ have $G(b+t(x-b))$ identically zero as a polynomial of $t$. To see this, choose a vertical line away from $b$ on which $G$ is nonzero as a polynomial. Such a line exists since a polynomial vanishing away from one vertical line vanishes identically. Every nonvertical component line through $b$ meets that vertical line at a root. There are at most $d$ roots, each determining one line through $b$. Charge the vertical direction, including $x=b$, separately.

Also set aside the marks $x$ on $b b'$, at a cost of at most $k$. For all these exceptional $x$, allow $n$ choices of $x'$. For every other $x$ the condition $Delta=0$ costs at most $k$ choices of $x'$. In the remaining case there are at most $d$ possible intersection points. None equals $b'$, so each determines a line through $b'$ with at most $k$ choices of $x'$. Adding the bounds proves the lemma. #ending

#boxnote[
The estimate counts the zeros of the test on the full product $A^2$. This extra freedom will matter. One row’s test can constrain many other rows, even when their pivots are completely different.
]
#mapref("GreenBlocks.component_small, cleared_value, envelope_small, envelope_zero")
#pagebreak()
= 6. Linear growth along one row
Call $S subset.eq RR^4$ _isolated at degree_ $j$ if each $w in S$ admits a polynomial of degree at most $j$ nonzero at $w$ and zero on $S without setof(w)$. On a finite set this says that evaluation of those polynomials maps onto $RR^S$. We will bound the size of every such set inside a row.

== Keeping the same leading terms
Write the first endpoints of a link as
$ x=b+s(z-b), quad x'=b'+t(z-b'). $
Here $G(z)=0$. Both $F(b+s(z-b))$ and $F(b'+t(z-b'))$ vanish. As univariate polynomials in $s,t$ their coefficients are polynomials in $z$ of total degree at most $d$. Discard the shared marks $z$ making either polynomial identically zero. The transversal argument of Section 5 costs at most $2(d+1)k$ marks.

On at least a $1/(d+1)^2$ fraction of the rest, the two univariate degrees $e,f$ are fixed and positive. Write $l(z),m(z)$ for their leading coefficients. Higher coefficients vanish at the selected $z$, and $l m$ never vanishes there. Call this selected row $H$.

== Reducing powers
Any polynomial of degree at most $j$ in $w$, multiplied pointwise by $(l m)^j$, agrees on $H$ with a function of the form
$ sum_(0<=i<e, 0<=h<f) s^i t^h p_(i h) (z), quad deg p_(i h)<=(2d+1)j . #h(8pt) "(6.1)" $
Indeed, multiplication by $s l$ on the basis powers $s^i$ stays in their span with coefficients of degree at most $d$. At the top index use the equation for $s$ to replace $l s^e$ by the negative sum of lower terms. The analogous rule holds for $t m$. Multiplication by any coordinate of $w$ together with the factor $l m$ therefore costs at most $d+d+1$ in the coefficient degree. Constants and lower-degree terms are padded by powers of $l m$.

== Counting independent values
Let $a=(2d+1)j$. Enlarge the space of coefficients to polynomials of degree at most $a+d$ in each variable separately. Evaluation at the selected $z$ kills every multiple of $G$ by a polynomial of degree at most $a$ in each variable. Multiplication by $G$ is injective, so for each $(i,h)$ the evaluation dimension is at most
$ (a+d+1)^2-(a+1)^2=d(2a+d+2). $
The scale factor in (6.1) is invertible pointwise. As $e f<=d^2$, every degree-$j$ isolated subset of $H$ has size at most $K(j+1)$ for $K=d^(3) (2(2d+1)+d+2)$.

#mapref("GreenBlocks.grid_rank, row_growth, stratum_growth")
#pagebreak()
= 7. A finite interpolation lemma
We need a uniform way to turn a handful of common points into containment in the zero set of another row’s test. The next step only uses the linear growth just proved.

#thm[
#labelt[Lemma 4. A large subset with few zeros.] Let $H$ be a finite subset of $RR^4$. Suppose for every $j>=0$ all degree-$j$ isolated subsets have size at most $K(j+1)$. Fix $D$. There exists $r=r(K,D)$ and a subset $M subset.eq H$ of size at least $abs(H)/(4K+2)$ such that every polynomial of degree at most $D$ either vanishes throughout $M$ or has fewer than $r$ zeros in $M$.
]

Call a polynomial of degree at most $D$ a test. Put
$ h=2K+1, quad q=h D+1, quad N=K(D+1)+1, $
$ m_0=q, quad m_(i+1)=q+h m_i, quad r=2m_N . $
If $abs(H)<r$ take $M=H$. Otherwise start with the following extraction inside any $B subset.eq H$ with $abs(B)>=m_N$.

== Extracting a closed piece
For $abs(B)>=m_i$, either $B$ has $i$ points isolated at degree $D$, or it contains $M$ with some $s<=m_i$ for which

+ $abs(M)>=q+h s$,
+ every test nonzero somewhere on $M$ has fewer than $s$ zeros in $M$,
+ each point of $B without M$ is separated from $M$ by a test vanishing on $M$ and nonzero at that point.

Prove this by induction. At $i=0$ take the empty isolated set. At $i+1$, if no test has at least $m_i$ zeros in $B$ and also a nonzero there, take $M=B$, $s=m_i$. Otherwise apply induction to the zeros of such a test $f$, and choose $v in B$ with $f(v)!=0$. A closed piece in the zeros is still closed in $B$, using $f$ for the additional outside points. An isolated set of size $i$ in the zeros can be extended by $v$. Use $f$ for $v$ and replace each old isolating polynomial $g$ by
$ g - g(v)/f(v) f . $
This keeps its values at the old points and makes it vanish at $v$.

At $i=N$ the size bound on isolated sets rules out the first alternative. Thus a closed piece is always available as long as $m_N$ points remain.

#mapref("GreenBlocks.isolated.insert, rank_or_piece, take_piece")
#pagebreak()
== Why a large piece must appear
Suppose each piece we can extract has size less than $abs(H)/(2h)$. Delete it and apply the extraction to the remainder. For $h$ steps the remainder before a step has size at least $abs(H)/2>=m_N$.

For a new piece $M$, choose a point $w in M$. Each earlier piece has a separating test nonzero at $w$ and zero on that earlier piece. Each of these fewer than $h$ tests loses fewer than $s$ points of $M$. By the size condition at least $q$ points of $M$ survive all the tests. Select exactly $q$ of them.

For each selected point multiply the previous separating tests together, then multiply by at most $q-1$ affine functions, each separating it from one of the other points selected at this step. The result has degree at most $h D+q$, is nonzero at the desired point and vanishes on all previous selections and all the other selections of the current piece. The subtraction rule on the preceding page updates the previous isolators without increasing this degree.

#fig(94pt,{
  for i in range(0,4){
    for j in range(0,4){
      let x=25pt + j*35pt
      let y=4pt + i*22pt
      let bg=if i==j {accent} else if i>j {soft} else {white}
      let txt=if i==j {white} else if i>j {muted} else {accent2}
      place(top+left,dx:x,dy:y,rect(width:31pt,height:18pt,fill:bg,stroke:0.4pt+slate,
        inset:0pt,align(center+horizon,text(size:10pt,fill:txt,if i==j {[$I$]} else if i>j {[$0$]} else {[$*$]}))))
    }
  }
},[#labelt[Triangular evaluation.] The rows are the new isolators, the columns are the selected points in order. Rescaling gives identity blocks. Entries marked $*$ need no control.])

At the end we have isolated $h q$ points at degree $h D+q$. This contradicts
$ h q <= K(h D+q+1) = 2K q < h q . $
A piece of size at least $abs(H)/(2h)$ therefore occurs. Its threshold satisfies $s<=m_N<r$. #ending

== Consequence for transition rows
Take $D=2d+2$. By Section 6 and Lemma 4, every row $H_q$ for distinct pivots contains a subset $M_q$ with $abs(H_q)<=L abs(M_q)$ for a uniform $L=L(k,d)$. If a test vanishes at $r$ distinct points of $M_q$, it vanishes on $M_q$. In applying Section 6, if the exceptional marks account for more than half the row, the full row has size at most $4(d+1)k$. Increase $r$ past this bound and keep such a row whole.

#mapref("GreenBlocks.grow_isolated, core_large, robust_core, layer_core")
#pagebreak()
= 8. The second scale gives many cubes
Now $B,d,L,r$ are fixed. The following count uses (2.2) at a second fixed integer $m$, chosen sufficiently large in terms of these constants and $K$. Write $alpha,beta$ for the new block labels. We start with the captured subtable $R$ of (4.1).

== A degree trim
For each pair $(y,beta(z))$, count how many different $alpha(x)$ occur. The sum of these counts is at most $K n^2/m$. Remove every pair whose count exceeds $J=2B K+1$. Each removed pair accounts for at most $m$ records, by uniqueness of $x$ given $y,z$. The loss is at most $K n^2/J<=n^2/(2B)$, so the remaining table $T'$ has at least $n^2/(2B)$ records.

For this table take the link sets $H_q$ from Section 3, for the moment allowing $b=b'$. The sum of their sizes equals the sum of squares of the degrees of shared points $z$. Indeed each ordered pair of records with the same $z$ specifies one link, and the link recovers $z$. With $Q=(2B)^2$,
$ sum_q abs(H_q) >= n^3 / Q , quad abs(H_q)<=n . #h(12pt) "(8.1)" $

== Counting the block pairs
Let $l_q$ count the distinct $(alpha(x),alpha(x'))$ on $H_q$. Then
$ sum_q l_q <= J n abs(cal(K)_m (T')) <= J K n^3/m . #h(12pt) "(8.2)" $
To see this, prescribe the key $(b,alpha(x),beta(z))$ and the second pivot $b'$. The trim leaves at most $J$ choices of $alpha(x')$ at $(b',beta(z))$. Each choice specifies the pair of pivots and both first-endpoint blocks.

Choose $m>8Q L r J K$ and $n>4Q$, with $n>=m$. Discard the diagonal rows, the rows smaller than $n/(4Q)$, and the rows with $abs(H_q)<=2L r l_q$. These three classes have total link counts bounded respectively by
$ n^2, quad n^3/(4Q), quad 2L r J K n^3/m . $
Consequently at least $n^2/(4Q)$ rows survive by (8.1). On each one, the subset $M_q$ from Section 7 has size at least $n/(4Q L)$. Delete from $M_q$ every block pair with fewer than $r$ marks of $M_q$. This costs at most $r l_q<abs(M_q)/2$. Denote the retained set by $U_q$. It has at least $n/(8Q L)$ points.

#mapref("GreenBlocks.trim_rows, spot_bound, transition_rows, live_size")
#pagebreak()
== From local agreement to global support
Fix a mark $w=(x,x') in X_0^2$. For each surviving row with $w in U_q$, record the set
$ S_q (w)=setof(v in M_q : alpha(v_1)=alpha(x) and alpha(v_2)=alpha(x')) . $
It has at least $r$ marks and lies in the same product of two blocks for every such $q$. There are at most $2^(m^2)$ possible sets at $w$. The number of rows through $w$ may grow with $n$.

#boxnote[
#labelt[The forcing step.] Pick just one representative $q_0$ for a realized set $S$. The intersection test $P_(q_0)$ vanishes on $S$. For every other row $q$ with that very same set, $S subset.eq M_q$ has at least $r$ marks, so the test vanishes on *all* of $M_q$. This only uses the interpolation property on the receiving row.
]

Lemma 3 bounds the number of zeros of this single test in $A^2$ by $(2d+3)k n$. Taking all possible sets at $w$ shows that
$ abs(union_(q: w in U_q) U_q) <= 2^(m^2)(2d+3)k n . $
There are at most $n^2$ choices of $w$, so the set $cal(S)$ of ordered pairs $(w,u)$ appearing together in some $U_q$ has size $O(n^3)$.

== The last Cauchy–Schwarz step
Each $q$ witnessing a pair in $U_q^2$ also witnesses that pair in the original table $T$. Since $Omega(n^2)$ surviving rows each contain $Omega(n)$ marks,
$ sum_((w,u) in cal(S)) W(w,u) >= sum_q abs(U_q)^2 >= c_1 n^4 $
for a fixed $c_1>0$. Hence
$ cal(C)(T) >= (c_1^2 n^8)/abs(cal(S)) >= c_2 n^5 . $
Input B now gives the desired linear cubic capture, proving Theorem 2. #ending

#mapref("GreenBlocks.near_small, rule_cubes, algebraic_rows, latin_cubic")

== The two scales serve different purposes
The first scale finds many records with the same pattern of positions inside their blocks. The positions identify whole arrays and let us invoke Input A. The second scale is chosen much later, after the curve degrees and interpolation threshold are fixed. Here the exact subset of a block pair can be used as a code. The resulting bound is uniform but the constants can be extremely small.
#pagebreak()
= 9. Geometric ways to find the partitions
A cut is a line equipped with two closed half-planes. Say a block is _crossed_ if it has a mark in each closed half-plane. One point exactly on the line suffices. A supporting set $X$ has _bounded crossings_ with parameter $J$ if for each $1<=m<=n$ it admits a partition into at most $J n/m$ blocks of size at most $m$, with every cut crossing at most $J$ blocks. Restricting to a subset preserves these bounds. Parameters add when we take a union, assigning overlaps to just one part.

== Projecting about the pivot
Suppose $X,Z$ both have parameter $J$. Select the table of (2.1) and the two partitions. For a fixed $y in Y_0$, write the slope of a point $x$ about it as
$ lambda_y (x)=(x_2-y_2)/(x_1-y_1). $
If either of a meeting pair of blocks is crossed by the vertical line through $y$, charge the pair to the other block, breaking ties arbitrarily. This costs at most $J$ per receiving block. For every other pair, slopes are defined throughout each block and the first coordinates on each side stay strictly on one side of the vertical line.

Both slope ranges contain the slope of the record. Charge to the block with smaller maximum slope. The other block is crossed by the line through $y$ with this maximum slope, since it has slopes both below and above that value in the weak sense. This costs at most $J$ more per receiving block.

#fig(72pt,{
  seg(10pt,58pt,174pt,58pt,c:slate)
  for t in (40pt,67pt,109pt,152pt) {seg(t,54pt,t,62pt,c:muted,th:0.65pt)}
  seg(40pt,20pt,109pt,20pt,c:accent,th:3pt)
  seg(67pt,40pt,152pt,40pt,c:col,th:3pt)
  seg(109pt,5pt,109pt,58pt,c:accent,th:0.8pt,dash:true)
  dot(109pt,20pt,[],c:accent)
  dot(109pt,40pt,[],c:col)
  place(top+left,dx:9pt,dy:14pt,text(size:11pt,fill:accent)[$I$])
  place(top+left,dx:9pt,dy:34pt,text(size:11pt,fill:col)[$J'$])
},[#labelt[Charging a pair.] The smaller upper endpoint of the two slope intervals lies in both. The corresponding cut need only cross the second block, even if the slopes attained there form a discrete set.])

There are at most $2J n/m$ receiving blocks for each of at most $n$ pivots. This proves (2.2) with $K=4J^2$. Theorem 2 gives the cubic conclusion whenever the two endpoint sets have bounded crossings.

#mapref("GreenBlocks.in_touches, economical_crossings, crossing_cubic")

We give two direct applications. The second uses a finite sign argument that avoids any assumption of smoothness or irreducibility.
#pagebreak()
== First application. Convex layers
Take a finite set $B$ such that at each $p in B$ there is some nonzero normal $(a,b)$ with
$ a(x_1-p_1)+b(x_2-p_2)>=0 quad (x in B). $
Where $b>0$, the mark has a lower supporting line of finite slope. Similarly $b<0$ gives an upper supporting line. The marks accounted for by $b=0$ lie on at most two vertical lines and hence number at most $2k$.

Consider one of the first two parts. For a common $sigma in {1,-1}$ each $p$ has some $s_p$ such that
$ s_p (x_1-p_1)<=sigma(x_2-p_2) $
for all other marks in the part. Order by first coordinate, breaking ties by the second. Use consecutive blocks of size $m$ with a possible shorter last block, hence at most $2n/m$ blocks.

For any cut, write a defining affine function as $u(x)=a x_1+b x_2+c$, choosing its sign so $b/sigma>=0$. At each $p$ there is then a slope $t_p=a+(b/sigma)s_p$ with
$ u(x)>=u(p)+t_p (x_1-p_1). $
At most $k$ blocks contain marks with $u=0$. If three other blocks in order had both signs, take $p$ with $u(p)>0$ in the middle one and negative marks in the first and last. For $t_p>=0$ the final negative mark contradicts the inequality, and for $t_p<=0$ the first one does. Thus at most two additional blocks are crossed.

Each of the two parts has parameter $k+2$. The vertical extremes can be partitioned into singleton blocks with parameter $2k$. Adding contributions gives parameter $4k+4$ for a layer and $r(4k+4)$ for $r$ layers. This proves Theorem 1(1). #ending

#mapref("GreenBlocks.bends.crossing, convexLayer.crossings, marked_layers")

== Second application. Algebraic curves
Fix $F!=0$ of degree at most $d$ and $B subset.eq A$ with $F=0$ on $B$. Choose a height $h$ such that $F(x,h)$ is a nonzero polynomial in $x$. Discard the marks $p$ with $F(p_1,h)=0$. These occupy at most $d$ vertical lines, costing at most $d k$ marks. Every surviving mark lies in a vertical fiber on which the polynomial is nonzero.

Group the remaining marks by the sign vector
$ chi(p)=(op("sgn")(partial_2^j F(p)))_(j=0)^d in {-1,0,1}^(d+1). $
There are at most $3^(d+1)$ groups. Partition each in horizontal order as above.
#pagebreak()
== A comparison of vertical roots
The following form of Thom’s sign argument works on two different fibers without assuming a common ordering of their roots.

#thm[
#labelt[Lemma 5. Reversed intervals.] Consider $a<=b$ at abscissa $u$ and $c<=e$ at abscissa $v$. If
$ chi(u,a)=chi(v,e), quad chi(u,b)=chi(v,c), $
then the signs of $F$ are constant and agree throughout the two vertical intervals.
]
For degree zero the claim holds. Otherwise apply induction to the vertical derivative on both intervals. Its signs agree throughout, so both fiber polynomials are monotone in the same direction. Their endpoint signs agree in reverse order. Thus all four endpoint signs must be equal, and monotonicity gives the conclusion. #ending

#fig(106pt,{
  seg(35pt,5pt,35pt,98pt,c:slate)
  seg(145pt,5pt,145pt,98pt,c:slate)
  seg(12pt,21pt,165pt,91pt,c:col,th:1.6pt)
  seg(35pt,31.52pt,35pt,82pt,c:accent,th:1.8pt)
  seg(145pt,16pt,145pt,81.85pt,c:accent,th:1.8pt)
  dot(35pt,82pt,[$a$],c:accent,dx:-10pt,dy:-4pt)
  dot(35pt,31.52pt,[$b$],c:col,dx:-11pt,dy:3pt)
  dot(145pt,81.85pt,[$c$],c:col,dx:1pt,dy:7pt)
  dot(145pt,16pt,[$e$],c:accent,dx:11pt,dy:-6pt)
},[#labelt[Reversed order.] The two blue marks have the same sign vector. If the two orange comparison points also had the same sign vector, the lemma would make $F$ vanish on an entire nontrivial vertical interval.])

Let the comparison line be $y=L(x)$. Take two surviving marks of the same group strictly on opposite sides. The vectors $chi$ at their comparison points $(x,L(x))$ must differ. Indeed, label the below-line mark $(u,a)$ and the above-line mark $(v,e)$ and put $b=L(u)$ and $c=L(v)$. If those vectors agreed, Lemma 5 would force the first fiber to vanish throughout $[a,b]$ and hence identically. This contradicts the choice of surviving marks.

== Breakpoints of a comparison line
The univariate functions $partial_2^j F(x,L(x))$ have degree at most $d$. Ignore identically zero ones. The others have altogether at most $d(d+1)$ distinct real roots. Opposite sides in a single block therefore require a root between the two first coordinates, by the intermediate value theorem.

A vertical cut crosses at most $k+2$ consecutive blocks in a group, by the horizontal ordering. Thus at most $k+(k+2)d(d+1)$ blocks meet the line at a mark or straddle it strictly. Including the exceptional columns, a valid parameter for every cut is
$ d k + 3^(d+1)(k+2)(1+d(d+1)). $
This proves Theorem 1(2). #ending
#mapref("GreenBlocks.reverse_signs, root_order, breakpoints, curve_partitions")
#pagebreak()
= 10. A single scale and arbitrary maps
We return to general point sets. Having established Theorem 1 independently, we can use it in place of the second scale in a new application of the argument of Section 4.

#theorem(6,[One scale])[
Fix positive integers $k,m,C$. Let $T$ be a table and take any two partitions of its endpoint sets into blocks of size at most $m$. If at least $n^2/C$ records belong to cells containing $k(k+3)$ or more records, there is linear cubic capture with a constant depending only on $k,m,C$.
]

The subfamily with a common word in Section 4 still has size at least $n^2/(C m^(2(k+3)))$. Input A on both sides gives the two bounded-degree curves on a dense subtable, unless we have already found a cubic. Its first and last entries give distinct ordered pairs by the Latin property. Theorem 1(2) applies, with all the necessary parameters now fixed. #ending

#mapref("GreenBlocks.paired_cubic, one_scale, one_partition")

== Changes of the endpoints
For functions $f,g:A arrow.r A$ and a record $u=(x,y,z)$ write
$ M_(f,g) (u)=(f(x),y,g(z)). $
We only ask that the changed record belong to a specified table when we say so. The two functions are chosen independently. They may take repeated values. Only their restrictions to the respective parts are relevant.

#theorem(7,[Simultaneous changes])[
Let $T$ be simple and $R subset.eq T$ with $abs(R)>=n^2/C$. Suppose $k+3$ pairs of functions $(f_i,g_i)$ have the following property. For every $u in R$, the $k+3$ triples $M_(f_i,g_i) (u)$ are distinct records of $T$.

Then there is linear cubic capture with constant depending only on $k,C$.
]

The pairs of functions are fixed across all of $R$. The identity is allowed as one pair. This has a useful consequence even if all that is given initially is a _single_ way of moving many records within every dense subtable. Section 11 makes that consequence precise.

#boxnote[
The reason arbitrary functions suffice is special to the Latin property. One well-chosen common neighbor forces all the maps on a given side to be injective at once, independently of their multiplicities on the whole set.
]
#pagebreak()
== Proof of Theorem 7
Consider the bipartite graph on $X_0,Z_0$ with one edge for each record of $R$, labeled by the pivot. This is a simple graph because a pair of endpoints specifies the record. For $z_0 in Z_0$ retain all edges whose first endpoints are neighbors of $z_0$. Summing the retained counts over $z_0$ gives
$ sum_(x in X_0) deg_R (x)^2 >= abs(R)^2/n . $
Some choice therefore retains at least $abs(R)^2/n^2>=n^2/C^2$ edges.

For that choice, if $f_i (x)=f_i (x')$ for two retained first endpoints, look at the edges $(x,z_0)$ and $(x',z_0)$. Their images under the $i$th change share both endpoints. They must have the same pivot by the Latin property of $T$, and the common pivot together with $z_0$ recovers $x=x'$.

#fig(106pt,{
  let X=16pt
  let Z=106pt
  for (p,l) in ((20pt,[$x$]),(81pt,[$x'$])) {
    seg(X,p,Z,50pt,c:muted)
    dot(X,p,l,c:accent,dx:-9pt,dy:-8pt)
  }
  dot(Z,50pt,[$z_0$],c:accent,dx:1pt,dy:8pt)
  seg(133pt,24pt,168pt,24pt,c:col,th:1.55pt)
  dot(133pt,24pt,[],c:col)
  dot(168pt,24pt,[],c:col)
  seg(133pt,76pt,168pt,76pt,c:col,th:1.55pt)
  dot(133pt,76pt,[],c:col)
  dot(168pt,76pt,[],c:col)
  place(top+left,dx:145pt,dy:43pt,text(fill:accent,size:13pt)[$=$])
},[#labelt[Common neighbor.] If $f_i$ identified the two first endpoints on the left, the two images on the right would be the same edge with the same label. The original edges would then be equal.])

On the retained graph repeat the argument from the other side. At least $n^2/C^4$ edges survive, and all $f_i$ and $g_i$ are now injective on their respective supports. For each surviving record use the two arrays
$ bold(x)=(f_i (x))_i, quad bold(z)=(g_i (z))_i . $
The marked lines are distinct because $T$ is simple. Each slot fixes its array by injectivity. Either array and the pivot, or both arrays, recover the original record.

Apply Input A in both directions. Unless a cubic is already obtained, a positive fraction of the records have the two first-slot endpoints on fixed curves of bounded degree. Their ordered pairs are distinct by the injectivity just proved and the Latin property. Theorem 1(2) gives the result. #ending

#mapref("GreenBlocks.common_neighbor, anchored, move_tables, moves_cubic")
#pagebreak()
= 11. The remaining obstruction
For a subtable $U$, say a record $u in U$ _returns_ under $(f,g)$ if
$ M_(f,g) (u) in U without setof(u) . $
We also consider the two other choices of fixed coordinate, by cyclically permuting the roles. A bound on the number of returns is always required separately for each pair of functions. The functions can be chosen afresh for each subtable.

#theorem(8,[Three choices of pivot])[
Fix $k>=1$, an inverse density $C>=1$ and any function $D:NN arrow.r NN_(>=1)$. Put
$ b_0=C, quad b_(j+1)=27D(b_j), quad l=3(k+1)+1 . $
Let $T$ be a simple table with $n^2<=C abs(T)$. Then at least one of the following holds.

+ A cubic contains at least $c n$ points of $A$ for some uniform $c=c(k,C,D)>0$.
+ For some $j<l$ there is $U subset.eq T$ of size at least $n^2/b_j$ such that for each of the three fixed coordinates, *every* pair of functions has at most $n^2/D(b_j)$ returns in $U$.
]

The function $D$ need not be monotone. For instance $D(b)=M b$ limits the fraction of returns to $1/M$ in the final subtable. One can choose much faster growth if required. The bounded number of steps is independent of the requested saving.

== Making one change permanent
Start with $T_0=T$. At stage $j$ the current table $T_j$ has size at least $n^2/b_j$. If the second conclusion fails there, choose an orientation and functions with more than $n^2/D(b_j)$ returns. Write the records in this orientation as $(x,y,z)$. Each returning record has $f(x)!=x$, since otherwise the pivot and first endpoint would force the entire record to be unchanged.

Color the points of $A$ independently with three colors. On average, $1/27$ of the returning records have colors $0,1,2$ on $x,f(x),y$ respectively. The three points are distinct by the return and the disjointness of the parts. Choose such a large subfamily as $T_(j+1)$, undoing the cyclic permutation. Each retained record now has a specific partner in $T_j without T_(j+1)$ under one fixed pair of functions. Indeed the partner’s first endpoint has color 1.

#mapref("GreenBlocks.disjoint_return, partners.add, fresh_move, iterate_moves")
#pagebreak()
== Why the iteration stops
For each surviving record the lost partners from distinct steps are distinct. They belong to the disjoint differences $T_j without T_(j+1)$. Their formulas still apply to that very record, since every later table is a subtable of the one on which we chose the formulas.

If the process takes $l$ steps, one of the orientations has been used at least $k+2$ times. On $T_l$, use those $k+2$ pairs of functions together with the identity. For each record they give $k+3$ distinct records of the original table in that orientation. Theorem 7 applies with $b_l$ in place of $C$, proving Theorem 8. #ending

#mapref("GreenBlocks.packed_cubic, quiet_alternative")

== An equivalent question
For each $k>=1$ and integer $C>=1$, can one choose a finite positive integer $D$ and $c>0$ so that every simple table of size at least $n^2/C$ has either

+ a pair of functions in some orientation with more than $n^2/D$ nonidentity returns in the table, or
+ a cubic containing at least $c n$ points of $A$?

#thm[
#labelt[Corollary 9.] This question is equivalent to Green’s Problem 69.
]

The forward implication to Green follows from (2.1) and Theorem 8. For each inverse density $b$ choose the promised $D(b)$ and $c(b)$. The second outcome of Theorem 8 gives cubic capture with constant $c(b_j)$. Use the minimum of the finitely many possible constants and the constant in its first outcome.

Conversely every record of a simple table gives a rich ordered pair, different records giving different pairs. Thus Green’s conclusion alone supplies the second alternative for $delta=1/C$. Cases with $n=0$, a line cap below three or a zero inverse density are immediate. #ending

#mapref("GreenBlocks.quietCase, of_quiet, quiet_equivalent")

#boxnote[
#labelt[What remains.] The restriction to few returns is substantial, but the proof still needs geometry to rule out the difficult case. The conditions of a partial Latin table and one record per line enter as necessary features of the extraction. The full problem asks what realizing such a table by points and straight lines forces.
]
#pagebreak()
= Sources and verification
== Problem and geometric inputs
#labelt[Statement.] Ben Green, #web(green)[_100 open problems_], Problem 69. We follow the #web("https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean")[Formal Conjectures statement], counting ordered pairs and allowing cubics of lower degree. For the related ten-point question and the setting of triple lines on curves, see G. Elekes and E. Szabó, #web(elekes)[_On triple lines and cubic curves — the orchard problem revisited_].

#labelt[Concurrent arrays and cube counts.] CongressionalInsights, #web(repo+"pull/262804")[Green 69, R5.H3], in the Left To Solve repository. For reproducibility we use #web(webbase+"#L1-L9402")[the source at revision 4f9d8f3a] through the high-energy theorem. That submission credits the incidence work on Erdős 1069 by JaviSoto and the original R5 reduction and a derivative bound by julianibarz. The inputs needed in Section 3 and their dependencies are checked directly in the accompanying file. Their use does not depend on a review decision for the submission.

#labelt[Counting and signs.] The sampling in Section 2 adapts #web(latinbase+"#L93-L160")[the carrier and three-color bounds of R5.H1]. The intermediate value argument in Section 9 uses #web(repo+"blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/mo-60168.lean#L298-L314")[a sign lemma from the proof of MO 60168], located via the LTS Wiki. The source comments record the exact lines.

== Lean files
#labelt[Layers.lean] contains the prerequisites with their credits, the proof under the block condition, and its consequences for bounded crossing number and convex layers. A fresh check in the pinned environment audited 28 declarations, including the two inputs.

#labelt[Returns.lean] extends the preceding file with the polynomial comparison argument, the single-scale theorem, arbitrary endpoint maps and the equivalence. The combined check audits 30 more declarations. The audited dependency lists use only propositional extensionality, classical choice and quotient soundness, or subsets of these.

The scripts #lean("verify-layers.py") and #lean("verify-returns.py") verify the source hashes and run Lean 4.33.1 on the pinned checkout. #lean("Layers-wiki.md") links each section in order, ending with #wiki("5122be5babcaad901f58")[the convex-layer theorem] and #wiki("e1acd4057b2f25fcb769")[the reduction]. The Wiki stores the files as unverified submissions. The local reports give the results of running Lean.

#tag[FORMAL CONJECTURES REVISION]
#v(2pt)
#lean("9097e2f90e66d2f6244209cb1c07f7120d17ec53")
