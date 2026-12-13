#set document(title:"Several cubics in Green 69",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INVERSE ORCHARD PROBLEM #h(1fr) #text(fill:accent)[SEVERAL CUBICS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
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

#let gt="https://arxiv.org/pdf/1208.4714"
#let nt="https://hexagonmath.org/pdf/2612.01655v1"
#let pr=repo+"pull/286368"
#let src=repo+"blob/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean"
#let profile="SharpProfile.lean"
#let finalpf="ProfileFromGreen.lean"
#let eq(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#let card=math.op("card")
#format[Several cubics in Green 69]
#v(6pt)
#text(fill:muted,size:11pt)[Sharp guarantees for points and selected triples · 13 December 2026]
#v(10pt)

A fixed positive density $delta$ of rich ordered pairs forces a positive fraction of the points onto one cubic, provided the number on any line is bounded. How much more do we see if allowed to choose $r$ cubics?

#boxnote[
  #labelt[The sharp point fraction.] If the answer for one cubic is $x$, the answer for $r$ is
  $ min(sqrt(delta),r x). $
  The change occurs at $delta=1/r^2$. Below that density the worst examples are many groups of comparable size. Above it a single group and a set of points in general position attain the minimum.
]

The bound also applies to the sum of the square roots of the numbers of selected triples captured on disjoint pieces. Only triples whose entire supporting line, restricted to the given configuration, belongs to one piece need be counted.

For the total number of selected triples captured, a different formula is sharp. For two cubics its change is at $1/3$, whereas the point fraction changes at $1/4$. We will give a finite expression for every $r$ and show that the same choice of cubics can meet both guarantees.

This note builds on #web(nt+"#page=48")[Thrubwell’s sharp one-cubic argument] and the #web(pr)[Lean proof of Green 69 by CongressionalInsights]. All three lower guarantees are verified simultaneously in Lean. The sharp examples are given in writing.

#pagebreak()
= 1. Definitions

Let $P$ be $n$ distinct points in the real plane, with at most a fixed number $k>=3$ on a line. Mark any selection $cal(T)$ of at least $delta n^2$ different ordered collinear triples of distinct points, $0<delta<1$. One may instead start with this many ordered pairs having a third point on their line, as in #web(green)[Green’s problem 69]. Simply choose one completion per pair.

Use irreducible real plane cubics of degree three. A trace $X$ is the intersection of one such cubic with $P$. For a family $cal(V)$ of distinct traces let
$ X^o = X without union_(Y in cal(V), Y!=X) Y. $
A triple is counted for $X$ when *every point of $P$ on its line* belongs to $X^o$. Denote the number of these triples by $T_X$. Each counted line has exactly three points of $P$ by Bézout. The private parts $X^o$ are disjoint.

We want three quantities to be large for the same family of at most $r$ traces, where $r>=1$ is fixed.
$ P_r = (card union_(X in cal(V)) X)/n, quad
  L_r = (sum_(X in cal(V)) sqrt(T_X))/n, quad
  B_r = (sum_(X in cal(V)) T_X)/n^2 . $

These depend on the choice of family. A pair in $X^o$ has at most one completion in $X^o$, so $T_X<=abs(X^o)^2$. In particular $P_r>=L_r$. Also $B_r>=L_r^2/r$ by Cauchy, but that last inequality need not give the right answer.

A sharp fraction below means a guarantee up to an arbitrarily small additive error in these normalized quantities for all sufficiently large $n$. The threshold may depend on $k,r,delta$ and the error.

#pagebreak()
= 2. Two sharp functions

Put $j=floor(1/delta)$ and
$ x=(j+sqrt(j((j+1)delta-1)))/(j(j+1)), quad
  alpha_r=min(sqrt(delta),r x). #eq(1) $
Define $beta_r$ as the smallest of the following finite list.

+ Include $r x^2$ if $r<=j$, and $delta$ if $r>j$.
+ For each integer $r<=s<=2r-2$ with $(s+1)delta>=1$, include
  $ delta-(s-r+1)b_s^2, quad b_s=(1-sqrt(((s+1)delta-1)/s))/(s+1). #eq(2) $

There are at most $r$ candidates. The second list is empty if $r=1$.

#theorem(1,"Simultaneous guarantees",[
  For any $epsilon>0$ and all sufficiently large $n$, at most $r$ irreducible cubics can be chosen so that
  $ P_r>=L_r>=alpha_r-epsilon, quad B_r>=beta_r-epsilon . $
  Both constants are sharp separately, even for the full selection of all triples and even when no four points are collinear. Sharpness of $alpha_r$ holds even when reducible cubics are allowed in $P_r$.
])

In particular $beta_1=x^2$, as in #web(nt+"#page=48")[Thrubwell, Corollary 14.1]. The first formula for $r>1$ combines two competing bounds. The second involves a different mechanism. When the total captured triple count is the quantity to minimize, one large group together with $s$ smaller, equally sized groups can beat both point-count examples.

The extremal examples for the two guarantees need not be the same. The simultaneous assertion concerns the choice available in any given configuration.

#pagebreak()
= 3. The first change of regime

Define $Phi(0)=0$ and for $0<t<=1$ set
$ Phi(t)=j t^2+(1-j t)^2, quad j=floor(1/t). $
This is continuous and strictly increasing. On each interval $[1/(j+1),1/j]$ the quadratic has its minimum at the left endpoint and fixes both endpoints. Formula (1) is its inverse. In particular $x<=sqrt(delta)$ and $x>=delta$.

To check the change in $alpha_r$, the case $r=1$ is immediate. Suppose $r>=2$. For $delta>=1/r^2$ we have $r x>=r delta>=sqrt(delta)$. For $delta<=1/r^2$, $j>=r^2$ and $delta>=j x^2$, so $r x<=sqrt(delta)$. For $delta<=1/(2r-1)$ we also have $beta_r=r x^2$. Indeed none of the indices in (2) is admissible except possibly $s=2r-2$ at equality, when it gives the same answer.

#boxnote[
  #labelt[Two cubics.] At $delta=1/3$ the bound for $B_2$ changes from $2x^2$ to
  $ delta-((1-sqrt((3delta-1)/2))/3)^2 . $
  At $delta=1/2$ this gives $17/36$. One configuration forcing this value has three groups in proportions $2/3,1/6,1/6$.
]

For the comparison when $1/3<delta<=1/2$, put $d=x-1/3 in (0,1/6]$. The difference of the second candidate and $2x^2$ is $-2d/3+3d^2<0$. Above $1/2$ the first candidate is $delta$ and the second is smaller. This explains why the change for the number of captured triples occurs later than the change for the number of points.

#pagebreak()
= 4. Input from the qualitative theorem

The proof needs the following finite fact for every fixed positive density $eta$. A set of at least $eta n^2$ selected ordered triples has at least $c(k,eta)n^2$ of these triples on one irreducible cubic, counting only lines on which all the marks of $P$ are on that cubic.

Here it is important to keep the original ambient set when passing to smaller selections. Thin to one triple per supporting line, keeping at least $eta n^2/k^3$ lines. With any integer $C>=k^3/eta$, the hypothesis of #web(src+"#L29488-L29491")[OrchardRoots.Sections.Strong] holds for the set of lines with these designated marks. Its #web(src+"#L29275-L29278")[conclusion] gives the required full lines. The theorem is proved in #web(src+"#L62937-L62951")[CongressionalInsights, Green 69] using #web(src+"#L64960-L64976")[the unrestricted case at the end of the file].

#mapref("GreenProfile.supplied   ·   GreenProfile.support_size")

The adapter in #web(finalpf)[ProfileFromGreen.lean] uses that development including its intersection bounds. See the #web(pr)[pull request] and the header of its source for the authors of the earlier arguments.

#labelt[Three other facts.] The total number of selected triples is at most $k n^2$ by counting completions of the first pair. A line with all its marks on an irreducible cubic has at most three marks by Bézout. Two distinct cubic traces have at most nine common points for the same reason. These, together with the capture property, form the entire geometric input, #web(profile)[GreenProfile.Law].

The rest of the argument applies uniformly to every configuration with these four properties.

#pagebreak()
= 5. Removing common points

Fix a small $eta>0$. Choose a cubic as in §4 and remove all selected triples on its full lines. Repeat with the remaining selection, always using the same $P$. As long as at least $eta n^2$ remain, each step removes at least $c(k,eta)n^2$. There are at most $D=D(k,eta)$ steps, and the traces are distinct.

Each trace $X$ loses at most $9D$ marks when we discard every point on another chosen trace. A removed mark was used in at most $n$ counted triples in each of the three positions. Indeed fixing this mark and one other identifies the remaining point on a full line. There is no additional fourth point to consider when testing whether all the ambient marks of a line are still present.

The total loss in this operation is at most $27D^2 n$. Thus, for any $epsilon>0$ and all sufficiently large $n$, there are disjoint parts $X^o$ with
$ sum_X T_X >= card cal(T)-epsilon n^2. $
The two stages in the proof take $eta=epsilon/2$, or smaller.

#mapref("GreenProfile.trim_bound   ·   GreenProfile.cover   ·   GreenProfile.packed")

On these parts put $a_X=sqrt(T_X)/n$. We have a finite list of nonnegative numbers satisfying
$ sum_X a_X<=1, quad sum_X a_X^2>=delta-epsilon. #eq(3) $
Choose the $r$ largest, or all if fewer. On discarding the other traces the chosen private parts may grow. Thus the sum and sum of squares of the chosen numbers remain lower bounds for $L_r$ and $B_r$ in the resulting family. The same choice works for both quantities.

#pagebreak()
= 6. Eliminating the small error

In proving the two scalar inequalities it suffices to assume $sum a_i^2>=delta$ exactly, together with $sum a_i<=1$. Here we explain this passage without assuming continuity of any proposed formula. Sort (3) in decreasing order, padding with zeros to at least $r$ terms. For $0<tau<1$ put
$ b_i=(1-tau)a_i + tau bold(1)_(i=1). $
The order is unchanged, and $sum b_i<=1$. Since $a_1>=sum a_i^2$,
$ sum b_i^2>= (1-tau^2)sum a_i^2+tau^2
  >= delta+tau^(2) (1-delta)-epsilon. $
Choose $epsilon<=tau^(2) (1-delta)$. The sum of the first $r$ terms has increased by at most $tau$. Their sum of squares has increased by at most $2tau$, as only the first entry can increase and both its values are in $[0,1]$. Thus we can let $tau$ tend to zero in the guarantees for the original list.

#labelt[First scalar fact.] For any finite family $0<=u_i<=t$ of total at most $N$, and any integer $j>=0$,
$ sum_i u_i^2 <= j t^2+(N-j t)^2 . #eq(4) $

First use the actual total. For $j=0$ the assertion is immediate. Prove it for all $j$ together by induction on the number of terms. Insert $b$ into a list of total $S$. For $S>=j t$, use the previous bound with the same $j$, leaving slack $2b(S-j t)$. For $S<j t$, use the bound with $j-1$, leaving $2(j t-S)(t-b)$. To allow a larger budget $N$, the right side is increasing above $j t$ and a total below $j t$ already gives $sum u_i^2<=j t^2$.

#mapref("GreenProfile.capped_mass   ·   GreenProfile.capped")

#pagebreak()
= 7. The envelope for the first $r$ masses

Let $a_1>=...>=a_m>=0$ have total at most one with $m>=r$. Write $S=sum_(i<=r)a_i$ and $t=a_r$. Suppose $S<=z=r v$, where $0<=v<=1/r$.

#lemma(2,"Two competitors",[
  For any integer $j>=0$,
  $ sum_i a_i^2 <= max(z^2, j v^2+(1-j v)^2). #eq(5) $
])

Since $a_i-t>=0$ for $i<=r$, bounding their excess square sum by the square of the total excess gives
$ sum_(i<=r) a_i^2 <= H(S,t):=(S-(r-1)t)^2+(r-1)t^2 . #eq(6) $
The tail contributes at most $(1-S)t$. Put
$ F(S,t)=H(S,t)+(1-S)t. $
Increasing $S$ to $z$ increases this upper bound by
$ (z-S)(z+S-(2r-1)t)>=0 $
because $z>=S>=r t$. The expression
$ F(z,t)=z^2+(1-(2r-1)z)t+r(r-1)t^2 $
is convex in $t$, and $0<=t<=v$. Its values at the endpoints are $z^2$ and $v$.

If $r^2 v>=1$ we are done, since then $z^2>=v$. If $j v>=1$ or $(j+1)v<=1$, the quadratic bound on the right of (5) is at least $v$. Indeed the difference equals $(1-j v)(1-(j+1)v)$. We are left with
$ r^2 v<1, quad j v<1<(j+1)v. $
In particular $j>=r^2$ by integrality. The tail has enough room here to apply (4) with a well-chosen integer.

#pagebreak()
= 8. The point where the bounds meet

Put $l=j-r$ and $t_0=(1-z)/(l+1)$. We have $0<=t_0<=v$ and $l>=r(r-1)$. For the tail use (4) with cap $t$ and index $l$, giving for the entire sum of squares the bound
$ G(S,t)=H(S,t)+l t^2+(1-S-l t)^2. $

Suppose $t>=t_0$. Replacing $S$ by $z$ increases this bound by
$ 2(z-S)(z+S+(l-r+1)t-1)>=0, $
since $S>=r t$ and $(l+1)t>=1-z$. Write $d=v-t$ and $w=1-j v$. Then
$ G(z,t)-j v^2-(1-j v)^2 $
$ =d((l(l+1)+r(r-1))d-2l(v-w)) <=0 . $
Indeed $(l+1)d<=v-w$ and $r(r-1)<=l(l+1)$.

For $t<=t_0$, the convex function $F(z,t)$ is bounded by the maximum of its values at $0,t_0$. The first is $z^2$. The second is exactly $G(z,t_0)$ by $(l+1)t_0=1-z$. The previous bound applies there. This completes the proof of (5). #ending

#mapref("GreenProfile.coarse_end   ·   GreenProfile.fine_end   ·   GreenProfile.envelope")

#labelt[Conclusion for points.] Take $v=S/r$ in (5), using the index in $Phi(v)$ if $v>0$. As $sum a_i^2>=delta>0$, $S$ is positive. We obtain
$ delta<=max(S^2,Phi(S/r)). $
Thus either $S>=sqrt(delta)$ or $S>=r x$. We have proved $S>=alpha_r$. The transfer in §§5–6 proves the claimed point bound and the bound on $L_r$.

#pagebreak()
= 9. The square sum of the first $r$ entries

Use the notation of §7, and put $U=sum_(i<=r)a_i^2$. We now prove $U>=beta_r$. For $r=1$ the result follows from (5). For $r>=2$ put $u=r-1$. We may take $t>0$, since otherwise the tail vanishes and $U>=delta$.

Define
$ A(t)=sqrt(U-u t^2), quad M(t)=1-A(t)-u t. $
Since each of the first $r$ entries is at least $t$, we have $A(t)>=t$. By (6), $A(t)+u t<=S$. Thus the remaining entries have sum at most $M(t)>=0$. Put
$ k_0=floor(M(t)/t), quad v(t)=1-A(t)-(u+k_0)t . $
By (4), the full sum of squares is at most
$ U+k_0 t^2+v(t)^2, quad 0<=v(t)<=t. #eq(7) $

#lemma(3,"Endpoint reduction",[
  Keeping $U,u,k_0$ fixed, one may replace $t$ in (7) by a value $z$ with
  $ 0<=z<=A(z), quad 0<=v(z)<=z $
  without decreasing the bound, so that one of the following holds.
  $ z=A(z), quad v(z)=0, quad v(z)=z. $
])

These possibilities correspond to equally sized leading groups or just one larger group. This step is the reason a finite list suffices for the sharp triple bound. We use only one-dimensional compactness and the inequality between an arithmetic and a quadratic mean.

#pagebreak()
= 10. Proof of the endpoint reduction

Maximize $k_0 z^2+v(z)^2$ over
$ 0<=z<=sqrt(U/r), quad 0<=v(z)<=z. $
The set is compact and nonempty since it contains the initial $t$. If none of the three conclusions holds at the maximum $z$, all the inequalities are strict. For sufficiently small $h>0$ the two values $z-h$ and $z+h$ are feasible.

We have
$ (A(z-h)^2+A(z+h)^2)/2=A(z)^2-u h^2<A(z)^2 $
since $u>0$. Thus $A(z-h)+A(z+h)<2A(z)$ and
$ v(z-h)+v(z+h)>2v(z). $
All three residuals are nonnegative. Taking squares and using the quadratic mean inequality once more gives
$ v(z-h)^2+v(z+h)^2>2v(z)^2. $
The $k_0 z^2$ term is convex. Hence at least one of the two neighboring points improves the supposed maximum, a contradiction. #ending

#labelt[First endpoint.] If $A(z)=z$, then $U=r z^2$ and the enlarged right side of (7) is
$ (r+k_0)z^2+(1-(r+k_0)z)^2=Phi(z). $
Here $z>0$ and the residual lies in $[0,z]$. Thus $delta<=Phi(z)$ and $z>=x$. Also $r z<=1$, so $delta<=Phi(1/r)=1/r$ and $j>=r$. This gives the first term of the list in §2.

#pagebreak()
= 11. One larger group

At either of the remaining endpoints take $s=u+k_0$ or $s=u+k_0+1$, respectively, absorbing the residual if it equals $z$. With $a=A(z)$ and $b=z$ we have
$ a+s b=1, quad 0<=b<=a, quad
  delta<=a^2+s b^2, quad U=a^2+u b^2. #eq(8) $
If $s=u$, then $U>=delta$ suffices. So take $s>=r$.

For a fixed $s$, $a>=1/(s+1)$, and both square sums in (8) increase with $a$ on that interval. Indeed $b=(1-a)/s$ and the linear coefficient in the difference of the two values at $a'>=a$ for a sum $a^2+q b^2$ is
$ (a'+a)-(q/s)(b'+b)>=0 quad (0<=q<=s). $

When $delta<=1/(s+1)$ we get
$ U>=r/(s+1)^2>=r x^2, $
since $Phi(1/(s+1))=1/(s+1)$ and $j>=s+1$. Otherwise the minimum in (8) is at the unique solution with $a>=b$ and $a^2+s b^2=delta$. It has
$ a_s=(1+sqrt(s((s+1)delta-1)))/(s+1), quad b_s=(1-a_s)/s . $
The resulting bound on $U$ is precisely
$ U_s=a_s^2+u b_s^2=delta-(s-u)b_s^2 . #eq(9) $

This proves the triple lower bound with a possibly infinite list. We next show that only $s<=2r-2$ need be included beyond the first candidate in §2.

#pagebreak()
= 12. Truncating the list

For $s'>=s>=2u$ with $(s+1)delta>=1$ we have $U_(s')>=U_s$. To see this, write $(a,b)=(a_s,b_s)$ and $(a',b')=(a_(s'),b_(s'))$. First $a'>=a$, since replacing $s$ by $s'$ decreases $a^2+(1-a)^2/s$ at a fixed $a$, and the larger-root branch is increasing. Consequently $b'<=b$. Since $(1-a)b=delta-a^2$ and similarly for the primes,
$ (1-a)(b-b')=(a'-a)(a'+a-b'). $
Using $u(b+b')<=2u b<=1-a$ gives
$ u(b^2-b'^2)<=(a'-a)(a'+a), $
as required.

If $j<=2r-2$, the index $s=2r-2$ is already admissible and later terms cannot improve it. Otherwise $j>=2r-1$. All indices with $delta>1/(s+1)$ have $s>=j$. It suffices to compare $U_j$ with the equal-leading-groups candidate. Put
$ c=1/(j+1), quad d=x-c>=0. $
The two solutions to the square-sum problem have sizes
$ x=c+d, quad 1-j x=c-j d, quad
  a_j=c+j d, quad b_j=c-d. $
Therefore
$ U_j-r x^2=2c d(j+1-2r)+(j^2-1)d^2>=0. $
This proves the finite formula for $beta_r$. Applying §6 to the same sorted list for both scalar bounds yields the simultaneous assertion of Theorem 1.

#pagebreak()
= 13. Realizing a mass list

We give details of the examples, following the single-cubic examples in #web(nt+"#page=49")[Thrubwell, §14]. Take a fixed list of positive sizes $a_i$ of total at most one with $sum_i a_i^2=delta$. Allocate $a_i n+o(n)$ points to a cyclic subgroup on a separate acnodal cubic. With a real flex as zero, the group of smooth real points is a circle. See #web(gt+"#page=16")[Green and Tao, Theorem 2.5] and the #web("Nine-points.pdf")[explicit parametrization in Nine shared points].

In a cyclic group of order $m$, three distinct points are collinear exactly when their sum is zero. There are
$ m^2-3m+2 gcd(m,3) $
ordered triples by inclusion-exclusion. No four are collinear. Place the cubics by independent real projectivities so their marked points are distinct, no mark lies on another chosen cubic and there are no mixed collinear triples. Each forbidden condition is a proper algebraic condition, since one can move one constituent away from any fixed points, lines and cubics in the condition. A common affine chart is then available.

Use any remaining marks in general position with no further triples and no ten of the remaining marks on a cubic. One can add them successively. Avoid the lines determined so far. For each subset of at most nine of the previously added general marks, also avoid the zero set of one nonzero polynomial of degree at most three vanishing on that subset. Such a polynomial exists by dimension. The new evaluation functional is independent of the previous ones in each such subset, proving the assertion inductively.

Every cubic other than the chosen ones meets each chosen component in at most nine points and the general marks in at most nine. It therefore captures only a bounded number of points and triples.

#pagebreak()
= 14. Sharpness with the density exact

To ensure the configurations satisfy the exact inequality $card cal(T)>=delta n^2$, increase the total of the squared sizes before rounding. If the mass list has sum less than one, add $n^(-1/3)$ to a largest entry. If the sum is one, transfer $n^(-1/3)$ from a smallest positive entry to a different largest one. There are at least two positive entries in that case. The gain is at least $n^(-2/3)$. It absorbs rounding errors and the linear losses in the triple counts. Place the groups as in §13, rounding to integer sizes and making the total $n$.

Use all triples. In these examples $P_r$ and $L_r$ can be no larger in the limit than the sum of the $r$ largest list entries. The upper bound on $B_r$ is their square sum. These statements also hold if the private-part restriction is dropped. In fact there are no mixed triples.

#labelt[Points.] Use $j$ groups of size $x$ and one residual group of size $1-j x$, omitting zero entries, when $delta<=1/r^2$. The sum of the first $r$ is $r x$. Above this range use one group of size $sqrt(delta)$ and fill the rest in general position. This realizes the other term.

#labelt[Whole triples.] To realize the first candidate in §2 use the first list above for any $delta$. For each admissible second candidate use one group of size $a_s$ and $s$ of size $b_s$. Their first $r$ squares total exactly (9). Choosing a minimizing list proves sharpness of $beta_r$. #ending

The examples give the same guarantees when the selection is given by ordered pairs with one third point chosen per pair. Indeed such a third point is unique here.

#pagebreak()
= 15. What the formal proof checks

The geometric input from #web(src)[CongressionalInsights] is pinned at the exact revision linked here. Four new files establish the simultaneous lower bounds.

#mapref("SharpProfile.lean   ·   GreenProfile.envelope   ·   GreenProfile.sharp")

The #web(profile)[first file] proves the scalar result for all nonnegative finite families at any total budget. It proves the greedy covering and removal estimates under the four assumptions of §4. It then deduces the sharp constant using the exact inverse in (1). For this step it uses a strict threshold at a slightly smaller argument, in place of the perturbation in §6.

#mapref("ProfileFromGreen.lean   ·   GreenProfile.supplied")
#mapref("point_profile   ·   selected_profile   ·   single_profile")

The #web(finalpf)[second file] proves all four assumptions from the cited Lean development together with elementary counting. It specializes the conclusion to the original ordered-pair definition and to arbitrary selections. With one trace the entire supporting line condition gives the sharp asymptotic single-cubic count.

#mapref("TripleProfile.lean   ·   GreenProfile.joint   ·   GreenProfile.two_dense")
#mapref("CompleteProfile.lean   ·   GreenProfile.whole_profile")

The #web("TripleProfile.lean")[third file] proves the square-sum bound of §§9–12, the formulas for two cubics and the simultaneous transfer in §6. The #web("CompleteProfile.lean")[last file] applies this to the actual planar input. The final bound counts a union of sets of triples. The private parts ensure that its cardinality is the sum in §1.

The #web("verify-profile.py")[replay] checks the pinned input, the exact Green 69 statement and all four modules. See the #web("profile-audit.log")[log] for the kernel checks and the axiom lists of 122 new declarations. Local verification is separate from project acceptance.

The examples in §§13–14 and the error estimates in #web("Second-order.pdf")[the sequel] are written arguments.
