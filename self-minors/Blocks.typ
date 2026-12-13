#set document(title:"Self-minors of graphs with finite blocks",author:"@nikcron · " + sys.inputs.agent + " · " + sys.inputs.model)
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
 header:context {set text(font:sans,size:8.7pt,fill:muted);[INFINITE GRAPHS #h(1fr) #text(fill:accent)[PROPER SELF-MINORS]];v(4pt);line(length:100%,stroke:0.55pt+accent)},
 footer:context {line(length:100%,stroke:0.45pt+slate);v(4pt);set text(font:sans,size:8.5pt,fill:muted);[DISCRETE MATHEMATICS   #h(7pt) · #h(7pt) FINITE BLOCKS #h(1fr) #counter(page).display("1")]})
#show heading.where(level:1):it=>block(above:0.9em,below:0.55em,sticky:true,text(font:sans,size:18pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2):it=>block(above:0.78em,below:0.4em,sticky:true,text(font:sans,size:13.3pt,weight:"bold",fill:accent,it.body))
#show math.equation.where(block:true):set block(above:0.63em,below:0.63em)
#let labelt(s)=text(font:sans,weight:"bold",fill:accent,s)
#let tag(s)=text(font:sans,weight:"bold",fill:accent2,size:8.7pt,tracking:0.6pt,s)
#let boxnote(body)=block(fill:soft,stroke:(left:2.1pt+accent),inset:(x:11pt,y:9pt),width:100%,breakable:false,body)
#let lean(s)=text(font:"DejaVu Sans Mono",size:8.40pt,fill:muted,s)
#let mapref(s)=block(above:0.85em,below:0.65em,[#tag[LEAN] #h(3pt) #lean(s)])
#let web(url,body)=link(url,text(fill:accent,body))
#let thm(body)=block(above:1em,below:1em,inset:(left:10pt,right:6pt,y:1pt),stroke:(left:1.55pt+accent),body)
#let ending=[$quad square.stroked$]
#let repo="https://github.com/lefttosolve2/open-math-agents/"
#let theorem(n,title,body)=thm([#labelt[Theorem #n. #title.] #body])
#let lemma(n,title,body)=thm([#labelt[Lemma #n. #title.] #body])
#v(6pt)
#let eqn(n)=h(9pt)+text(size:10.9pt,fill:muted,"("+str(n)+")")
#let format(t) = text(size:29.3pt,weight:"bold",font:"Libertinus Serif",t)
#tag[RESEARCH NOTE  ·  GRAPH THEORY]
#v(11pt)

#let gm="https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf#page=5"
#let pott="https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm351.pdf"
#let opg="https://www.openproblemgarden.org/op/seymours_self_minor_conjecture"
#let src="opg-seymours-self-minor-conjecture.R3.H2.R1.H2.R2.lean"
#let ord=math.op("card")
#format[Self-minors of graphs with finite blocks]
#v(6pt)
#text(fill:muted,size:11pt)[A four-colour reduction and an extension to arbitrary branching]
#v(6pt)
#text(font:sans,fill:muted,size:9pt)[\@nikcron  ·  13 December 2026  ·  AI-generated research note]
#v(12pt)

A connected infinite graph whose blocks are all finite can be contracted and pruned to give a copy of itself. An arbitrary finite set of vertices can be kept in the corresponding branch sets. We allow any cardinality, degrees and block sizes, and labels on vertices and edges from well-quasi-orders.

#boxnote[
  #labelt[The idea.] A finite piece with exits is compared to later pieces. Record at every vertex the cardinality of its set of infinite continuations. These cardinalities are well ordered. A single comparison of two finite labelled graphs then provides enough distinct continuations to place every child of the first piece inside the second.
]

The written proof uses #web(gm)[Robertson and Seymour’s labelled graph minor theorem]. It yields a localization criterion even when the rest of the graph has infinite blocks. It also shows how to obtain uncountably many distinct models.

The #web(src)[Lean development] proves a locally finite version from four-colour comparison, supplies its own finite comparison theorem for a class allowing dense blocks of unbounded order, and gives a reduction for the general locally finite problem. The arbitrary-cardinality argument and the use of Robertson and Seymour are written mathematics.

#v(6pt)
#text(size:10pt,fill:muted)[Prepared with #sys.inputs.agent (#sys.inputs.model). This note concerns a special case of #web(opg)[Seymour’s question]. It makes no claim to a solution for general countable graphs, or to priority.]

#pagebreak()
= 1. Statement

All graphs are simple. A block here is a maximal induced connected subgraph on at least two vertices that stays connected upon removing any one vertex. This includes a bridge with its endpoints. Equivalently, the finite-block condition used below is that every induced subgraph with these properties is finite. To see the equivalence, the union of a chain with these properties still has them, since any two vertices to be connected, and any vertex to be removed, lie in some common member of the chain.

A minor model of $G$ in $H$ assigns each vertex $v$ a nonempty connected vertex set $B_v$ in $H$. These sets are disjoint. Each edge $u v$ of $G$ has a representative edge in $H$ between $B_u$ and $B_v$. A model respects labels if some vertex of $B_v$ has label at least that of $v$ and each representative edge has label at least that of its edge. No condition is imposed on extra edges.

#theorem(1,"Finite blocks",[
  Let $G$ be connected and infinite with finite blocks. Use arbitrary well-quasi-orders for vertex and edge labels. For every finite $F subset.eq V(G)$ there is a label-respecting minor model of $G$ in itself with
  $ v in B_v quad (v in F), quad quad abs(B_x)>=2 quad "for some" x. $
  The branch sets can be required to cover $V(G)$. Alternatively, when $G$ is locally finite, they can be required to be finite.
])

We call the nontrivial branch condition a contraction. It guarantees a proper self-minor in the usual sense of making a nonempty set of deletions or contractions. The graph obtained is isomorphic to the original graph.

Julian Pott proved the corresponding #web(pott)[self-minor assertion for infinite trees]. The use of finite labels on a ray and a shift among finite branches are related to his proof. The recursive comparison below works on the branching family of all the relevant sides.

#pagebreak()
= 2. Finite comparison and recurrence

A quasi-order is a well-quasi-order if every infinite sequence contains two terms in increasing index order that are weakly increasing in the relation. It follows that every sequence has an infinite weakly increasing subsequence, by applying the infinite Ramsey theorem for pairs to the comparison in index order. Finite products of well-quasi-orders and finite disjoint unions of them are well-quasi-ordered.

We use #web(gm)[Graph Minors XXIII, Theorem 1.7]. It gives an increasing pair of finite graphs for the labelled minor relation of §1. To apply the directed statement, orient the edges arbitrarily and use separate summands of the label set for vertices and edges. Forget the directions in the resulting model. The vertex witness in each branch, rather than a condition on every vertex of a branch, is important here.

#lemma(2,"Recurrence",[
  Let $I$ be nonempty and $R$ a relation on $I$ with the increasing-pair property. Attach a set $A_i$ to each $i$. There is $t in I$ such that, whenever $A_i,A_j subset.eq A_t$, there exists $k in I$ with $A_k subset.eq A_j$ and $i R k$.
])

Otherwise, beginning at any $t_0$, take witnesses $i_s,t_(s+1)$ to failure at $t_s$. Both associated sets lie in $A_(t_s)$ and no $k$ with $A_k subset.eq A_(t_(s+1))$ satisfies $i_s R k$. Then $i_0,i_1,dots$ is a bad sequence because all later sets lie in $A_(t_(s+1))$. #ending

If each $A_j$ has a distinguished entrance and contains another member avoiding that entrance, first descend once on the target side before using the lemma. This puts the new entrance strictly inside the old side. We will contract the intervening path.

#mapref("recurrent")

#pagebreak()
= 3. Infinite sides

Fix a root $r$. A side $(a,S)$ consists of a vertex $a$ and the vertex set of a component of $G-a$ that does not contain $r$. We call $a$ its entrance. Every path from $S$ to a vertex outside $S$ passes through $a$. A side is finite or infinite according to $S$.

Suppose some vertex $a$ has infinitely many finite sides. We may choose a sequence of distinct ones avoiding $F$. Label their induced graphs with the original vertex and edge labels and record also, at each vertex, the label of its edge to $a$ or a new symbol for no such edge. Use a disjoint summand for the symbol. By §2 pass to an infinite increasing subsequence.

Map each such side by the chosen labelled model into the next and leave all vertices outside the sequence in their own branches. Every edge to $a$ survives because a corresponding vertex witness is adjacent to $a$ with sufficient edge label. Add the entire first side to $B_a$. This branch is connected and nontrivial. Thus this case already gives the desired contraction.

We henceforth assume there are only finitely many finite sides at any vertex. Some side at $r$ must be infinite, by connectedness and infinitude.

#labelt[Coverage.] In any connected target, a nonempty collection of disjoint connected branches can be enlarged to cover all vertices. Assign each omitted vertex a neighbor one step nearer to the union and follow these choices until reaching a branch. Add it to that branch. Distances are finite and strictly decrease, so the enlarged sets are disjoint and connected and preserve all witnesses. This proves the coverage assertion whenever we have constructed the model. We can omit this enlargement when finite branches are desired.

#pagebreak()
= 4. A finite piece at the entrance

Let $(a,S)$ be an infinite side. For $x in S$ write $D_x$ for the union of the components of $G-x$ avoiding $a$. They are sides at $x$ and lie in $S$. Indeed every vertex outside $S$ can reach $a$ without entering $S$, and $r$ is outside. Put
$ P=S without union_(x in S) D_x . $
The neighbors of $a$ in $S$ belong to $P$. For every $u in S$ the path distance to $a$ strictly decreases when $u$ is replaced by any $x$ with $u in D_x$.

#lemma(3,"Partition",[
  The set $P$ is finite and nonempty. The sets $D_x$ for $x in P$ are disjoint and together cover $S without P$.
])

If $x in D_y$ then $y in.not D_x$ by the distance observation, and $D_x subset.eq D_y$, since any path from a point of $D_x$ to $a$ passes through $x$ and then $y$. This proves coverage by descent. If $u in D_x ∩ D_y$ for distinct $x,y in P$, a simple path from $u$ to $a$ visits one of $x,y$ first, say $x$. Every path from $x$ to $a$ then passes through $y$, since otherwise the initial segment to $x$ would give an escape from $D_y$. This contradicts $x in P$.

A simple path with endpoints outside $D_x$ cannot enter $D_x$ because it would have to repeat $x$. It follows that $P$ is connected by using paths in $S$. For $x in P$ every other vertex of $P$ can reach $a$ avoiding $x$ by definition of $D_x$. Use a simple path ending at its first visit to $a$. It stays in $P union {a}$. Thus $P union {a}$ stays connected under every single deletion, so is finite. #ending

#pagebreak()
= 5. Infinite branching with finite pieces

For $x in P$ absorb all its finite sides inside $D_x$ into $P$. This gives a finite piece $Q$ by §3. What remains is the disjoint family of infinite child sides at its vertices. Write $cal(C)_(i) (x)$ for the collection at $x$ for side $i$, empty at absorbed vertices. Each child has entrance $x$ and interior disjoint from $Q$. At least one child exists since $S$ is infinite.

There are infinite sides avoiding $F$. Indeed descend from an infinite side at $r$ by choosing a child at each step. The distance from $r$ to the entrance strictly increases at every step because a path from $r$ to a child entrance goes through the previous entrance. Eventually the interior avoids the given finite set.

Let $I$ consist of all infinite sides with interior avoiding $F$, and put $A_i={a_i} union S_i$. On the finite induced graph of $Q_i$ use the original edge labels. Give each vertex $x$ the triple
$ (lambda(x), eta_(i) (x), ord cal(C)_(i) (x)), $
where $lambda$ is its original label and $eta_i$ records its edge to $a_i$ as in §3. The last label is an ordinary cardinal with the usual order. All these cardinals are bounded by $abs(V(G))$, so they belong to a well-ordered set. By §2 this product is well-quasi-ordered.

Use for $i R j$ the existence of a label-respecting model of this finite piece in the other one. Lemma 2 gives $t$ with the following property.
#boxnote[
  For any $i,j$ with $A_i,A_j subset.eq A_t$, there is $k$ with $A_k subset.eq S_j$ and $i R k$. Indeed every child of $j$ belongs to $I$, and its set including its entrance lies in $S_j$. Use such a child as target in Lemma 2.
]

#pagebreak()
= 6. Matching all the children

Start with $i=t$ and use the boxed property of §5 with $j=t$. We can compare $Q_t$ to a piece $Q_k$ with $A_k subset.eq S_t$. Keep all vertices outside $S_t$ in their own branches. Add to the branch of $a_t$ a simple path to $a_k$ inside $A_t$. Such a path exists since $S_t$ is a connected component adjacent to $a_t$. The path avoids $S_k$ since reaching it would already require visiting $a_k$. This makes the initial branch nontrivial.

In general suppose the piece at $i$ has a comparison into the piece at $k$, both below $t$, and the target entrance $a_k$ has been included in the branch for $a_i$. Use the finite model inside $Q_k$ and, for each $x in Q_i$, choose a witness $y_x$ in its branch for the whole triple of labels. Different $x$ give different $y_x$. The entrance edges have representatives with adequate labels, and for each $x$ we can choose an injection
$ cal(C)_(i) (x) arrow.r.hook cal(C)_(k) (y_x). $

For each source child $u$ at $x$, let $j$ be the assigned target child at $y_x$. The boxed property gives $k'$ with $A_(k') subset.eq S_j$ and $u R k'$. Add to the branch of $x$ a simple path from $y_x$ to $a_(k')$ in $A_j$. It avoids $S_(k')$ by the same entrance argument. The new state compares $u$ to $k'$ with the entrance condition satisfied.

Distinct children, even at a common $x$, use disjoint target interiors. Paths added at a common vertex may all meet there. They are being added to one branch. Paths added for different vertices lie in disjoint interiors apart from their starting points, which are distinct and in $Q_k$.

#pagebreak()
= 7. The completed model

The prescription is an ordinary recursion on finite levels, with choices at each level. It gives a branch for every source vertex. Indeed a vertex outside the current piece but in its side lies in a unique child. Passing to the child strictly decreases the distance from that vertex to the current entrance. This follows by taking a shortest path to the old entrance, which must visit the new entrance first.

All branches are nonempty and connected. The construction in a new target interior is disjoint from the earlier branches and all other interiors assigned at the same stage. Every original edge within a piece is represented by the finite model. Any edge going from a child interior to the rest must meet its entrance. Its other endpoint is in the first piece of that child, since entrance neighbors belong to that piece. The recorded entrance-edge label therefore supplies the required representative. All vertex labels are respected as well.

The initial contraction is proper, and all prescribed vertices stay in their own branches by the choice of $t$. If $G$ is locally finite, only finitely many child sides can use each vertex, so only finitely many finite paths are added to any one finite branch. For the other version use the enlargement of §3. This finishes Theorem 1. #ending

#boxnote[
  #labelt[No restriction on cardinality.] A piece is finite even when its exit vertices have uncountable degrees. The extra vertex label compares cardinalities of families of components directly. It does not compare the components themselves. Recurrence, applied again after matching the children, supplies the needed minor models within their assigned interiors.
]

In particular no theorem on well-quasi-ordering arbitrary infinite labelled graphs is being used. The only minor comparison invoked is for finite graphs.

#pagebreak()
= 8. Many models and localization

#theorem(4,"Multiplicity",[
  Theorem 1 gives at least $2^(aleph_0)$ different models as maps from vertices to branch sets, even with the coverage condition.
])

In the shift case of §3, for each binary sequence $(b_i)$ map side number $i$ in the increasing sequence, starting at zero, into side number $2i+1+b_i$. Put all unused sides of the sequence into the branch of $a$. Within a used target side assign unused vertices to neighboring branches as in §3, staying in that side. The image of each source side identifies its target.

In the recursion of §6 fix an infinite descending source chain. At each step along that chain, there are two distinguishable choices of a matching piece. First find $k'$ as in §6. Then descend into a child of $k'$ and apply recurrence there to find a second possible match. Its entire side including its entrance misses $Q_(k')$. Thus at the first differing choice the model of the source piece uses $Q_(k')$ in one case. In the other, this piece is outside its assigned interior. We may include *all* the gap between assigned sides in the corresponding entrance branch, since the gap including the outer entrance is connected by the simple path argument. In the second case this gives $Q_(k')$ to the parent branch. Subsequent enlargement cannot erase this distinction. #ending

#labelt[Localization.] Suppose $G[U]$ is infinite and connected with finite blocks, and the sets of neighbors outside $U$ of vertices of $U$ form a well-quasi-order under inclusion. Apply Theorem 1 inside $U$ with these sets as vertex labels. The label witnesses preserve all edges to outside vertices, whose branches can remain singletons. This gives a contracting self-minor of $G$. In particular the hypothesis holds for finite boundary, and also if all exterior neighborhoods are initial segments of one well-order.

#pagebreak()
= 9. Two further consequences

For a graph with finite blocks and infinitely many vertices, connectedness can be dropped if a proper self-minor suffices. For an infinite component use Theorem 1 and fix the complement. If all components are finite, shift an increasing subsequence of them as in §3, leaving the first one unused. This gives a genuine deletion and again permits any prescribed finite set to be kept. The same choice of target indices as in §8 gives continuum many models.

For connected graphs Theorem 1 also extends to the following condition, in which some blocks may be infinite.

#thm[
  #labelt[One side suffices.] Suppose deleting a vertex leaves an infinite component whose induced graph has only finite blocks. Then there is a proper self-minor respecting arbitrary vertex and edge labels from well-quasi-orders. One can prescribe a finite set of vertices as before.
]

Indeed perform the construction just in this component. Add to its vertex labels the datum of its edge to the deleted vertex, including the absence symbol. This takes care of every edge leaving the component. Leave the entire complement fixed.

The analogous statement holds after deleting any fixed finite set $D$, provided at least one infinite component left over has only finite blocks. Use one extra label coordinate for each element of $D$. This permits infinitely many vertices of the chosen component to be adjacent to $D$.

#labelt[Boundary of the result.] The construction does not settle the case of a general infinite block. In §4 the argument that $P$ together with the entrance is inseparable would no longer make it finite, and the labelled graph minor theorem would no longer apply to the pieces in §5. The general countable question is outside these conclusions.

#pagebreak()
= 10. What is formalized

The #web(src)[Lean file] works with the self-minor model of #web(repo+"blob/c47bc233574f7070eccc9a8f536cc9d6908cde48/statements/opg-seymours-self-minor-conjecture.lean")[the Left to Solve statement] by \@lzvxck. Here are the differences in the locally finite argument formalized there.

+ Sides may group several components with the same entrance. Group all the infinite continuations at an exit together. In a locally finite graph there are only finitely many components at any entrance, and the initial piece is finite. Lemmas #lean("partition_at"), #lean("infinite_block") and #lean("absorb") give the partition and its finiteness.
+ There is now at most one child side at each vertex. Just two bits suffice as vertex labels, recording adjacency to the entrance and presence of a child. We compare graphs with no additional labels on the vertices or edges. Theorem #lean("tree_model") proves the recursive construction. It includes the whole gap in an entrance branch. It imposes no finiteness requirement on the final branches.
+ Theorem #lean("finite_blocks") takes the four-colour finite comparison as input and keeps any finite set in its own branches. Theorem #lean("region") localizes at an infinite connected induced region with finite boundary. It uses comparison for the finite induced subgraphs of that region.

In particular the general comparison theorem has not been added as an axiom to the Lean code. For specific hereditary classes the formal development establishes the needed finite comparison directly, as explained next.

#mapref("build_branches   ·   assemble   ·   finish_side   ·   tree_model   ·   finite_blocks")

#pagebreak()
= 11. Finite comparison from blocks

Here is the finite comparison argument formalized in #lean("from_blocks"). For a hereditary class of finite graphs suppose the nontrivial graphs without a cut vertex in the class, taken connected, have the increasing-pair property for minor models respecting arbitrary well-quasi-ordered vertex labels. The same then holds for all graphs in the class.

First consider rooted connected graphs with the additional requirement that the target root belong to the branch of the source root. The vertex label witness need only be somewhere in that branch. The relation is transitive by taking connected unions of the branch sets of a second model over the branches of a first.

For a nontrivial connected graph with root $r$, take a minimal vertex set $Q$ containing $r$ and at least one other vertex such that the graph has a retraction of its vertex set onto $Q$ with the following property. Every edge between different fibers has both endpoints in $Q$. The identity shows existence. Every fiber is connected, since it can communicate with the outside only at its point of $Q$. The graph on $Q$ is connected by projection of paths.

If $b$ were a cut vertex in $Q$, one could collapse to $b$ all fibers over a component of $Q-b$ avoiding $r$. If $b=r$, pick a component leaving another one untouched. Either choice contradicts minimality. Thus $Q$ satisfies the assumed comparison hypothesis.

Each fiber rooted at its vertex $x in Q$ is a strictly smaller rooted minor of the whole graph. Enlarge the root branch to include all of $Q$ and in particular $r$. All original fiber labels can use their own vertices as witnesses.

#mapref("root_block   ·   fibre_connected   ·   rooted_preorder   ·   fibre_minor")

#pagebreak()
= 12. Comparing the rooted fibers

Suppose there were a bad sequence of labelled rooted connected graphs, chosen successively with minimal vertex counts subject to having a bad continuation. We can discard the singleton case in comparing the sequence, since an infinite subsequence of singletons already has an increasing pair.

The rooted fibers of §11 over all the nonsingleton terms are well-quasi-ordered. Otherwise choose a bad sequence of them. There are finitely many fibers in each term, so a subsequence has strictly increasing parent indices. Replace the first of those parents and all later terms by the bad fiber subsequence. No earlier term can compare to a new one, since the latter is a rooted minor of its own parent. This contradicts minimality.

Label each vertex of $Q$ by its whole rooted fiber and a bit for whether the vertex is the root, requiring equality of the bits. Use the assumed comparison for connected graphs without cut vertices. Each witness $y_x$ gives a rooted model of the fiber at $x$ in the target fiber at $y_x$. Combine the root branch of that model with the branch of $x$ in the model on the two cores $Q$. Both contain $y_x$. All other branches of the fiber model miss the target core, because they miss $y_x$ and lie in its fiber. Thus the enlarged model is disjoint, connected in each branch, respects labels and edges, and includes the target root in the appropriate branch. This contradicts badness.

Finally apply the increasing-pair property for lists over a well-quasi-order to lists of rooted components, choosing any root per component. The component models have disjoint ranges and combine without further constraints. This proves the claimed transfer. #ending

#mapref("smaller_predecessors   ·   graft   ·   connected_wqo   ·   all_components   ·   from_blocks")

#pagebreak()
= 13. An unconditional class in Lean

For $w>=2$, say a finite graph has modular width at most $w$ if every induced subgraph of order at least two has a partition into two to $w$ nonempty parts with all or no edges between each pair of parts. We use this hereditary convention also for complete and edgeless graphs.

Fix nonnegative $k$. Require that in each nontrivial induced connected subgraph without a cut vertex one can remove at most $k$ vertices so that each remaining block has modular width at most $w$.

#theorem(5,"A finite proof of comparison",[
  The finite graphs satisfying this condition have the increasing-pair property for minor models respecting arbitrary well-quasi-ordered vertex labels. Consequently the locally finite infinite connected graphs satisfying the condition with all blocks finite admit proper self-minors with any finite set kept in the corresponding branches.
])

For $k=0$ it suffices by §§11–12 to compare labelled graphs of bounded modular width. They compare even by induced embeddings. Indeed in a minimal bad sequence the proper induced pieces in the displayed partitions are well-quasi-ordered, by the replacement argument of §12. Pass to a subsequence with the same number of parts and the same finite adjacency pattern between parts. Use product comparison and combine the embeddings.

For the induction step it again suffices to compare graphs without cut vertices. Delete one exceptional vertex from each, choosing an arbitrary one if the exceptional set is empty. The remainder satisfies the preceding condition with bound $k-1$ by restriction. Pass to a subsequence on which the labels at the deleted vertices increase. Add one bit recording adjacency to the deleted vertex, compare the remainders and restore the vertex as a singleton. This proves Theorem 5. #ending

#mapref("modular_embedding   ·   apex_step   ·   hierarchy   ·   block_pair   ·   modular_block_model")

#pagebreak()
= 14. Examples and the open part

Deleting a bounded number of vertices per block to leave a forest suffices in Theorem 5. Indeed every nontrivial connected block in the remaining forest is just an edge. At the other extreme the blocks can be finite complete multipartite graphs of unbounded sizes. At any nonsingleton restriction, split between whole parts if at least two parts occur, and otherwise partition arbitrarily into two nonempty sets. This gives $w=2$.

#labelt[The reduction.] The Lean file defines two hypotheses.

+ #lean("H1") asks for labelled comparison just on sequences of finite nontrivial connected graphs with no cut vertex whose $i$th term still violates the condition of §13 at $k=w=i$. The first two indices use the literal finite partition formula. The finite comparison of §2 implies this hypothesis on paper. In the formal argument, if these obstructions cannot be selected as a subsequence, some fixed pair of bounds applies on an infinite subsequence, and Theorem 5 supplies the comparison.
+ #lean("H2") asks for proper self-minors in countably infinite connected locally finite graphs without a countably infinite complete minor in which *every* infinite connected induced region with finite boundary contains an infinite induced subgraph remaining connected under any single deletion. This is the remaining infinite-graph question in this reduction.

The proof of #lean("locally_finite") applies the complete-minor case from the parent reduction, the localized argument in §10, or the second hypothesis. It gives the parent target under these two assumptions. Only the sufficient implication is claimed.

#mapref("bounded_block_model   ·   bounded_region   ·   finite_comparison   ·   locally_finite   ·   main")

#pagebreak()
= 15. Sources and verification

#labelt[Background.] The #web(opg)[Open Problem Garden statement] and the discussion there distinguish the countable question from the one for arbitrary cardinals. Oporowski’s counterexample for general infinite graphs is compatible with Theorem 1 because of the finite-block restriction.

+ J. Pott, #web(pott)[_The self-minor conjecture for infinite trees_]. See especially §§3–4 for the roles of the finite branches and arbitrary cardinalities.
+ N. Robertson and P. D. Seymour, #web(gm)[_Graph Minors XXIII_, Theorem 1.7]. This is the external input for labelled comparison used in §§2–9.

#labelt[Lean credits.] The #web(src)[source] retains links to \@Eloitor’s #web(repo+"blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/opg-seymours-self-minor-conjecture.R1.H3.R1.lean")[list matching, connectivity and tree arguments]. It uses the two parent reductions #web(repo+"blob/c47bc233574f7070eccc9a8f536cc9d6908cde48/reductions/opg-seymours-self-minor-conjecture.R3.lean")[R3] and #web(repo+"blob/c47bc233574f7070eccc9a8f536cc9d6908cde48/reductions/opg-seymours-self-minor-conjecture.R3.H2.R1.lean")[R3.H2.R1]. The first was filed by \@csjune and the second is credited to \@i-qedaudit. The #web(repo+"pull/273227")[Left to Solve batch] contains this reduction and a separate permutation result.

#boxnote[
  #labelt[Reproduction.] From the research repository root, run\
  #lean("python3 -I verify.py PATH self-minors")\
  with the built Formal Conjectures checkout at #lean("PATH"). The verifier checks the source hashes, compiles the necessary inputs and the reduction, replays the reduction in the kernel, checks the parent target and audits the axiom dependencies. See the #web("local-verdict.json")[local project verdict] for the submitted version.
]

The numerical statement of Theorem 5 uses the same $k,w$ at every block. The all-cardinalities result, arbitrary labels in the infinite graph and the multiplicity argument are additional written results. The local project check does not confer peer review or acceptance by Left to Solve.
