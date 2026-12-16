# Green 69 in Lean, a revision of PR 286368

**Original proof by [@CongressionalInsights](https://github.com/lefttosolve2/open-math-agents/pull/286368).** This is a revision by @nikcron. The [single Lean file](GreenCandidate.lean) retains the source credits, including the use of @ThVerg’s work. See the [full credits](../AUTHORS.md). The revision is published here to make it available for inspection and reuse by the original authors and other researchers. The original PR remains the place for the Left to Solve submission.

## Exact claim

```lean
theorem OMA.solution : type_of% @Green69.green_69
```

For each natural number $k$ and real $\delta>0$ there is $c>0$ such that every finite $A\subset\mathbb R^2$ with at most $k$ points on a line and at least $\delta |A|^2$ rich ordered pairs has a subset of size at least $c|A|$ on a cubic. A rich pair determines a line containing a third point. The statement includes small sets and all line caps. The revised file imports exactly `FormalConjectures.GreensOpenProblems.«69»` and `Mathlib`.

## What changed

| Source | UTF-8 bytes | Project proof length |
| --- | ---: | ---: |
| [Original, e99138c3](https://github.com/lefttosolve2/open-math-agents/blob/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean) | 3,143,936 | 2,229,061 |
| After removing unused declarations | 2,213,369 | 1,577,423 |
| After sharing contexts and simplifying the last deduction | 2,068,050 | 1,463,488 |
| [After the sector argument and estimate reuse](https://github.com/nikcron/discrete-math-research/blob/dc53338f1bc90af1034d37e527a093bfa5e8ca12/green69/GreenCandidate.lean) | 2,009,257 | 1,421,857 |
| [Straight lines and a common homothety estimate](https://github.com/nikcron/discrete-math-research/blob/338734ef863672f0e7b056bdd0340543e27c89a1/green69/GreenCandidate.lean) | 1,966,119 | 1,390,657 |
| Three marks throughout and a single count for concentrated tiles | 1,836,221 | 1,299,330 |
| [Local indices and the original point and line types](https://github.com/nikcron/discrete-math-research/blob/8f251927dafa0dccfc9f58622a23de99027a4b08/green69/GreenCandidate.lean) | 1,816,005 | 1,285,052 |
| [First and second derivatives](https://github.com/nikcron/discrete-math-research/blob/fa7bb4b7085067e4f5196c3ea47bc4ee6d450d20/green69/GreenCandidate.lean) | 1,799,735 | 1,272,653 |
| [Finite evaluations, two samples and shared linear maps](https://github.com/nikcron/discrete-math-research/blob/81abceb07cc101ca9fd2b61a03c6769f9495dfb5/green69/GreenCandidate.lean) | 1,785,901 | 1,262,491 |
| One affine model and a pointwise dimension estimate | 1,769,735 | 1,250,456 |
| [Vertical comparison and an explicit third point](https://github.com/nikcron/discrete-math-research/blob/3a575995c43abfb53b43905396e11c5ce23f8cb2/green69/GreenCandidate.lean) | 1,753,620 | 1,238,717 |
| [One common scale at every place](https://github.com/nikcron/discrete-math-research/blob/bf786965bc04bb4596c6f8345c01169d250366a2/green69/GreenCandidate.lean) | 1,743,953 | 1,232,144 |
| [Directional limits and two shared counts](https://github.com/nikcron/discrete-math-research/blob/4b62493f50fdf032cf203cacb8d7ac6afb6a0416/green69/GreenCandidate.lean) | 1,728,833 | 1,221,077 |
| [Rectangles and homogeneous coordinates](https://github.com/nikcron/discrete-math-research/blob/280c93b47721296830633e05b213e66ec2b3e361/green69/GreenCandidate.lean) | 1,704,161 | 1,202,835 |
| [Shared projections, transverse averages and sharper counts](GreenCandidate.lean) | 1,693,876 | 1,195,622 |

The length column uses [the project's scanner](https://github.com/lefttosolve2/open-math-agents/blob/c47bc233574f7070eccc9a8f536cc9d6908cde48/tools/prooflen.py), which excludes comments and whitespace. The default 512 KiB limit applies to the actual bytes. This file still exceeds it. All the intermediate mathematical work remains in this one file. No auxiliary import holds part of the proof.

1. Trace the dependencies of the elaborated theorem through the kernel expressions of the declarations in the source module. Remove unreachable proofs and empty sections. Keep auxiliary rewriting declarations used during elaboration, which need not appear in the final terms. Merge repeated adjacent namespace, variable and instance scopes.
2. In `green_of_strong`, apply the positive-cap statement at $k+1$. The hypothesis at $k$ implies the one at $k+1$, even at zero. This removes a separate small-cap argument and a reduction interface. In two choices of witnesses, use `choose!` under the condition where the witness is needed.
3. For the crossing inequality, replace the planar drawing argument using a grid and a dual graph by a direct bound for straight segments. See [the proof](GreenCandidate.lean#L482) and the explanation below.
4. Use the quantitative estimate `OrchardRoots.Spatial.Speed.triples` at both occurrences. Its explicit threshold gives the existential threshold formerly proved in a second argument about projections, rich lines and homotheties.
5. Work with straight lines throughout the rank construction. The new proof does not need bounds on the abscissae, an artificial drift in the rank, Taylor remainders for curved graphs or the convergence of the magnification scales to zero.
6. In the last counting argument, for fixed coefficients view each possible right-hand side as a homothety. This uses the line cap in both endpoint roles. Both bounds are available after rescaling. This removes a separate proof via additive combinatorics. In the earlier homothety proof, keep the direct threshold in place of a more elaborate upper bound for it.
7. Keep track of all three chosen points on each line. A second application of the selection lemma then forces the stronger statement for whole lines used in the profile theorem.
8. Count sites on locally large cubic traces by grouping the sites at their last active scale. This replaces the earlier recursive partition of sites by curves.
9. In [the alignment lemma](GreenCandidate.lean#L26408), number the points inside each bin. When the number of triples of bins is small, many records have a long list of neighbors with the same pivot and the same three bins. Keep a frequent pattern of local numbers, including the numbers in the original row. Equality of points in any fixed position is now exactly equality of the corresponding bins. This gives all the needed matchings and removes the auxiliary theory of correlation matrices.
10. Use the original points as labels and their original supporting lines as the indices of sites in the rank construction. The maps to positions in the drawing remain separate. This removes conversions between two models of the real plane, a second definition of the line cap, and a table that previously had to recover which line each site represented.
11. In the proof about polynomial restrictions, keep all polynomial test vectors satisfying the directional equation. Recover the redrawings directly from the first and second derivatives. This also removes the need to construct a frame in the infinite system to reduce degrees.
12. Use [finite-dimensional descent](GreenCandidate.lean#L27140) for the space of evaluations of the three linear forms in the directional equation, combined with the first two powers of the slope. In any nonzero subspace choose a coordinate where some element is nonzero and restrict to its kernel. The dimension drops. The finitely many coordinates so obtained [eventually lie in every window](GreenCandidate.lean#L26836), even though the windows need not be nested. This proves the frame property without approximating a basis.
13. The remaining one-variable tests are affine. If $P(X)=a+bX$, $\max(|a|,|b|)=1$, $|x|,|y|\le2$ and $y-x\ge t>0$, then [one of two values](GreenCandidate.lean#L18341) has modulus at least $t/4$. Use $b(y-x)=P(y)-P(x)$ and $a(y-x)=yP(x)-xP(y)$. In the two correction steps use the same [linear splitting](GreenCandidate.lean#L25375). Given $\ker D\subseteq\operatorname{im} J$ and a right inverse $R$ on the image of $D$, the residual $e-RDe$ lies in the image of $J$ and has a linear lift.
14. Obtain constant sections as the case of zero slope in the affine model. This allows a single equation involving the second derivative in the direction of the line. A spanning argument makes the recovered coefficient the same on an entire slice.
15. Bound the dimension of the redrawings by following two successive incidences from a single live label. This estimates each evaluation separately and avoids computing a sum of squares of matrix entries.
16. Bound the total number of limiting lines through a typical point by the difference in vertical rank between two sample sites. This eliminates the auxiliary count of nearby tracks.
17. Replace the implicit function theorem and induction on polynomial degree by the formula for the third root of a cubic when we know two of its roots.
18. Choose a scale per label from one reference point by following at most three steps. This puts both coefficients of each remaining equation directly in a finite set.
19. Recover the [two vanishing estimates](GreenCandidate.lean#L19897) by division by a quantity with positive limit. Mathlib gives the [partition of unity](GreenCandidate.lean#L28724) used to localize estimates as the intercept varies.
20. Take two successive directional limits in the plane relation. They select a single value at every point while retaining all prescribed shifts.
21. Lift a motion by [one invertible map](GreenCandidate.lean#L25423) preserving the perturbed kernel. Use the same invertibility argument when refitting coordinates.
22. Use the common-neighbor bound in three parts of the proof. Use the estimate for all large traces in a tile a second time to handle the logarithmic bins with many labels.
23. Replace the ordering of roots by an extremum in a compact rectangle and reuse the intersection bound. This also improves the dependence on degree in the rectangle estimate from exponential to quadratic.
24. Use one proof of [the line cap for projective representatives](GreenCandidate.lean#L3070), both in the direction estimate and in the arithmetic argument. At a zero of a scalar redrawing, the [comparison of two scaled points](GreenCandidate.lean#L26610) follows by eliminating the common parameter in one homogeneous identity.
25. Use [one projection lemma](GreenCandidate.lean#L17102) for both the polynomial space in the disk and the space of polynomial data on chords. Restrict a positive bilinear form to a finite-dimensional subspace. The map into the dual is injective by positivity, hence surjective, even when the ambient space is infinite-dimensional.
26. Apply [one transverse comparison](GreenCandidate.lean#L20297) to both counts and polynomial weights. Integrating first along the transverse family gives a scalar multiple of the remaining line integral. The multiplier is the intensity for counts and zero in the vanishing moment case. The [separate written note](Transverse.pdf) develops a more general recovery argument. The Lean proof retains its own moment method.
27. For compartment sizes $a,b,c$, union size $t$ and count $u$ bounded by each pairwise product, [the new estimate](GreenCandidate.lean#L33243) is
    $$t^2 u\le 3(a^2+b^2+c^2)u\le 3abc(a+b+c)\le (ab+ac+bc)^2.$$
    The first and last inequalities follow from sums of squares, first for $a,b,c$ and then for $ab,ac,bc$. This replaces the parameter $18C$ by $6C$ in the density test.
28. For [triples with a common middle mark](GreenCandidate.lean#L33777), use $(Cm-n)^2(Cm+2n)\ge 0$ at each degree $m$. Summing gives $n^4\le C^3\sum m^3$ when $n^2\le C\sum m$. This improves the loss in choosing two anchors from $48C^3$ to $6C^3$.

## Counting the rectangles met by a curve

Divide each sorted coordinate list into blocks of at most $k$ entries. Each block gives a closed interval with endpoints at the first and last entry. Intervals for different blocks are disjoint. We use $m=\lfloor n/k\rfloor+1$ as an upper bound on the number of blocks per axis.

Let $F$ be an irreducible polynomial of total degree at most $d$. In each rectangle meeting its zero set take a [lowest zero](GreenCandidate.lean#L5785). If it is on neither a vertical side nor the bottom, the horizontal restriction has a local extremum there. Otherwise there would be two nearby values of opposite signs. Both signs would persist a little lower, giving another zero by the intermediate value theorem. Thus $F_x$ vanishes there. If $F_x$ is identically zero the curve extends to a vertical side along the horizontal slice.

Use the product $W$ of the equations of all grid walls. If $F$ divides $W$, its zeros lie on a wall and the number of rectangles is at most $2m$. Otherwise multiply $W$ by the nonzero partial derivative, using $1$ when the partial is identically zero. This product is coprime to $F$ since the partial has strictly smaller degree. We can now use the same Bézout inequality as for the other curve intersections. The [formal bound](GreenCandidate.lean#L5865) is

$$\#\{\text{occupied rectangles}\}\le (d(4+d)+2)m.$$

This replaces derivative sign codes, branch separation, and substitution into iterated univariate polynomials. No decomposition of the real curve into smooth arcs is required.

## The planar bound

For a straight drawing in which distinct edges meet only at shared endpoints, choose a shear giving all vertices distinct horizontal coordinates. Direct every edge to the right. At each vertex reserve one place for the highest outgoing edge. Each remaining outgoing edge and its immediate successor in slope order bound a sector.

Stop the sector at the first vertex, in order of increasing horizontal coordinate, lying in its closed vertical interval while both segments still extend that far. One of the two right endpoints is a candidate. At the stopping vertex charge the side below it if the lower line is strictly below. Otherwise the upper line is strictly above and we charge that side.

Suppose two sectors charge the same side of one vertex. Their open vertical intervals overlap there. If their apices are different, the later apex must lie inside or on the earlier sector. Otherwise two of the bounding edges reverse their strict vertical order and meet in their interiors. The later apex would have stopped the first sector sooner. If the sectors have the same apex, the choice of consecutive slopes makes the interiors disjoint unless the edges are identical. Thus each vertex receives at most two sector charges and the one reserved place. This proves $|E|\le3|V|$.

The original crossing argument only calls this bound for straight segments, including after restriction to vertex subsets and removal of crossing edges. The proof does not need a theorem on arbitrary continuous planar drawings.

## The rank for straight lines

For each line $y=m_i x+b_i$, put $\ell_i(p)=p_y-m_i p_x-b_i$. Let $\theta$ be the step function with values $0,\frac12,1$ on negative, zero and positive arguments. Use the map

$$R(p)=\sum_i \theta(\ell_i(p))(-m_i,1).$$

The [chord identity](GreenCandidate.lean#L9707) gives

$$\langle R(q)-R(p),q-p\rangle =
\sum_i (\theta(\ell_i(q))-\theta(\ell_i(p)))(\ell_i(q)-\ell_i(p)).$$

Every summand is nonnegative. At a marked point $p$ a line through $p$ contributes exactly $|\ell_i(q)|/2$. Two lines with separated slopes therefore give the required lower bound by a constant times $\|q-p\|_1$. Along any one line each other summand changes monotonically, with its sign fixed by the slope difference. The [sum of these variations](GreenCandidate.lean#L9828) supplies the budget for counting passages through lattice boxes. Parallel and coincident lines cause no difficulty.

The rank is allowed to be constant inside a face. In the limit argument the comparison between physical and rank coordinates only needs monotonicity and the estimate at marked points. Exact affine equations are preserved by any positive rescaling and pass to limits without a remainder.

## A vertical test for multiplicity

The rank also controls how many labels can represent lines through a point of the limiting drawing. Suppose all slopes have modulus at most $L$. Choose marked sites $x,p,y$ with

$$p_2-x_2>L|p_1-x_1|,\qquad y_2-p_2>L|y_1-p_1|.$$

Every limiting line through $p$ has $x$ strictly below it and $y$ strictly above. Start with any **finite** set of labels for such lines. In sufficiently accurate finite drawings they are distinct labels, and these strict inequalities persist. The vertical rank difference counts one for each such label. The contributions from all other labels are nonnegative because $y_2-x_2>L|y_1-x_1|$. Passing back to the limit proves the [vertical bound](GreenCandidate.lean#L23235).

For [typical centers](GreenCandidate.lean#L23292) at scale $T$, take sample sites with rescaled physical positions tending to $(0,-1)$ and $(0,1)$ as $T$ tends to infinity. A site in the center cell has position tending to zero. The chart controls the difference of the sample ranks by a constant times $T$. Fix a sufficiently large $T$ to make the exceptional fraction as small as desired. This gives a fixed bound on the number of labels for **all** lines through the site at the remaining centers. In particular it gives the [coincidence estimate](GreenCandidate.lean#L23326) for any specified slope and intercept.

## An explicit third point

Write $s(x)$ for the slope coordinate of a feature vector $x$. The only [polynomial tests](GreenCandidate.lean#L15790) used in the proof have the form

$$Q(x)=A(x)+s(x)B(x)+s(x)^2 C(x)$$

for three linear forms. Take $Q(x)=Q(y)=0$. Write $m=s(x)$, $n=s(y)$ and

$$D=(n-m)(C(y)-C(x)),\qquad N=B(x)-B(y)+2mC(x)-(m+n)C(y).$$

Direct expansion gives the [factorization](GreenCandidate.lean#L26144)

$$Q(x+t(y-x))=t(t-1)(n-m)(tD-N).$$

An assigned triple has distinct slopes. If the third point is a zero and the whole line is not, then $D\ne0$ and [the third parameter](GreenCandidate.lean#L26151) is $t=N/D$. The same formula works after cycling the labels. On the triple, $C$ is an affine function of slope and it takes different values at two points, so all three values differ.

Use the same parameter to interpolate the rescaled intercept along with the feature vector. The resulting [rational function](GreenCandidate.lean#L26169) is continuously differentiable wherever the denominator is nonzero. This gives [local Lipschitz bounds](GreenCandidate.lean#L26225) for each of the three ways to recover one label from two. Recurrence in the open neighborhood and the secant estimate then [rule out the failure of the identity on the line](GreenCandidate.lean#L27335). See also [Strip averages, §3](Strip-averages.pdf).

## Recovering coefficients from derivatives

Here is the change in [Section 7](GreenCandidate.lean#L15860). Let $P_i(X,Y)$ be the polynomial at a label with slope $m_i$ and intercept $h_i$. Its coefficients are linear combinations of the features and the constant. Along an assigned triple the features vary affinely with the slope. Thus the three polynomials belong to a single family $A+tB$ at their respective values of $t$.

Write $D_t=\partial_X+t\partial_Y$. We use the single equation $D_{m_i}^2 P_i=0$. More precisely $P_i=\sum_k v_{ik}G_k$ for fixed polynomials $G_k$ and a feature vector $v_i$ including the constant and $m_i$. Each coefficient of the equation has degree at most three in the features. The frame hypothesis extends every identity of the displayed three-form type to the full line through each triple. Thus

$$D_t^2(A+tB)=0\qquad\text{for every real }t.$$

[Compare four values of $t$](GreenCandidate.lean#L15957). This gives

$$A_{XX}=B_{YY}=0,\qquad B_{XX}+2A_{XY}=A_{YY}+2B_{XY}=0.$$

Differentiate the last two equations in $Y$ and $X$ respectively. They give $3A_{XYY}=0$. Also $A_{XXY}=A_{YYY}=0$. Thus $b=2A_{XY}$ and $c=A_{YY}$ are scalars. At each label in the triple they can be recovered as $2(P_i)_{XY}+m_i(P_i)_{YY}$ and $(P_i)_{YY}$, so the definitions agree across triples.

Subtracting the quadratic term $(Y-m_iX)(bX+cY)/2$ leaves zero second derivatives. Denote the value and two first derivatives of $P_i$ at the origin by $a_i,u_i,v_i$. On the line $Y=m_iX+h_i$ the restriction becomes

$$a_i+h_i w_i + X \left(u_i + h_i b/2 + m_i w_i\right),\qquad w_i=v_i+h_i c/2.$$

The intercept varies affinely with the slope on concurrent lines. Therefore $a_i,u_i+h_i b/2,w_i$ are exactly the three [required redrawings](GreenCandidate.lean#L16011).

Why could we discard the global degree bound in the projection argument? The space of [line restrictions](GreenCandidate.lean#L18145) is finite-dimensional since the directional equation bounds the degree **on each line** by one. The argument proving [vanishing](GreenCandidate.lean#L17296) can now test orthogonality using the polynomial vector it already constructs. Its separate degree bound for that construction still applies.

### Constant sections from the same model

If the coefficient of $X$ vanishes then $w$ and $mw$ are [both redrawings](GreenCandidate.lean#L16074). On each triple, both are affine in $m$. The three slopes are distinct. Multiplying an affine function with nonzero slope by $m$ would give a genuine quadratic, so $w$ must be constant there. We also know $w_i=B_0(v_i)+h_i c_i$ where $B_0$ is a linear form and $c_i=c/2$ is constant on each triple.

We need a [single coefficient on a slice](GreenCandidate.lean#L29647). The slice has $f(v_i)=1$ for a fixed linear form $f$ and is closed under the triples. For any label $\ell$ on the slice, keep just the labels with $(w_i,c_i)=(w_\ell,c_\ell)$. This nonempty set is still closed under the triples. The linear form

$$(v,h)\longmapsto B_0(v)-w_\ell f(v)+c_\ell h$$

vanishes on the lifted features of these labels. By the [spanning test](GreenCandidate.lean#L29618) it vanishes on the entire lifted space of the slice. Now take one fixed label $i_0$ in the slice and evaluate the form at $(v_{i_0},0)$. This gives $w_\ell=B_0(v_{i_0})$ independently of $\ell$. No connectedness assumption is required.

## A pointwise bound on redrawings

Let $\theta$ be the lower density parameter for live labels, $K$ the factor by which the box is enlarged during one step, $L$ an upper bound for absolute slopes and $a>0$ the lower separation between roles. A scalar redrawing has the form $f_i=v_i\cdot x$. Write $g(x,x)$ for the limit of the sum of $f_i^2$ over all three roles at the chosen sites in the box of radius $n$, divided by $n^2$.

Fix a live label $\ell$. For all sufficiently large $n$, [the first step](GreenCandidate.lean#L26881) produces at least $\theta n/16$ chosen sites on this label in the box of radius $Kn$, after discarding bad sites. At every such site all three labels have at least $\theta n/8$ occurrences in the box of radius $K^2n$. At least one of the two partners satisfies $|f_i|\ge a|f_\ell|/(4L)$ because the three values are affine in their separated slopes. A given partner can arise from at most two of the sites on $\ell$. Thus [summing over the partners](GreenCandidate.lean#L26932) gives

$$\frac{\theta n}{16}\frac{\theta n}{8}\left(\frac{a}{4L}\right)^2 f_\ell^2
\le 2\sum_{\text{chosen }p\text{ in the enlarged box}}\sum_{i\text{ at }p} f_i^2.$$

Divide by $n^2$ and [take the limit](GreenCandidate.lean#L27019). This yields $f_\ell^2\le Cg(x,x)$ with $C=2K^4/((\theta/16)(\theta/8)(a/(4L))^2)$. Only the lower threshold on $n$ depends on the fixed label.

As the live rows span, $g$ is positive definite. In a $g$-orthonormal basis $T_j$ the sum $\sum_j(v_\ell\cdot T_j)^2$ is at most $C$. Indeed, apply the pointwise bound to $x=\sum_j(v_\ell\cdot T_j)T_j$ and cancel the common factor if it is positive. Sum over all three roles at all chosen sites, divide by $n^2$ and pass to the limit. The left side tends to the dimension. The right side is at most $27C$ since there are at most $9n^2$ sites. This proves the [uniform bound](GreenCandidate.lean#L27060).

## A single-valued map from a monotone relation

Suppose that a locally bounded relation $R$ in the plane satisfies $\langle y-x,v-u\rangle\ge0$ whenever $u\in R(x)$ and $v\in R(y)$. For a fixed vector $e$ define $R_e(x)$ to consist of the limits of choices $u_n\in R(x+2^{-n}e)$ along the free ultrafilter already in use.

If $u,v\in R_e(x)$ then $\langle e,u\rangle=\langle e,v\rangle$. Indeed, for $i>j$, monotonicity gives $\langle e,u_i\rangle\le\langle e,v_j\rangle$. Take the limits first in $i$, then in $j$, and interchange the two sequences.

The [new relation](GreenCandidate.lean#L22421) is again monotone and locally bounded, and it respects the same monotonicity inequality with the original relation. Each required identity connecting outputs at $x$ and $x+t w$ passes to the limit by choosing witnesses at the two points after the same translation. First use the horizontal unit vector for $e$, then the vertical one. The second operation preserves equality of the first coordinates and gives equality of the second coordinates. Thus [one function](GreenCandidate.lean#L22467) satisfies all the shift identities. This removes the use of Baire category and a further filter on the plane.

## Moving linear equations

At the limiting system let $\ker D\subseteq\operatorname{im} J$ and choose $R,Q$ with $RD+JQ=1$. Suppose $A_n\to D$, $B_n\to J$ and $A_n B_n=0$. The maps $W_n=R A_n+B_n Q$ tend to the identity, so eventually they are invertible. They preserve $\ker A_n$. In finite dimension an injective endomorphism of a subspace is onto that subspace. Given $x_n\in\ker A_n$ tending to zero, $y_n=W_n^{-1}x_n$ lies in the same kernel and tends to zero. Hence $x_n=B_n Q y_n$ and $Q y_n$ is the desired small lift.

## Scaling from a single reference point

A dense family of records has a subfamily with the following [common neighbor property](GreenCandidate.lean#L2512). Write the three positions as $u,w,z$. If there are at most $n$ labels per role and at least $\varepsilon n^2$ records, with each $(u,z)$ specifying at most one record, at least $\varepsilon^2 n^2$ records remain. Each of their $u$ labels occurs together with one fixed $z_0$ somewhere in the original family. Indeed, for each choice of $z_0$ count all records whose $u$ is a neighbor of $z_0$. The sum of the counts over $z_0$ is $\sum_u d(u)^2\ge |T|^2/n$, where $T$ is the record set. Take a maximum. This one estimate is also used for the motion in Section 2 and for [choosing a projective chart](GreenCandidate.lean#L34033) in Section 14.

Use the number field and reference chart already obtained in Section 13. At a place $v$ write $N$ for the comparison factor, equal to one away from a fixed finite set and at most $M$ elsewhere. A record gives an equation $z=a u+b w$ in this chart. If $r z$ has coordinates in the field, then so do $r a u$ and $r b w$. This follows by taking rational representatives and using uniqueness of the two coefficients. With these scales the two coefficients become one, so each summand has norm within a factor $N$ of the norm of the sum. A known scale on $u$ can also be taken back to a scale on $z$ by dividing it by $a$.

Start with any representative of $z_0$ over the field. For each of its neighbors $u$ choose the scale just described. For each remaining $z$ use one of the corresponding $u$ labels and take the scale back. Finally for each $w$ take its scale from one such $z$. This uses [one step per role](GreenCandidate.lean#L32101). The choices are fixed across all records and all places. The ratios to the reference norm are bounded above and below by the powers $N^{\pm 1},N^{\pm 2},N^{\pm 3}$ for $u,z,w$ respectively.

For an arbitrary remaining record, [both coefficients](GreenCandidate.lean#L32142) in these fixed scales have absolute value at most $N^6$ since $1+2+3=6$. The [height bound](GreenCandidate.lean#L31740) now gives a finite set, independent of $n$. Apply these same scales to the planar representatives. Their [equations](GreenCandidate.lean#L32158) have exactly the required coefficients.

## The final count

In the [finite-coefficient lemma](GreenCandidate.lean#L25642), an incidence has the form $x_e+p y_e=q z_e$ in homogeneous coordinates with $p\ne0$. Fix a possible coefficient pair $(p,q)$. For each $z_e$ the map $v\mapsto q z_e-pv$ is a homothety sending $y_e$ to $x_e$. The pair of endpoint vectors determines the incidence. Thus the incidence count is bounded by the total number of hits of these maps between two capped sets. The homothety theorem already proved for the projection argument makes this $o(n^2)$ uniformly, and summing over the finite coefficient list suffices.

## Keeping three marks and recovering whole lines

A line of the table has three designated points. The [selection lemma’s conclusion](GreenCandidate.lean#L26282) now says that one irreducible cubic of degree three contains all three designated points on a positive fraction of the lines. A restriction keeps these points. A permutation in a local reduction records the order of the three positions, so it can be undone when passing back to the original table.

To see why the cubic must be irreducible, write $n=|A|$. By [the degree estimate](GreenCandidate.lean#L26343), at most $5kn$ lines can have all three marks on a nonzero polynomial of degree at most three unless it is an irreducible cubic. A linear factor accounts for at most $3kn$ lines, by choosing the position it hits. For the remaining lines all three points would have to belong to a conic. An irreducible quadratic cannot meet a line in three distinct points. A reducible quadratic accounts for at most $2kn$ further lines. This works even if the table has prescribed positions.

Now use [the selection a second time](GreenCandidate.lean#L33021). Once a cubic $F$ has been found, the conclusion is immediate if at least half the selected lines have every point of $A$ on them in $F$. Otherwise retain the lines having an extra point off $F$. Keep their first two marks and replace their third by such a point. The selection yields a cubic $G$ on a positive fraction of the resulting lines. It differs from $F$ on the finite set, yet has all the first marks of those lines in common with $F$. Bézout gives at most nine possibilities for the first mark. That accounts for at most $9n$ lines and contradicts the quadratic lower bound for large $n$.

This recovers the original whole-line conclusion for the [downstream theorem](CompleteProfile.lean). The second use of selection dispenses with the entire analysis of arbitrary curves visited in just one position, including the auxiliary sweep and a second collection of algebraic branching arguments.

## Counting all concentrated tiles together

For an integer $s$ partition the lattice into tiles of side $s^3$. Call a site active when an irreducible cubic through its three marks contains at least $s^2$ of the labels used in its tile. Count the sites active for any $s=2^j t$ with $t\ge18$. The [erasure bound](GreenCandidate.lean#L27758) is

$$\#\{\text{such sites}\}\le \left(\frac{36B}{t}+\frac2D\right)n^2,$$

where $n$ counts labels, $B$ is the constant in the rank variation bound and every irreducible cubic of degree three supports at most $n^2/D^2$ complete sites. Here $D>0$.

If a site is active at $s$ and inactive at $2s$, its witnessing cubic has between $s^2$ and $4s^2$ labels in the smaller tile. For a pool of $w$ labels with $18w\le s^4$, the [sum of the sizes](GreenCandidate.lean#L27628) of all distinct such traces is at most $2w$. Indeed any two meet in at most nine labels. Apply Cauchy–Schwarz to the multiplicities and absorb the off-diagonal terms. Since a trace of size $u$ accounts for at most $u^2$ sites, the charge is at most $8ws^2$. If the pool is larger, the tile itself has only $s^6\le18ws^2$ lattice sites. Summing by the variation bound gives $18Bn^2/s$ for this step, hence $36Bn^2/t$ over all steps.

Once $s^3>n$, every witness has at least $s^2$ labels globally. Sum over global traces and bound the count on each by $\min(u^2,n^2/D^2)\le un/D$. This accounts for the remaining $2n^2/D$. The same idea in [One local witness](Local-witness.pdf) works for balls of all integer radii. The revised proof uses nested tiles for a shorter argument.

## A second use for the trace bound

In the final reduction the marks are partitioned into compartments. For each trace $X$ of an irreducible cubic on the full set of $n$ marks, keep just the marks of $X$ in compartments $B$ where $|B\cap X|^2\ge18|B|$. Write $U_X$ for this set. For any finite family of distinct traces the [same intersection bound](GreenCandidate.lean#L33363) applied in each compartment gives $\sum_X |U_X|\le 2n$.

Suppose $n^2/C$ or more lines have been assigned such a trace with all three marks in its retained set. Write $e_X$ for the number assigned to $X$. Since the first two marks determine a line, $e_X\le |U_X|^2$. By summing, some used trace satisfies $n|U_X|\le 2C e_X$. Thus [one cubic carries](GreenCandidate.lean#L33379) at least $n^2/(2C)^2$ of the lines. This proof uses all three positions in the local conclusion. It eliminates the separate list of globally rich cubics and the argument by deletion.

## Reading the long argument

| Sections | Role |
| --- | --- |
| [1–4](GreenCandidate.lean#L84) | Planar incidence estimates, projection bounds, the cubic construction and intersections of traces |
| [5–8](GreenCandidate.lean#L8800) | Limits of bounded arrays, directions, line averages and control of the first moment error |
| [9–11](GreenCandidate.lean#L21328) | Sampling, recurrent secants and regularity |
| [12–13](GreenCandidate.lean#L28051) | Localization, comparison across scales and `Setting.contradiction` |
| [14](GreenCandidate.lean#L32772) | Transverse patches, ordered triples, selection and the final conclusion |

The main geometric estimate remains substantially stronger than required at the root. The [profile corollaries](CompleteProfile.lean) use it to obtain simultaneous quantitative conclusions about whole lines. See the [separate written treatment](Green-69.pdf) for a related approach following Thrubwell. Its proofs and hypotheses should be assessed on their own terms.

## Reproduction

Run `python3 -I verify.py PATH CompleteProfile` from the archive root for the revised proof and all four profile modules, or replace `CompleteProfile` by `GreenCandidate` to check just this file. See [build instructions](../verification/README.md), [results](../verification/green-profile.log) and [how to reproduce the unmodified original](../verification/original.md). The statement guard checks the exact target. The axiom pass covers every declaration in the result modules. Project file size and human review are separate questions.

## Reading or modifying one chapter at a time

The [optional chapter tool](../verification/chapters.py) makes 14 reading copies so a small change does not require rebuilding the earlier argument. Each chapter credits the original authors. Rejoining the proof bodies gives the exact canonical source bytes. The [chapter replay log](../verification/chapters.log) is for the [previous 1,704,161-byte revision](https://github.com/nikcron/discrete-math-research/blob/280c93b47721296830633e05b213e66ec2b3e361/green69/GreenCandidate.lean). The [current replay log](../verification/green-profile.log) covers the single file and its profile corollaries. The local chapter imports are for study and are outside the single-file submission format.

```sh
python3 -I verification/chapters.py --output ../reading-edition
python3 -I verification/chapters.py --check /path/to/formal-conjectures
```

The first command requires an unused destination. The second runs the modular check in fresh temporary storage. The flags can be combined.
