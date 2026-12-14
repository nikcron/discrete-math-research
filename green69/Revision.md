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
| [Finite evaluations, two samples and shared linear maps](GreenCandidate.lean) | 1,785,901 | 1,262,491 |

The length column uses [the project's scanner](https://github.com/lefttosolve2/open-math-agents/blob/c47bc233574f7070eccc9a8f536cc9d6908cde48/tools/prooflen.py), which excludes comments and whitespace. The default 512 KiB limit applies to the actual bytes. This file still exceeds it. All the intermediate mathematical work remains in this one file. No auxiliary import holds part of the proof.

1. Trace the dependencies of the elaborated theorem through the kernel expressions of the declarations in the source module. Remove unreachable proofs and empty sections. Keep auxiliary rewriting declarations used during elaboration, which need not appear in the final terms. Merge repeated adjacent namespace, variable and instance scopes.
2. In `green_of_strong`, apply the positive-cap statement at $k+1$. The hypothesis at $k$ implies the one at $k+1$, even at zero. This removes a separate small-cap argument and a reduction interface. In two choices of witnesses, use `choose!` under the condition where the witness is needed.
3. For the crossing inequality, replace the planar drawing argument using a grid and a dual graph by a direct bound for straight segments. See [the proof](GreenCandidate.lean#L873) and the explanation below.
4. Use the quantitative estimate `OrchardRoots.Spatial.Speed.triples` at both occurrences. Its explicit threshold gives the existential threshold formerly proved in a second argument about projections, rich lines and homotheties.
5. Work with straight lines throughout the rank construction. The new proof does not need bounds on the abscissae, an artificial drift in the rank, Taylor remainders for curved graphs or the convergence of the magnification scales to zero.
6. In the last counting argument, for fixed coefficients view each possible right-hand side as a homothety. This uses the line cap in both endpoint roles. Both bounds are available after rescaling. This removes a separate proof via additive combinatorics. In the earlier homothety proof, keep the direct threshold in place of a more elaborate upper bound for it.
7. Keep track of all three chosen points on each line. A second application of the selection lemma then forces the stronger statement for whole lines used in the profile theorem.
8. Count sites on locally large cubic traces by grouping the sites at their last active scale. This replaces the earlier recursive partition of sites by curves.
9. In [the alignment lemma](GreenCandidate.lean#L27885), number the points inside each bin. When the number of triples of bins is small, many records have a long list of neighbors with the same pivot and the same three bins. Keep a frequent pattern of local numbers, including the numbers in the original row. Equality of points in any fixed position is now exactly equality of the corresponding bins. This gives all the needed matchings and removes the auxiliary theory of correlation matrices.
10. Use the original points as labels and their original supporting lines as the indices of sites in the rank construction. The maps to positions in the drawing remain separate. This removes conversions between two models of the real plane, a second definition of the line cap, and a table that previously had to recover which line each site represented.
11. In the proof about polynomial restrictions, keep all polynomial test vectors satisfying the directional equation. Recover the redrawings directly from the first and second derivatives. This also removes the need to construct a frame in the infinite system to reduce degrees.

12. Use [finite-dimensional descent](GreenCandidate.lean#L28442) for the space of evaluations of polynomials of degree at most three. In any nonzero subspace choose a coordinate where some element is nonzero and restrict to its kernel. The dimension drops. The finitely many coordinates so obtained [eventually lie in every window](GreenCandidate.lean#L28394), even though the windows need not be nested. This proves the frame property without approximating a basis.
13. The remaining one-variable tests are affine. If $P(X)=a+bX$, $\max(|a|,|b|)=1$, $|x|,|y|\le2$ and $y-x\ge t>0$, then [one of two values](GreenCandidate.lean#L18996) has modulus at least $t/4$. Use $b(y-x)=P(y)-P(x)$ and $a(y-x)=yP(x)-xP(y)$. In the two correction steps use the same [linear splitting](GreenCandidate.lean#L26743). Given $\ker D\subseteq\operatorname{im} J$ and a right inverse $R$ on the image of $D$, the residual $e-RDe$ lies in the image of $J$ and has a linear lift.

## The planar bound

For a straight drawing in which distinct edges meet only at shared endpoints, choose a shear giving all vertices distinct horizontal coordinates. Direct every edge to the right. At each vertex reserve one place for the highest outgoing edge. Each remaining outgoing edge and its immediate successor in slope order bound a sector.

Stop the sector at the first vertex, in order of increasing horizontal coordinate, lying in its closed vertical interval while both segments still extend that far. One of the two right endpoints is a candidate. At the stopping vertex charge the side below it if the lower line is strictly below. Otherwise the upper line is strictly above and we charge that side.

Suppose two sectors charge the same side of one vertex. Their open vertical intervals overlap there. If their apices are different, the later apex must lie inside or on the earlier sector. Otherwise two of the bounding edges reverse their strict vertical order and meet in their interiors. The later apex would have stopped the first sector sooner. If the sectors have the same apex, the choice of consecutive slopes makes the interiors disjoint unless the edges are identical. Thus each vertex receives at most two sector charges and the one reserved place. This proves $|E|\le3|V|$.

The original crossing argument only calls this bound for straight segments, including after restriction to vertex subsets and removal of crossing edges. The proof does not need a theorem on arbitrary continuous planar drawings.

## The rank for straight lines

For each line $y=m_i x+b_i$, put $\ell_i(p)=p_y-m_i p_x-b_i$. Let $\theta$ be the step function with values $0,\frac12,1$ on negative, zero and positive arguments. Use the map

$$R(p)=\sum_i \theta(\ell_i(p))(-m_i,1).$$

The [chord identity](GreenCandidate.lean#L10069) gives

$$\langle R(q)-R(p),q-p\rangle =
\sum_i (\theta(\ell_i(q))-\theta(\ell_i(p)))(\ell_i(q)-\ell_i(p)).$$

Every summand is nonnegative. At a marked point $p$ a line through $p$ contributes exactly $|\ell_i(q)|/2$. Two lines with separated slopes therefore give the required lower bound by a constant times $\|q-p\|_1$. Along any one line each other summand changes monotonically, with its sign fixed by the slope difference. The [sum of these variations](GreenCandidate.lean#L10190) supplies the budget for counting passages through lattice boxes. Parallel and coincident lines cause no difficulty.

The rank is allowed to be constant inside a face. In the limit argument the comparison between physical and rank coordinates only needs monotonicity and the estimate at marked points. Exact affine equations are preserved by any positive rescaling and pass to limits without a remainder.

## Recovering coefficients from derivatives

Here is the change in [Section 7](GreenCandidate.lean#L16474). Let $P_i(X,Y)$ be the polynomial at a label with slope $m_i$ and intercept $h_i$. Its coefficients are linear combinations of the features and the constant. Along an assigned triple the features vary affinely with the slope. Thus the three polynomials belong to a single family $A+tB$ at their respective values of $t$.

Write $D_t=\partial_X+t\partial_Y$. For either $j=1$ or $j=2$ we are given $D_{m_i}^j P_i=0$. Each coefficient in this identity has degree at most $j+1$ in the features. The frame hypothesis extends identities of degree at most three to the full line through each triple. Thus

$$D_t^j(A+tB)=0\qquad\text{for every real }t.$$

For $j=1$, the equations are $A_X=B_Y=A_Y+B_X=0$. In particular $A_Y$ is a scalar, common to the triple, so the restriction to the given line is $P_i(0,0)+h_i A_Y$.

For $j=2$, [compare four values of $t$](GreenCandidate.lean#L16547). This gives

$$A_{XX}=B_{YY}=0,\qquad B_{XX}+2A_{XY}=A_{YY}+2B_{XY}=0.$$

Differentiate the last two equations in $Y$ and $X$ respectively. They give $3A_{XYY}=0$. Also $A_{XXY}=A_{YYY}=0$. Thus $b=2A_{XY}$ and $c=A_{YY}$ are scalars. At each label in the triple they can be recovered as $2(P_i)_{XY}+m_i(P_i)_{YY}$ and $(P_i)_{YY}$, so the definitions agree across triples.

Subtracting the quadratic term $(Y-m_iX)(bX+cY)/2$ leaves zero second derivatives. Denote the value and two first derivatives of $P_i$ at the origin by $a_i,u_i,v_i$. On the line $Y=m_iX+h_i$ the restriction becomes

$$a_i+h_i w_i + X \left(u_i + h_i b/2 + m_i w_i\right),\qquad w_i=v_i+h_i c/2.$$

The intercept varies affinely with the slope on concurrent lines. Therefore $a_i,u_i+h_i b/2,w_i$ are exactly the three [required redrawings](GreenCandidate.lean#L16636).

Why could we discard the global degree bound in the projection argument? The space of [line restrictions](GreenCandidate.lean#L18790) is finite-dimensional since the directional equation bounds the degree **on each line** by $j-1$. The argument proving [vanishing](GreenCandidate.lean#L17896) can now test orthogonality using the polynomial vector it already constructs. Its separate degree bound for that construction still applies.

## The final count

In the [finite-coefficient lemma](GreenCandidate.lean#L27069), an incidence has the form $x_e+p y_e=q z_e$ in homogeneous coordinates with $p\ne0$. Fix a possible coefficient pair $(p,q)$. For each $z_e$ the map $v\mapsto q z_e-pv$ is a homothety sending $y_e$ to $x_e$. The pair of endpoint vectors determines the incidence. Thus the incidence count is bounded by the total number of hits of these maps between two capped sets. The homothety theorem already proved for the projection argument makes this $o(n^2)$ uniformly, and summing over the finite coefficient list suffices.

## Keeping three marks and recovering whole lines

A line of the table has three designated points. The [selection lemma’s conclusion](GreenCandidate.lean#L27759) now says that one irreducible cubic of degree three contains all three designated points on a positive fraction of the lines. A restriction keeps these points. A permutation in a local reduction records the order of the three positions, so it can be undone when passing back to the original table.

To see why the cubic must be irreducible, write $n=|A|$. By [the degree estimate](GreenCandidate.lean#L27820), at most $5kn$ lines can have all three marks on a nonzero polynomial of degree at most three unless it is an irreducible cubic. A linear factor accounts for at most $3kn$ lines, by choosing the position it hits. For the remaining lines all three points would have to belong to a conic. An irreducible quadratic cannot meet a line in three distinct points. A reducible quadratic accounts for at most $2kn$ further lines. This works even if the table has prescribed positions.

Now use [the selection a second time](GreenCandidate.lean#L34653). Once a cubic $F$ has been found, the conclusion is immediate if at least half the selected lines have every point of $A$ on them in $F$. Otherwise retain the lines having an extra point off $F$. Keep their first two marks and replace their third by such a point. The selection yields a cubic $G$ on a positive fraction of the resulting lines. It differs from $F$ on the finite set, yet has all the first marks of those lines in common with $F$. Bézout gives at most nine possibilities for the first mark. That accounts for at most $9n$ lines and contradicts the quadratic lower bound for large $n$.

This recovers the original whole-line conclusion for the [downstream theorem](CompleteProfile.lean). The second use of selection dispenses with the entire analysis of arbitrary curves visited in just one position, including the auxiliary sweep and a second collection of algebraic branching arguments.

## Counting all concentrated tiles together

For an integer $s$ partition the lattice into tiles of side $s^3$. Call a site active when an irreducible cubic through its three marks contains at least $s^2$ of the labels used in its tile. Count the sites active for any $s=2^j t$ with $t\ge18$. The [erasure bound](GreenCandidate.lean#L29083) is

$$\#\{\text{such sites}\}\le \left(\frac{36B}{t}+\frac2D\right)n^2,$$

where $n$ counts labels, $B$ is the constant in the rank variation bound and every irreducible cubic of degree three supports at most $n^2/D^2$ complete sites. Here $D>0$.

If a site is active at $s$ and inactive at $2s$, its witnessing cubic has between $s^2$ and $4s^2$ labels in the smaller tile. For a pool of $w$ labels with $18w\le s^4$, the [sum of the sizes](GreenCandidate.lean#L28955) of all distinct such traces is at most $2w$. Indeed any two meet in at most nine labels. Apply Cauchy–Schwarz to the multiplicities and absorb the off-diagonal terms. Since a trace of size $u$ accounts for at most $u^2$ sites, the charge is at most $8ws^2$. If the pool is larger, the tile itself has only $s^6\le18ws^2$ lattice sites. Summing by the variation bound gives $18Bn^2/s$ for this step, hence $36Bn^2/t$ over all steps.

Once $s^3>n$, every witness has at least $s^2$ labels globally. Sum over global traces and bound the count on each by $\min(u^2,n^2/D^2)\le un/D$. This accounts for the remaining $2n^2/D$. The same idea in [One local witness](Local-witness.pdf) works for balls of all integer radii. The revised proof uses nested tiles for a shorter argument.

## Reading the long argument

| Sections | Role |
| --- | --- |
| [1–4](GreenCandidate.lean#L54) | Planar incidence estimates, projection bounds, the cubic construction and intersections of traces |
| [5–8](GreenCandidate.lean#L9162) | Limits of bounded arrays, directions, line averages and control of the first moment error |
| [9–11](GreenCandidate.lean#L22115) | Sampling, recurrent secants and regularity |
| [12–13](GreenCandidate.lean#L29375) | Localization, comparison across scales and `Setting.contradiction` |
| [14](GreenCandidate.lean#L34392) | Transverse patches, ordered triples, selection and the final conclusion |

The main geometric estimate remains substantially stronger than required at the root. The [profile corollaries](CompleteProfile.lean) use it to obtain simultaneous quantitative conclusions about whole lines. See the [separate written treatment](Green-69.pdf) for a related approach following Thrubwell. Its proofs and hypotheses should be assessed on their own terms.

## Reproduction

Run `python3 -I verify.py PATH CompleteProfile` from the archive root for the revised proof and all four profile modules, or replace `CompleteProfile` by `GreenCandidate` to check just this file. See [build instructions](../verification/README.md), [results](../verification/green-profile.log) and [how to reproduce the unmodified original](../verification/original.md). The statement guard checks the exact target. The axiom pass covers every declaration in the result modules. Project file size and human review are separate questions.

## Reading or modifying one chapter at a time

The [optional chapter tool](../verification/chapters.py) makes 14 reading copies so a small change does not require rebuilding the earlier argument. Each chapter credits the original authors. The largest is 219,207 bytes. Rejoining the proof bodies gives the exact canonical source bytes. We also [compiled and kernel-replayed the chapters](../verification/chapters.log) and checked the same target and axioms. The local chapter imports are for study and are outside the single-file submission format.

```sh
python3 -I verification/chapters.py --output ../reading-edition
python3 -I verification/chapters.py --check /path/to/formal-conjectures
```

The first command requires an unused destination. The second runs the modular check in fresh temporary storage. The flags can be combined.
