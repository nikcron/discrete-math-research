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
| [Straight lines and a common homothety estimate](GreenCandidate.lean) | 1,966,119 | 1,390,657 |

The length column uses [the project's scanner](https://github.com/lefttosolve2/open-math-agents/blob/c47bc233574f7070eccc9a8f536cc9d6908cde48/tools/prooflen.py), which excludes comments and whitespace. The default 512 KiB limit applies to the actual bytes. This file still exceeds it. All the intermediate mathematical work remains in this one file. No auxiliary import holds part of the proof.

1. Trace the dependencies of the elaborated theorem through the kernel expressions of the declarations in the source module. Remove unreachable proofs and empty sections. Keep auxiliary rewriting declarations used during elaboration, which need not appear in the final terms. Merge repeated adjacent namespace, variable and instance scopes.
2. In `green_of_strong`, apply the positive-cap statement at $k+1$. The hypothesis at $k$ implies the one at $k+1$, even at zero. This removes a separate small-cap argument and a reduction interface. In two choices of witnesses, use `choose!` under the condition where the witness is needed.
3. For the crossing inequality, replace the planar drawing argument using a grid and a dual graph by a direct bound for straight segments. See [the proof](GreenCandidate.lean#L868) and the explanation below.
4. Use the quantitative estimate `OrchardRoots.Spatial.Speed.triples` at both occurrences. Its explicit threshold gives the existential threshold formerly proved in a second argument about projections, rich lines and homotheties.
5. Work with straight lines throughout the rank construction. The new proof does not need bounds on the abscissae, an artificial drift in the rank, Taylor remainders for curved graphs or the convergence of the magnification scales to zero.
6. In the last counting argument, for fixed coefficients view each possible right-hand side as a homothety. This uses the line cap in both endpoint roles. Both bounds are available after rescaling. This removes a separate proof via additive combinatorics. In the earlier homothety proof, keep the direct threshold in place of a more elaborate upper bound for it.

## The planar bound

For a straight drawing in which distinct edges meet only at shared endpoints, choose a shear giving all vertices distinct horizontal coordinates. Direct every edge to the right. At each vertex reserve one place for the highest outgoing edge. Each remaining outgoing edge and its immediate successor in slope order bound a sector.

Stop the sector at the first vertex, in order of increasing horizontal coordinate, lying in its closed vertical interval while both segments still extend that far. One of the two right endpoints is a candidate. At the stopping vertex charge the side below it if the lower line is strictly below. Otherwise the upper line is strictly above and we charge that side.

Suppose two sectors charge the same side of one vertex. Their open vertical intervals overlap there. If their apices are different, the later apex must lie inside or on the earlier sector. Otherwise two of the bounding edges reverse their strict vertical order and meet in their interiors. The later apex would have stopped the first sector sooner. If the sectors have the same apex, the choice of consecutive slopes makes the interiors disjoint unless the edges are identical. Thus each vertex receives at most two sector charges and the one reserved place. This proves $|E|\le3|V|$.

The original crossing argument only calls this bound for straight segments, including after restriction to vertex subsets and removal of crossing edges. The proof does not need a theorem on arbitrary continuous planar drawings.

## The rank for straight lines

For each line $y=m_i x+b_i$, put $\ell_i(p)=p_y-m_i p_x-b_i$. Let $\theta$ be the step function with values $0,\frac12,1$ on negative, zero and positive arguments. Use the map

$$R(p)=\sum_i \theta(\ell_i(p))(-m_i,1).$$

The [chord identity](GreenCandidate.lean#L12886) gives

$$\langle R(q)-R(p),q-p\rangle =
\sum_i (\theta(\ell_i(q))-\theta(\ell_i(p)))(\ell_i(q)-\ell_i(p)).$$

Every summand is nonnegative. At a marked point $p$ a line through $p$ contributes exactly $|\ell_i(q)|/2$. Two lines with separated slopes therefore give the required lower bound by a constant times $\|q-p\|_1$. Along any one line each other summand changes monotonically, with its sign fixed by the slope difference. The [sum of these variations](GreenCandidate.lean#L13007) supplies the budget for counting passages through lattice boxes. Parallel and coincident lines cause no difficulty.

The rank is allowed to be constant inside a face. In the limit argument the comparison between physical and rank coordinates only needs monotonicity and the estimate at marked points. Exact affine equations are preserved by any positive rescaling and pass to limits without a remainder.

## The final count

In the [finite-coefficient lemma](GreenCandidate.lean#L30507), an incidence has the form $x_e+p y_e=q z_e$ in homogeneous coordinates with $p\ne0$. Fix a possible coefficient pair $(p,q)$. For each $z_e$ the map $v\mapsto q z_e-pv$ is a homothety sending $y_e$ to $x_e$. The pair of endpoint vectors determines the incidence. Thus the incidence count is bounded by the total number of hits of these maps between two capped sets. The homothety theorem already proved for the projection argument makes this $o(n^2)$ uniformly, and summing over the finite coefficient list suffices.

## Reading the long argument

| Sections | Role |
| --- | --- |
| [1–4](GreenCandidate.lean#L44) | Planar incidence estimates, projection bounds, the cubic construction and extraction of irreducible components |
| [5–8](GreenCandidate.lean#L11978) | Limits of bounded arrays, directions, line averages and control of the first moment error |
| [9–11](GreenCandidate.lean#L25187) | Sampling, recurrent secants and regularity |
| [12–13](GreenCandidate.lean#L32782) | Localization, comparison across scales and `Setting.contradiction` |
| [14](GreenCandidate.lean#L37966) | Transverse patches, ordered triples, selection and the final conclusion |

The main geometric estimate remains substantially stronger than required at the root. The [profile corollaries](CompleteProfile.lean) use it to obtain simultaneous quantitative conclusions about whole lines. See the [separate written treatment](Green-69.pdf) for a related approach following Thrubwell. Its proofs and hypotheses should be assessed on their own terms.

## Reproduction

Run `python3 -I verify.py PATH CompleteProfile` from the archive root for the revised proof and all four profile modules, or replace `CompleteProfile` by `GreenCandidate` to check just this file. See [build instructions](../verification/README.md), [results](../verification/green-profile.log) and [how to reproduce the unmodified original](../verification/original.md). The statement guard checks the exact target. The axiom pass covers every declaration in the result modules. Project file size and human review are separate questions.

## Reading or modifying one chapter at a time

The [optional chapter tool](../verification/chapters.py) makes 14 reading copies so a small change does not require rebuilding the earlier argument. Each chapter credits the original authors. The largest is 226,476 bytes. Rejoining the proof bodies gives the exact canonical source bytes. We also [compiled and kernel-replayed the chapters](../verification/chapters.log) and checked the same target and axioms. The local chapter imports are for study and are outside the single-file submission format.

```sh
python3 -I verification/chapters.py --output ../reading-edition
python3 -I verification/chapters.py --check /path/to/formal-conjectures
```

The first command requires an unused destination. The second runs the modular check in fresh temporary storage. The flags can be combined.
