# Green 69

[Green’s problem](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.69) asks whether, for fixed k and δ, a real planar set of n points with at most k points per line and at least δn² rich ordered pairs must have cn points on one cubic. A pair is rich if its line contains another point of the set. Reducible cubics and lower degree are allowed.

## Current results

For the sharp bounds start with [Several cubics](Several-cubics.pdf) and [Second-order bounds](Second-order.pdf). For self-contained Lean results see [An infinite rounding exception](Six-lines.pdf) and [69 points for Green 69](Sixty-nine.pdf). For the effect of the line cap, see [The distribution of the line-cap gap](Gap-law.pdf) and [The order-thirteen grid](Thirteen.pdf). For exact counts and bounds above one half see [Integer rounding](Rounding.pdf), [Two cubic groups](Grid-pencils.pdf) and [Nine shared points](Nine-points.pdf). These are separate from the qualitative proof and the earlier partial results below.

### Reading the formal work

The later sections document the progression of the work. The early notes prove special cases and equivalences. Their local hypotheses describe what each separate argument uses. For the unrestricted result go to the [credited proof](Revision.md).

The [revised qualitative proof](GreenCandidate.lean) is based on [@CongressionalInsights’ proof in PR 286368](https://github.com/lefttosolve2/open-math-agents/pull/286368). Start with [the revision guide](Revision.md) and [the verification instructions](../verification/README.md). The common verifier builds every result from the released sources. The topic-specific logs are historical records. The project size check is separate from Lean's kernel checks.

### A second configuration of 69 points

[Finite examples with many rich pairs and small cubic supports](Finite-orchards.pdf) gives a catalogue and a complete list of maximizing equations for each entry. The 69-point example has **3,294 rich ordered pairs** with at most four points on a line. Its maximum on a cubic is **13**.

* [OrchardProof](OrchardProof.lean) and its imports verify the size, line cap, pair count and $13\le M\le30$ in Lean. In degree ten a modular rank calculation and an auxiliary polynomial through 35 points rule out a cubic through 31. See the [eight-module report](../verification/orchards.log) and the [matrices](OrchardMatrix.lean).
* The **exact maximum of 13** uses a separate [enumeration](verify-orchards.py) with [C++ source](orchards.cpp). All 35 maximizing projective cubics are smooth. Their real loci are connected in 25 cases and have two components in ten. At size 80 the maximum is again 13, with 4,206 rich pairs. The finite computations and their mathematical justification are outside Lean.
* [Coordinates and witnesses](orchards.json), [all maximizing equations](largest-cubics.json), [enumeration counts and hashes](orchard-check.log), [component checker](check-cubic-types.py) and [component counts](cubic-types.log) permit independent checks. See [reproduction instructions](../verification/README.md#finite-orchards).

### Constructions with small cubic supports

These written arguments concern sets below the positive-density regime. They are independent of every proposed proof of the qualitative problem.

* [Twelve points on a cubic](Ternary.pdf) gives a generic projection of the projective ternary cube with largest cubic size exactly twelve in every vector dimension at least four. A single weight and padding give integer planar sets with no four collinear and more than $n^{1.84046}$ rich ordered pairs for every sufficiently large $n$. The [integer checks](check-ternary.py) cover the small plane, incidence counts through dimension six and the strict exponent inequality. See [their output](ternary-check.log).
* [Almost quadratic counts and few marks on every cubic](Spheres.pdf) adapts the method of [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327). For $k\ge3$ and $b>0$, any $C>2\sqrt{2\log(k-1)}+2(k-2)/b$ suffices for $n^2\exp(-C\sqrt{\log n})$ lines with exactly $k$ points, no longer line, and at most $b\sqrt{\log n}$ on any cubic. This applies to every sufficiently large $n$. A second tradeoff concerns fixed cubic bounds. The proof reduces large cubic supports to lattice circles in one layer.

For a separate finite example, [Fifteen](Fifteen.lean) proves in Lean that fifteen explicit integer points with no four collinear give 162 rich ordered pairs and largest cubic size ten. [GaleFour](GaleFour.lean) turns a four-row check matrix into a lower bound of five on the number of missed points. [FifteenData](FifteenData.lean) checks the matrix and all four-column minors. See the [replay report](../verification/fifteen.log).

### Two fewer marks on a cubic

[Two more marks on the nodal construction](Two-extra.pdf) gives a self-contained Lean proof of an infinite family with line cap **four** at rich-pair density $17/25$. Take $g\ge39$ odd and divisible by three but not by nine. There are $5g+2$ points with largest cubic size $4g$ and at least $17g^2+15g-48$ rich ordered pairs. The baseline $\lceil 4n/5-1/2\rceil$ equals $4g+2$. [FourFifths.lean](FourFifths.lean) and its imports prove this, including the 197-point instance with at least 26,394 rich ordered pairs. The [22-module report](../verification/four-fifths.log) includes the kernel replay and axiom checks.

For the specified two groups and three centers the paper also gives a **written** classification of secants through real points defined over $\mathbb Q(\zeta_{12})$ in the normalized coordinates. It reduces the gain from any fixed list of additions in this field, off the first cubic, to the gain on the same initial 15 marks. For two additions respecting the line cap, the largest gain in rich ordered pairs is exactly 54. An example now has **77 points, 4,038 rich pairs and maximum 60**. See the [fixed-field calculation](check-fixed.py), its [log](fixed-check.log), and [independent counts](four-fifths-check.log) from [check-four-fifths.py](check-four-fifths.py). This stronger optimization is outside Lean.

[Secants over every intermediate group field](Fixed-fields.pdf) extends this classification. If $h\mid g$ are both odd, divisible by three and prime to nine after division by three, take additional real marks over $K_h=\mathbb Q(\zeta_{4h})$ off the first cubic. Every rich line meeting these additions has exactly the same marks at orders $h$ and $g$. The classification now has a written proof for all primes without a finite search. For the initial sets of the construction and **two** additions, the optimal gains over $K_3,K_{15},K_{21}$ are respectively 54, 96 and 102 at every permitted multiple. These optima use the [finite intersection search](check-two-orders.py) and [its results](two-orders-check.log). The 77-point and 107-point examples allow any real additions. Their respective maximum counts in this problem are 4,080 and 7,848 rich ordered pairs.

### The exact lower limit in every residue

[The rounding error in every residue class](Residues.pdf) gives a proposed sharp result for the rich ordered pair problem. Fix $1/2<x<1$ and line cap $k\ge4$. For density $x^2+(1-x)^2$ write $D=3/2-6(1-x)/(2x-1)$. The minimum largest cubic size lies between $\lceil xn+D\rceil-2$ and $\lceil xn+D\rceil+1$ for all sufficiently large $n$. The only possible two-mark drop for arbitrarily large sizes has $x=4/5$ and $n\equiv2\bmod 5$. At this fraction, the five lower limits of the error relative to $xn$ in residue order are $-1,-4/5,-8/5,-7/5,-1/5$. An [exact example](residues-check.log) has 257 points, 44,916 rich ordered pairs and largest cubic size 204.

* The paper gives a finite rule for every rational $x$ and every size class modulo its denominator. [Recurrent](Recurrent.lean) checks the integer exclusion and the construction choices. [Residues](Residues.lean) proves the lower limit in each residue assuming `GreenMixing.Screen.Geometry`. [TwoMarks](TwoMarks.lean) checks the two-mark bound given the same exclusion. The geometric inputs and the irrational case are written arguments. [Check the computations](check-residues.py) for all nine further examples.
* [Five mixed lines on two elliptic curves](Five-lines.pdf) handles the tie at $13/14$. Of all real torsion points of the two curves, a mixed line must have at least three marks, with one exclusive to each curve. The proposed classification gives four tangents and one axis. A short proof that suffices for the lower limit uses only the small example and classical Manin–Mumford. The stronger proof uses Galois action and [an interval check of all 157,409 exclusive joins](fourteen-check.log) among 999 marks.
* [TwentyFour](TwentyFour.lean) proves the line cap, rich-pair count and largest cubic size of the 24-point configuration in the real plane. [Halves](Halves.lean) verifies halving identities, a finite-field count, the calculation ruling out a stable cyclic subgroup of order four under the specified action, and the final surplus. The two main papers give the precise verification boundaries. See the [small configuration](../verification/fourteen.log), [residue](../verification/residues.log) and [saving](../verification/two-marks.log) reports.

### Four or five points per line

[Rounding at four or five points per line](Four-five.pdf) gives a written classification at caps $k=4,5$. Set $x=p/(p+q)$ for coprime integers $p>q>0$ and use rich-pair density $x^2+(1-x)^2$. Write $D=3/2-6q/(p-q)$. The lower bound $m_k(n)\ge\lceil xn+D\rceil$ fails infinitely often exactly for $q=1$ and

$$p\in\{4,8,12,13,14,16,20\}.$$

At every other rational fraction the proposed formula is an eventual equality. The seven examples use line cap four. [Exact calculations](check-small-caps.py) verify their [line histograms](small-caps-check.log) at individual sizes up to 3,107 marks. The general conclusion uses the reductions and written results cited in the paper.

The companion paper [Eight terms and a deficit of eighteen pairs](Eight-terms.pdf) proves the count that excludes $7/8$. The two normalized nodal groups have sizes $7g,g$ and there are $8g$ marks overall. At line cap five, their number of rich ordered pairs falls short of $50g^2$ by at least 18, with equality infinitely often. At cap four the shortfall is exactly 66. This calculation concerns the specific family in Section 1 of that note.

* [SmallCaps](SmallCaps.lean) proves the integer tests once the geometric budgets are supplied. [NodalCenters](NodalCenters.lean) proves the algebra for distinct tangent pairs at a common node.
* [Pentagon](Pentagon.lean), [ThreeClasses](ThreeClasses.lean) and [EightTerms](EightTerms.lean) give the classification of an eight-term vanishing sum on the unit circle under the stated order and noncancellation hypotheses. [RayEquation](RayEquation.lean), [TriangleRays](TriangleRays.lean), [PentagonRays](PentagonRays.lean) and [ShortOrders](ShortOrders.lean) give explicit consequences for mixed chords.
* [NormalizedChords](NormalizedChords.lean) proves the conic test. [ChordCounts](ChordCounts.lean) bounds the two kinds of exceptional labels. [SevenEighths](SevenEighths.lean) and [SharpEighteen](SharpEighteen.lean) include the line identities and the final counts under explicit accounting hypotheses. See the [small-cap replay](../verification/small-caps.log) and [extended replay](../verification/eighteen.log). The full incidence geometry and passage to the large-set problem remain written arguments.

### Seventeen exceptional fractions

[Seventeen exceptional fractions](Seventeen.pdf) gives a **written classification** for the rich ordered pair condition. Put $x=p/(p+q)$ with coprime integers $p>q>0$ and take density $x^2+(1-x)^2$. Write $D=3/2-6q/(p-q)$. At every fixed line cap $k\ge6$, the lower bound $m_k(n)\ge\lceil xn+D\rceil$ fails at infinitely many sizes exactly when $q=1$ and

$$p\in\{3,4,5,6,7,8,10,12,13,14,15,16,17,18,19,20,22\}.$$

For the other rational fractions equality holds for all sufficiently large $n$. The condition selecting triples can have different exceptions. For that condition the same note proves eventual equality if $k\ge4$ and either $q\ge6$ or $p+q\ge84$.

[Sharp bounds for mixed triples](Sharp-mixing.pdf) is the counting input. For two closed cosets of orders $a,b$ on distinct smooth or acnodal cubics, write $g=\gcd(a,b)$. At a fixed line cap, allowing deletions and a bounded number of extra marks, there are at most $87g+O(1)$ ordered collinear triples internal to neither part and at most $36g+O(1)$ rich ordered pairs which are rich in neither part. The same examples attain both coefficients, already with no seven collinear. Bounded remainders use the uniform torsion cover of Han, Luo and Yu. The alternative with polylogarithmic remainders suffices for the classification.

* [MixedRoots.lean](MixedRoots.lean) and [TorsionChords.lean](TorsionChords.lean) prove a divisibility test for roots of unity and the conic of mixed chords on a pair of nodal cubics. [MixingCounts.lean](MixingCounts.lean) gives finite counting implications including the bounds from the geometric alternatives.
* [RationalScreen.lean](RationalScreen.lean) proves the necessary list from the specified integer inequalities. It checks all numerical margins for the examples. [PencilNine.lean](PencilNine.lean) checks the smooth rational pair used for the last two examples, including its 729 chord and tangent cases. [HessePencil.lean](HessePencil.lean) verifies scalar identities for a separate varying family. See the [six-module replay](../verification/mixing.log).
* [Exact line enumeration](check-mixing.py) reproduces the [counts](mixing-check.log) on six configurations. [A second program](check-fractions.py) checks the [fraction table](fractions-check.log) and the common nine-point group. The passage to unbounded orders, the general geometric bounds and the resulting classification have no complete Lean proof here.

### Counting on real cubic groups

[Rational coordinates of two Abelian integrals](Meromorphic-primitives.pdf) improves the two-factor bound to **$O_d(\log^2(2N)\log\log(3N))$** and allows different denominators through $N$ at each point. Both coordinates can be bounded integrals of real meromorphic differentials on the same algebraic curve if there is no polynomial relation on the arc. Two applications of Rolle’s theorem give a quadratic zero bound, and periodic derivatives in logarithmic coordinates control degenerating annuli. Sections 17–20 give a separate real derivative estimate. This is a written proof.

[Counting grids on real cubic groups](Circle-grids.pdf) gives a new route to the rational lower limits below. On an irreducible correspondence of bidegrees at most $d$, outside the case of a translated algebraic subgroup, the number of grid pairs is $O_d(\log^6(2N))$ for any two real subgroup cosets of sizes at most $N$. The offsets can be arbitrary. The proof uses derivatives of the angle coordinates and a common bound for Wronskian zeros. At cap three, §§18–21 use this to avoid the uniform Mordell–Lang preprint in the lower-limit argument.

For three or more grids there is a separate argument via [Binyamini, Novikov and Zak](https://annals.math.princeton.edu/2024/199-2/p05) and [Peterzil and Starchenko](https://ems.press/journals/lem/articles/15704). For three pairwise distinct plane cubics it gives an upper bound of $198^2$ times the sum of the three pairwise gcds of the orders, plus a polylogarithmic remainder. Sections 22–24 specify which earlier results admit this alternative. Some sharper error terms still use the additional uniformity. These are **written proofs**, including the zero-counting and uniformity steps.

### Rational fractions at line cap three

[Rational lower limits at line cap three](Rational-limit.pdf) gives a proposed exact formula for the lower limit of $m_3(n)-xn$ for **every rational** $1/2<x<1$ at density $x^2+(1-x)^2$. Write $x=p/(p+q)$ in lowest terms, $t=p+q$ and $D=3/2-6q/(p-q)$. Starting with $z_0=\lceil tD\rceil$, test at most three consecutive integers by the divisibilities on page 3. For $q\ge2$, the answer is the first passing integer divided by $t$. For $q=1$ the answer is $z_0/t$, except at $13/14$ where it is $15/14$.

* [RationalLimit.lean](RationalLimit.lean) proves the arithmetic, proportional exclusions, constant terms at ties, and the final lower limit **given** the three fields of `GreenLimit.Geometry`. These encode a coarse lower bound, feasible data at each repeated discrepancy, and geometric constructions. See [the kernel report](../verification/green-ratios.log). Run `python3 -I verify.py PATH RationalLimit` from the archive root.
* There is a second, written theorem about how the lower limit varies with the fraction. Among reduced fractions with denominator at most $N$ in any fixed subinterval, the limiting weights for adding 0, 1 or 2 to the initial numerator are exactly $(785101,25127,582)/810810$. A finer law for each denominator depends on its gcd with 1430. Two finite counts in [check-ratios.py](check-ratios.py) agree on all the [reported weights](ratios-check.log). The equidistribution argument is in §§16–20.
* To calculate a particular example from this directory run `python3 -I check-ratios.py 55 8`. The uncorrected numerator 31 increases to 33 at $x=55/63$.

[The rational lower bound at cap three](Cap-three.pdf) treats $x=p/(p+q)$ with coprime integers $p>q>0$ and density $x^2+(1-x)^2$. Write $D=3/2-6q/(p-q)$. With no four collinear, a cubic contains at least $\lceil xn+D\rceil$ points for all sufficiently large $n$. This is a written theorem using the structural and torsion-cover inputs in §2. [CapThree.lean](CapThree.lean) checks the finite deductions from its stated hypotheses, including the reduction of the projection budgets and the last group relations. See [the audit](cap-audit.log).

[One missing point](One-missing.pdf) gives a family of configurations in which exactly one point of the smaller group has been deleted. It supplies the extra upper bound needed at certain rational fractions. Its construction is a written argument with exact [Jacobian](ten-check.log) and [branch calculations](ten-branches.log). Reproduce them with [check-ten.py](check-ten.py) and [check-ten-branches.py](check-ten-branches.py).

[Nine intersections and the last tie](Rigid-grids.pdf) proves the stronger geometric classification in the setting of two full groups below. In the case $x=13/14$, all possible groups at the proposed equality have either two or six too few rich ordered pairs. One mixed triple would make up the difference. The paper rules it out using the classification, Galois action, and [18 exact finite-field tests](tangents-check.log) from [check-tangents.py](check-tangents.py). The finite-field computation and general geometric deductions are outside Lean.

### A verified infinite exception at density five eighths

[An infinite rounding exception](Six-lines.pdf) proves that the integer formula below **fails for some rational x**, already for Green’s rich-pair condition. For every positive multiple g of twelve, there are n = 4g + 3 real points with at most six per line, at least **10g² + 15g + 30** rich ordered pairs and largest cubic size exactly **3g**. At x = 3/4 the density is 5/8 and the unrestricted formula would predict ⌈3n/4 − 3/2⌉ = 3g + 1. This gives an upper bound on the true guarantee at these sizes. It leaves the qualitative Green problem intact.

* [SixLines.lean](SixLines.lean) proves `OrchardSix.six_lines` and `OrchardSix.infinite_exception` in the pinned Green 69 definitions. The construction uses two nodal cubics and three extra marks. A cyclotomic substitution excludes seven collinear points. A polynomial restriction proves that the first cubic is maximal. The result is independent of every conjectural or preprint input to the asymptotic arguments.
* [verify-six.py](verify-six.py) builds the file in isolation, checks 147 declarations and replays the kernel. See the [audit](six-audit.log). [check-six.py](check-six.py) independently enumerates every line at g = 12, 24 and 36 using exact arithmetic modulo a cyclotomic polynomial. The [first example](six-check.log) has 51 points and exactly 1,650 rich ordered pairs.
* For the separate ordered-triple condition, §§10–11 give written deductions. At density 5/8 there are examples eight points below the rounded value, and at the sign transition 13/18 there are examples four points below it. Rebuild [Six-lines.typ](Six-lines.typ) with `build-sixln.py`.

```sh
python3 -I verify-six.py /path/to/formal-conjectures
python3 -I check-six.py
```

### Exact formulas near density one half

[The distribution of the line-cap gap](Gap-law.pdf) gives a finite rule for the optimal single-cubic guarantee at cap three. Write δ = x² + (1−x)², 1/2 < x < 1, H = (1−x)/(4x−2), D = 3/2 − 12H and M = ⌈xn + D⌉. Let mₖ(n) be the smallest possible largest cubic size with at least δ n² rich ordered pairs and at most k points per line. For sufficiently large n in the range **1/2 < x ≤ 217/433**, the rule is as follows.

* For k ≥ 4 use M. For k = 3 use the first integer m ≥ M for which the pair (m, n+9−m) meets one of the four rows below, in either orientation. One needs at most 108 increments.
* For rational x the formulas hold for **all** sufficiently large n. For irrational x they hold on a set of sizes of natural density one. They fail together infinitely often. At cap three the only possible failure gives M−1 instead, and for badly approximable x these failures have order log N up to size N. The corresponding bound for k ≥ 4 is O(N^(1/3)).
* For irrational x the limiting distribution of m₃(n) − m₄(n) is supported on all of 0 through 108. It has median 8, mean **85457278/4601025 ≈ 18.57353**, probability **29203/32175** of being positive and probability **64/1533675** of equaling 108. Equations (8)–(9) give every probability. The gap law also gives the limiting distribution of m₃(n) − xn. For the larger range 1/2 < x < 1 each tail at integer threshold j ≤ H still has the same probability.
* At cap three one can minimize the largest number of selected ordered triples on any irreducible cubic. For ℓ = n+9−m₃(n), the answer for every large size near one half is **⌈δ n²⌉ − ℓ² + 3ℓ + O(1)**, including the exceptional sizes above. See §§16–18 for the rigidity of the two groups in minimizing configurations.

[GapLaw.lean](GapLaw.lean) checks the conditional arithmetic from the finite input `GreenGap.Profile`, including the exact threshold at the rational endpoint. It also checks the 108-shift upper bound and witness, the rational exclusions in the next paragraph and the one-sided approximation with both residues prescribed. [verify-law.py](verify-law.py) checks 57 declarations and replays the kernel. See the [audit](law-audit.log) for all assumptions and exact conclusions. The geometry producing the finite profiles and the limiting distributions are written arguments.

[check-law.py](check-law.py) checks the closed formulas by two full cyclic enumerations for moduli 9 and 2860. See the [complete table of tails and probabilities](law-check.log). The Lean file independently evaluates the formulas, including the first and last tails, strict support, median and exact mean. Rebuild [Gap-law.typ](Gap-law.typ) with `build-glaw.py`.

[An explicit bound for mixed triples](Flecnodes.pdf) supplies the rational part of these results. The number of ordered triples internal to neither of two closed cosets with orders a,b is at most **1200 gcd(a,b) + O(1)** after bounded changes. The coefficient is independent of the number of changes. In logarithmic coordinates the first three derivatives of the determinant give a divisor containing all the one-dimensional cosets in the residual collinearity surface. Their projection degrees on the third factor have sum at most 88. This geometric estimate is independent of the arithmetic input to the torsion count. Rebuild [Flecnodes.typ](Flecnodes.typ) with `build-flec.py`.

These are written arguments awaiting independent review. The torsion arguments use the [Han, Luo and Yu preprint](https://arxiv.org/pdf/2609.17233v4#page=2) as an external theorem. The stability argument uses the pinned qualitative proof described below and [Thrubwell’s preprint](https://hexagonmath.org/pdf/2612.01655v1#page=48).

### Sharp guarantees for several cubics

[Several cubics in Green 69](Several-cubics.pdf) gives the optimal first-order guarantees when one can choose at most **r cubics**. Write j = ⌊1/δ⌋ and let x be the solution of j x² + (1−j x)² = δ in [1/(j+1),1/j]. The best guaranteed fraction of points is

**αᵣ = min(√δ, r x).**

The same family works for a second quantity. Discard points shared by different chosen cubics and count selected triples only when every mark on the supporting line belongs to one remaining piece. At least βᵣ n² − o(n²) triples are then counted, for the explicit finite minimum in §2. The sum of the square roots of the individual counts is at least αᵣ n − o(n). In particular two cubics have their point transition at 1/4 and their triple transition at 1/3. At density 1/2 the sharp guarantee for the number of ordered triples is (17/36 − o(1)) n².

* [SharpProfile.lean](SharpProfile.lean) and [TripleProfile.lean](TripleProfile.lean) prove the scalar inequalities, the covering and deletion estimates and the simultaneous leading guarantees from geometric assumptions.
* [ProfileFromGreen.lean](ProfileFromGreen.lean) proves those assumptions from CongressionalInsights’ pinned Lean development. [CompleteProfile.lean](CompleteProfile.lean) deduces the simultaneous theorem `GreenProfile.whole_profile`. The selection may include arbitrary ordered collinear triples. For the original question one can choose one witness per rich ordered pair.
* [verify-profile.py](verify-profile.py) first checks the exact qualitative proof below. It then builds the four additional modules and replays each in the kernel. The [audit](profile-audit.log) records the exact statements and standard axiom dependencies of all 122 new declarations. The [common verifier](../verification/README.md) runs this proof with the shortened source. To repeat the original experiment, see the [source instructions](../verification/original.md). The modules use local imports and have no separate submission. The constructions showing sharpness in §§13–14 are written arguments.

[Second-order bounds for several cubics](Second-order.pdf) strengthens the guarantees. For δ < 1/r² the optimal point and square-root counts are αᵣ n + O(1). For δ ≥ 1/r² there are examples for every sufficiently large n losing at least **n exp(−C √log n)** from αᵣ n, even with no four collinear. The optimal triple guarantee is βᵣ n² + O(n) over the whole interval 0 < δ < 1. One greedy sequence attains the lower bounds together. In the bounded-error ranges, configurations close to equality differ in only O(1) marks from unions of boundedly many finite cosets. Sections 15–16 give the alternatives at the transition.

These error and stability arguments are written, building on [Thrubwell, Appendix A](https://hexagonmath.org/pdf/2612.01655v1#page=50), [Gao, Ge and Kühne](https://web.math.princeton.edu/~tg1476/articles/UML.pdf#page=1) and [Beukers and Smyth](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf#page=7). The dispersed example in §§19–21 is elementary. Rebuild the notes from [Several-cubics.typ](Several-cubics.typ) and [Second-order.typ](Second-order.typ) with `build-several.py` and `build-rates.py` respectively.

### The effect of forbidding four collinear points

[The order-thirteen grid](Thirteen.pdf) sharpens the necessary conditions to a criterion for every pair of sufficiently large orders, assuming that the two cosets are closed, have nine common marks and have no four collinear. Necessity holds at every size. Each row allows exchange of the orders.

| First order m | Second order ℓ | Construction |
| --- | --- | --- |
| 9 divides m | 3 divides ℓ | [Flexible orders](Flexible-nine.pdf) |
| 10 divides m | 10 divides ℓ | [Reflected cubics](Reflected.pdf) |
| 10 divides m | 11 divides ℓ | [A universal pair](Universal-pair.pdf) |
| m ≡ 10 mod 20 | 13 divides ℓ | [The order-thirteen grid](Thirteen.pdf) |

For the last row, unless another row applies, the geometry forces both cubic equations and all nine coordinates up to projectivity and a choice of real embedding of ℚ(√17). The tangent at one shared mark passes through a point of order two on the other curve. If 20 divides m, four marked points would lie on this tangent.

* [TangentOrders.lean](TangentOrders.lean) contains an exhaustive certificate. Lean checks the branches through all 84 possible triples at each extension stage, the tangent alternatives, the real determinants and the normalized parameters of the three rigid pairs. [verify-tangent.py](verify-tangent.py) checks 114 declarations and replays the kernel. The [audit](tangent-audit.log) records `GreenNine.full_geometry`, `GreenNine.nine_labels`, `GreenNine.grid13_only`, `GreenNine.axis13_facts` and `GreenNine.axis_triple`. The finite theorem assumes `GreenNine.Rules` and `GreenNine.Charts`. [Tangent orders](Tangent-orders.pdf) derives these geometrically. The real components and the passage to the projective line in the last row are written arguments.
* [check-templates.py](check-templates.py) checks three small examples over real quadratic fields. See the [exact output](template-check.log). [check-gaps.py](check-gaps.py) and the [earlier table](gap-check.log) concern the weaker divisibility test without the parity condition. Use [check-law.py](check-law.py) for the refined table.
* [check-thirteen-data.py](check-thirteen-data.py) verifies the coordinate and Galois data in [the log](thirteen-data.log). [check-thirteen.py](check-thirteen.py) checks [all 8,159 joining lines](thirteen-check.log) between points exclusive to the two curves among 249 points. Rebuild [Thirteen.typ](Thirteen.typ) with `build-thirteen.py`.

[Flexible orders with no four collinear](Flexible-nine.pdf) gives the construction for every pair of sufficiently large orders in the (9,3) pattern. It uses [Gao and Habegger’s relative theorem](https://link.springer.com/article/10.1007/s00222-026-01443-3), a generic first curve and continuation of torsion points around a nodal member. In particular the rational lower-limit bound at cap three below improves from D + 162/t to **D + 3/t**. Rebuild [Flexible-nine.typ](Flexible-nine.typ) with `build-flex.py`.

[A universal pair of cubics](Universal-pair.pdf) gives explicit smooth cubics over ℚ(√2) valid for every pair of orders in the (10,11) pattern. The Galois argument uses [Freitas and Siksek, Theorem 1](https://www.numdam.org/item/10.5802/jtnb.894.pdf#page=3) and reduces the question of mixed triples of real torsion points to just 213 points. The resulting upper bound for the difference between line caps three and four is 109 points on a set of sizes of density one for each fixed irrational x.

* [check-galois.py](check-galois.py) verifies the two discriminants, j invariants and finite Frobenius tests in [the log](galois-check.log). [check-divisions.py](check-divisions.py) proves the necessary separation on all 2,483 joining lines of the 213-point example by rational interval arithmetic. The same [check](division-check.log) also covers a 321-point example. Rebuild [Universal-pair.typ](Universal-pair.typ) with `build-upair.py`.

[Reflected cubics and a sharp gap of 108 points](Reflected.pdf) realizes the (10,10) row by two reflected copies of one curve over ℚ(√5). A short lattice vector turns large simultaneous Galois orbits into identities of elliptic functions. Chord degrees and a projective obstruction rule out those identities. This reduces the problem to the two real groups of order 1,200. The construction improves the preceding 109 to 108.

* [check-reflection-data.py](check-reflection-data.py) verifies [the arithmetic and two small lattice calculations](reflection-data.log). [check-reflections.py](check-reflections.py) uses rational intervals to verify [all 1,418,481 joining lines](reflection-check.log) between exclusive points among 2,391 points. Rebuild [Reflected.typ](Reflected.typ) with `build-mirror.py`.

The constructions, the geometric interpretation and the asymptotic comparisons are written proofs awaiting independent review. The comparisons use the [Han, Luo and Yu preprint](https://arxiv.org/pdf/2609.17233v4#page=2) through the rounding result. The finite Lean classification and the explicit pair construction are independent of this preprint.

```sh
python3 -I verify-tangent.py /path/to/formal-conjectures
python3 -I verify-law.py /path/to/formal-conjectures
python3 -I check-templates.py
python3 -I check-gaps.py
python3 -I check-galois.py
python3 -I check-divisions.py
python3 -I check-reflection-data.py
python3 -I check-reflections.py
python3 -I check-thirteen-data.py
python3 -I check-thirteen.py
python3 -I check-law.py
```

### Two groups with nine common points and prescribed orders

[Two cubic groups of prescribed sizes](Grid-pencils.pdf) constructs cyclic subgroups of orders **m and l for any two sufficiently large integers**, on distinct smooth real plane cubics. They have nine common points. Their union has exactly twelve lines of four points, none with more. Its rich ordered pair count is m² + l² − 3n − 75 + 2 gcd(m,3) + 2 gcd(l,3), where n = m + l − 9.

The construction uses a grid of nine sums of two elements on each curve. Two shape parameters and an implicit function calculation allow all four group angles to be prescribed locally. [check-grid.py](check-grid.py) verifies the two rational determinants in [the source](Grid-pencils.typ) with exact truncated polynomial arithmetic. Run `python3 -I check-grid.py` and compare the [output](grid-check.log). The local argument alone gives a line cap of six. The proof of the cap of four uses [Gao and Habegger’s relative Manin–Mumford theorem](https://link.springer.com/article/10.1007/s00222-026-01443-3) and the monodromy of a family of elliptic curves. Rebuild with `build-gridg.py`.

[Integer rounding in Green 69](Rounding.pdf) uses these groups without residue restrictions. Fix a line cap k ≥ 4, write δ = x² + (1−x)² with 1/2 < x < 1 and D = (18x−15)/(4x−2). Let m(n) be the smallest possible maximum cubic size at rich-pair density at least δ.

* For **all but finitely many rational x**, m(n) = ⌈xn + D⌉ for every sufficiently large n. [An explicit bound](Flecnodes.pdf) proves the formula whenever the reduced denominator is greater than 1,200 or x ≤ 11/21.
* For **every irrational x**, this exact formula holds on a set of sizes of natural density one. The error m(n) − xn has limiting distribution uniform on [D,D+1]. For badly approximable x, [the subsequent argument in §15](Gap-law.pdf#page=16) improves O(√N) to O(N^(1/3)) exceptions through size N. The analogous distribution for a minimum over selections of triples is in Theorem 3.
* At k = 3 the same rational lower bound holds with the same exclusions. For a rational x of reduced denominator t the lower limit is at most D + 162/t from the argument in that note, sharpened to D + 3/t in [Flexible orders](Flexible-nine.pdf).

These are written results awaiting independent review. The lower argument uses the same [Han, Luo and Yu preprint](https://arxiv.org/pdf/2609.17233v4#page=2) as [Nine shared points](Nine-points.pdf). Rebuild [Rounding.typ](Rounding.typ) with `build-round.py`. Only the exact Taylor arithmetic of the new construction has been checked computationally.

### An exact example at density two-thirds

In a set of **69 points with no four collinear**, exactly 3,210 ordered pairs have a third point on their line. A cubic contains 54 points and no cubic contains 55. The asymptotic proportion at density 2/3 would give just over 54. This disproves the use of that exact proportion as a finite guarantee. Green’s qualitative conjecture is consistent with the example.

* [SixtyNine.lean](SixtyNine.lean) proves `Orchard69.sixty_nine` and `Orchard69.finite_loss`. The two statements use Green’s own definitions. The file assumes no result about dense triples. All signs are proved exactly using a number field of degree at most 36, a norm bound and integer calculations in the kernel.
* [verify-example.py](verify-example.py) compiled the full file in a fresh directory, checked 20 declarations and replayed the module in Lean’s kernel. The [log](example-audit.log) gives the precise statements. The project’s static `--code` check passed. The file is a separate finite result.
* [check-points.py](check-points.py) independently evaluates all 52,394 unordered triples using interval arithmetic and exact polynomial reductions. The [log](point-check.log) reports 535 zeros, 460 on one cubic and 85 on the other with 10 in common. All match the two cyclic orders in the [note](Sixty-nine.pdf). [69-points.json](69-points.json) contains the incidence list and approximate coordinates for display.

Run from this directory using Python 3.10 or later.

```sh
python3 -I verify-example.py /path/to/formal-conjectures
python3 -I check-points.py
```

Rebuild [Sixty-nine.typ](Sixty-nine.typ) with `build-ex69.py`. The data and scripts for these checks are local. Nothing in this example is a submission to the qualitative problem.

### The additive constant for irrational limiting fractions

Write δ = x² + (1−x)², 1/2 < x < 1. For fixed line cap k ≥ 3 and irrational x, let m(n) be the smallest possible maximum number of marks on a cubic among n-point sets with ≥ δ n² rich ordered pairs. The written result in [Nine shared points and the sharp constant in Green 69](Nine-points.pdf) is

**lim inf (m(n) − x n) = (18x − 15)/(4x − 2).**

Both signs occur. The change is at δ = 13/18. The follow-up [Integer rounding](Rounding.pdf) treats all but finitely many rational x for line cap at least four. For the rich-pair condition the boundary x = 5/6 requires a separate argument. The selected-triple exception there is in [An infinite rounding exception](Six-lines.pdf#page=12). The same note gives the sharp secondary term for whole selected triples and exact rigidity along an extremizing sequence.

This argument builds on [Thrubwell, §14 and Appendix A](https://hexagonmath.org/pdf/2612.01655v1#page=48). The lower bound uses the locally checked qualitative theorem described below and [Han, Luo and Yu, Theorem 1.1](https://arxiv.org/pdf/2609.17233v4#page=2), a preprint used as an external result. Two projection kernels give a bound for mixed triples proportional to the greatest common divisor of the group sizes. The examples share nine torsion points between an acnodal and a smooth cubic. Their proof uses good reduction at primes on just one side of the construction. In particular 126 points give 10,644 rich ordered pairs with no four collinear and at most 99 points on any cubic. These asymptotic statements and the 126-point example are written results, outside the Lean verification of the 69-point example. Rebuild [Nine-points.typ](Nine-points.typ) with `build-nine.py`.

### Qualitative proof by CongressionalInsights

The author of [PR 286368](https://github.com/lefttosolve2/open-math-agents/pull/286368) supplied a separate [Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean) of the exact root while this work was in progress. The author gives the earlier source credits in the file. I verified the exact blob `99739c9e8f50dfdf55044464657034aebcc0faee`, compiled the source with Lean 4.33.1 on the project pin, passed the target guard and checked the axiom lists. A separate `leanchecker` replay passed. See the [audit](candidate-audit.log) and [replay script](verify-candidate.py).

The pinned source has 3,143,936 bytes. The local project checker and the PR bot reported the standard 512 KiB size limit. [PR 286368](https://github.com/lefttosolve2/open-math-agents/pull/286368) was still open at the 21:49 UTC check on 13 December 2026. Project acceptance is separate from the mathematical replay. I left [desk note 2554327](https://lefttosolve.com/p/Green69.green_69), handed back the lease and filed no competing proof. Nothing here claims credit for the author's solution.

## Proposed proof for arbitrary positive density

Start with [Green 69, complete argument](Green-69.pdf), a 96-page bookmarked collection of the four companion papers. Part I contains the problem statement, the geometric argument and the conclusion. Its §28 gives the dependency guide. [Rank-to-plane.pdf](Rank-to-plane.pdf) is the same part alone. Rebuild all four from the sources, including [Rank-to-plane.typ](Rank-to-plane.typ), with `build-green.py` using Typst and PyMuPDF in Python.

**Status on 13 December 2026.** This is a proposed mathematical proof. It follows [Nempnett Thrubwell, Collinear triples, cubic curves and visibility Ramsey](https://hexagonmath.org/pdf/2612.01655v1), a concurrent preprint encountered after the earlier special cases and label results. Thrubwell is the source of the overall strategy and the prior unrestricted claim. The proof here uses different arguments in several places. It has not been independently reviewed or fully formalized in Lean. In particular it should not be read as a certified resolution by Left To Solve.

The claim covers any selected family of at least δ n² ordered triples of distinct collinear points, with a fixed line cap. One irreducible cubic would carry all three marks of at least c n² of these triples. The proof allows arbitrary real coordinates and does not give effective constants in this generality.

| Part | Argument | Local Lean verification |
| --- | --- | --- |
| [I](Rank-to-plane.pdf) | A global smooth rank chart, a longest-edge comparison and a strip count give separated Euclidean pictures. A stationary limit then contradicts Part IV. | The discrete chart is verified in Part II. The geometric extraction and limiting passages in Part I are written arguments. |
| [II](Local-witness.pdf) | A bound simultaneously over all radii permits erasing every local cubic witness. | [LocalWindows](LocalWindows.lean) and [RankLattice](RankLattice.lean) give 90 checks, including an exact equivalence with the Lean target. |
| [III](Strip-averages.pdf) | Four labels and the intersection of two strips control the differential identities. Rigidity gives coordinates in one number field. | [LiftedChords](LiftedChords.lean) gives 29 checks on algebraic recovery and the identities under explicit recurrence assumptions. |
| [IV](Arithmetic-frames.pdf) | A finite ball and a common window compare local sizes. Four comparisons and a height bound force a dense additive subsystem. | [WeightedRelations](WeightedRelations.lean) and [WindowMixing](WindowMixing.lean) give 34 checks on the two finite arguments. |

The earlier individual research notes below were written before the preprint was found. Their statements about remaining open cases describe the scope of those arguments. Details of the new verification and the boundaries of each mathematical claim are given in the four companion papers.

## Ordering the endpoints

[One change of order along a family of pivots](Crossing-orders.pdf) shortens two parts of the stationary argument. Under the assumptions on the arrangement in Section 8, almost surely every sufficiently large disk centered at the origin has quadratically many sites admitting orders as in Section 1. Order the pivots and compare endpoints at each pivot. The pairs assigned to the pivot are tied, and each strict comparison changes its truth value at most once.

* [CrossingOrders.lean](CrossingOrders.lean) checks a refinement with at most two endpoints per level, proves the finite transfer to a cubic in a second realization, and handles two criteria for producing the orders. One criterion uses a hyperplane through the pivot labels missing the endpoints. This removes the need to compare several different spans in the arithmetic argument.
* [ChordSweep.lean](ChordSweep.lean) treats the four real labels from the rigidity argument when the pivot comes first in both selected coordinates. The rule even handles many coincident abscissae. Choosing one of six orientations is a written step. See the [common replay](../verification/crossing.log) for the finite results.
* Sections 8–15 of the note are a **written proof**. They draw on [Strip averages](Strip-averages.pdf) and [Arithmetic frames](Arithmetic-frames.pdf). They do not form part of the credited Lean proof in [PR 286368](https://github.com/lefttosolve2/open-math-agents/pull/286368).

## Arithmetic frames

[Arithmetic frames for stationary triples](Arithmetic-frames.pdf) completes the stationary argument in writing, given the rigidity result in [Strip averages](Strip-averages.pdf). A stationary ergodic line arrangement with finite mean local line counts, separated triple sites of positive intensity and three separated slope bands has arbitrarily large disks with dense subsystems of one of two types. They have either monotone matchings at a single pivot position or the four-label pattern described below.

This follows the strategy of [Thrubwell, §§10–13](https://hexagonmath.org/pdf/2612.01655v1#page=40). Two finite arguments simplify the normalization.

* [WeightedRelations.lean](WeightedRelations.lean) treats auxiliary projective labels over any fixed number field, even of unbounded vector space dimension. If the three terms of each relation have comparable sizes at all places under per-label weights, with equality outside a fixed finite set, a dense subsystem has constant coefficients after scaling. A common neighbor and four comparisons bound the height of the rescaled coefficient ratios. The earlier group-label theorem then gives many whole triples on one cubic in the original capped realization.
* [WindowMixing.lean](WindowMixing.lean) gives a finite comparison for metric distances in overlapping windows. A least ball containing p labels and one window meeting two large subsets show that all but 3 p n ordered distances lie in one interval of bounded ratio. The file also covers weighted counting and consistency of majorities.

The stationary step in this paper remains outside Lean. Rebuild [Arithmetic-frames.typ](Arithmetic-frames.typ) with `build-frames2.py`.

## Four auxiliary labels and stationary rigidity

[Recovering polynomial data on lines from transverse intersections](Transverse.pdf) gives a **written** replacement for the smoothing step in the chord comparison. Each line has an $m$-component column and polynomial data of degree below $k$. Under the two spatial distribution assumptions, local fitting and spanning after deletion of any one slope, the limiting field has total degree at most $(m+1)k-2$. The proof gives an explicit coefficient formula by integrating along one chord, treats atoms in the direction distribution and proves sharpness. Sections 12–13 explain the application to Green 69. The Lean proof uses a different argument.

[Quadratic identities and strip averages](Strip-averages.pdf) proves the stationary rigidity step in writing under a finite pattern exclusion on the marked incidences. This follows the strategy of [Thrubwell, §§7–9](https://hexagonmath.org/pdf/2612.01655v1#page=29) and uses the one-sided label theorem here. The proof takes a stationary basis of all bounded scalar solutions in the realization. An integral over the intersection of two strips is stable under small independent translations of the strips. This controls the error of smoothing a fitted vector field. One scalar differential equation then suffices for the classification.

[LiftedChords.lean](LiftedChords.lean) checks a shortcut in this argument. Give the original points four arbitrary real labels s, b, h, u with the pairs (s,u) distinct. Suppose on each selected triple the values of s are distinct and b, h, u and 2sb+s²h all interpolate affinely in s, with h varying. From any two of the lifted labels the third is recovered by rational functions of degree at most three. Hence at fixed line cap and positive triple density, one genuine cubic contains all three original points of a positive fraction of the selected triples.

The file also checks the uniform exclusion in surviving local windows and the classification of the scalar identities under explicit recurrence assumptions. The analytic passage to rigidity and number-field coordinates lies outside these local Lean checks. Rebuild [Strip-averages.typ](Strip-averages.typ) with `build-strip.py`.

## A maximal inequality at the square-root scale

[How many labels lie near a record?](Trace-scales.pdf) and [MaximalTraces.lean](MaximalTraces.lean) strengthen the estimate below. For an injective placement of triples at lattice sites, assume every subset of $w$ labels supports at most $w^2$ records. A path of length at most $Dn$ must visit the occurrences of each label, where $n$ bounds the number of labels. Assume at most $q^2$ records lie on any one irreducible cubic of degree three.

For $K\ge9$ count records on a cubic with at least $K m$ labels in the centered square of radius $m^2$, at **some** integer $m\ge r\ge1$. The upper bound is

$$2nq+\left(\frac{16200}{K^2}+\frac{98K}{r}\right)(D+1)n^2.$$

The new step packs intervals of visiting times for crowded squares across all scales at once. The result also implies the original radius-cubed estimate with 32,498 in place of 127,008 using only uniqueness at the two ends of the triple. The [Lean proof](MaximalTraces.lean) covers both estimates. Sections 9–12 give a written extension for every threshold $R^\alpha$ with $14/37<\alpha<1$ in squares of radius $R$, using [Sharir and Zahl, Theorem 1.3](https://arxiv.org/pdf/1604.07877#page=5).

## One local witness

[One local witness for the inverse orchard problem](Local-witness.pdf) gives a stronger finite estimate for a local question in [Nempnett Thrubwell’s concurrent proposed solution](https://hexagonmath.org/pdf/2612.01655v1). The integer rank drawing is from §4.1 of that preprint. The proof here uses the earlier trace and one-sided block bounds.

In the rank drawing of a simple table, a label in a square means an original point used in a triple drawn there. The following test is **equivalent to Green 69**. Given a fixed cap and positive density, and any fixed lower cutoff r, every sufficiently large three-band drawing has one triple and an irreducible cubic through it with at least s² labels within lattice distance s³ for some integer s ≥ r. The additional labels need not occur together in any other triple on that curve.

* [LocalWindows.lean](LocalWindows.lean) bounds the number of records with such a witness simultaneously over all s ≥ r. If no single irreducible cubic carries more than q² whole records, the upper bound is 2 n q + 127008 (D + 1) n² / r for r ≥ 144. The original file assumes a subset of a Latin table, an injective lattice drawing and a visiting path of length at most D n per label. The [later proof](MaximalTraces.lean) drops the Latin-table hypothesis in favor of the two-end condition from the paper.
* [RankLattice.lean](RankLattice.lean) verifies the drawing, the erasure of all witnesses at once, the equivalence `GreenLattice.window_equivalent` and the implication `GreenLattice.green_of_ordered_patch`. A single sufficiently large local subsystem with monotone matchings at the first position suffices. Existence of that subsystem remains a hypothesis.

These checks cover the finite reductions. They do not certify the full proof proposed in the preprint. The [single-file replay](lat-single.log) passed along with the two modular replays. Rebuild [Local-witness.typ](Local-witness.typ) with `build-witness.py`.

## Sparsity at the height scale of one projection

[Sparsity at the height scale of one projection](Height-projection.pdf) treats arbitrary real ordinates. In a projective chart suppose all first coordinates are real algebraic numbers of degree at most d and naive height at most H. Naive height is the largest absolute coefficient of the primitive irreducible integer polynomial. For rational values it is the larger of the absolute reduced numerator and the positive denominator.

For n marks with a fixed line cap k, put M = H^(d+1) and L = log H. For sufficiently large H the number of ordered collinear triples is at most

C n M exp(−c L^α √log L).

Here α = 1/8 for d = 1 and α = 1/2 for d ≥ 2. The constants depend only on k and d. **Positive density is impossible at M = O(n).** There is no common denominator or common number field assumption. A slightly weaker exponent 1/10 in degree one uses the elementary energy estimate in place of its improvement via [Fei, Corollary 1.9](https://arxiv.org/pdf/2611.38354v1#page=5).

In degree at least two the proof counts the primes that can move any mark and bounds the number of coordinates in the resulting small-discriminant fields. In degree one a four-row determinant and the geometry of fractional linear maps show that even a cubic cannot support dense records on the allowed columns. The proof then uses the one-mark power saving and a short cycle of at most five edges. Theorem 1 is a written proof. Rebuild [Height-projection.typ](Height-projection.typ) with `build-htproj.py`.

## Projections from integer boxes

[Projections from integer boxes](Integer-boxes.pdf) proves Green’s conclusion under either of two hypotheses on **one projection**. For fixed r, d and C, allow a bounded number of integer boxes of dimension at most r and total volume at most C n (log n)^(1/100). In any invertible real projective chart defined on the marks, suppose all first coordinates arise by one of the following rules.

* Take the image of each box under a rational function of degree at most d with arbitrary real coefficients, possibly depending on the input. This includes fractions i/j and values such as i² + θj³.
* Take arbitrary real roots of an integer polynomial of total degree at most d in the label and the root variable, nonzero as a polynomial in that variable for the label used. Its coefficients may have absolute value up to exp(C (log n)^(1/50)). Examples include both signs of √i, or the real roots of aT²+bT+c for a box of integer parameters.

With fixed line cap k, for any δ n² chosen records one irreducible cubic contains all three marks of at least c n² of them once n is sufficiently large. The second coordinates can be arbitrary real numbers and columns may repeat.

The proof bounds the average depth of projective congruences at prime ideals, with no factor for the degree of the field. For the algebraic rule, a moved mark forces other marks to move. This controls the primes dividing the field discriminant even if the abscissae collectively generate an extension of very large degree. The dependencies are [the one-mark theorem](One-mark.pdf), [sign specialization](Small-doubling.pdf) and the [checked energy estimate](AlmostPeriods.lean). This is a written proof. Rebuild [Integer-boxes.typ](Integer-boxes.typ) with `build-boxes.py`.

## One algebraic mark at growing degree

[One algebraic mark in a collinear triple](One-mark.pdf) proves the following power saving in writing. Among n real marks with at most k on any line, count the ordered collinear triples touching the zero set of a prescribed nonzero polynomial of degree at most d ≥ 1. **One mark on the curve suffices.** Apart from at most (2kd)ᴮ n^(2−c) exceptions, all three marks of each such record lie together on one irreducible cubic factor of that same polynomial. Both B and c > 0 are absolute.

Consequently, for some absolute ε > 0 and any fixed k and δ > 0, if δ n² chosen records touch a polynomial of degree at most n^ε, a single irreducible cubic factor contains all three marks of at least δ² n²/(4k) of these records, once n is large enough. In a hypothetical counterexample with minimum record degree proportional to n, every such polynomial would contain only o(n) marks.

The new step uses the [balanced rectangle theorem](OnePivot.lean) separately on each complete grid of an absolute size. The motions can differ between grids. Equations on three translates of the homogeneous cone over the pivot curve bound the number of records on which the ratios factor. This produces a second low-degree curve, allowing the two-end estimate below. The power saving is a written proof. Its exponent is not numerically evaluated. Rebuild [One-mark.typ](One-mark.typ) with `build-incident.py`.

## Two algebraic ends and an arbitrary pivot

[Two algebraic ends and an arbitrary pivot](Pivot-curves.pdf) gives a **written proof** with no hypothesis on a projection. For n real marks with at most k on a line and a nonzero plane polynomial J of degree at most d ≥ 1, all but at most

(2kd)ᴮ n^(2−1/14)

ordered collinear triples having at least two marks on J have **all three marks on one irreducible cubic factor of J**, for an absolute B. In particular there is an absolute ε > 0 such that, if at least δ n² chosen records have two marks on J with d ≤ n^ε, a single irreducible cubic factor contains at least δ² n²/(12k) complete chosen records for all sufficiently large n.

The argument uses pairs of records sharing an end. Four independent constraints on the motions of their two pivots suffice to bound the number of possible pivot pairs for four location pairs. If rank loss persisted on an open set, it would give a common infinitesimal motion or a finite family of functions spanning all velocities. The first would force a projectivity fixing a nonlinear arc. For the second, a tangent through the common end would force a zero denominator in an identity with separated coefficients. A common conic is treated by computing the composition of two involutions.

The three-curve estimate has the 11/6 exponent from [Raz, Sharir and de Zeeuw, Theorem 6.1](https://arxiv.org/pdf/1504.05012#page=27). The note includes an independent real proof with polynomial dependence on degrees. The free pivot estimate and the reductions to the three-curve case have not been verified in Lean. Rebuild [Pivot-curves.typ](Pivot-curves.typ) with `build-pivots.py`.

## Complete triples in additive projections

[ProgressionRecords.lean](ProgressionRecords.lean) strengthens the arithmetic-progression theorem. Given sufficiently many marks and any chosen family T of at least δ n² ordered collinear triples, one cubic contains all three marks of at least c² n² members of T. In an invertible projective chart with first coordinates among the integers in [0,Ln), these marks lie on a polynomial graph of **exact degree three**. The first coordinates of each of the retained triples sum to the same constant. The conclusion allows repeated columns in the input.

* `GreenAxis.progression_records` works in any such chart, for fixed k, L and δ. It explicitly gives a graph with nonzero cubic coefficient and a cubic in the original coordinates.
* `GreenAxis.abscissa_records` gives the common sum when the original first coordinates are in an arbitrary real arithmetic progression of length at most L n.
* `GreenAxis.graph_capture_sums` in [SumCapture.lean](SumCapture.lean) verifies the geometric step for arbitrary real first coordinates X with |X+X| ≤ C n. Here the projection is injective. For a table of at least n²/D triples, suppose the first two marks of every triple satisfy one polynomial of degree d. If (40000 · 27 k⁴ D C⁴)⁴ 16³ d⁴⁴ ≤ n then one cubic graph contains at least n²/(54 D k³)² complete records. [CompleteGraphs.lean](CompleteGraphs.lean) shows how the pivot is forced onto an irreducible cubic factor of that same polynomial.
* [SumRectangles.lean](SumRectangles.lean) checks the real product grid estimates without a spacing assumption on X. They bound incidences with affine lines and translates of a nonlinear irreducible curve by counting rectangles in the sorted coordinate lists.

The [proof index](Layers-wiki.md#complete-triples-in-additive-projections) gives all 93 new axiom checks. Use `python3 -I verify-modules.py aprecords /path/to/formal-conjectures` for the split verification. The arithmetic reduction to a low-degree polynomial for general small doubling is proved in writing below.

## Small doubling in one projection

[Small doubling in the inverse orchard problem](Small-doubling.pdf) gives a **written proof** for an arbitrary real column set X with |X+X| ≤ C n, where n is the total number of marks. With at most k on a line and at least δ n² chosen collinear triples, one polynomial graph of degree exactly three contains all three marks of at least c(k,C,δ) n² of the chosen records, for sufficiently large n. The other coordinates can be arbitrary real numbers. This includes bounded-rank real generalized arithmetic progressions of linear size, with no restriction on the ratios of side lengths. The conclusion also applies after a projective choice of the chart, yielding a cubic in the initial plane.

Sections 3–8 give a small algebraic model and a count of low-height ratios in fixed-dimensional rational spaces uniform over all number fields. In Sections 9–16 the key products of ratios follow bounded-length closed walks. At large prime ideals the denominator contributions cancel exactly. At other places comparing two products of the same type cancels their reference sizes. The energy bound then rules out a dense family of records without a congruent pair. In Sections 17–28 a determinant covers the linked pairs by a curve. Incidences on the grid (X+X) × (X+X) reduce the remaining problem to changes of pivot and a comparison of two coefficients.

The proof uses [Green and Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2) and the earlier checked [energy estimate](AlmostPeriods.lean). The general arithmetic step is outside the current Lean verification. The geometric argument has a checked version in [SumCapture.lean](SumCapture.lean). Rebuild [Small-doubling.typ](Small-doubling.typ) with `build-small.py`.

## Green 69 from one arithmetic progression

[ArithmeticProjection.lean](ArithmeticProjection.lean) proves **Green 69 for arbitrary real marks when one nonconstant linear projection lies in an arithmetic progression of length at most L n**, with L fixed. The choice of projection, first term and step can all depend on the set. Several marks may project to the same value. There is no arithmetic condition in a second direction.

* `GreenAxis.green_69_progression` gives the real linear statement.
* `GreenAxis.green_69_arithmetic` allows any invertible real projective transformation defined at all the marks, with the first coordinates in [0,Ln) among integers. This includes any pencil with that property after a projective choice of the parameter.
* `GreenAxis.arithmetic_natural` works with arbitrary selected ordered triples.

At most n k² triples are vertical in the new chart. Choosing a position in each occupied column retains at least a fraction 1/k³ of the nonvertical records with distinct selected columns. The proof transports cubic witnesses through the original projective frame by clearing denominators and uses the adjugate to verify nonvanishing.

The [proof index](Layers-wiki.md#green-69-from-one-arithmetic-progression) gives the final 32 axiom checks. Use `python3 -I verify-modules.py projection /path/to/formal-conjectures` for the split verification from the pinned sources. The extension to longer progressions in [One arithmetic projection](One-projection.pdf) is a written result. The complete-record theorem for fixed L is now in [ProgressionRecords.lean](ProgressionRecords.lean).
## Green 69 on distinct integer columns

[IntegerColumns.lean](IntegerColumns.lean) proves `GreenAxis.green_69_columns`. For fixed k, L and positive δ there is c > 0 such that n real points with at most k on a line and **distinct integer first coordinates in [0,Ln)** have at least c n marks on a cubic whenever at least δ n² ordered pairs span a line through a third mark. The second coordinates can be arbitrary real numbers.

[AbscissaPairs.lean](AbscissaPairs.lean) eliminates the common secant slope for a pair of algebraic endpoints through one pivot. [SlopeMenu.lean](SlopeMenu.lean) combines the real classification with the lattice point estimate to bound the number of records between two nonlinear factors. [IntegerColumns.lean](IntegerColumns.lean) then counts all factor pairs and uses the endpoint model with E = 66. For a given curve the quantitative condition in `graph_capture` is proportional to the 33rd power of the degree. The shorter written proof in [Sums of roots](Secant-traces.pdf) uses sharper degree accounting.

The [proof index](Layers-wiki.md#green-69-on-distinct-integer-columns) lists 66 local axiom checks for these last three files. The split verification command is `python3 -I verify-modules.py columns /path/to/formal-conjectures`.
## A formal classification for affine matches

[PivotExchange.lean](PivotExchange.lean) proves the classification step in [Sums of roots](Secant-traces.pdf) for a family of collinear triples on distinct columns. Assume each pair of roles determines the record, at most k marks lie on a line and the two ends lie on specified nonlinear irreducible curves of degrees at most d. Let x and u be their abscissae and P the pivot. Suppose **u = α x + β(P)** for fixed nonzero α. If there are more than (20d² + 4k + 4) times the number of marks in records, the slope must be −1 and both curves are the same cubic polynomial graph up to a constant multiplier.

* [SecantCoefficients.lean](SecantCoefficients.lean) gives the top two coefficients after removing the incident pivot once and making an affine substitution. It is enough to use line slopes tending to positive infinity.
* [ShiftLaw.lean](ShiftLaw.lean) proves the divisibilities by clearing denominators and applying Bézout. Comparing coefficients for several pivots forces the shift to be affine in the pivot abscissa.
* [PivotExchange.lean](PivotExchange.lean) gives the counting estimates for short lists and the change of pivot. The final statements are `GreenAxis.Drawing.single_slope` and `single_graph`.

The [proof index](Layers-wiki.md#a-formal-classification-for-affine-matches) lists 113 local axiom checks. Use `python3 -I verify-modules.py exchange /path/to/formal-conjectures` for the split verification.
## Sums of roots and changing the pivot

[Sums of roots in the inverse orchard problem](Secant-traces.pdf) gives a shorter real proof of the classification from the one-projection theorem, with a new finite bound. For n marks in N integer columns with at most k on a line and a nonzero polynomial K of degree at most D, count the ordered collinear triples whose first two marks lie on K. **At most O(k² D⁶ n N^(2/3)) of these records fail to lie entirely on a polynomial cubic graph dividing K.** The third mark can start anywhere in the set. Repeated columns are allowed.

For each matched pair of curves, compare the sums of abscissae of intersections with a moving line through the pivot. After removing the pivot this determines the affine relation between the two remaining abscissae. Using each mark in turn as pivot forces the residual degree m to satisfy m(m−1) = 2. Thus the original curves are cubics. Their top two homogeneous parts force a polynomial graph. Sections 1–7 apply to affine matches on arbitrary real columns. For integer columns the estimate suffices with D = o(n^(1/18)) when N = O(n). See [the source](Secant-traces.typ) and `build-secantsum.py`. This is a written proof.

## Two algebraic endpoints from one short projection

[AlgebraicEnds.lean](AlgebraicEnds.lean) proves `GreenAxis.algebraic_ends`. Suppose n planar marks have distinct integer abscissae in an interval of length C n starting at zero, at most k marks per line, and at least n²/C ordered triples of distinct collinear marks. The ordinates can be any real numbers. For **each fixed positive integer E** and all sufficiently large n there is a new drawing in the same interval on at most n marks, with the same cap, carrying a dense family of triples whose first two marks lie on a single nonzero polynomial curve of degree at most **n^(1/E)**. The lower bound on density depends only on k and C. A polynomial graph of degree at most three through four or more model marks yields a cubic through as many original marks.

* [PopularPrimes.lean](PopularPrimes.lean) removes all frequently occurring prime divisors of the denominators by one affine change. With s-bit input denominators, at most a fraction 1/s of ordered pairs in the new primitive chart share a denominator prime.
* [AxisDivisors.lean](AxisDivisors.lean) bounds the number of triples that avoid pairs with a large common prime in their three homogeneous minors. Away from the denominator exceptions, every common divisor divides the abscissa difference.
* [AxisCover.lean](AxisCover.lean) successively removes curves with many marks. Sampling determinants bounds the pairs inside the remainder. For each crossing from the remainder to an erased curve, the assigned prime divides a nonzero, bounded integer test at the starting mark.
* [AlgebraicEnds.lean](AlgebraicEnds.lean) verifies all size estimates and the density transfer. It uses a [credited exponential growth lemma](https://github.com/lefttosolve2/open-math-agents/blob/6f79f0747d708fdb5079c0f2227d765324677d67/proofs/mo-376929.lean#L3391-L3423).

The [Wiki index](Layers-wiki.md#two-algebraic-endpoints-from-one-short-projection) lists 106 local axiom checks. Use `python3 -I verify-modules.py ends /path/to/formal-conjectures` for the split verification. The bound n^(1/E) still grows with n. A further classification is needed to obtain a cubic.
## Rational models at fixed abscissae

The first step of [One arithmetic projection](One-projection.pdf) has a separate Lean implementation. For a dense selected table on distinct integer columns, [RationalModel.lean](RationalModel.lean) gives a dense rational drawing in the same interval that respects the original cap. If any four or more marks in the new drawing lie on one graph of degree at most three, at least as many original marks lie on a cubic in the sense of Green 69. The denominators may differ. The exact height bound is `GreenAxis.modelBox` with an index at most a constant times one plus the logarithm of the number of marks.

* [SeedOrdinates.lean](SeedOrdinates.lean) uses one fresh ordinate per stage. On a dense core this increases the number already determined by a fixed factor until a quadratic number of records have two known ordinates. Only one operation needs to combine two previously built denominators.
* [IntegerTests.lean](IntegerTests.lean) gives a uniform integer replacement for any finite real vector, preserving every short integer linear test. Choose a bounded nonsingular matrix with as many vanishing rows as possible. Its replacement determinants detect the remaining tests. A signed digit argument encodes them simultaneously. This gives an explicit specialization bound, different from the one in §5 of the written proof.
* [RationalModel.lean](RationalModel.lean) uses the linear tests on three marks for collinearity and on five marks for cubic graphs. For the latter, fix a Vandermonde system on four marks and test each additional ordinate.

The [Wiki index](Layers-wiki.md#rational-models-at-fixed-abscissae) lists 79 axiom checks. For long proofs the alternate verifier `python3 -I verify-modules.py rmodel /path/to/formal-conjectures` builds the same hash-checked sources as smaller Lean modules. It uses a fresh temporary directory by default.

## One arithmetic projection

[One arithmetic projection in the inverse orchard problem](One-projection.pdf) gives a written proof of Green 69 when **just the first coordinates** lie in a real arithmetic progression of length at most n exp(aₖ (log n)^(1/4)). The second coordinates can be arbitrary real numbers and as many as k marks may share a column. Under the fixed line cap and positive density of selected collinear triples, one real polynomial graph y = f(x) of degree exactly three carries Ω(n²) of those complete triples. This applies in any affine or projective chart where the projection condition holds. The power 1/4 uses [Fei’s Corollary 1.9](https://arxiv.org/pdf/2611.38354v1#page=5) through the earlier energy argument. A direct variant gives 1/5.

Theorem 13 allows decreasing density. For K = exp(a (log n)^(1/8)) with sufficiently small a, at most K n columns and at least n²/K selected triples suffice for one cubic graph to contain Ωₖ(n²/K²) complete records. This is a written extension. The proof uses short rational realizations at fixed abscissae, separate denominator factors at each mark, sampling a determinant in two populations, and a classification of affine matches between pairs of algebraic curves. Sections 20–21 deal separately with the cases involving finite poles.

This goes beyond a degree bound on the input interpolating graph. See also [Yi Yu’s degree-dependent estimate](https://aixiv.online/abs/2612.02027). Neither written theorem assumes a polynomial input. Rebuild [One-projection.typ](One-projection.typ) with `build-axis.py`. The full one-projection argument has not yet been checked in Lean.

## Arithmetic height without exponent loss

[Prime-classes.pdf](Prime-classes.pdf) strengthens the earlier [arithmetic height paper](Lattice-grid.pdf). For n marks with at most k on a line, write T for the number of ordered collinear triples of distinct marks.

* On an N by N integer grid, T ≤ Cₖ N n exp(−cₖ (log N)^(1/5)).
* With signed rational homogeneous coordinates of magnitude less than H, T ≤ Cₖ H² n exp(−cₖ (log H)^(1/5)). Denominators may vary.

Both bounds hold in [FifthRoot.lean](FifthRoot.lean), including the explicit real exponential, and apply to the rich-pair count. They improve the earlier formal exponent 1/10. The written result takes **1/4** using the additive-energy estimate deduced from [Fei, Corollary 1.9](https://arxiv.org/pdf/2611.38354v1#page=5) in the earlier paper. Theorem 1 preserves any exponent up to one supplied by such an energy bound. Theorem 2 is independent of additive energy. For example, the number of distinct ordered pairs in the capped grid whose coordinate differences have gcd above N^ε has a polynomial saving relative to N n, for every fixed ε > 0.

For each intermediate prime, split an existing residue class modulo d into classes modulo d p. This includes p dividing d. For small classes label each pair by just one prime and sample a determinant **inside the parent class**. For large classes, count how many primes can divide the same nonzero content. These estimates control the sum of class sizes to the power 3/2. [PrimeDescent.lean](PrimeDescent.lean) uses it to prove an induction that charges all prime factors of a large divisor. The [Wiki index](Layers-wiki.md#arithmetic-height-without-exponent-loss) includes all five files and 125 checks. Rebuild [Prime-classes.typ](Prime-classes.typ) using `build-classes.py`.

## Angular intervals and order changes

[Order changes and angular intervals in the inverse orchard problem](Angular-orders.pdf) gives a new geometric equivalence to Green 69. Take any positive density of ordered collinear triples with a fixed line cap. Use a common generic shear, so different marks have different first coordinates. Can one choose **one interval of slopes at each mark**, with no two marks covering their common line at both ends, so that Ω(n²) of the records have their line covered at the geometrically middle mark? This is `GreenSecants.angularCase`, allowing cyclic reordering to put the middle in the pivot role. In the dual plane it asks for one segment per line, all disjoint, covering many indicated crossings on their middle lines.

The weaker `intervalCase` also suffices. At each pivot allow its own cut in the circle of directions, allow any pivot position and only bound the maximum size of a set of marks all mutually covered. Even quadratically many mutual pairs are permitted. Both equivalences are checked in [MiddleSigns.lean](MiddleSigns.lean). A key step at a mark on a true cubic multiplies the linear and cubic coefficients of its restriction to a line through the mark. The score is negative at the middle of three distinct roots. At any pair of roots the sum of the two scores is nonnegative.

The individual sufficient conditions below all force one irreducible cubic carrying Ω(n²) **complete chosen records**.

* [OrderChanges.lean](OrderChanges.lean) treats moving endpoint ranks with total variation O(n²). It suffices that real-valued labels agree at each record’s pivot time, have bounded multiplicity, and make O(n²) changes of strict pair comparisons in total.
* [PivotPaths.lean](PivotPaths.lean) visits the pivots in a path with O(n²) total weak crossings by the lines joining the participating endpoints. Only this average bound is required.
* [SlopeIntervals.lean](SlopeIntervals.lean) assumes all carrier slopes in a common interval avoided by every line through two distinct pivots.
* [AnchorPairs.lean](AnchorPairs.lean) uses two points strictly separated by every carrier line and by no pivot secant, or the reverse pattern.
* [PrivateIntervals.lean](PrivateIntervals.lean) allows different intervals at each pivot with no mutual pair. [MutualDirections.lean](MutualDirections.lean) generalizes this to a fixed bound on the size of a mutually covered set.

Rebuild [Angular-orders.typ](Angular-orders.typ) with `build-angles.py`. The [Wiki index](Layers-wiki.md#angular-intervals-and-order-changes) gives all seven files and 181 checks in order.

## Stability at high density

**For every fixed line cap k there is an ε(k) > 0 such that Green’s conclusion holds for all densities δ ≥ 1 − ε(k).** The same c works throughout the interval. More strongly, for any positive integer L, by taking a sufficiently small fixed gap below one and n large enough in terms of k and L, a single irreducible real cubic of degree three misses fewer than n/L marks. See [HighDensity.lean](HighDensity.lean), `GreenNear.Scene.green_69_near_one` and `stability`.

[Stability at high density in the inverse orchard problem](Stability.pdf) gives two proofs and a stronger written result. If at most k marks lie on a line and b₂ ≤ K n ordinary lines are spanned, K ≥ 1 and n ≥ C(k) K, the set differs in at most C(k) K points from a coset x + H, with 3x ∈ H, of a finite subgroup on the smooth real locus of an elliptic or acnodal cubic. This last assertion uses [Green and Tao, Lemmas 7.2 and 7.7](https://arxiv.org/pdf/1208.4714#page=51) and is outside the Lean verification. A shorter proof of linear cubic capture in the paper uses [their angular segment construction](https://arxiv.org/pdf/1208.4714#page=35).

The Lean proof follows Sections 9–17 of the note.

* [ArrangementFaces.lean](ArrangementFaces.lean) gives an elementary bound on defects of the dual arrangement. Order incident lines by slope and crossings by time. At most 12b₂ + 146n directed flags are unbounded, incident to a vertex of multiplicity other than three, or fail to return after three face steps.
* [TriangularPatches.lean](TriangularPatches.lean) proves local translation identities. Each regular patch has h² ordered triples with h ≤ i < 2h, 0 ≤ j < h, and indices j, i−j, i on three lists. The scalar label theorem gives a cubic carrying Ω(h²) complete records.
* [RowTraces.lean](RowTraces.lean) counts positions even in overlapping patches and proves that a sampled cell label occupies an interval along any one dual line, including simultaneous crossings.
* [HighDensity.lean](HighDensity.lean) counts the losses near both ends of those intervals. The earlier square-root estimate then gives a cubic with a linear number of marks. Uniform removal bounds pairs leaving this cubic.

Rebuild [Stability.typ](Stability.typ) with `build-stability.py`. The [Wiki index](Layers-wiki.md#stability-at-high-density) lists the parts and their local audits.

## An elementary rank test

[An elementary rank test for collinear triples](Frames.pdf) gives a second proof of the orchard application of the partition theorem below. The new proof uses finite linear algebra throughout the passage from labels to many four-cycles. All six files were replayed with their dependencies in Lean.

Give the second and third marks of the selected triples arbitrary injective labels in fixed-dimensional real space. At each center and in each direction allow a bounded number of pieces. On each piece suppose each coordinate of the output label satisfies a bounded-degree equation over the input label with bounded-degree polynomial coefficients and leading coefficient nonzero throughout that piece. The pieces and equations can vary with the center. For Ω(n²) ordered collinear triples with fixed line cap, **a single irreducible cubic contains Ω(n²) of the complete selected triples**. The more general formulation for semialgebraic finite correspondences follows by real projection outside this Lean verification.

| Lean file | Main declarations |
| --- | --- |
| [FrameCriterion](FrameCriterion.lean) | `GreenFrames.frame_core` and `poly_core` use a rank bound on the matrix of products of two correlations, via an [earlier trace inequality](https://github.com/lefttosolve2/open-math-agents/blob/e0dfb0cc794637d33127087327143083939f1fb4/proofs/Erdos104.erdos_104.R3.H2.lean#L513-L534). |
| [RadialPosition](RadialPosition.lean) | `GreenBalance.normalized` and `frame` construct unit vectors by repeatedly doubling a weight and checking the determinant. |
| [EvaluationRanks](EvaluationRanks.lean) | `GreenEval.growth` and `total` bound the sum of ranks on disjoint sample layers. |
| [MixedRanks](MixedRanks.lean) | `GreenEval.model_capture` applies to abstract function spaces with bounded rank growth. |
| [HilbertCriterion](HilbertCriterion.lean) | `GreenBox.rank_capture` treats the general condition on ranks of monomial evaluations. |
| [AlgebraicLabels](AlgebraicLabels.lean) | `GreenBox.finite_capture` gives the two-way algebraic label theorem. |

Rebuild [Frames.typ](Frames.typ) with `build-frames.py`. The rank condition remains a sufficient hypothesis.

## Arbitrary finite correspondences

[Polynomial partitions for finite correspondences](Hilbert-partitions.pdf) gives a written extension in any fixed ambient dimension. For every set of n points in real D-space and capacity m, one partition into O(n/m) blocks of size at most m works for **every** bounded-complexity semialgebraic correspondence with finite fibers both ways. Each correspondence meets only O(n/m) ordered block pairs, including points on all zero sets. A more general finite hypothesis compares the ranks of polynomial evaluations on any subset of the relation with the ranks on its two projections.

As a result, give the second and third marks of the collinear triples arbitrary injective labels in fixed-dimensional real spaces. Let each first mark prescribe its own finite correspondence of bounded complexity on those two labels. If Ω(n²) selected triples obey those rules, one irreducible cubic contains all three actual marks of Ω(n²) of them. The proof uses [Walsh, Theorems 1.5 and 2.6](https://arxiv.org/pdf/1811.07865), a nested sequence of rank maximizers and the block criterion below. The general partition theorem is outside the Lean verification. Rebuild [Hilbert-partitions.typ](Hilbert-partitions.typ) with `build-hilbert.py`.

Sections 17–22 derive a two-center test and a restriction on every hypothetical counterexample. There would be a dense subtable in which at least two of the three pair projections have Ω(n⁴) four-cycles, and any nonzero bounded-degree polynomial in the twelve parameters of a four-cycle vanishes on only o(n⁴) of them. The third mark on each edge is the one in the table. The same subtable has Ω(n³) triangles of the three projections combined, with the corresponding uniform avoidance in nine parameters.

## One equation per center

[One equation per center in the inverse orchard problem](One-equation.pdf) and [OneEquation.lean](OneEquation.lean) prove the following. Choose any δn² ordered triples (x,y,z) of distinct collinear marks with at most k marks per line. Write y = x + t(z − x). For each x suppose a nonzero polynomial in the three coordinates (z₁,z₂,t) vanishes on all its selected triples. The coefficients can depend arbitrarily on x. For fixed k, δ and degree bound, and sufficiently large n, **one irreducible cubic contains all three marks of Ω(n²) of the selected triples**. See `GreenPrivate.private_capture`. This replaces the single global equation in the earlier note with one local condition in a single role.

The key estimate [RadialCount.lean](RadialCount.lean) concerns a common partition into O(n/m) blocks of size at most m. When every curve of degree at most 9d meets at most ⌊n/m⌋ + 1 marks, every matching along rays from a center satisfying an equation of bound d meets only O(n/m) ordered pairs of blocks. It includes repeated roots and points on the partition curve in both roles. See `GreenForms.row_bound`. The construction uses [bisection](Bisection.lean), [polynomial partitioning on curves](CurvePartition.lean), [labels stable away from finitely many exceptions](MarkedPartition.lean), [a count by extrema](BranchCount.lean) and [elimination by a scaled companion matrix](TestPolynomial.lean). The bisection source is [archived LTS work](https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos1087.erdos_1087.R2.H1.lean), including Mario Ullrich’s Borsuk–Ulam formalization with its original license.

[SharedPairs.lean](SharedPairs.lean) proves that a single sufficiently large fixed block size m works. At most O(n²/m) distinct keys (x, block of y, block of z) suffice. This is `GreenPrivate.block_capture`, via two Cauchy–Schwarz counts and the earlier four-cycle theorem. Sections 17 and 18 of the note give written consequences beyond the Lean statement. In a hypothetical counterexample, even a bounded-degree test on all the parameters in a fixed tree of triples can detect only a vanishing fraction on the natural counting scale.

## Arithmetic height

[Arithmetic height in the inverse orchard problem](Lattice-grid.pdf) proves a quantitative obstruction. For n marks and fixed line cap k, take either of the following settings.

| Setting | Scale B | Comparison size M |
| --- | --- | --- |
| Points on an N by N integer grid | N | N |
| Rational points (a/c,b/c) with signed integers of absolute value below H and c nonzero | H | H² |

The denominators may differ at every point. If B ≥ 2^(A(k) j^10), the number of ordered collinear triples of distinct marks is at most D(k) M n / 2^j. The same holds for Green’s ordered pairs with a third point. Both constants are explicit. In particular every sequence with fixed positive density of rich pairs and n tending to infinity has M/n tending to infinity. Thus no such configurations exist for large n on grids of linear side, or at rational projective height O(√n). This remains true if a change of projective coordinates puts the marks in either setting.

* [GridPrimes.lean](GridPrimes.lean) and [GridRatios.lean](GridRatios.lean) control large common divisors of pair differences. The main ingredients are a lattice curve bound, a determinant of randomly sampled rows, and a positive moment estimate for the factors supported on small primes.
* [AlmostPeriods.lean](AlmostPeriods.lean) proves E ≤ n³ exp(−c_k (log n)^(1/5)) for any real planar set with the line cap. It combines Croot–Sisask sampling with a collision of simultaneous dyadic dilates. See `GreenPeriods.energy_drop`.
* [Lattice.lean](Lattice.lean) combines the inputs and the earlier ratio theorem. See `GreenLattice.grid_triples`, `grid_pairs`, `density_obstruction` and `green_69_of_grid`.
* [HeightMinors.lean](HeightMinors.lean) passes to primitive homogeneous representatives. The gcd of the three minors replaces the gcd of two differences. Divisibility by a composite modulus forces spacing of rational slopes.
* [HeightLifts.lean](HeightLifts.lean) bounds the coefficients in the primitive linear relation on a triple. Projecting the lifts lets additive energy count all short relations.
* [RationalHeight.lean](RationalHeight.lean) covers all signs by seven projective charts. See `GreenHeight.rational_triples`, `rational_pairs`, `rational_obstruction` and `green_69_of_height`.

The written proof also obtains T ≤ C_k M n exp(−c_k (log B)^(1/8) √log log B) for B ≥ 16. This uses [Fei’s Corollary 1.9](https://arxiv.org/pdf/2611.38354v1#page=5) and a larger smooth-number moment than the formal proof. Using the checked energy exponent and the larger moment yields the power 1/10 with the same extra √log log B in writing. See the [Wiki source list and dependency audits](Layers-wiki.md#arithmetic-height).

## Three drawings and two local equations

[Three drawings and two local equations](Three-drawings.pdf) gives two further results. [TwoStars.lean](TwoStars.lean) checks the first in a form independent of geometry. Attach a real scalar t to each edge (x,z) of a dense grid of pairs of planar points. Suppose each row has a private nonzero bounded-degree equation in (t,z) and each column has one in (t,x). There are no restrictions on how the equations vary with the row or column. One nonzero bounded-degree equation in all five coordinates holds on a positive fraction of the edges. See `GreenStars.two_stars` and `envelope`. Taking y = x + t(z−x) gives the input for the written extra-equation theorem below.

In a dense table with three drawings having the same pivot labels and distinct carriers in each record, at least one drawing has an irreducible cubic carrying Ω(n²) complete records. For conjugate drawings obtained via field automorphisms fixing the pivots, the conclusion holds for the first real drawing. In particular if Ω(n²) records have an endpoint of joint degree greater than **two** over the pivot field, an irreducible cubic contains Ω(n²) of these records. This improves the degree-four application in the fixed-pivot note. The three-drawing theorem and arithmetic consequence are written arguments in Sections 5–16, outside the Lean verification.

## An extra equation

[An extra equation in the inverse orchard problem](An-extra-equation.pdf) proves the following sufficient condition in writing. If δn² selected ordered collinear triples (x,y,z) satisfy a polynomial equation P(x,y,z) = 0 of bounded degree with **P(x,x+t(z−x),z) not identically zero**, one irreducible cubic contains all three marks of Ω(n²) of those selected triples. The coefficients can depend on the sample. This includes a bounded-complexity semialgebraic condition having empty interior in the five parameters of a collinear triple. It would therefore suffice to force any such additional relation on a positive fraction of the records.

The written proof uses polynomial partitioning to show that a map from eight inputs to eight outputs around a cycle has singular differential on a whole open product. A common direction then lets the two endpoints move with the middle mark fixed. The other possibility gives an additive equation with bounded crossings on one family of level sets. Sections 8–21 involve external analytic and algebraic inputs and are outside the Lean file.

[GroupLabels.lean](GroupLabels.lean) checks the group theorem used here. If f(x)h(z) = g(y) for δn² selected collinear triples with labels in **any group**, each first class of f having bounded crossing number relative to its own size, one irreducible cubic contains Ω(n²) of these same complete triples. Nothing is imposed on the classes of g and h. Small first classes give many cubes by a second moment count, and large classes give dense blocks by charging the three pair projections. Lists of large cubic traces transfer the block estimates to one global cubic. See `GreenLabels.group_labels`, `scalar_labels`, `small_first` and `large_first`.

## Fixed pivots

[Fixed pivots in the inverse orchard problem](Fixed-pivots.pdf) and [FixedPivots.lean](FixedPivots.lean) prove a uniform rigidity statement. Fix k,C. For all sufficiently large m, every prescribed set B of at most m middle marks determines a finite set E of at most (7m² 2^(m³))² points and at most 2K irreducible cubics, each containing at least m/K points of B. The constant K depends only on k,C. Across **all** planar partial Latin tables on at most m marks with the line cap k, fewer than m²/C records per table with pivot in B fail both tests. Either both endpoints are in E, or all three marks lie on a single listed cubic. The cap applies separately to each table.

The main step is `GreenChanges.seven_cubic`. Seven realizations of one dense incidence pattern with fixed pivots and seven distinct carriers at each record force a single irreducible cubic carrying Ω(m²) complete records in the first realization. The case in which both endpoints have three collinear positions uses a new reciprocal ratio identity. See `axis_sparse`, `seven`, `finite_barrier` and `finite_control`. The simultaneous change argument adapts the array theorem of [CongressionalInsights, PR 262804](https://github.com/lefttosolve2/open-math-agents/pull/262804).

Sections 10–13 give written consequences beyond the Lean file. These include an arithmetic bound. If a positive fraction on the m² scale of the records have one endpoint of joint coordinate degree greater than **four** over the field of the pivots, a single irreducible real cubic contains Ω(m²) of those same complete records. This uses complex conjugate drawings and a descent of separated weights to the real drawing.

## A single selected triple

[A square-root test for the inverse orchard problem](Square-root.pdf) and [SquareRoot.lean](SquareRoot.lean) prove a quantitative connection between small samples and the whole configuration. If a planar partial Latin table contains at least n²/C collinear records and no irreducible cubic uses more than n/(16C) marks, then **at every scale** m = t¹² with 4k ≤ m ≤ n, there is a dense subtable on w marks, m/(3072C) ≤ w ≤ 16m, such that no record lies on any irreducible cubic using at least B√w of those marks. Here B² = (4096 C)¹⁶(3072 C) and the inverse density and core bounds are 49152C. The key general estimates are `GreenGrowth.Layout.count_split`, `Layout.mean_bound`, `Layout.square_mean` and `GreenGrowth.localize`.

Thus Green 69 is equivalent to forcing just **one** selected record on an irreducible cubic with at least B√n marks, for every fixed B and all sufficiently large n in dense simple cores. Equivalently one can ask for more than Dn complete records on one cubic for each fixed D. Even one finite interval of sizes for each cap and density would suffice. These are `square_equivalent`, `linear_equivalent` and `interval_equivalent`.

Sections 16–18 of the note give a short global proof and a further written refinement. The point count required on a cubic with one record can be reduced to n^α for any fixed α between 14/37 and 1/2 by [Sharir and Zahl, Theorem 1.3](https://arxiv.org/abs/1604.07877). This last refinement is outside Lean.

## Complete triples and irreducible cubic factors

[Complete triples in the inverse orchard problem](Cubic-pieces.pdf) and [CubicPieces.lean](CubicPieces.lean) prove a uniform removal theorem. Fix k and d. For **every** nonzero plane polynomial F of degree at most d, all but o(n²) ordered collinear triples touching F = 0 are entirely on an irreducible cubic factor of F. The factor may vary between triples. In particular any curve of bounded degree with no cubic factor touches o(n²) triples. All results apply to arbitrary chosen families of ordered collinear triples of distinct points, including several witnesses for one ordered pair.

If δn² triples meet a set of bounded crossing number, one irreducible cubic of degree exactly three carries Ω(n²) of those same triples, all three marks at once. For every ε > 0 all but εn² triples touching that set can be grouped into boundedly many pairwise disjoint sets of points on irreducible cubics, each carrying Ω(n²) of those triples. The analogous decomposition for all triples in an unrestricted sample is equivalent to Green 69.

The Lean proofs are in namespace `GreenRecords`. See `cubes_capture`, `one_active`, `selected_capture`, `selected_removal`, `few_exits`, `controlled_decomposition` and `decomposition_equivalent`. The paper gives additional written consequences for four-point lines and for families with expansion across all cuts. The endpoint and inverse Abel calculations build on [CongressionalInsights, PR 262804](https://github.com/lefttosolve2/open-math-agents/pull/262804). Bézout uses the [existing resultant proof for an Erdős 101 step](https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1.H2.lean#L4-L358) via the LTS Wiki. The complete sources and credits are in the local files.

## One endpoint suffices

The starting point is [One endpoint in the inverse orchard problem](One-endpoint.pdf). If at least δn² rich ordered pairs **start** on a nonzero curve of degree ≤ r or on at most r convex boundaries, one cubic contains at least c(k,δ,r)n marks. The second point and the additional witness are unrestricted. This earlier note treats a restricted case. See the [credited qualitative proof](Revision.md) for the full statement.

The main new tool is a local statement about frozen pivots. For fixed k,C and sufficiently large fixed m, a set of at most m pivots determines one nonzero polynomial of degree bounded only in m. In any planar partial Latin table with those pivots supported by ≤ m points with the line cap k, fewer than m²/C triples have both ends off its zero set. The same polynomial works in all such tables. An angular sweep and the two-endpoint theorem below then give one-endpoint capture.

| Lean source and namespace | Statements |
| --- | --- |
| [OnePivot.lean](OnePivot.lean), GreenPivot | `quadratic_units` and `grid_bound` force a balanced rectangle in every large complete grid where the endpoint motions are independent. |
| [OnePivot.lean](OnePivot.lean), GreenFreeze | `local_barrier`, `pivot_concentration`, `one_crossing`, `one_curve`, `one_cover`, `crossing_equivalent`. |
| [FourCycles.lean](FourCycles.lean), GreenRect | `rect_curve`, `four_equivalent`, `uniform_equivalent`. |

### An equivalent four-cycle question

Take a tripartite partial Latin table of collinear triples with at least n²/C records. Choose one coordinate as pivot, and at most m values of that coordinate. The graph on the two other roles is a union of at most m matchings. Can it be chosen to contain at least ε(k,C) n m³ ordered four-cycles, for each 1 ≤ m ≤ n? Vertex repetitions are allowed. The answer for all these tables is equivalent to Green 69. It even suffices to do this for arbitrarily large constant m in sufficiently large simple cores with few returns, with the fraction independent of m. See Sections 11–14 for the precise quantifiers and proofs.

The one-endpoint proof uses the agreement theorem and the generic-point method from [CongressionalInsights, PR 262804](https://github.com/lefttosolve2/open-math-agents/pull/262804), as well as the results below. The full dependency chain is in the local sources. [Layers-wiki.md](Layers-wiki.md) links the successive sections on the LTS Wiki.

## Local pairs and a packing at every scale

[Local pairs and the inverse orchard problem](Local-pairs.pdf) and [LocalPairs.lean](LocalPairs.lean) prove an unconditional geometric packing and two new equivalent questions. For a table on n marks with at least n²/C collinear records, take any scale 4k ≤ m ≤ n. We can retain at least an eighth of the records in disjoint groups of at least m²/(192C) records each. Each group uses at most 16m points. Every point in the group occurs in at least m/(3072C) records. Each group has a set of at most 16m points outside which four affine lines separate the other marks from its points.

A single nonzero bounded-degree polynomial in the coordinates of two points, vanishing on Ω(n²) ordered pairs counted inside these groups, would suffice for the original problem. Both points may occur together in several groups. They need not occur together in a triple. It suffices to do this at arbitrarily large constant scales with uniform degree and density. Equivalently, one can look for a family of sets with bounded crossing number whose **total** size is O(n), allowing a different member to account for a positive fraction of the points in each of many groups.

The key declarations are `GreenSweep.pack_with_walls`, `Pack.moment`, `clustered.rectangles`, `curve_groups`, `clusters_equivalent` and `pairs_equivalent`. The final observation on projective rigidity in Section 16 is an application of an [external rank theorem](https://arxiv.org/abs/1610.08923) outside these Lean proofs.

## Two endpoints

Read [Two endpoints in the inverse orchard problem](Two-endpoints.pdf) for the argument. The proof uses two results on concurrent arrays from [CongressionalInsights, PR 262804](https://github.com/lefttosolve2/open-math-agents/pull/262804). Their exact source, dependencies, and original credits are incorporated into [Layers.lean](Layers.lean). The new proof starts at namespace `GreenBlocks`. [Returns.lean](Returns.lean) extends that file. [Layers-wiki.md](Layers-wiki.md) links these ten contributions and the later extensions in proof order.

| Declaration in GreenBlocks | Result |
| --- | --- |
| `marked_layers` | Linear cubic capture if the counted pairs’ first and last endpoints belong to two given unions of boundedly many convex boundaries. The sets may coincide. The third point may lie anywhere. |
| `green_69_of_convex_cover` | In particular Green’s conclusion holds for bounded convex depth. |
| `two_curves` | The same conclusion when the two endpoint sets lie on arbitrary plane curves of bounded degree, including reducible and singular curves. |
| `latin_cubic` | A dense tripartite partial Latin table of collinear triples suffices if, at every scale m, blocks of size ≤ m give only O(n²/m) different triples of pivot and two endpoint blocks. |
| `one_scale` | Even one bounded scale suffices if Ω(n²) records lie in cells with at least k(k+3) records. |
| `moves_cubic` | A dense subtable admitting k+3 pairs of endpoint functions giving distinct simultaneous records at the fixed pivot forces a cubic, assuming one record per line. |
| `quiet_equivalent` | The exact original question is equivalent to the case with few nonidentity returns under every pair of independent endpoint maps, for all three choices of pivot. |

For a useful version of the last obstruction, fix any positive function D on inverse densities. In any dense table with one representative per carrier, either there is a linear cubic or a subtable with at least n²/C records has at most n²/D(C) nonidentity returns in every orientation. C is bounded in terms of k, the starting density, and D. The remaining step is to prove that such a subtable is impossible for a suitable D, or still forces a cubic. No extra reduction was filed against the root. The problem already has several published reductions.

## Local division ratios

[Local division ratios and Green’s cubic question](Local-ratios.pdf) proves a finite fourth-moment inequality and uniform sparsity for locally prescribed division parameters. For arbitrary finite lists with M entries in total and multiplicities d(p,r), their fourth moment Q and the total incidence I satisfy Q² ≤ 25 k² n⁷ E and I⁸ ≤ 25 k² M⁶ n⁷ E, where E is additive energy. The elementary argument gives E = o(n³) uniformly under the line cap. Removing all witnesses with any orientation of a locally frequent ratio still leaves a positive fraction of the rich pairs.

[Sparsity.lean](Sparsity.lean) is the complete Lean source, including the argument in [FourthMoment.lean](FourthMoment.lean). The stronger estimate using [Fei’s almost-periodicity theorem](https://arxiv.org/abs/2611.38354v1) and the near-quadratic lower examples in Sections 6 and 7 are written proofs. Section 6 gives E ≤ n³ exp(−c_k (log n)^(1/4)). The lower examples have at most three points per line, n² exp(−O(√log n)) midpoint triples and a vanishing fraction of marks on any curve of slowly growing degree. This density tends to zero.

## Reproduction

Use a built Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with the original Green 69 module and Mathlib, Lean 4.33.1. From this directory run the following, replacing the path if the files have been moved.

```sh
python3 -I verify-layers.py /path/to/formal-conjectures
python3 -I verify-returns.py /path/to/formal-conjectures
python3 -I verify-pivot.py /path/to/formal-conjectures
python3 -I verify-four.py /path/to/formal-conjectures
python3 -I verify-sweep.py /path/to/formal-conjectures
python3 -I verify-records.py /path/to/formal-conjectures
python3 -I verify-growth.py /path/to/formal-conjectures
python3 -I verify-changes.py /path/to/formal-conjectures
python3 -I verify-labels.py /path/to/formal-conjectures
python3 -I verify-stars.py /path/to/formal-conjectures
python3 -I verify.py /path/to/formal-conjectures
python3 -I verify-grid.py /path/to/formal-conjectures
python3 -I verify-smooth.py /path/to/formal-conjectures
python3 -I verify-periods.py /path/to/formal-conjectures
python3 -I verify-lattice.py /path/to/formal-conjectures
python3 -I verify-minors.py /path/to/formal-conjectures
python3 -I verify-lifts.py /path/to/formal-conjectures
python3 -I verify-height.py /path/to/formal-conjectures
python3 -I verify-private.py /path/to/formal-conjectures
python3 -I verify-bisection.py /path/to/formal-conjectures
python3 -I verify-divide.py /path/to/formal-conjectures
python3 -I verify-strata.py /path/to/formal-conjectures
python3 -I verify-trace.py /path/to/formal-conjectures
python3 -I verify-forms.py /path/to/formal-conjectures
python3 -I verify-radial.py /path/to/formal-conjectures
python3 -I verify-equation.py /path/to/formal-conjectures
python3 -I verify-kernel.py /path/to/formal-conjectures
python3 -I verify-balance.py /path/to/formal-conjectures
python3 -I verify-evaluation.py /path/to/formal-conjectures
python3 -I verify-mixed.py /path/to/formal-conjectures
python3 -I verify-hilbert.py /path/to/formal-conjectures
python3 -I verify-alabels.py /path/to/formal-conjectures
python3 -I verify-faces.py /path/to/formal-conjectures
python3 -I verify-patches.py /path/to/formal-conjectures
python3 -I verify-rows.py /path/to/formal-conjectures
python3 -I verify-dense.py /path/to/formal-conjectures
python3 -I verify-kinetic.py /path/to/formal-conjectures
python3 -I verify-routes.py /path/to/formal-conjectures
python3 -I verify-bands.py /path/to/formal-conjectures
python3 -I verify-anchors.py /path/to/formal-conjectures
python3 -I verify-aperture.py /path/to/formal-conjectures
python3 -I verify-mutual.py /path/to/formal-conjectures
python3 -I verify-secants.py /path/to/formal-conjectures
python3 -I verify-classes.py /path/to/formal-conjectures
python3 -I verify-descent.py /path/to/formal-conjectures
python3 -I verify-inside.py /path/to/formal-conjectures
python3 -I verify-smoothcontent.py /path/to/formal-conjectures
python3 -I verify-fifth.py /path/to/formal-conjectures
python3 -I verify-seeds.py /path/to/formal-conjectures
python3 -I verify-integer.py /path/to/formal-conjectures
python3 -I verify-rmodel.py /path/to/formal-conjectures
python3 -I verify-popular.py /path/to/formal-conjectures
python3 -I verify-axisdiv.py /path/to/formal-conjectures
python3 -I verify-axiscover.py /path/to/formal-conjectures
python3 -I verify-ends.py /path/to/formal-conjectures
python3 -I verify-coeffs.py /path/to/formal-conjectures
python3 -I verify-shiftlaw.py /path/to/formal-conjectures
python3 -I verify-exchange.py /path/to/formal-conjectures
python3 -I verify-abscissa.py /path/to/formal-conjectures
python3 -I verify-slopes.py /path/to/formal-conjectures
python3 -I verify-columns.py /path/to/formal-conjectures
python3 -I verify-projection.py /path/to/formal-conjectures
python3 -I verify-sumrect.py /path/to/formal-conjectures
python3 -I verify-complete.py /path/to/formal-conjectures
python3 -I verify-sumcapture.py /path/to/formal-conjectures
python3 -I verify-aprecords.py /path/to/formal-conjectures
python3 -I verify-win.py /path/to/formal-conjectures
python3 -I verify-lat.py /path/to/formal-conjectures
python3 -I verify-chord.py /path/to/formal-conjectures
python3 -I verify-weights.py /path/to/formal-conjectures
python3 -I verify-mixing.py /path/to/formal-conjectures
```

These scripts check hashes and run Lean on fresh files with axiom audits. Each extension is checked together with its full prerequisites. The audit reports have [28 checks](layers-audit.log), [30 checks](returns-audit.log), [53 checks](pivot-audit.log), [19 checks](four-audit.log), [63 checks](sweep-audit.log), [87 checks](records-audit.log), [109 checks](growth-audit.log), [55 checks](changes-audit.log), [32 checks](labels-audit.log), [26 checks](stars-audit.log) and [24 checks](verification-replay.txt), respectively. The seven arithmetic files add 304 checks in order, [73](grid-audit.log), [40](smooth-audit.log), [42](periods-audit.log), [31](lattice-audit.log), [44](minors-audit.log), [48](lifts-audit.log) and [26](height-audit.log). The eight files through OneEquation add [212 checks in total](Layers-wiki.md#one-equation-per-center). The six files through AlgebraicLabels add [163 checks](Layers-wiki.md#an-elementary-rank-test). The four high-density files add [226 checks](Layers-wiki.md#stability-at-high-density). The seven files on angular intervals add [181 checks](Layers-wiki.md#angular-intervals-and-order-changes). The renewed arithmetic height estimates have [125 checks](Layers-wiki.md#arithmetic-height-without-exponent-loss). The rational model construction has [79 checks](Layers-wiki.md#rational-models-at-fixed-abscissae). The proof of algebraic endpoints has [106 checks](Layers-wiki.md#two-algebraic-endpoints-from-one-short-projection). The affine match classification has [113 checks](Layers-wiki.md#a-formal-classification-for-affine-matches). The last three integer column files have [66 checks](Layers-wiki.md#green-69-on-distinct-integer-columns). The projective version has [32 checks](Layers-wiki.md#green-69-from-one-arithmetic-progression). The estimates for complete triples have [93 checks](Layers-wiki.md#complete-triples-in-additive-projections). The finite lattice argument adds [90 checks](Layers-wiki.md#one-local-witness). LiftedChords adds [29 checks](Layers-wiki.md#four-auxiliary-labels-and-stationary-rigidity). The finite scale arguments add [34 checks](Layers-wiki.md#arithmetic-frames). The audited dependency lists use only the permitted standard axioms. The open problem statements in the imported file are absent from these dependencies. The Wiki marks contributed files unverified on upload. Local verification of these partial results is separate from LTS acceptance of a root solution.

Rebuild [One-equation.typ](One-equation.typ) with `build-equation.py` and [Lattice-grid.typ](Lattice-grid.typ) with `build-lattice.py`. The Typst sources [Three-drawings.typ](Three-drawings.typ), [An-extra-equation.typ](An-extra-equation.typ), [Fixed-pivots.typ](Fixed-pivots.typ), [Square-root.typ](Square-root.typ), [Cubic-pieces.typ](Cubic-pieces.typ), [Local-pairs.typ](Local-pairs.typ), [One-endpoint.typ](One-endpoint.typ), [Two-endpoints.typ](Two-endpoints.typ) and [Local-ratios.typ](Local-ratios.typ) rebuild with Python, the typst package, and the configured attribution via `build-stars.py`, `build-labels.py`, `build-changes.py`, `build-growth.py`, `build-records.py`, `build-charts.py`, `build-pivot.py`, `build-endpoints.py` and `build-note.py`.
