# Collinear triples and related problems in discrete mathematics

This archive contains **research notes, Lean proofs and reproducible computations** from work on five problems. It is an independent, AI-generated research release by [@nikcron](https://github.com/nikcron). The written proofs are proposals for mathematical scrutiny. See the [paper index](PAPERS.md), [credits and sources](AUTHORS.md), [reproduction instructions](verification/README.md) and [citation information](CITATION.cff).

## Green 69

How many points of a real planar set must lie on one cubic if a positive fraction of the pairs lie on lines with a third point, and the number on any line is bounded?

**Credit for the qualitative Lean proof belongs to [@CongressionalInsights, Left to Solve PR 286368](https://github.com/lefttosolve2/open-math-agents/pull/286368).** The [revised proof](green69/GreenCandidate.lean) preserves its exact statement and original credits. The [revision guide](green69/Revision.md) explains the changes, the size issue and how to verify both versions. This work has no separate Green 69 filing.

| Start here | What is established |
| --- | --- |
| [Finite orchards](green69/Finite-orchards.pdf) | A new 69-point set has 3,294 rich ordered pairs and line cap four. [Lean](green69/OrchardProof.lean) bounds the maximum on a cubic between 13 and 30. [Enumeration](green69/orchard-check.log) gives exactly 13 and [35 smooth maximizing cubics](green69/cubic-types.log). |
| [Transverse intersections](green69/Transverse.pdf) | A written compactness theorem for polynomial data on lines, with an explicit recovery formula and sharp degree bound. |
| [Twelve points on a cubic](green69/Ternary.pdf) | The signed ternary construction has no four collinear after restriction to one weight and gives $R>n^{1.84046}$ with at most twelve on any cubic. A written proof and [exact small counts](green69/ternary-check.log). |
| [Spherical layers](green69/Spheres.pdf) | A written construction with no four collinear, at least $n^2\exp(-4.36\sqrt{\log n})$ three-point lines and at most $\sqrt{\log n}$ points on every cubic. |
| [Fifteen points](green69/Fifteen.lean) | [Lean verifies](verification/fifteen.log) a maximum of ten on a cubic for fifteen integer points with no four collinear and 162 rich ordered pairs. |
| [Two more marks on the nodal construction](green69/Two-extra.pdf) | [Lean verifies](green69/FourFifths.lean) an infinite two-mark saving at density $17/25$ and line cap four. A written argument with [exact computations](green69/fixed-check.log) gives the optimal gain of 54 for the fixed-field additions and a 77-point example. |
| [Secants over every intermediate group field](green69/Fixed-fields.pdf) | A written classification of all fixed points on secants lifts [two finite optima](green69/two-orders-check.log) for the nodal construction to all permitted multiples. |
| [The rounding error in every residue class](green69/Residues.pdf) | The proposed exact lower limit at every rational slope and fixed cap of four or more, in each residue. [Lean checks the arithmetic](green69/Residues.lean) with explicit geometric hypotheses. Only $4/5$ can give a two-mark saving infinitely often. |
| [Five mixed lines on two elliptic curves](green69/Five-lines.pdf) | A [Lean proof](green69/TwentyFour.lean) gives 24 real points, at most four on a line, 450 rich ordered pairs and largest cubic size twenty. An [interval computation](green69/fourteen-check.log) supports the written argument for all real torsion. |
| [Four or five points per line](green69/Four-five.pdf) | The proposed list of rounding exceptions for these two caps has seven fractions. Lean checks the [integer exclusion](green69/SmallCaps.lean) and [nodal calculations](green69/NodalCenters.lean). |
| [Eight terms and a deficit of eighteen pairs](green69/Eight-terms.pdf) | The exact borderline at $7/8$ on two nodal groups. A [Lean classification](green69/EightTerms.lean) of reciprocal sums leads to [three or twelve labels](green69/ChordCounts.lean). The geometric counting argument is written. |
| [Seventeen exceptional fractions](green69/Seventeen.pdf) | A proposed classification of the rational fractions where rounding fails infinitely often, at every fixed line cap of at least six. Lean checks the [arithmetic](green69/RationalScreen.lean) and [nine-point calculation](green69/PencilNine.lean). |
| [Sharp bounds for mixed triples](green69/Sharp-mixing.pdf) | Written sharp coefficients of 87 for ordered triples and 36 for additional rich ordered pairs, in units of the common divisor. Includes an [elementary torsion test in Lean](green69/TorsionChords.lean). |
| [Several cubics](green69/Several-cubics.pdf) | The sharp leading guarantees for up to a fixed number of cubics. The simultaneous lower bounds are proved in [Lean](green69/CompleteProfile.lean) using the qualitative proof. The matching examples are written arguments. |
| [An infinite exception](green69/Six-lines.pdf) | [Lean proof](green69/SixLines.lean) of an infinite family at density 5/8 for which the simple proposed integer formula fails at line cap six. |
| [69 points](green69/Sixty-nine.pdf) | [Lean proof](green69/SixtyNine.lean) of a real configuration with no four collinear, 3,210 rich ordered pairs and largest cubic size exactly 54. |
| [Second-order bounds](green69/Second-order.pdf) and [nine common points](green69/Nine-points.pdf) | Written proofs of finer asymptotic bounds, stability and an additive constant. See the stated external inputs, including preprints. |
| [Rational lower limits](green69/Rational-limit.pdf), [cap three](green69/Cap-three.pdf), [rigid grids](green69/Rigid-grids.pdf) and [gap distribution](green69/Gap-law.pdf) | Written structural and arithmetic results about forbidding four collinear points, with Lean checks of specified finite steps and separate exact computations. |
| [Rational coordinates of two Abelian integrals](green69/Meromorphic-primitives.pdf) | A sharper written estimate of order $\log^2(2N)\log\log(3N)$ for shifted rational pairs with denominators at most $N$. The bound applies to grids on real cubic groups and also to more general integrals. |
| [Counting grids on real cubic groups](green69/Circle-grids.pdf) | A written bound for two real grids using Wronskians. It removes the uniform Mordell–Lang preprint from the lower-limit proof at cap three. A separate counting argument covers products. |
| [Local counts at all scales](green69/Trace-scales.pdf) | [Lean proof](green69/MaximalTraces.lean) of a square-root threshold for local cubic traces. The extension to exponents above $14/37$ is a written proof. |
| [One change of order](green69/Crossing-orders.pdf) | Lean checks the [direction criterion](green69/CrossingOrders.lean) and the [comparison rule](green69/ChordSweep.lean) for auxiliary chords. The resulting simpler argument for stationary arrangements is written mathematics. |
| [Alternative argument](green69/Green-69.pdf) | A proposed four-part treatment following [Nempnett Thrubwell](https://hexagonmath.org/pdf/2612.01655v1). Parts of its finite reasoning are formalized. Its limiting argument is written mathematics. |

The [full Green 69 guide](green69/README.md) includes the hypotheses for each result, many earlier special cases and a [Wiki contribution index](green69/Layers-wiki.md). Those earlier papers describe the scope of their own arguments.

## Four further problems

| Problem | Result and status |
| --- | --- |
| [One extra edge and a four-cycle](four-cycles/README.md) | [Lean](four-cycles/BinaryOrders.lean) gives exactly one unlabelled four-cycle at one edge beyond the extremal number for every order $n=q^2+q+2$ with $q=2^m$, $m\ge7710$. This extends the [team work led by @thehalvo](https://github.com/lefttosolve2/open-math-agents/pull/273446). [Paper](four-cycles/One-extra-edge.pdf) |
| [Self-minors with finite blocks](self-minors/README.md) | A [written proof](self-minors/Blocks.pdf) for arbitrary infinite connected graphs with finite blocks and well-quasi-ordered labels. Lean proves locally finite special cases and a reduction. The general countable problem remains open here. |
| [Moments for permutations fixing a set](permutations/README.md) | A Lean reduction and sampling identity, a [written convergence argument](permutations/Lower-moments.pdf), and reproducible sampling. The nonconstant-coefficient conjecture remains open. |
| [Sun’s cubic and OEIS A352356](cubic/README.md) | Lean verifies a criterion for the coordinate planes, local results, a singleton certificate and a reduction. The [density argument](cubic/Sun-cubic.pdf) is a written proof. Two exact programs cover $0\le n\le10^9$. The conjecture for every index remains open. |

## How to read the verification records

* A **Lean result** is the theorem in the linked source with its stated hypotheses. A reduction proves an implication. Its open hypotheses remain to be established.
* A **written proof** can use formal lemmas or cited mathematical results. The complete proof requires human review. A cited preprint may itself be unreviewed.
* A **computation** certifies the reported output relative to the algorithm and implementation. Simulations have additional sampling and numerical uncertainty. The full data and replay programs are available.
* A **project filing** is distinct from kernel verification, statement review and acceptance. The three reductions were submitted in [PR 273227](https://github.com/lefttosolve2/open-math-agents/pull/273227) and [PR 274596](https://github.com/lefttosolve2/open-math-agents/pull/274596). Check the linked project records for current status.

The first two releases are preserved in [Software Heritage](https://archive.softwareheritage.org/swh:1:snp:224e4a1fa41a5de81c976e530c00d6ab8757a3e9/). Use the version and individual filename when identifying results. Please open a public issue with the statement, page or Lean declaration if you find a gap or have a shorter argument. The archive has no official affiliation with Left to Solve, Formal Conjectures, or the authors whose work it draws on.
