# Papers and editable sources

All papers are AI-generated research notes. Links in the title column open the PDFs. The files are grouped by subject and reading order. See [credits](AUTHORS.md) and [verification](verification/README.md).

## Green 69, examples and leading terms

For complete formal constructions see [FourFifths](green69/FourFifths.lean), [SixtyNine](green69/SixtyNine.lean) and [SixLines](green69/SixLines.lean). The maximum gain of 54 over the fixed field is a written theorem with [exact checks](green69/check-fixed.py). The simultaneous leading guarantees are formalized in [CompleteProfile](green69/CompleteProfile.lean) using the [credited qualitative proof](green69/Revision.md). The constructions for sharpness, stability and error terms use written arguments.

| Paper | Pages | Source |
| --- | ---: | --- |
| [Two more marks on the nodal construction](green69/Two-extra.pdf) | 16 | [Typst](green69/Two-extra.typ) |
| [Secants over every intermediate group field](green69/Fixed-fields.pdf) | 14 | [Typst](green69/Fixed-fields.typ) |
| [Twelve points on a cubic](green69/Ternary.pdf) | 10 | [Typst](green69/Ternary.typ) |
| [Almost quadratic counts and few marks on every cubic](green69/Spheres.pdf) | 13 | [Typst](green69/Spheres.typ) |
| [Finite examples with many rich pairs and small cubic supports](green69/Finite-orchards.pdf) | 16 | [Typst](green69/Finite-orchards.typ) |
| [69 points for Green 69](green69/Sixty-nine.pdf) | 10 | [Typst](green69/Sixty-nine.typ) |
| [An infinite rounding exception at density five eighths](green69/Six-lines.pdf) | 12 | [Typst](green69/Six-lines.typ) |
| [Several cubics in Green 69](green69/Several-cubics.pdf) | 16 | [Typst](green69/Several-cubics.typ) |
| [Second-order bounds for several cubics](green69/Second-order.pdf) | 22 | [Typst](green69/Second-order.typ) |
| [Nine shared points and the sharp constant in Green 69](green69/Nine-points.pdf) | 25 | [Typst](green69/Nine-points.typ) |

## Exceptional fractions and exact counts

These are proposed classifications for the rich ordered pair condition. The [small-cap article](green69/Four-five.pdf) and [list for caps at least six](green69/Seventeen.pdf) rely on the earlier stability arguments. The [arithmetic](green69/SmallCaps.lean), [label count](green69/ChordCounts.lean) and [checks on finite configurations](green69/small-caps-check.log) have separate verification records.

| Paper | Pages | Source |
| --- | ---: | --- |
| [The rounding error in every residue class](green69/Residues.pdf) | 14 | [Typst](green69/Residues.typ) |
| [Rounding at four or five points per line](green69/Four-five.pdf) | 22 | [Typst](green69/Four-five.typ) |
| [Eight terms and a deficit of eighteen pairs](green69/Eight-terms.pdf) | 20 | [Typst](green69/Eight-terms.typ) |
| [Seventeen exceptional fractions in Green 69](green69/Seventeen.pdf) | 24 | [Typst](green69/Seventeen.typ) |
| [Sharp bounds for mixed triples](green69/Sharp-mixing.pdf) | 29 | [Typst](green69/Sharp-mixing.typ) |

## Rounding and line caps

The conditional arithmetic is in [RationalLimit](green69/RationalLimit.lean), [CapThree](green69/CapThree.lean) and [GapLaw](green69/GapLaw.lean). Several geometric inputs use recent preprints. The [distribution code](green69/check-ratios.py) checks probabilities with exact arithmetic.

| Paper | Pages | Source |
| --- | ---: | --- |
| [Rational lower limits at line cap three](green69/Rational-limit.pdf) | 21 | [Typst](green69/Rational-limit.typ) |
| [Rational coordinates of two Abelian integrals](green69/Meromorphic-primitives.pdf) | 22 | [Typst](green69/Meromorphic-primitives.typ) |
| [Counting grids on real cubic groups](green69/Circle-grids.pdf) | 26 | [Typst](green69/Circle-grids.typ) |
| [The rational lower bound at cap three in Green 69](green69/Cap-three.pdf) | 23 | [Typst](green69/Cap-three.typ) |
| [Nine intersections and the last tie](green69/Rigid-grids.pdf) | 15 | [Typst](green69/Rigid-grids.typ) |
| [The distribution of the line-cap gap in Green 69](green69/Gap-law.pdf) | 20 | [Typst](green69/Gap-law.typ) |
| [Integer rounding in Green 69](green69/Rounding.pdf) | 15 | [Typst](green69/Rounding.typ) |
| [An explicit bound for mixed triples in Green 69](green69/Flecnodes.pdf) | 19 | [Typst](green69/Flecnodes.typ) |

## Real cubics, intersections and torsion

The [finite classification](green69/TangentOrders.lean) starts from two explicit conditions on group labels and coordinates. The surrounding geometry, Galois arguments and constructions are written proofs. See [computations](verification/geometry.log).

| Paper | Pages | Source |
| --- | ---: | --- |
| [Two cubic groups of prescribed sizes](green69/Grid-pencils.pdf) | 19 | [Typst](green69/Grid-pencils.typ) |
| [Tangent orders and the line cap in Green 69](green69/Tangent-orders.pdf) | 19 | [Typst](green69/Tangent-orders.typ) |
| [Flexible orders with no four collinear](green69/Flexible-nine.pdf) | 17 | [Typst](green69/Flexible-nine.typ) |
| [A universal pair of cubics with no mixed torsion triples](green69/Universal-pair.pdf) | 17 | [Typst](green69/Universal-pair.typ) |
| [Reflected cubics and a sharp gap of 108 points](green69/Reflected.pdf) | 18 | [Typst](green69/Reflected.typ) |
| [The order-thirteen grid in Green 69](green69/Thirteen.pdf) | 17 | [Typst](green69/Thirteen.typ) |
| [Five mixed lines on two elliptic curves](green69/Five-lines.pdf) | 16 | [Typst](green69/Five-lines.typ) |
| [Nine intersections with one point removed](green69/One-missing.pdf) | 18 | [Typst](green69/One-missing.typ) |

## An alternative approach to the qualitative theorem

The first volume combines the four papers that follow it. The approach follows [Nempnett Thrubwell](https://hexagonmath.org/pdf/2612.01655v1). The work is a proposed proof, with selected finite steps checked in Lean.

| Paper | Pages | Source |
| --- | ---: | --- |
| [Green 69 · Collinear triples and one local witness](green69/Green-69.pdf) | 96 | [Assembly](green69/build-green.py) |
| [From rankings to separated triples in Green 69](green69/Rank-to-plane.pdf) | 30 | [Typst](green69/Rank-to-plane.typ) |
| [One local witness for the inverse orchard problem](green69/Local-witness.pdf) | 15 | [Typst](green69/Local-witness.typ) |
| [Quadratic identities and strip averages in the inverse orchard problem](green69/Strip-averages.pdf) | 26 | [Typst](green69/Strip-averages.typ) |
| [Arithmetic frames for stationary triples](green69/Arithmetic-frames.pdf) | 25 | [Typst](green69/Arithmetic-frames.typ) |
| [Recovering polynomial data on lines from transverse intersections](green69/Transverse.pdf) | 14 | [Typst](green69/Transverse.typ) |
| [How many labels lie near a record?](green69/Trace-scales.pdf) | 13 | [Typst](green69/Trace-scales.typ) |
| [One change of order along a family of pivots](green69/Crossing-orders.pdf) | 16 | [Typst](green69/Crossing-orders.typ) |

## Subconfigurations, pivots and algebraic constraints

The individual [Green 69 guide](green69/README.md) records the scope of each partial result. Earlier notes describe which cases their own proofs leave open.

| Paper | Pages | Source |
| --- | ---: | --- |
| [Two endpoints in the inverse orchard problem](green69/Two-endpoints.pdf) | 19 | [Typst](green69/Two-endpoints.typ) |
| [Local division ratios and Green’s cubic question](green69/Local-ratios.pdf) | 13 | [Typst](green69/Local-ratios.typ) |
| [Local pairs and the inverse orchard problem](green69/Local-pairs.pdf) | 23 | [Typst](green69/Local-pairs.typ) |
| [One endpoint in the inverse orchard problem](green69/One-endpoint.pdf) | 23 | [Typst](green69/One-endpoint.typ) |
| [Complete triples in the inverse orchard problem](green69/Cubic-pieces.pdf) | 22 | [Typst](green69/Cubic-pieces.typ) |
| [Fixed pivots in the inverse orchard problem](green69/Fixed-pivots.pdf) | 18 | [Typst](green69/Fixed-pivots.typ) |
| [An extra equation in the inverse orchard problem](green69/An-extra-equation.pdf) | 23 | [Typst](green69/An-extra-equation.typ) |
| [Three drawings and two local equations](green69/Three-drawings.pdf) | 20 | [Typst](green69/Three-drawings.typ) |
| [One equation per center in the inverse orchard problem](green69/One-equation.pdf) | 20 | [Typst](green69/One-equation.typ) |
| [Polynomial partitions for finite correspondences](green69/Hilbert-partitions.pdf) | 24 | [Typst](green69/Hilbert-partitions.typ) |
| [An elementary rank test for collinear triples](green69/Frames.pdf) | 18 | [Typst](green69/Frames.typ) |
| [Order changes and angular intervals in the inverse orchard problem](green69/Angular-orders.pdf) | 23 | [Typst](green69/Angular-orders.typ) |
| [Stability at high density in the inverse orchard problem](green69/Stability.pdf) | 20 | [Typst](green69/Stability.typ) |

## Arithmetic structure and projections

These are auxiliary results or special cases. The [contribution index](green69/Layers-wiki.md) links to the shared work and the source credits.

| Paper | Pages | Source |
| --- | ---: | --- |
| [Arithmetic height in the inverse orchard problem](green69/Lattice-grid.pdf) | 22 | [Typst](green69/Lattice-grid.typ) |
| [Arithmetic height without exponent loss](green69/Prime-classes.pdf) | 21 | [Typst](green69/Prime-classes.typ) |
| [One arithmetic projection in the inverse orchard problem](green69/One-projection.pdf) | 39 | [Typst](green69/One-projection.typ) |
| [Sums of roots in the inverse orchard problem](green69/Secant-traces.pdf) | 14 | [Typst](green69/Secant-traces.typ) |
| [Two algebraic ends and an arbitrary pivot](green69/Pivot-curves.pdf) | 28 | [Typst](green69/Pivot-curves.typ) |
| [Small doubling in the inverse orchard problem](green69/Small-doubling.pdf) | 37 | [Typst](green69/Small-doubling.typ) |
| [One algebraic mark in a collinear triple](green69/One-mark.pdf) | 15 | [Typst](green69/One-mark.typ) |
| [Projections from integer boxes](green69/Integer-boxes.pdf) | 38 | [Typst](green69/Integer-boxes.typ) |
| [Sparsity at the height scale of one projection](green69/Height-projection.pdf) | 26 | [Typst](green69/Height-projection.typ) |
| [A square-root test for the inverse orchard problem](green69/Square-root.pdf) | 20 | [Typst](green69/Square-root.typ) |

## Four other problems

Read the separate accounts of [four-cycles](four-cycles/README.md), [self-minors](self-minors/README.md), [permutations](permutations/README.md) and [the cubic representation problem](cubic/README.md) for what Lean verifies in each case.

| Paper | Pages | Source |
| --- | ---: | --- |
| [One four-cycle at one edge beyond the extremal number](four-cycles/One-extra-edge.pdf) | 22 | [Typst](four-cycles/One-extra-edge.typ) |
| [Self-minors of graphs with finite blocks](self-minors/Blocks.pdf) | 16 | [Typst](self-minors/Blocks.typ) |
| [An effective series for the lower permutation moment](permutations/Lower-moments.pdf) | 6 | [Typst](permutations/Lower-moments.typ) |
| [Many positive representations by a Markoff cubic](cubic/Sun-cubic.pdf) | 22 | [Typst](cubic/Sun-cubic.typ) |
