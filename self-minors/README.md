# Self-minors of graphs with finite blocks

[The research note](Blocks.pdf) gives a written proof for **every infinite connected graph with finite blocks**, of any cardinality. A block here may be a bridge with its endpoints. The proof uses [Robertson and Seymour, Graph Minors XXIII, Theorem 1.7](https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf#page=5).

Given a finite set of vertices, each can belong to its own branch set in a model of the graph inside itself. Some branch contains at least two vertices. Arbitrary vertex and edge labels from well-quasi-orders can be preserved in the weakly increasing direction. There are at least continuum many distinct models even if every target vertex must be used. The result localizes, for example to an infinite connected component with finite blocks left after deleting a finite vertex set. The unrestricted countable [self-minor conjecture](https://www.openproblemgarden.org/op/seymours_self_minor_conjecture) remains open in this work.

The key finite object is the piece at the entrance to a side. When there are infinitely many infinite children at an exit, its label includes the cardinality of that family. An increasing pair of pieces then supplies an injection on the children. Applying recurrence inside each assigned child yields disjoint continuations.

## Formal results

The [Lean file](opg-seymours-self-minor-conjecture.R3.H2.R1.H2.R2.lean) treats the locally finite case. It was submitted in [Left to Solve PR 273227](https://github.com/lefttosolve2/open-math-agents/pull/273227). The [local checker verdict](local-verdict.json) records the exact type and both hypotheses.

| Declaration | Scope |
| --- | --- |
| `finite_blocks`, `region` | Connected locally finite graphs with finite blocks, or a suitable region with finite boundary, conditional on finite labelled minor comparison |
| `from_blocks`, `apex_step` | Transfer labelled comparison to a hereditary class from its connected graphs with no cut vertex, and restore an exceptional vertex |
| `modular_block_model`, `bounded_block_model` | Unconditional locally finite cases with finite blocks of bounded modular width after bounded deletion per block, or bounded feedback vertex number per block |
| `locally_finite`, `main` | Reduction to finite labelled comparison on a restricted sequence and the residual infinite case in §14 |

The extension to arbitrary cardinalities, labels on the infinite graph, and multiplicity are **written proofs**. The two remaining hypotheses in the formal reduction are explicit. The first follows on paper from the cited finite theorem. The second remains a research problem.

See [verification instructions](../verification/README.md). From the repository root, `python3 -I verify.py PATH self-minors` runs the kernel and statement checks with a built Formal Conjectures checkout at `PATH`. The [Typst source](Blocks.typ) and [build script](build-note.py) are included.
