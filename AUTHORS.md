# Credits and provenance

This is an independent research archive by [@nikcron](https://github.com/nikcron). The work in this archive was generated using `codex` with model `gpt-6.3-astra`. The papers are research notes circulated for scrutiny. They have no journal or conference referee reports here. No priority claim is intended. Please cite original sources for their results and use the release and individual filenames to identify the relevant new work.

## Green 69

The [original Lean proof](https://github.com/lefttosolve2/open-math-agents/pull/286368) is by **@CongressionalInsights**, at [commit e99138c3](https://github.com/lefttosolve2/open-math-agents/blob/e99138c368bd7b6702ca6484add575ac438770d2/proofs/Green69.green_69.lean). The shortened proof is a derivative of that proof. It retains the full credits and documents the revisions. The original source SHA-256 is `4354f0ee22b3fbff4011ffc3fb82ef7304b04d7ae563eb276e5736c4bd5784cb`. There is a single Left to Solve filing for that proof by its original author.

In particular the proof adapts @ThVerg's [Erdős 101](https://github.com/lefttosolve2/open-math-agents/pull/275917) and [Erdős 104](https://github.com/lefttosolve2/open-math-agents/pull/269990) arguments, and @CongressionalInsights' [earlier](https://github.com/lefttosolve2/open-math-agents/pull/260977) [geometry](https://github.com/lefttosolve2/open-math-agents/pull/262804). See its header for credits to @LordMike, @CrimsonSithria, @ubuwaits, @julianibarz, @JaviSoto and the sources of the incidence and crossing arguments. Our earlier endpoint work also uses the concurrent-array inputs credited in [Layers.lean](green69/Layers.lean).

An important mathematical source for the separate written treatment and sharp bounds is Nempnett Thrubwell, [Collinear triples, cubic curves and visibility Ramsey](https://hexagonmath.org/pdf/2612.01655v1). Several sharp refinements use [Han, Luo and Yu](https://arxiv.org/abs/2609.17233v4) or [Gao and Habegger](https://link.springer.com/article/10.1007/s00222-026-01443-3). See the individual notes for hypotheses and dependencies. A citation of a written result does not imply a formal verification of it.

The dimension calculation in [Interpolation.lean](green69/Interpolation.lean) adapts the proof in `OrchardRoots.Cross` of PR 286368. The finite orchard witnesses and the transverse recovery note are separate results in this archive. The latter builds on the stationary approach of Thrubwell and [the strip averages note](green69/Strip-averages.pdf).

The spherical layers construction builds on [József Solymosi and Miloš Stojaković](https://arxiv.org/abs/1107.0327). They give an almost quadratic number of collinear $k$-tuples with no $k+1$ collinear, for $k>3$. Our [written proof](green69/Spheres.pdf) treats $k\ge3$ and controls the largest number on a cubic at the same time.

## Other topics

* **Erdős 60, two copies.** [The team filing](https://github.com/lefttosolve2/open-math-agents/pull/273446) is by lead @thehalvo. The research extensions draw on the work of @thehalvo, @bravehon8690, @V16-git and @nickbryanmiller, and on [Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00751v1). [The source](four-cycles/BinaryOrders.lean) preserves section-level credits. See also [Ning and Zhai](https://arxiv.org/abs/2112.15279v1) on an earlier announcement by He, Ma and Yang.
* **Self-minors.** The formal development uses @Eloitor's list, tree and connectivity arguments. The written extension builds on [Pott](https://preprint.math.uni-hamburg.de/public/papers/hbm/hbm351.pdf) and [Robertson and Seymour](https://web.math.princeton.edu/~pds/papers/GM23/GM23.pdf). The formal reduction is in [PR 273227](https://github.com/lefttosolve2/open-math-agents/pull/273227).
* **Permutations fixing a set.** [Green and Sawhney](https://arxiv.org/abs/2604.28116) introduced the analytic problem and the measures studied in this archive. The formal reduction is in the same [PR 273227](https://github.com/lefttosolve2/open-math-agents/pull/273227).
* **Sun's cubic.** The problem is [Zhi-Wei Sun's conjecture in OEIS A352356](https://oeis.org/A352356). The written argument adapts a method of [Ghosh and Sarnak](https://arxiv.org/abs/1706.06712) with an input of [Wang in Mishra, Appendix A](https://arxiv.org/abs/2408.06846v1). The formal reduction is in [PR 274596](https://github.com/lefttosolve2/open-math-agents/pull/274596).

## Reproducibility inputs

The [Left to Solve snapshot](https://github.com/lefttosolve2/open-math-agents/tree/c47bc233574f7070eccc9a8f536cc9d6908cde48) provides the statements and reductions used in [inputs](inputs), and the [statement checker](inputs/oma_guard.lean). The graph, cubic and permutation statements are by @lzvxck, @ceejcake and [@AkiRA-COM-FP](https://github.com/lefttosolve2/open-math-agents/commit/d8d8b7de8e98512ed8e9d24347f7101f7fdc3526) respectively. The parent reductions were filed by [@csjune](https://github.com/lefttosolve2/open-math-agents/commit/46e9de7ef84b8bc462047c8773341fe0597b1ce8) and @i-qedaudit. These files are unchanged apart from their paths.

The imported [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) statements are copyright The Formal Conjectures Authors. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.33.1) is the common mathematical library. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
