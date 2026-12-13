# Sun’s cubic representation problem

[Read the 22-page note](Sun-cubic.pdf) for the analytical argument, elementary arithmetic, formal theorem statements and references. The [Typst source](Sun-cubic.typ) and [build script](build-note.py) are included. The conjecture of [Zhi-Wei Sun](https://oeis.org/A352356) asks for a nonnegative solution of
\[
  2x^2+5y^2+9z^2+xyz=12n+5
\]
at every nonnegative integer index. This remains open.

## Results

* For all but \(O(N(\log\log N)^5/(\log N)^2)\) indices in \((N,2N]\), the number of ordered positive triples with \(z<y<x\) is at least \(c(\log N)^2/(\log\log N)^{5/2}\) for some absolute \(c>0\). The note proves a more general statement for positive integer coefficients and smoothly admissible levels. This is a written proof using [Wang's Theorem A.1 in the appendix to Mishra](https://arxiv.org/abs/2408.06846v1) and the [Ghosh–Sarnak](https://arxiv.org/abs/1706.06712) variance strategy. It has no Lean formalization.
* [Local.lean](Local.lean) gives arbitrarily large positive congruence solutions with invertible first derivative at every modulus. [Planes.lean](Planes.lean) characterizes exactly when a representation with one coordinate zero exists and settles all primes times squares.
* The [Lean reduction](oeis-a352356.R1.lean) strengthens the characterization to the squarefree kernel, proves invariance under square scaling and checks both directions of the equivalence in Section 12. Its two remaining hypotheses are open. The [official local verdict](reduction-verdict.json) and [ten axiom checks](reduction-audit.txt) are included. The separate telemetry request returned HTTP 503.
* [Singleton.lean](Singleton.lean) verifies that the **only** triple at index 874830 is \((1237,9,481)\). This disproves the proposed list of singleton indices in the OEIS comments consulted in December 2026. Positivity holds at this index.

## Reproduction

Run these commands from this directory. The Python audits use only the standard library with Python 3.10 or later. Compiling the enumerators needs GCC with C++20 and OpenMP.

```sh
python3 -I audit.py
python3 -I reproduce.py
python3 -I reproduce.py --all
python3 -I ../verify.py /path/to/formal-conjectures cubic
```

The [audit](audit.txt) checks interval continuity, rare counts, all ten singleton triples by exact discriminants, the four pairs in the Lean screen, and the good-prime point-count formula for 3505 combinations. The default [reproduction test](reproducibility-test.txt) compiles both programs and tests the start and end of the range. The full replay takes considerably longer and runs in chunks. The two algorithms agree on all interval reports in [the first 100 million](first100m.txt) and [the remaining 900,000,001 indices](next900m.txt). These are computational checks. Only the single new singleton is certified in Lean.

An interval row beginning with `s` lists the inclusive start and exclusive stop, minimum, maximum, sum, sum of squares, a coefficient checksum modulo \(2^{64}\) in base 1,000,003, then the frequencies for counts zero through ten. Preceding `w` rows list the index and count for counts at most two in the first log and six in the second.

The verification command uses the [common replay](../verification/README.md) with a built Formal Conjectures checkout. The additional historical check using `python3 -I verify.py /path/to/open-math-agents` needs a configured Left To Solve checkout. It checks the statement bytes and pinned formal-conjectures commit, builds the statement module in temporary storage and replays [21 axiom checks](verification-replay.txt) across the three standalone Lean files. For the reduction, the reference client runs `tools/oma.sh check oeis-a352356.R1` from the checkout containing the supplied file under `reductions/`.

The LTS Wiki hosts the [local theorem](https://lefttoask.com/contribute/273e7371f35561de8c8d), [plane criterion](https://lefttoask.com/contribute/5b1fd683da8c49d70569) and [singleton certificate](https://lefttoask.com/contribute/ebc92d64b789b476aeaf). The Wiki stores contributions without independently running Lean.

The reduction was submitted in [Left to Solve PR 274596](https://github.com/lefttosolve2/open-math-agents/pull/274596). Its source hash appears in the [common manifest](../verification/lean.sha256).
