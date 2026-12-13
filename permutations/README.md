# The lower permutation moment

[Read the six-page proof and table](Lower-moments.pdf). It gives an elementary, quantitative series for the measure in Proposition 1.4 of [Green and Sawhney](https://arxiv.org/abs/2604.28116). The deterministic bound is of order `n^(-1/2)` for the lower process. Its large constants leave nonvanishing at the critical frequency open. The proof of this bound is written mathematics.

The [Lean reduction](arxiv-2604.28116.R2.lean) is separate. Its first hypothesis is a transfer formula from the paper recast on a finite diagonal. Its second is a condition on two explicit integrals over unit cubes. The file verifies that the condition is necessary and sufficient under the transfer formula and proves an unbiased sampling identity for one of the integrals. Neither hypothesis is proved here. The accompanying axiom audit includes the helper theorems as well as the final implication.

## Numerical data

The logs and [pooled estimates](estimates.txt) are from plain C++20 with GCC, OpenMP, 80-bit extended precision and libquadmath on x86-64 Linux. To reproduce them, copy the folder to a fresh directory, then run

```sh
bash reproduce.sh test
bash reproduce.sh
```

The first command runs cross-checks, including exhaustive mask enumeration on small inputs. The second runs the full table and takes substantially longer. To recompute the pooled table from the supplied data without a C++ compiler, use `python3 -I summarize.py`. The executable programs require four or five worker threads to reproduce the random streams. Any elapsed time columns will vary. CPU, compiler, standard library and floating point differences can affect the final figures.

Each trial uses independent uniforms to generate the arrival spacings as negative logarithms. We use pseudorandom numbers. Standard errors use the actual weighted observations, with zeros for skipped paths, and estimate sampling variation only. They are neither certified error bars nor bounds on the limiting coefficients.

* `moments.cpp` uses pruned direct counting for the upper process and, only in small control runs, exact distinct-sum counting for the lower process. Avoid the direct lower mode on large inputs since the sets of translates can grow exponentially. Mode T compares both counts with complete enumeration.
* `upper.cpp` uses fixed-point integers for the scaled subset sums. It repeats near-boundary cases with quadruple precision logarithms and exponentials. Mode T checks the pruning decisions against a full quadruple-precision recount. At length 55 expensive paths with maximum arrival deficit D are selected with probability `2^(-0.31 max(D-6,0))`. The weight includes the inverse selection probability. The cap on long paths is probabilistic. The program does not cap or truncate counts on retained paths.
* `lower.cpp` uses the negative-binomial method of page 6. A short exact prefix bitset, of span at most 32767, is followed by random tail masks. If the last jumps exceed the total earlier size, they double all counts exactly and can be dropped. At the first position where adding a bit allows the same sum using only earlier positions, that mask has a smaller competing representation. Otherwise it is minimal, since a smaller competitor would have a highest differing bit of exactly this kind. The earlier attainable sums are checked by a depth-first search with reflection about half the total. If `q` is the minimum over retained prefix lengths of the span-plus-one divided by the number of masks, also capped by the exactly counted prefix ratio, the trial selection probability is `min(1,4 q^0.65)`. The compensation is its reciprocal. Prefix conditioning and thinning leave the mathematical expectation unchanged. For very large sampled integers, harmonic inversion uses an asymptotic expansion and quadruple precision. Floating point sampling and inversion are approximations.
* In paired mode P of `lower.cpp`, the empirical differences on 200000 length-18 paths were +0.000072 and +0.000257 with standard errors 0.000240 and 0.000256. The identity established in Lean applies to the ideal probability model.

## Columns

In `series1.log`, the first eight fields give mode, length, trials, seed, threads, number of nonzero samples, maximum tree visits and seconds. Pairs of means and standard errors then give the mass followed by real and imaginary parts for modes 1 through 6. In `upper-series.log` the first thirteen fields give mode, length, trials, seed, threads, threshold, slope, nonzero count, maximum visits, retained calls, recomputed cases, total visits and seconds. The same moment pairs follow. In `lower-series.log` the first eleven fields give mode, length, trials, seed, threads, r, retained count, maximum failures, maximum visits, total visits and seconds. The following pairs are the real and imaginary estimates, their exact-count controls and paired differences when applicable, and the squared modulus of the observation. The simulation table quotes the first moments with the normalization from the paper. H1 and H2 in the Lean file absorb that common factor into the free positive constant.

Run `paper.py` with the original attribution environment to typeset the note from Typst. This step uses the Python packages typst and pymupdf. The PDF is already included.

See [Left to Solve PR 273227](https://github.com/lefttosolve2/open-math-agents/pull/273227) for the batch containing the reduction, [local-verdict.json](local-verdict.json) for the formal statement and [verification](../verification/README.md) for a clean kernel replay. The full computational replay uses temporary storage and compares all rows with the reported outputs.
