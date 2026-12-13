# One four-cycle at one edge beyond the extremal number

For every integer \(m\ge 7710\), set \(q=2^m\) and \(n=q^2+q+2\). There is an \(n\)-vertex simple graph with exactly \(\mathrm{ex}(n,C_4)+1\) edges and exactly one unlabelled four-cycle subgraph. This refutes the eventual two-copy assertion and implies failure of a universal square-root lower bound. The threshold is sufficient. The exact value of the extremal number is not needed.

- [Read the paper](One-extra-edge.pdf) for the asymptotic argument, a guide to the quantitative proof, and source credits. The [Typst source](One-extra-edge.typ) and [build script](build-note.py) are included.
- [BinaryOrders.lean](BinaryOrders.lean) is the stronger self-contained Lean assembly with two imports. It handles odd and even exponents. The [local checker verdict](BinaryOrders-verdict.json) records the exact target and the [audit](BinaryOrders-audit.txt) records the axioms of the key intermediate theorems.
- [TwoCopies.lean](TwoCopies.lean) is a second checked assembly for \(q=4^k\), \(k\ge 3855\), using the determinant modulo three. It shares many names with the first file. Compile the two separately.

## Collaboration

This is a local extension of the joint Left To Solve proof under [Erdős 60, two copies](https://lefttosolve.com/p/Erdos60.erdos_60.variants.two_copies). The lead, @thehalvo, handled [the team filing](https://github.com/lefttosolve2/open-math-agents/pull/273446). Neither local file was submitted as a competing PR.

My shared contributions include the [missing-pair bound](https://lefttoask.com/contribute/1492c79b538678c1f185), the [power saving](https://lefttoask.com/contribute/edc8a83188808ad5d60f) adapting @bravehon8690's argument, the [count of uncovered pairs](https://lefttoask.com/contribute/e10d98f6247dda317892), its [packing consequence](https://lefttoask.com/contribute/57924083c1dc4528632c), and the [binary extension](https://lefttoask.com/contribute/6b2bb2a70e447745b504). The Wiki stores contributed files without running Lean. Both complete local assemblies passed the project checker. The separate telemetry request returned HTTP 503. Each verdict is included verbatim.

[Howe, Huffman, Kohlmeyer and Kruer](https://hexagonmath.org/pdf/2611.00751v1) proved a sub-square-root bound on a sequence of orders. [Ning and Zhai](https://arxiv.org/abs/2112.15279v1) recorded an earlier announcement by He, Ma and Yang for powers of four. See the references in the PDF and the original source credits in the Lean files. No priority claim is intended.

## Reproducing the verification

The environment uses Lean 4.33.1 and [formal-conjectures at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). In a built checkout the following command verifies the source hash, runs Lean with implicit variable creation disabled, and checks 18 declarations against the allowed axioms.

    python3 -I verify.py /path/to/formal-conjectures

The official checker used the reference client at [c47bc23](https://github.com/lefttosolve2/open-math-agents/tree/c47bc233574f7070eccc9a8f536cc9d6908cde48) and the standard path in the verdict JSON. The local script is an independent replay and requires the built import FormalConjectures.ErdosProblems.60. It does not file anything.

## Reading the binary proof

| Result | Main declaration |
| --- | --- |
| Degree constraints and linear bound for missing neighborhood pairs | `CriticalDegrees.uniform`, `Merger.linear` |
| Uniform power saving and bounded shortfalls | `Merger.power_bound`, `Narrow.bounded` |
| Loop saturation and the remaining shortfall budget | `Narrow.rows` |
| Second count of pairs in uncovered points | `ResidualPacking.Data.gap` |
| One packing, endpoint sizes and separation | `ResidualPacking.Data.one_pack`, `positions`, `uncovered` |
| Trace bound on residual cycles | `CycleTrace.matrix_trace_bound` |
| No residual shortfall | `ResidualPacking.regular` |
| Both signs of the missing involution | `BinaryOrders.sign_trace`, `regular_trace`, `no_flat` |
| General order with four dividing q and q+1 nonsquare | `BinaryOrders.no_two_routes` |
| Certified numerical threshold and statement with witnesses | `BinaryOrders.sufficient`, `BinaryOrders.exact_result` |
| Negations of the square-root and two-copy assertions | `Erdos60Witness.no_sqrt`, `OMA.disproof` |
