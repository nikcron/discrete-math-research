"""Re-run the local theorem and axiom checks in a built formal-conjectures checkout."""
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import tempfile
import sys
import re

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "4cc7855f8616cdbc52d2343e48015b189858519b232bc17876414f03a58a81cf"
BASE = "10ed632f7eefa0a174917dfe37112fee390f92d6ef5f1eaa73669ab7af2c424b"
EXT = "a57c49004901aa4886b716f087a23fbc170a3bb27eca42551fdd661b4f3ef2e2"
RECT = "d3b612ebc95e76efdebf2bc9f356663261507e06a38b8f16e1ab4df893d721f5"
SWEEP = "99a26fc6b1a020762b621e1b5a08b7333adc8b38be0ef8beddf1d0ba6cac87aa"
RECORDS = "afc15c3d54611a1b8505893e0d4bd7106afcc95d2ac9e16cc6e39a3a231694bd"
GROWTH = "c3fe63d3841038315a20dc21c655b704bcd720e1214692fbb272b5e2e9bbc60e"
CHANGES = "1c11f1b8c4cec21c8b3a213bef003fff9743fa60e565b00401e32fc9202e267d"
LABELS = "62d13eccca8deaa2585898b7bfb92ff9fbd6a955d096a6c0357a58ad0baaa6e8"
STARS = "91ca3932b6a1c8a4826785b8421f757d371994625a12a8112008b3bdf8599430"
GRID = "54f4c796b6d118d73a012ee6add3eac7c0f0fcb897a052de4b97f7047c6850cf"
SMOOTH = "bce28e0b190d7934754468ee02a8466bc0f5d9adee81755b6b79d3704962a57b"
SPARSITY = "9c83720bc28ed0fcb932afd52ab50febbbc3cbc1506fabd48e784faf5fa21287"
PERIODS = "ab1ec686ad87268eb51623a11574f13a602cfda7abeb952d201daf532f0cbe09"
LATTICE = "89f1137aac642e00dd3f110cf9c3a1c6fb52953e3255a95b3a6a534392fc9052"
MINORS = "de96fc309b2c42b2f23c12eaf36bf9d889d334c73d325ea239df5b0bad3b7476"
LIFTS = "94e1532fa6bfb6bc456bc16acab47d161a790f12df4de6c73ce25ec35486d4eb"
HEIGHT = "672411c50389e7de316cd048fed2bea0e2cc795739202eecce19db58ac5b3690"
PRIVATE = "7b1a01c48cf1ba2db3cae16bc0e8955f4cd0cb4c3e4358582ad3963ce9776dec"
BISECTION = "d2d2605dbba70be036c40093263233b3334bc656509245fff86af1f18ff111a6"
DIVIDE = "fc1aaf2648f3c23e4d5b79bedcf9cf6ab28e6d1a89524073b75fae237b4a181a"
STRATA = "047066583eab6f7e8e4fd145075e01a7928f04a9b02228393314c13ec7f6dc59"
TRACE = "9abe041ba9eb32a368edded74cd3369ea72bcd3221e7e0b6966aaa789225dfaa"
FORMS = "d8684188e4c7f30c18c1bce74da42930eb5116c6965dda4fe1a65429eac17874"
RADIAL = "920835e1862fb48682ae22ec6340bfd81488b2174cc50cb5f5e2a6356e7965ee"
EQUATION = "35cd290dc35fb5873d24c05115d5c8ded256489bad0843c16c833bcbcb76c825"
KERNEL = "a21f8e08943abbb784a3c095b9a82c0be48c438333df7fac4daf98c7f2b8c343"
BALANCE = "0137e8e85a2ef2d718681e4619a1904d00c540d825adfdb0e1c8cf9dccb3b8d8"
EVALUATION = "f375f04cd25cfa8949bf2d68f368fbdb8af0afd3ea80f51a7a019b6710bf3526"
MIXED = "6b81f77bef6b138ded98e4dc4aa326f1d7d4b453290a51920ad51269f6880c27"
HILBERT = "483e8defe8a4413fa5bdd8783f179e4be4ee5d0aa316913a231d19e87cd6b8b1"
ALABELS = "f26dffd9c9835603c3894034f2518de804f0f16b9b97554e4462a0943483c1de"
FACES = "0aa9e3d1c4a5a90297f0adef5245b3b9cc26955cf975064c95dd605b8a4ce682"
NAMES = (
    "GreenNear.number_lt",
    "GreenNear.number_strict",
    "GreenNear.number_le",
    "GreenNear.number_iff",
    "GreenNear.number_inj",
    "GreenNear.numbered",
    "GreenNear.lookup_spec",
    "GreenNear.Scene.affine",
    "GreenNear.Scene.slopes",
    "GreenNear.Scene.mark",
    "GreenNear.Scene.at_vertex",
    "GreenNear.Scene.meet_star",
    "GreenNear.Scene.meet_eq",
    "GreenNear.Scene.unique",
    "GreenNear.Scene.vertex_iff",
    "GreenNear.Scene.once",
    "GreenNear.Scene.limited",
    "GreenNear.Scene.aligned",
    "GreenNear.Scene.on_star",
    "GreenNear.Scene.two",
    "GreenNear.Scene.disjoint_pairs",
    "GreenNear.Scene.all_pairs",
    "GreenNear.Scene.pair_bound",
    "GreenNear.Scene.rich_card",
    "GreenNear.Scene.three_marks",
    "GreenNear.Scene.double_bound",
    "GreenNear.Scene.in_fan",
    "GreenNear.Scene.flag_iff",
    "GreenNear.Scene.node",
    "GreenNear.Scene.thru",
    "GreenNear.Scene.lies",
    "GreenNear.Scene.degree",
    "GreenNear.Scene.star_order",
    "GreenNear.Scene.slot_lt",
    "GreenNear.Scene.tick_lt",
    "GreenNear.Scene.slot_unique",
    "GreenNear.Scene.tick_unique",
    "GreenNear.Scene.size_fan",
    "GreenNear.Scene.fans_disjoint",
    "GreenNear.Scene.count_flags",
    "GreenNear.Scene.many",
    "GreenNear.Scene.R_v",
    "GreenNear.Scene.R_spec",
    "GreenNear.Scene.turn",
    "GreenNear.Scene.R_changes",
    "GreenNear.Scene.R_inj",
    "GreenNear.Scene.turn_three",
    "GreenNear.Scene.straight",
    "GreenNear.Scene.six",
    "GreenNear.Scene.T_p",
    "GreenNear.Scene.T_span",
    "GreenNear.Scene.T_spec",
    "GreenNear.Scene.across",
    "GreenNear.Scene.reverse_interior",
    "GreenNear.Scene.twice",
    "GreenNear.Scene.T_inj",
    "GreenNear.Scene.T_changes",
    "GreenNear.Scene.step",
    "GreenNear.Scene.F_inj",
    "GreenNear.Scene.F_changes",
    "GreenNear.Scene.edge_end",
    "GreenNear.Scene.no_one",
    "GreenNear.Scene.no_two",
    "GreenNear.Scene.time_order",
    "GreenNear.Scene.no_between",
    "GreenNear.Scene.delta",
    "GreenNear.Scene.constant_sign",
    "GreenNear.Scene.tie_compare",
    "GreenNear.Scene.low_own",
    "GreenNear.Scene.low_tied",
    "GreenNear.Scene.rotated",
    "GreenNear.Scene.lower_turn",
    "GreenNear.Scene.lower_along",
    "GreenNear.Scene.invariant",
    "GreenNear.Scene.below",
    "GreenNear.Scene.above",
    "GreenNear.Scene.start_right",
    "GreenNear.Scene.start_left",
    "GreenNear.Scene.starts_first",
    "GreenNear.Scene.starts_slope",
    "GreenNear.Scene.starts_unique",
    "GreenNear.Scene.new_spec",
    "GreenNear.Scene.starts_size",
    "GreenNear.Scene.rim_size",
    "GreenNear.Scene.pull_le",
    "GreenNear.Scene.backed",
    "GreenNear.Scene.lost",
    "GreenNear.Scene.kept_start",
    "GreenNear.Scene.kept_flag",
    "GreenNear.Scene.kept_steps",
    "GreenNear.Scene.first_two",
    "GreenNear.Scene.first_three",
    "GreenNear.Scene.strip_iff",
    "GreenNear.Scene.strip_flags",
    "GreenNear.Scene.apart_one",
    "GreenNear.Scene.apart_two",
    "GreenNear.Scene.F2_inj",
    "GreenNear.Scene.strip_count",
    "GreenNear.Scene.after_strip",
    "GreenNear.Scene.enough",
    "GreenNear.Scene.shortage",
    "GreenNear.Scene.broken_size",
    "GreenNear.Scene.reserve",
    "GreenNear.Scene.special_cost",
    "GreenNear.Scene.defects",
    "GreenNear.Scene.faults_bound",
    "GreenNear.Scene.clean.weaken",
    "GreenNear.Scene.clean.safe",
    "GreenNear.Scene.clean.rot",
    "GreenNear.Scene.clean.rev",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check():
    if len(sys.argv) != 2:
        raise SystemExit("Pass the path to the built formal-conjectures checkout")
    root = Path(sys.argv[1]).resolve(strict=True)
    head = sp.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if head != PIN:
        raise SystemExit(f"Expected formal-conjectures at {PIN}, found {head}")
    data = Path(__file__).with_name("Returns.lean").read_bytes()
    if sha256(data).hexdigest() != SHA:
        raise SystemExit("Returns.lean differs from the checked file")
    print("Verified source SHA-256", SHA, flush=True)
    with tempfile.TemporaryDirectory(prefix="green-faces-") as directory:
        test = Path(directory) / "Audit.lean"
        layers = Path(__file__).with_name("Layers.lean").read_bytes()
        if sha256(layers).hexdigest() != BASE:
            raise SystemExit("The Layers.lean prerequisite has changed")
        print("Verified prerequisite SHA-256", BASE, flush=True)
        assert data.startswith(b"import Layers\n")
        combined = layers + data.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        ext = Path(__file__).with_name("OnePivot.lean").read_bytes()
        if sha256(ext).hexdigest() != EXT:
            raise SystemExit("OnePivot.lean differs from the checked file")
        print("Verified extension SHA-256", EXT, flush=True)
        assert ext.startswith(b"import Returns\n")
        combined += ext.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        rect = Path(__file__).with_name("FourCycles.lean").read_bytes()
        if sha256(rect).hexdigest() != RECT:
            raise SystemExit("FourCycles.lean differs from the checked file")
        print("Verified fourth moment SHA-256", RECT, flush=True)
        assert rect.startswith(b"import OnePivot\n")
        combined += rect.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        local = Path(__file__).with_name("LocalPairs.lean").read_bytes()
        if sha256(local).hexdigest() != SWEEP:
            raise SystemExit("LocalPairs.lean differs from the checked file")
        print("Verified sweep SHA-256", SWEEP, flush=True)
        assert local.startswith(b"import FourCycles\n")
        combined += local.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        records = Path(__file__).with_name("CubicPieces.lean").read_bytes()
        if sha256(records).hexdigest() != RECORDS:
            raise SystemExit("CubicPieces.lean differs from the checked file")
        print("Verified records SHA-256", RECORDS, flush=True)
        assert records.startswith(b"import LocalPairs\n")
        combined += records.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        growth = Path(__file__).with_name("SquareRoot.lean").read_bytes()
        if sha256(growth).hexdigest() != GROWTH:
            raise SystemExit("SquareRoot.lean differs from the checked file")
        print("Verified growth SHA-256", GROWTH, flush=True)
        assert growth.startswith(b"import CubicPieces\n")
        combined += growth.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        changes = Path(__file__).with_name("FixedPivots.lean").read_bytes()
        if sha256(changes).hexdigest() != CHANGES:
            raise SystemExit("FixedPivots.lean differs from the checked file")
        print("Verified changes SHA-256", CHANGES, flush=True)
        assert changes.startswith(b"import SquareRoot\n")
        combined += changes.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        labels = Path(__file__).with_name("GroupLabels.lean").read_bytes()
        if sha256(labels).hexdigest() != LABELS:
            raise SystemExit("GroupLabels.lean differs from the checked file")
        print("Verified labels SHA-256", LABELS, flush=True)
        assert labels.startswith(b"import FixedPivots\n")
        combined += labels.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        stars = Path(__file__).with_name("TwoStars.lean").read_bytes()
        if sha256(stars).hexdigest() != STARS:
            raise SystemExit("TwoStars.lean differs from the checked file")
        print("Verified stars SHA-256", STARS, flush=True)
        assert stars.startswith(b"import GroupLabels\n")
        combined += stars.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        grid = Path(__file__).with_name("GridPrimes.lean").read_bytes()
        if sha256(grid).hexdigest() != GRID:
            raise SystemExit("GridPrimes.lean differs from the checked file")
        print("Verified grid SHA-256", GRID, flush=True)
        assert grid.startswith(b"import TwoStars\n")
        combined += grid.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        sparsity = Path(__file__).with_name("Sparsity.lean").read_bytes()
        if sha256(sparsity).hexdigest() != SPARSITY:
            raise SystemExit("Sparsity.lean differs from the checked file")
        print("Verified sparsity SHA-256", SPARSITY, flush=True)
        combined += b"\n".join(line for line in sparsity.split(b"\n") if not line.startswith(b"import ")).replace(b"/-!", b"/-", 1)
        smooth = Path(__file__).with_name("GridRatios.lean").read_bytes()
        if sha256(smooth).hexdigest() != SMOOTH:
            raise SystemExit("GridRatios.lean differs from the checked file")
        print("Verified smooth SHA-256", SMOOTH, flush=True)
        assert smooth.startswith(b"import GridPrimes\n")
        combined += b"\n".join(smooth.split(b"\n")[2:]).replace(b"/-!", b"/-", 1)
        periods = Path(__file__).with_name("AlmostPeriods.lean").read_bytes()
        if sha256(periods).hexdigest() != PERIODS:
            raise SystemExit("AlmostPeriods.lean differs from the checked file")
        print("Verified periods SHA-256", PERIODS, flush=True)
        assert periods.startswith(b"import GridRatios\n")
        combined += periods.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        lattice = Path(__file__).with_name("Lattice.lean").read_bytes()
        if sha256(lattice).hexdigest() != LATTICE:
            raise SystemExit("Lattice.lean differs from the checked file")
        print("Verified lattice SHA-256", LATTICE, flush=True)
        assert lattice.startswith(b"import AlmostPeriods\n")
        combined += lattice.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        minors = Path(__file__).with_name("HeightMinors.lean").read_bytes()
        if sha256(minors).hexdigest() != MINORS:
            raise SystemExit("HeightMinors.lean differs from the checked file")
        print("Verified minors SHA-256", MINORS, flush=True)
        assert minors.startswith(b"import Lattice\n")
        combined += minors.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        lifts = Path(__file__).with_name("HeightLifts.lean").read_bytes()
        if sha256(lifts).hexdigest() != LIFTS:
            raise SystemExit("HeightLifts.lean differs from the checked file")
        print("Verified lifts SHA-256", LIFTS, flush=True)
        assert lifts.startswith(b"import HeightMinors\n")
        combined += lifts.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        height = Path(__file__).with_name("RationalHeight.lean").read_bytes()
        if sha256(height).hexdigest() != HEIGHT:
            raise SystemExit("RationalHeight.lean differs from the checked file")
        print("Verified height SHA-256", HEIGHT, flush=True)
        assert height.startswith(b"import HeightLifts\n")
        combined += height.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        private = Path(__file__).with_name("SharedPairs.lean").read_bytes()
        if sha256(private).hexdigest() != PRIVATE:
            raise SystemExit("SharedPairs.lean differs from the checked file")
        print("Verified private SHA-256", PRIVATE, flush=True)
        assert private.startswith(b"import RationalHeight\n")
        combined += private.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        bisection = Path(__file__).with_name("Bisection.lean").read_bytes()
        if sha256(bisection).hexdigest() != BISECTION:
            raise SystemExit("Bisection.lean differs from the checked file")
        print("Verified bisection SHA-256", BISECTION, flush=True)
        assert bisection.startswith(b"import SharedPairs\n")
        combined += bisection.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        divide = Path(__file__).with_name("CurvePartition.lean").read_bytes()
        if sha256(divide).hexdigest() != DIVIDE:
            raise SystemExit("CurvePartition.lean differs from the checked file")
        print("Verified divide SHA-256", DIVIDE, flush=True)
        assert divide.startswith(b"import Bisection\n")
        combined += divide.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        strata = Path(__file__).with_name("MarkedPartition.lean").read_bytes()
        if sha256(strata).hexdigest() != STRATA:
            raise SystemExit("MarkedPartition.lean differs from the checked file")
        print("Verified strata SHA-256", STRATA, flush=True)
        assert strata.startswith(b"import CurvePartition\n")
        combined += strata.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        trace = Path(__file__).with_name("BranchCount.lean").read_bytes()
        if sha256(trace).hexdigest() != TRACE:
            raise SystemExit("BranchCount.lean differs from the checked file")
        print("Verified trace SHA-256", TRACE, flush=True)
        assert trace.startswith(b"import MarkedPartition\n")
        combined += trace.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        forms = Path(__file__).with_name("TestPolynomial.lean").read_bytes()
        if sha256(forms).hexdigest() != FORMS:
            raise SystemExit("TestPolynomial.lean differs from the checked file")
        print("Verified forms SHA-256", FORMS, flush=True)
        assert forms.startswith(b"import BranchCount\n")
        combined += forms.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        radial = Path(__file__).with_name("RadialCount.lean").read_bytes()
        if sha256(radial).hexdigest() != RADIAL:
            raise SystemExit("RadialCount.lean differs from the checked file")
        print("Verified radial SHA-256", RADIAL, flush=True)
        assert radial.startswith(b"import TestPolynomial\n")
        combined += radial.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        equation = Path(__file__).with_name("OneEquation.lean").read_bytes()
        if sha256(equation).hexdigest() != EQUATION:
            raise SystemExit("OneEquation.lean differs from the checked file")
        print("Verified equation SHA-256", EQUATION, flush=True)
        assert equation.startswith(b"import RadialCount\n")
        combined += equation.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        kernel = Path(__file__).with_name("FrameCriterion.lean").read_bytes()
        if sha256(kernel).hexdigest() != KERNEL:
            raise SystemExit("FrameCriterion.lean differs from the checked file")
        print("Verified kernel SHA-256", KERNEL, flush=True)
        assert kernel.startswith(b"import OneEquation\n")
        combined += kernel.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        balance = Path(__file__).with_name("RadialPosition.lean").read_bytes()
        if sha256(balance).hexdigest() != BALANCE:
            raise SystemExit("RadialPosition.lean differs from the checked file")
        print("Verified balance SHA-256", BALANCE, flush=True)
        assert balance.startswith(b"import FrameCriterion\n")
        combined += balance.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        evaluation = Path(__file__).with_name("EvaluationRanks.lean").read_bytes()
        if sha256(evaluation).hexdigest() != EVALUATION:
            raise SystemExit("EvaluationRanks.lean differs from the checked file")
        print("Verified evaluation SHA-256", EVALUATION, flush=True)
        assert evaluation.startswith(b"import RadialPosition\n")
        combined += evaluation.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        mixed = Path(__file__).with_name("MixedRanks.lean").read_bytes()
        if sha256(mixed).hexdigest() != MIXED:
            raise SystemExit("MixedRanks.lean differs from the checked file")
        print("Verified mixed SHA-256", MIXED, flush=True)
        assert mixed.startswith(b"import EvaluationRanks\n")
        combined += mixed.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        hilbert = Path(__file__).with_name("HilbertCriterion.lean").read_bytes()
        if sha256(hilbert).hexdigest() != HILBERT:
            raise SystemExit("HilbertCriterion.lean differs from the checked file")
        print("Verified hilbert SHA-256", HILBERT, flush=True)
        assert hilbert.startswith(b"import MixedRanks\n")
        combined += hilbert.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        alabels = Path(__file__).with_name("AlgebraicLabels.lean").read_bytes()
        if sha256(alabels).hexdigest() != ALABELS:
            raise SystemExit("AlgebraicLabels.lean differs from the checked file")
        print("Verified alabels SHA-256", ALABELS, flush=True)
        assert alabels.startswith(b"import HilbertCriterion\n")
        combined += alabels.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        faces = Path(__file__).with_name("ArrangementFaces.lean").read_bytes()
        if sha256(faces).hexdigest() != FACES:
            raise SystemExit("ArrangementFaces.lean differs from the checked file")
        print("Verified faces SHA-256", FACES, flush=True)
        assert faces.startswith(b"import AlgebraicLabels\n")
        combined += faces.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        test.write_bytes(combined + b"\n" + "".join(f"#print axioms {n}\n" for n in NAMES).encode())
        proc = sp.run(["lake", "env", "lean", "-DautoImplicit=false",
                       "-DrelaxedAutoImplicit=false", str(test)],
                      cwd=root, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    print(proc.stdout, end="")
    proc.check_returncode()
    for name in NAMES:
        entry = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", proc.stdout)
        if entry is None:
            if f"'{name}' does not depend on any axioms" in proc.stdout.splitlines():
                continue
            raise SystemExit(f"Missing audit line for {name}")
        unexpected = set(entry.group(1).split(", ")) - ALLOWED
        if unexpected:
            raise SystemExit(f"Unexpected axioms for {name}: {unexpected}")
    print(f"Checked {len(NAMES)} declarations")

if __name__ == "__main__":
    check()
