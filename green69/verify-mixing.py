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
PATCHES = "6301ca7f52b0bc67ffa855c4202c1431245d2d0a967d3c756fb42c652ad23e70"
ROWS = "49b961aeb11df06bc3614e38fd5f4e95d98f9f7756a70a29024f9e348a3b2881"
DENSE = "f9820516679daffdded9591176334622b951886fe833622658d363396f4a1255"
KINETIC = "0ddb84d7c97fecc040dcf856e80d31415bd3808eb3f454da8d8b626b0cc2c18a"
ROUTES = "8828d0d9150e816a5563e874ae62b70e73cf245a29220a3bbdb24c215d13ba7b"
BANDS = "a10c18ac508c6928ddb13b614a680b1dd9c67f53cad3e0e89234aeda10ae5b85"
ANCHORS = "63081826f18abc998a683cfec9becc298e322139b5bf02b1e7938fba32d6ca17"
APERTURE = "6362ead2b0b034269b67b64d1f2fcd061b24ae0836b78db4650907c0423ffff0"
MUTUAL = "cd8239029ac3b0cec3777227607c713bed00c5ae90cc9d832ec19e3d6edff1ac"
SECANTS = "cb3ac290fdaa6d722e648553e6fd56779858442ecc8b2840bbae59845ec17bca"
CLASSES = "89007ebac12c859ba6c2681e2221350787acca44a6a01a3503d8f72265850784"
DESCENT = "66dff9807258b6e54b8a67fc878259bc307d52a6f123ba2f5814dd222c085c5a"
INSIDE = "1fde94cff77e82469b1cea3af7974c4d75ac8539aa80109cc1c4dfc6258f30d1"
SMOOTHCONTENT = "5fc7b946873dde0663fac5e498d5acc8b650245be8c2ad319c8858a23296261b"
FIFTH = "bccd211f69051240c9c2ec0ffadb1d4bd8ef0ca47ca41fda78caefa6be882506"
SEEDS = "19dd0d5be9faf8a5b480b1928a9d1ddcc10b65c2246c1cd1e68689685479a145"
INTEGER = "9b8a9150642076267b8ae8d5b860643ed73a7068626bac27caddebb7f4e0d3a0"
RMODEL = "5f01b2ff503a6a2069324006cb9c9b2dc832b92eb7f14d8f4097bc7a88d3bbda"
POPULAR = "2f86827f0dab892cd86632d5872ffd7af84b8d0b4eda8520a08c43060041a864"
AXISDIV = "04d97eb60a4d977775d2dad83942b390ab22edb7158d1be7e14e3547738890b5"
AXISCOVER = "ca70cc87bd59b07cd9258f36c982c78eaf620335d6f000bcee6c169503edad76"
ENDS = "910f36de397e5e6ce478880ce00c729d481eec33eb0f03766126346a2d310883"
COEFFS = "9f01840cd85afaab4b44c0a2551dacabca4f4b111d3b0d0f5e4cc26fde0b81bb"
SHIFTLAW = "86569f390a8c8e83dfeab60d6e7d9029f136dcaca302d70a49e8ad2eafa997fb"
EXCHANGE = "2f1c9e8ebe1d202dbe6909d96fee5e830576561b2157623756c1063bb4678a2b"
ABSCISSA = "cd814731a1ea90d60ec7a3313e19ccc18747d1a660a249256edf6e3d55035237"
SLOPES = "c9fc42accbf83da4cabb60c540f07ff115fe702e9f29a034c182b95e50459b62"
COLUMNS = "4dcb8dcb3cda456a75ddd7124e68b1e728dbbde3a41f218b0a9ccd8d0542123a"
PROJECTION = "6bef738d541b83dde7cc6c2a92d0aacbaa59bfb2ff73ee8889c7f752ac50369a"
SUMRECT = "b206176ee5981f07951e59867dd261cfb5e59879f1a3a64a527af37878ac8c86"
COMPLETE = "b55ebdd4778eda91d7c0559b75c48a7ff1bbb8db9f58fd6db380f1ae9833d252"
SUMCAPTURE = "7598cd32563957b5d08e4ac978931d92520375ac08ef12deedba2236b5ba33b1"
APRECORDS = "00bcedcc38248d652e419c7928c146916e31569b3cb437229f51992323237ebd"
WIN = "d93a3a3342baa4e6204fae0d0c1c941ff4a2a4f5f96b5682d19ed7523c8250a1"
LAT = "a12979db249b9d787c8f0941fecb1de17a3246adb66c1646f09adc61acb4bf3a"
CHORD = "ef4ff6ea7e5706bade8a9da007c039f32b5feb8a6a2e67d01bea86e423d1c158"
WEIGHTS = "26168478c04aa5a7cdcc03109276420de9a875c5fa823ebb1a841c28c58a1743"
MIXING = "c6322fe3648c6e179479db0cbc1c0c97e2f92c25cddb40ebb13b476d121a7d7c"
NAMES = (
    "GreenSpread.least_ball",
    "GreenSpread.pair_in",
    "GreenSpread.diameter",
    "GreenSpread.outside",
    "GreenSpread.rare_count",
    "GreenSpread.spread",
    "GreenSpread.overlap",
    "GreenSpread.usual_scale",
    "GreenSpread.enough",
    "GreenSpread.local_of_selection",
    "GreenSpread.one_color",
    "GreenSpread.compatible",
    "GreenSpread.persist",
    "GreenSpread.carry",
    "GreenSpread.consistent",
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
    with tempfile.TemporaryDirectory(prefix="green-mixing-") as directory:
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
        patches = Path(__file__).with_name("TriangularPatches.lean").read_bytes()
        if sha256(patches).hexdigest() != PATCHES:
            raise SystemExit("TriangularPatches.lean differs from the checked file")
        print("Verified patches SHA-256", PATCHES, flush=True)
        assert patches.startswith(b"import ArrangementFaces\n")
        combined += patches.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        rows = Path(__file__).with_name("RowTraces.lean").read_bytes()
        if sha256(rows).hexdigest() != ROWS:
            raise SystemExit("RowTraces.lean differs from the checked file")
        print("Verified rows SHA-256", ROWS, flush=True)
        assert rows.startswith(b"import TriangularPatches\n")
        combined += rows.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        dense = Path(__file__).with_name("HighDensity.lean").read_bytes()
        if sha256(dense).hexdigest() != DENSE:
            raise SystemExit("HighDensity.lean differs from the checked file")
        print("Verified dense SHA-256", DENSE, flush=True)
        assert dense.startswith(b"import RowTraces\n")
        combined += dense.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        kinetic = Path(__file__).with_name("OrderChanges.lean").read_bytes()
        if sha256(kinetic).hexdigest() != KINETIC:
            raise SystemExit("OrderChanges.lean differs from the checked file")
        print("Verified kinetic SHA-256", KINETIC, flush=True)
        assert kinetic.startswith(b"import HighDensity\n")
        combined += kinetic.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        routes = Path(__file__).with_name("PivotPaths.lean").read_bytes()
        if sha256(routes).hexdigest() != ROUTES:
            raise SystemExit("PivotPaths.lean differs from the checked file")
        print("Verified routes SHA-256", ROUTES, flush=True)
        assert routes.startswith(b"import OrderChanges\n")
        combined += routes.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        bands = Path(__file__).with_name("SlopeIntervals.lean").read_bytes()
        if sha256(bands).hexdigest() != BANDS:
            raise SystemExit("SlopeIntervals.lean differs from the checked file")
        print("Verified bands SHA-256", BANDS, flush=True)
        assert bands.startswith(b"import PivotPaths\n")
        combined += bands.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        anchors = Path(__file__).with_name("AnchorPairs.lean").read_bytes()
        if sha256(anchors).hexdigest() != ANCHORS:
            raise SystemExit("AnchorPairs.lean differs from the checked file")
        print("Verified anchors SHA-256", ANCHORS, flush=True)
        assert anchors.startswith(b"import SlopeIntervals\n")
        combined += anchors.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        aperture = Path(__file__).with_name("PrivateIntervals.lean").read_bytes()
        if sha256(aperture).hexdigest() != APERTURE:
            raise SystemExit("PrivateIntervals.lean differs from the checked file")
        print("Verified aperture SHA-256", APERTURE, flush=True)
        assert aperture.startswith(b"import AnchorPairs\n")
        combined += aperture.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        mutual = Path(__file__).with_name("MutualDirections.lean").read_bytes()
        if sha256(mutual).hexdigest() != MUTUAL:
            raise SystemExit("MutualDirections.lean differs from the checked file")
        print("Verified mutual SHA-256", MUTUAL, flush=True)
        assert mutual.startswith(b"import PrivateIntervals\n")
        combined += mutual.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        secants = Path(__file__).with_name("MiddleSigns.lean").read_bytes()
        if sha256(secants).hexdigest() != SECANTS:
            raise SystemExit("MiddleSigns.lean differs from the checked file")
        print("Verified secants SHA-256", SECANTS, flush=True)
        assert secants.startswith(b"import MutualDirections\n")
        combined += secants.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        classes = Path(__file__).with_name("PrimeClasses.lean").read_bytes()
        if sha256(classes).hexdigest() != CLASSES:
            raise SystemExit("PrimeClasses.lean differs from the checked file")
        print("Verified classes SHA-256", CLASSES, flush=True)
        assert classes.startswith(b"import MiddleSigns\n")
        combined += classes.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        descent = Path(__file__).with_name("PrimeDescent.lean").read_bytes()
        if sha256(descent).hexdigest() != DESCENT:
            raise SystemExit("PrimeDescent.lean differs from the checked file")
        print("Verified descent SHA-256", DESCENT, flush=True)
        assert descent.startswith(b"import PrimeClasses\n")
        combined += descent.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        inside = Path(__file__).with_name("InsideClasses.lean").read_bytes()
        if sha256(inside).hexdigest() != INSIDE:
            raise SystemExit("InsideClasses.lean differs from the checked file")
        print("Verified inside SHA-256", INSIDE, flush=True)
        assert inside.startswith(b"import PrimeDescent\n")
        combined += inside.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        smoothcontent = Path(__file__).with_name("SmoothDivisor.lean").read_bytes()
        if sha256(smoothcontent).hexdigest() != SMOOTHCONTENT:
            raise SystemExit("SmoothDivisor.lean differs from the checked file")
        print("Verified smoothcontent SHA-256", SMOOTHCONTENT, flush=True)
        assert smoothcontent.startswith(b"import InsideClasses\n")
        combined += smoothcontent.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        fifth = Path(__file__).with_name("FifthRoot.lean").read_bytes()
        if sha256(fifth).hexdigest() != FIFTH:
            raise SystemExit("FifthRoot.lean differs from the checked file")
        print("Verified fifth SHA-256", FIFTH, flush=True)
        assert fifth.startswith(b"import SmoothDivisor\n")
        combined += fifth.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        seeds = Path(__file__).with_name("SeedOrdinates.lean").read_bytes()
        if sha256(seeds).hexdigest() != SEEDS:
            raise SystemExit("SeedOrdinates.lean differs from the checked file")
        print("Verified seeds SHA-256", SEEDS, flush=True)
        assert seeds.startswith(b"import FifthRoot\n")
        combined += seeds.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        integer = Path(__file__).with_name("IntegerTests.lean").read_bytes()
        if sha256(integer).hexdigest() != INTEGER:
            raise SystemExit("IntegerTests.lean differs from the checked file")
        print("Verified integer SHA-256", INTEGER, flush=True)
        assert integer.startswith(b"import SeedOrdinates\n")
        combined += integer.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        rmodel = Path(__file__).with_name("RationalModel.lean").read_bytes()
        if sha256(rmodel).hexdigest() != RMODEL:
            raise SystemExit("RationalModel.lean differs from the checked file")
        print("Verified rmodel SHA-256", RMODEL, flush=True)
        assert rmodel.startswith(b"import IntegerTests\n")
        combined += rmodel.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        popular = Path(__file__).with_name("PopularPrimes.lean").read_bytes()
        if sha256(popular).hexdigest() != POPULAR:
            raise SystemExit("PopularPrimes.lean differs from the checked file")
        print("Verified popular SHA-256", POPULAR, flush=True)
        assert popular.startswith(b"import RationalModel\n")
        combined += popular.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        axisdiv = Path(__file__).with_name("AxisDivisors.lean").read_bytes()
        if sha256(axisdiv).hexdigest() != AXISDIV:
            raise SystemExit("AxisDivisors.lean differs from the checked file")
        print("Verified axisdiv SHA-256", AXISDIV, flush=True)
        assert axisdiv.startswith(b"import PopularPrimes\n")
        combined += axisdiv.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        axiscover = Path(__file__).with_name("AxisCover.lean").read_bytes()
        if sha256(axiscover).hexdigest() != AXISCOVER:
            raise SystemExit("AxisCover.lean differs from the checked file")
        print("Verified axiscover SHA-256", AXISCOVER, flush=True)
        assert axiscover.startswith(b"import AxisDivisors\n")
        combined += axiscover.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        ends = Path(__file__).with_name("AlgebraicEnds.lean").read_bytes()
        if sha256(ends).hexdigest() != ENDS:
            raise SystemExit("AlgebraicEnds.lean differs from the checked file")
        print("Verified ends SHA-256", ENDS, flush=True)
        assert ends.startswith(b"import AxisCover\n")
        combined += ends.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        coeffs = Path(__file__).with_name("SecantCoefficients.lean").read_bytes()
        if sha256(coeffs).hexdigest() != COEFFS:
            raise SystemExit("SecantCoefficients.lean differs from the checked file")
        print("Verified coeffs SHA-256", COEFFS, flush=True)
        assert coeffs.startswith(b"import AlgebraicEnds\n")
        combined += coeffs.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        shiftlaw = Path(__file__).with_name("ShiftLaw.lean").read_bytes()
        if sha256(shiftlaw).hexdigest() != SHIFTLAW:
            raise SystemExit("ShiftLaw.lean differs from the checked file")
        print("Verified shiftlaw SHA-256", SHIFTLAW, flush=True)
        assert shiftlaw.startswith(b"import SecantCoefficients\n")
        combined += shiftlaw.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        exchange = Path(__file__).with_name("PivotExchange.lean").read_bytes()
        if sha256(exchange).hexdigest() != EXCHANGE:
            raise SystemExit("PivotExchange.lean differs from the checked file")
        print("Verified exchange SHA-256", EXCHANGE, flush=True)
        assert exchange.startswith(b"import ShiftLaw\n")
        combined += exchange.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        abscissa = Path(__file__).with_name("AbscissaPairs.lean").read_bytes()
        if sha256(abscissa).hexdigest() != ABSCISSA:
            raise SystemExit("AbscissaPairs.lean differs from the checked file")
        print("Verified abscissa SHA-256", ABSCISSA, flush=True)
        assert abscissa.startswith(b"import PivotExchange\n")
        combined += abscissa.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        slopes = Path(__file__).with_name("SlopeMenu.lean").read_bytes()
        if sha256(slopes).hexdigest() != SLOPES:
            raise SystemExit("SlopeMenu.lean differs from the checked file")
        print("Verified slopes SHA-256", SLOPES, flush=True)
        assert slopes.startswith(b"import AbscissaPairs\n")
        combined += slopes.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        columns = Path(__file__).with_name("IntegerColumns.lean").read_bytes()
        if sha256(columns).hexdigest() != COLUMNS:
            raise SystemExit("IntegerColumns.lean differs from the checked file")
        print("Verified columns SHA-256", COLUMNS, flush=True)
        assert columns.startswith(b"import SlopeMenu\n")
        combined += columns.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        projection = Path(__file__).with_name("ArithmeticProjection.lean").read_bytes()
        if sha256(projection).hexdigest() != PROJECTION:
            raise SystemExit("ArithmeticProjection.lean differs from the checked file")
        print("Verified projection SHA-256", PROJECTION, flush=True)
        assert projection.startswith(b"import IntegerColumns\n")
        combined += projection.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        sumrect = Path(__file__).with_name("SumRectangles.lean").read_bytes()
        if sha256(sumrect).hexdigest() != SUMRECT:
            raise SystemExit("SumRectangles.lean differs from the checked file")
        print("Verified sumrect SHA-256", SUMRECT, flush=True)
        assert sumrect.startswith(b"import ArithmeticProjection\n")
        combined += sumrect.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        complete = Path(__file__).with_name("CompleteGraphs.lean").read_bytes()
        if sha256(complete).hexdigest() != COMPLETE:
            raise SystemExit("CompleteGraphs.lean differs from the checked file")
        print("Verified complete SHA-256", COMPLETE, flush=True)
        assert complete.startswith(b"import SumRectangles\n")
        combined += complete.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        sumcapture = Path(__file__).with_name("SumCapture.lean").read_bytes()
        if sha256(sumcapture).hexdigest() != SUMCAPTURE:
            raise SystemExit("SumCapture.lean differs from the checked file")
        print("Verified sumcapture SHA-256", SUMCAPTURE, flush=True)
        assert sumcapture.startswith(b"import CompleteGraphs\n")
        combined += sumcapture.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        aprecords = Path(__file__).with_name("ProgressionRecords.lean").read_bytes()
        if sha256(aprecords).hexdigest() != APRECORDS:
            raise SystemExit("ProgressionRecords.lean differs from the checked file")
        print("Verified aprecords SHA-256", APRECORDS, flush=True)
        assert aprecords.startswith(b"import SumCapture\n")
        combined += aprecords.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        win = Path(__file__).with_name("LocalWindows.lean").read_bytes()
        if sha256(win).hexdigest() != WIN:
            raise SystemExit("LocalWindows.lean differs from the checked file")
        print("Verified win SHA-256", WIN, flush=True)
        assert win.startswith(b"import ProgressionRecords\n")
        combined += win.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        lat = Path(__file__).with_name("RankLattice.lean").read_bytes()
        if sha256(lat).hexdigest() != LAT:
            raise SystemExit("RankLattice.lean differs from the checked file")
        print("Verified lat SHA-256", LAT, flush=True)
        assert lat.startswith(b"import LocalWindows\n")
        combined += lat.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        chord = Path(__file__).with_name("LiftedChords.lean").read_bytes()
        if sha256(chord).hexdigest() != CHORD:
            raise SystemExit("LiftedChords.lean differs from the checked file")
        print("Verified chord SHA-256", CHORD, flush=True)
        assert chord.startswith(b"import RankLattice\n")
        combined += chord.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        weights = Path(__file__).with_name("WeightedRelations.lean").read_bytes()
        if sha256(weights).hexdigest() != WEIGHTS:
            raise SystemExit("WeightedRelations.lean differs from the checked file")
        print("Verified weights SHA-256", WEIGHTS, flush=True)
        assert weights.startswith(b"import LiftedChords\n")
        combined += weights.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
        mixing = Path(__file__).with_name("WindowMixing.lean").read_bytes()
        if sha256(mixing).hexdigest() != MIXING:
            raise SystemExit("WindowMixing.lean differs from the checked file")
        print("Verified mixing SHA-256", MIXING, flush=True)
        assert mixing.startswith(b"import WeightedRelations\n")
        combined += mixing.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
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
