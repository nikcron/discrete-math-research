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
NAMES = (
    "GreenGrid.value_cont",
    "GreenGrid.last_root",
    "GreenGrid.no_opposite",
    "GreenGrid.cell_exit",
    "GreenGrid.low_dvd",
    "GreenGrid.critical_count",
    "GreenGrid.along_bound",
    "GreenGrid.no_ray",
    "GreenGrid.down_ne",
    "GreenGrid.vertical_bound",
    "GreenGrid.horizontal_bound",
    "GreenGrid.move_degree",
    "GreenGrid.move_eval",
    "GreenGrid.shift_bound",
    "GreenGrid.pair_bound",
    "GreenGrid.two_bins",
    "GreenGrid.overlaps",
    "GreenGrid.count_cells",
    "GreenGrid.pt_inj",
    "GreenGrid.cell_pt",
    "GreenGrid.cell_size",
    "GreenGrid.grid_interval",
    "GreenGrid.in_cell",
    "GreenGrid.signs_count",
    "GreenGrid.same_interval",
    "GreenGrid.displacement",
    "GreenGrid.extra_pairs",
    "GreenGrid.arc_count",
    "GreenGrid.zero_product",
    "GreenGrid.grid_degree",
    "GreenGrid.curve_count",
    "GreenGrid.switch_twice",
    "GreenGrid.slice_bound",
    "GreenGrid.change_twice",
    "GreenGrid.pair_average",
    "GreenGrid.single_collision",
    "GreenGrid.collision_bound",
    "GreenGrid.seen_mem",
    "GreenGrid.reversed_pair",
    "GreenGrid.unique_color",
    "GreenGrid.seen_bound",
    "GreenGrid.all_seen",
    "GreenGrid.sum_seen",
    "GreenGrid.seen_outside",
    "GreenGrid.plain_sample",
    "GreenGrid.sampling",
    "GreenGrid.defective_sub",
    "GreenGrid.cut_row",
    "GreenGrid.must_zero",
    "GreenGrid.redundant_bound",
    "GreenGrid.singular_bound",
    "GreenGrid.gridMon_apply_zero",
    "GreenGrid.gridMon_apply_one",
    "GreenGrid.gridMon_injective",
    "GreenGrid.combo_ne",
    "GreenGrid.combo_degree",
    "GreenGrid.combo_eval",
    "GreenGrid.row_thin",
    "GreenGrid.det_size",
    "GreenGrid.factor_bound",
    "GreenGrid.exponent",
    "GreenGrid.determinant_colors",
    "GreenGrid.eval_nonsingular",
    "GreenGrid.eval_small",
    "GreenGrid.residue_dvd",
    "GreenGrid.colors_bound",
    "GreenGrid.tags.respects",
    "GreenGrid.column_size",
    "GreenGrid.same_residue",
    "GreenGrid.residue_size",
    "GreenGrid.near_count",
    "GreenGrid.assigned",
    "GreenGrid.prime_pairs",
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
    with tempfile.TemporaryDirectory(prefix="green-grid-") as directory:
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
