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
NAMES = (
    "GreenChanges.dual_dense",
    "GreenChanges.sparse_dual",
    "GreenChanges.moved",
    "GreenChanges.wedge_sub_left",
    "GreenChanges.normalized",
    "GreenChanges.left_cross",
    "GreenChanges.right_cross",
    "GreenChanges.along_normal",
    "GreenChanges.normal_sym",
    "GreenChanges.reversed",
    "GreenChanges.frame_det",
    "GreenChanges.dual_frame",
    "GreenChanges.carrier_weights",
    "GreenChanges.good_origin",
    "GreenChanges.atLine_eq",
    "GreenChanges.cell_ratio",
    "GreenChanges.translated",
    "GreenChanges.axis_coupled",
    "GreenChanges.tab_maps",
    "GreenChanges.axis_sparse",
    "GreenChanges.room_row",
    "GreenChanges.room_rows",
    "GreenChanges.room_ratio",
    "GreenChanges.room_sparse",
    "GreenChanges.room_endpoint",
    "GreenChanges.five",
    "GreenChanges.common_three",
    "GreenChanges.bad_sparse",
    "GreenChanges.seven",
    "GreenChanges.Copy.allow",
    "GreenChanges.Copy.count",
    "GreenChanges.Copy.line_count",
    "GreenChanges.sites_count",
    "GreenChanges.sites_cap",
    "GreenChanges.copy_tables",
    "GreenChanges.copy_bound",
    "GreenChanges.held_contact",
    "GreenChanges.contact",
    "GreenChanges.seven_cubic",
    "GreenChanges.matching",
    "GreenChanges.line_list",
    "GreenChanges.named_copy",
    "GreenChanges.universal_lines",
    "GreenChanges.count_crossings",
    "GreenChanges.equal_lines",
    "GreenChanges.bounded_star",
    "GreenChanges.crossing_bound",
    "GreenChanges.universal_points",
    "GreenChanges.finite_barrier",
    "GreenChanges.many_pivots",
    "GreenChanges.ten",
    "GreenChanges.trace_threshold",
    "GreenChanges.small_catalogue",
    "GreenChanges.barrier.controls",
    "GreenChanges.finite_control",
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
    with tempfile.TemporaryDirectory(prefix="green-changes-") as directory:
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
        test.write_bytes(combined + b"\n" + "".join(f"#print axioms {n}\n" for n in NAMES).encode())
        proc = sp.run(["lake", "env", "lean", "-DautoImplicit=false",
                       "-DrelaxedAutoImplicit=false", str(test)],
                      cwd=root, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    print(proc.stdout, end="")
    proc.check_returncode()
    for name in NAMES:
        entry = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", proc.stdout)
        if entry is None:
            raise SystemExit(f"Missing audit line for {name}")
        unexpected = set(entry.group(1).split(", ")) - ALLOWED
        if unexpected:
            raise SystemExit(f"Unexpected axioms for {name}: {unexpected}")
    print(f"Checked {len(NAMES)} declarations")

if __name__ == "__main__":
    check()
