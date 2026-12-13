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
NAMES = (
    "GreenSweep.same.convex",
    "GreenSweep.same_of_serial",
    "GreenSweep.either_owns",
    "GreenSweep.read_code",
    "GreenSweep.conflicts.fresh",
    "GreenSweep.sideCode_inj",
    "GreenSweep.four_deletions",
    "GreenSweep.hit_one",
    "GreenSweep.trouble_bound",
    "GreenSweep.increment_sum",
    "GreenSweep.expected",
    "GreenSweep.half",
    "GreenSweep.retain",
    "GreenSweep.cutting",
    "GreenSweep.cutting_ties",
    "GreenSweep.general_view",
    "GreenSweep.row_small",
    "GreenSweep.in_row",
    "GreenSweep.dual_cut",
    "GreenSweep.many_cells",
    "GreenSweep.pruned_cell",
    "GreenSweep.pack",
    "GreenSweep.Pack.lower",
    "GreenSweep.Pack.frequency",
    "GreenSweep.incident_fourth",
    "GreenSweep.Chart.moment",
    "GreenSweep.Pack.moment",
    "GreenSweep.Pack.many_cycles",
    "GreenSweep.between_strict",
    "GreenSweep.crosses_middle",
    "GreenSweep.no_switch",
    "GreenSweep.split_by_walls",
    "GreenSweep.have_guard",
    "GreenSweep.guard_cell",
    "GreenSweep.surround_cells",
    "GreenSweep.pack_with_walls",
    "GreenSweep.large_blocks",
    "GreenSweep.choose_groups",
    "GreenSweep.Collection.select",
    "GreenSweep.popular",
    "GreenSweep.clustered.popular_block",
    "GreenSweep.clustered.rectangles",
    "GreenSweep.trace_rank",
    "GreenSweep.trace_bound",
    "GreenSweep.copy_growth",
    "GreenSweep.through_bound",
    "GreenSweep.class_cost",
    "GreenSweep.class_curve",
    "GreenSweep.popularity",
    "GreenSweep.force_class",
    "GreenSweep.rich_class",
    "GreenSweep.long_piece",
    "GreenSweep.class_collection",
    "GreenSweep.curve_groups",
    "GreenSweep.Pack.select_pairs",
    "GreenSweep.pairs_force",
    "GreenSweep.Pack.end_count",
    "GreenSweep.from_green",
    "GreenSweep.four_of_clusters",
    "GreenSweep.clusters_of_pairs",
    "GreenSweep.pairs_of_green",
    "GreenSweep.clusters_equivalent",
    "GreenSweep.pairs_equivalent",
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
    with tempfile.TemporaryDirectory(prefix="green-sweep-") as directory:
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
