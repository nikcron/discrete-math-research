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
NAMES = (
    "GreenGrowth.chain",
    "GreenGrowth.chain_gap",
    "GreenGrowth.moment",
    "GreenGrowth.spans.rev",
    "GreenGrowth.restrict_time",
    "GreenGrowth.history",
    "GreenGrowth.owner_stable",
    "GreenGrowth.same_key",
    "GreenGrowth.key_iff",
    "GreenGrowth.same_hits",
    "GreenGrowth.includes_gap",
    "GreenGrowth.nested_same",
    "GreenGrowth.separated_time",
    "GreenGrowth.starts_inside",
    "GreenGrowth.Layout.active_mono",
    "GreenGrowth.Layout.anchor_clear",
    "GreenGrowth.Layout.gap",
    "GreenGrowth.Layout.label_mem",
    "GreenGrowth.Layout.same_label",
    "GreenGrowth.Layout.zone_eq",
    "GreenGrowth.Layout.in_local",
    "GreenGrowth.Layout.local_eq",
    "GreenGrowth.Layout.at_time",
    "GreenGrowth.Layout.left_unique",
    "GreenGrowth.Layout.stop_time",
    "GreenGrowth.Layout.straddles",
    "GreenGrowth.Layout.mark_start",
    "GreenGrowth.Layout.count_boundary",
    "GreenGrowth.Layout.count_split_in_label",
    "GreenGrowth.Layout.count_split",
    "GreenGrowth.membership_sum",
    "GreenGrowth.double_membership",
    "GreenGrowth.overlaps",
    "GreenGrowth.sum_large",
    "GreenGrowth.zeros_order",
    "GreenGrowth.nine",
    "GreenGrowth.trace_sum",
    "GreenGrowth.charge_traces",
    "GreenGrowth.support_self",
    "GreenGrowth.marks_le",
    "GreenGrowth.marks_mono",
    "GreenGrowth.Layout.in_table",
    "GreenGrowth.Layout.local_sub",
    "GreenGrowth.Layout.Realized.local_small",
    "GreenGrowth.Layout.Realized.count",
    "GreenGrowth.Layout.Realized.local_count",
    "GreenGrowth.Layout.points_eq",
    "GreenGrowth.Layout.contact",
    "GreenGrowth.Layout.split_cost",
    "GreenGrowth.Layout.weak_cost",
    "GreenGrowth.Layout.monotone_cubic",
    "GreenGrowth.Layout.transition",
    "GreenGrowth.Layout.top_count",
    "GreenGrowth.Below.mono",
    "GreenGrowth.Below.add",
    "GreenGrowth.Below.fixed",
    "GreenGrowth.Below.reduce",
    "GreenGrowth.sub_averages",
    "GreenGrowth.Below.nested",
    "GreenGrowth.Below.exchange",
    "GreenGrowth.Below.taper",
    "GreenGrowth.Below.scale",
    "GreenGrowth.Below.split",
    "GreenGrowth.Below.reverse",
    "GreenGrowth.Layout.tail_event",
    "GreenGrowth.Layout.excess_mean",
    "GreenGrowth.Layout.excess_weaker",
    "GreenGrowth.size_mul",
    "GreenGrowth.rate",
    "GreenGrowth.next_cost",
    "GreenGrowth.trace_cost",
    "GreenGrowth.error_cost",
    "GreenGrowth.count_bound",
    "GreenGrowth.nesting",
    "GreenGrowth.Layout.scaled_transfer",
    "GreenGrowth.Layout.start_estimate",
    "GreenGrowth.Layout.lift_estimate",
    "GreenGrowth.Layout.mean_bound",
    "GreenGrowth.Layout.cover_zone",
    "GreenGrowth.Layout.realized",
    "GreenGrowth.plane_realized",
    "GreenGrowth.cutoff_bound",
    "GreenGrowth.cutoff_split",
    "GreenGrowth.cutoff_cost",
    "GreenGrowth.cutoff_counts",
    "GreenGrowth.Layout.first_transfer",
    "GreenGrowth.Layout.square_mean",
    "GreenGrowth.Layout.half_small",
    "GreenGrowth.Layout.scaled_upper",
    "GreenGrowth.Layout.rich_in_small",
    "GreenGrowth.Layout.rem_split",
    "GreenGrowth.Layout.large_remainder",
    "GreenGrowth.Layout.large_label",
    "GreenGrowth.Layout.remain_active",
    "GreenGrowth.Layout.remain_avoids",
    "GreenGrowth.Layout.sparse_chart",
    "GreenGrowth.smaller_table",
    "GreenGrowth.chart_estimates",
    "GreenGrowth.sparse_no_witness",
    "GreenGrowth.localize",
    "GreenGrowth.interval_of_square",
    "GreenGrowth.crossing_of_interval",
    "GreenGrowth.green_of_interval",
    "GreenGrowth.linear_of_green",
    "GreenGrowth.witness_of_count",
    "GreenGrowth.square_of_linear",
    "GreenGrowth.interval_equivalent",
    "GreenGrowth.square_equivalent",
    "GreenGrowth.linear_equivalent",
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
    with tempfile.TemporaryDirectory(prefix="green-growth-") as directory:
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
