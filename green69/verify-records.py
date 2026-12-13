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
NAMES = (
    "GreenRecords.along_double",
    "GreenRecords.three_roots",
    "GreenRecords.two_zeros",
    "GreenRecords.conic_value",
    "GreenRecords.pencil_zero",
    "GreenRecords.shared_conic",
    "GreenRecords.retained",
    "GreenRecords.conic_rows",
    "GreenRecords.push_comm",
    "GreenRecords.pin_test",
    "GreenRecords.price_mono",
    "GreenRecords.start_mono",
    "GreenRecords.pinned_cut",
    "GreenRecords.pinned_pivots",
    "GreenRecords.pinned_no_pair",
    "GreenRecords.pinned_frame",
    "GreenRecords.free_endpoint",
    "GreenRecords.descend_three",
    "GreenRecords.inverse_three",
    "GreenRecords.three_of_match",
    "GreenRecords.three_of_corner",
    "GreenRecords.pass_three",
    "GreenRecords.select_three",
    "GreenRecords.escape_three",
    "GreenRecords.cover_triples",
    "GreenRecords.hit_cost",
    "GreenRecords.FullCover.count",
    "GreenRecords.count_full",
    "GreenRecords.full_drawn",
    "GreenRecords.full_regular",
    "GreenRecords.first_free",
    "GreenRecords.free_collect",
    "GreenRecords.sparse_hits",
    "GreenRecords.rich_of_failure",
    "GreenRecords.cubes_capture",
    "GreenRecords.full_capture",
    "GreenRecords.full_transfer",
    "GreenRecords.richOn.sub",
    "GreenRecords.richOn.unspin",
    "GreenRecords.economical_active",
    "GreenRecords.two_active",
    "GreenRecords.scale_core",
    "GreenRecords.active_cost",
    "GreenRecords.controlled_cost",
    "GreenRecords.one_active",
    "GreenRecords.euclid_inj",
    "GreenRecords.bezout",
    "GreenRecords.line_cost",
    "GreenRecords.conic_channel",
    "GreenRecords.conic_cost",
    "GreenRecords.degree_pos",
    "GreenRecords.product_cost",
    "GreenRecords.true_of_rich",
    "GreenRecords.richOn.exact_degree",
    "GreenRecords.full_incident",
    "GreenRecords.hit_intersection",
    "GreenRecords.factor_capture",
    "GreenRecords.factor_removal",
    "GreenRecords.hit_dvd",
    "GreenRecords.crosses_few",
    "GreenRecords.triples.sub",
    "GreenRecords.triples.of_table",
    "GreenRecords.triples.leg",
    "GreenRecords.triples.lines",
    "GreenRecords.select_latin",
    "GreenRecords.triples.extract",
    "GreenRecords.incident_of_sub",
    "GreenRecords.extraction_pos",
    "GreenRecords.selected_capture",
    "GreenRecords.selected_removal",
    "GreenRecords.few_exits",
    "GreenRecords.residue_support",
    "GreenRecords.pieces_insert",
    "GreenRecords.residual_bound",
    "GreenRecords.internal_eq",
    "GreenRecords.contact_at",
    "GreenRecords.residue_cost",
    "GreenRecords.greedy_step",
    "GreenRecords.triples.support",
    "GreenRecords.triples.bound",
    "GreenRecords.decompose",
    "GreenRecords.controlled_decomposition",
    "GreenRecords.full_from_green",
    "GreenRecords.decomposition_from_green",
    "GreenRecords.part_size",
    "GreenRecords.crossing_from_decomposition",
    "GreenRecords.decomposition_equivalent",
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
    with tempfile.TemporaryDirectory(prefix="green-records-") as directory:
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
