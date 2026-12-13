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
NAMES = (
    "GreenBlocks.down_small",
    "GreenBlocks.heightAt_deriv",
    "GreenBlocks.reverse_signs",
    "GreenBlocks.vertical_constant",
    "GreenBlocks.root_order",
    "GreenBlocks.breakpoints",
    "GreenBlocks.strict_cover",
    "GreenBlocks.curve_partitions",
    "GreenBlocks.two_curves",
    "GreenBlocks.table_pairs",
    "GreenBlocks.paired_cubic",
    "GreenBlocks.one_scale",
    "GreenBlocks.one_partition",
    "GreenBlocks.common_neighbor",
    "GreenBlocks.anchored",
    "GreenBlocks.move_tables",
    "GreenBlocks.moves_cubic",
    "GreenBlocks.disjoint_return",
    "GreenBlocks.partners.add",
    "GreenBlocks.partners.full",
    "GreenBlocks.next_planar",
    "GreenBlocks.next_separate",
    "GreenBlocks.fresh_move",
    "GreenBlocks.iterate_moves",
    "GreenBlocks.packed_cubic",
    "GreenBlocks.quiet_alternative",
    "GreenBlocks.clean",
    "GreenBlocks.obtain_table",
    "GreenBlocks.of_quiet",
    "GreenBlocks.quiet_equivalent",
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
    with tempfile.TemporaryDirectory(prefix="green-returns-") as directory:
        test = Path(directory) / "Audit.lean"
        layers = Path(__file__).with_name("Layers.lean").read_bytes()
        if sha256(layers).hexdigest() != BASE:
            raise SystemExit("The Layers.lean prerequisite has changed")
        print("Verified prerequisite SHA-256", BASE, flush=True)
        assert data.startswith(b"import Layers\n")
        combined = layers + data.split(b"\n", 1)[1].replace(b"/-!", b"/-", 1)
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
