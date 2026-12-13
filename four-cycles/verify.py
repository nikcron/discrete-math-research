"""Re-run the local theorem and axiom checks in a built formal-conjectures checkout."""
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import tempfile
import sys
import re

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "3c4aa20ee3630e6a1f45c42db5c5f70b38270335816f7ee9fcbb15549b350153"
NAMES = (
    "CriticalDegrees.uniform", "Merger.linear", "Merger.power_bound",
    "Defect.graph_sublinear", "Narrow.bounded", "Narrow.rows",
    "CycleTrace.matrix_trace_bound", "ResidualPacking.regular",
    "Matched.pairing", "BinaryOrders.sign_trace", "BinaryOrders.regular_trace",
    "BinaryOrders.no_flat", "BinaryOrders.no_two_routes", "BinaryOrders.sufficient",
    "BinaryOrders.obstruction", "BinaryOrders.exact_result",
    "Erdos60Witness.no_sqrt", "OMA.disproof",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check():
    if len(sys.argv) != 2:
        raise SystemExit("Pass the path to the built formal-conjectures checkout")
    root = Path(sys.argv[1]).resolve(strict=True)
    head = sp.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if head != PIN:
        raise SystemExit(f"Expected formal-conjectures at {PIN}, found {head}")
    data = Path(__file__).with_name("BinaryOrders.lean").read_bytes()
    if sha256(data).hexdigest() != SHA:
        raise SystemExit("BinaryOrders.lean differs from the checked file")
    print("Verified source SHA-256", SHA, flush=True)
    with tempfile.TemporaryDirectory(prefix="binary-orders-") as directory:
        test = Path(directory) / "Audit.lean"
        test.write_bytes(data + b"\n" + "".join(f"#print axioms {n}\n" for n in NAMES).encode())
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
