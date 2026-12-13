"""Re-run the local theorem and axiom checks in a built formal-conjectures checkout."""
from hashlib import sha256
from pathlib import Path
import subprocess as sp
import tempfile
import sys
import re

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "9c83720bc28ed0fcb932afd52ab50febbbc3cbc1506fabd48e784faf5fa21287"
NAMES = (
    'GreenRatios.energy_ge',
    'GreenRatios.energy_slope',
    'GreenRatios.total_mass',
    'GreenRatios.center_mass',
    'GreenRatios.joint_fiber',
    'GreenRatios.label_budget',
    'GreenRatios.rectangles',
    'GreenRatios.bound_excess',
    'GreenRatios.divide_bound',
    'GreenRatios.fourth_bound',
    'GreenRatios.local_fourth',
    'GreenRatios.local_lists',
    'GreenRatios.bounded_growth',
    'GreenRatios.multiples',
    'GreenRatios.pack_tube',
    'GreenRatios.small_difference_cap',
    'GreenRatios.popular_edges',
    'GreenRatios.pick_pivot',
    'GreenRatios.subset_difference',
    'GreenRatios.sparse_energy',
    'GreenRatios.sparse_moment',
    'GreenRatios.sparse_lists',
    'GreenRatios.many_avoid',
    'GreenRatios.diffuse_pairs',
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check():
    if len(sys.argv) != 2:
        raise SystemExit("Pass the path to the built formal-conjectures checkout")
    root = Path(sys.argv[1]).resolve(strict=True)
    head = sp.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if head != PIN:
        raise SystemExit(f"Expected formal-conjectures at {PIN}, found {head}")
    data = Path(__file__).with_name("Sparsity.lean").read_bytes()
    if sha256(data).hexdigest() != SHA:
        raise SystemExit("Sparsity.lean differs from the checked file")
    print("Verified source SHA-256", SHA, flush=True)
    with tempfile.TemporaryDirectory(prefix="green-ratios-") as directory:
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
