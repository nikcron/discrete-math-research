"""Reproduce the 69-point example, its axiom audit and the kernel replay."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess as sp
import sys
import tempfile

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "b04db12c2096dc98ffb35815bafde3df96b9bf878ac4416f4e8bd3d7021ea8eb"
HERE = Path(__file__).resolve().parent
CHECKS = (
    "Height.gap", "number_bounds", "Est.eq_zero", "exact_seeds",
    "basis_valid", "det_valid", "curve_valid", "exact_location",
    "exact_curve", "exact_rows", "exact_total", "diagram_of_test",
    "row_facts", "Diagram.at_most_three", "Diagram.rich_total",
    "cubic_rigidity", "Diagram.trace_count", "Diagram.trace_maximal",
    "sixty_nine", "finite_loss",
)

def replay(fc):
    fc = Path(fc).resolve()
    if sp.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip() != PIN:
        raise SystemExit("Incorrect Formal Conjectures revision")
    src = (HERE / 'SixtyNine.lean').read_bytes()
    if sha256(src).hexdigest() != SHA:
        raise SystemExit("Source digest mismatch")
    prefix = Path(sp.check_output(["lean", "--print-prefix"], cwd=fc, text=True).strip())
    libs = [fc/'.lake/build/lib/lean', *sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    if not (libs[0]/'FormalConjectures/GreensOpenProblems/69.olean').exists():
        raise SystemExit("Build FormalConjectures.GreensOpenProblems.«69» first")
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        env = dict(PATH=str(prefix/'bin')+os.pathsep+os.defpath, LANG="C.UTF-8",
                   LEAN_PATH=os.pathsep.join(map(str, [tmp, *libs])), LEAN_NUM_THREADS="2")
        def run(*cmd):
            res = sp.run(cmd, check=False, cwd=tmp, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
            print(res.stdout, end="", flush=True)
            res.check_returncode()
            return res.stdout
        print("Formal Conjectures", PIN)
        print("SixtyNine.lean SHA256", SHA)
        run("lean", "--version")
        (tmp/"SixtyNine.lean").write_bytes(src)
        run("lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-o", "SixtyNine.olean", "SixtyNine.lean")
        (tmp/"Audit.lean").write_text("import SixtyNine\n/-! # Axiom audit -/\n"+
            "".join("#print axioms _root_.Orchard69."+s+"\n" for s in CHECKS)+
            "#check Orchard69.sixty_nine\n#check Orchard69.finite_loss\n")
        log = run("lean", "Audit.lean")
        for name in CHECKS:
            match = re.search(r"^'Orchard69\."+re.escape(name)+
                              r"' depends on axioms: \[([^\]]*)\]$", log, flags=re.MULTILINE)
            if "'Orchard69."+name+"' does not depend on any axioms" in log.splitlines():
                continue
            if not match or set(s.strip() for s in match[1].split(',')) - {'propext','Classical.choice','Quot.sound'}:
                raise SystemExit("Axiom audit did not pass for "+name)
        print("Checked",len(CHECKS),"declarations")
        run("leanchecker", "-v", "SixtyNine")
        print("Kernel replay passed")

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I verify-example.py FORMAL_CONJECTURES_CHECKOUT")
    replay(sys.argv[1])
