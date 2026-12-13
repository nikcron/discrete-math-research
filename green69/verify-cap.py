"""Reproduce the cap-three arithmetic, its axiom audit and the kernel replay."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess as sp
import sys
import tempfile

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "9d5026ad138d69453019bd2f34240355fe956849b466adba8fe3b4c6dd0d1b0b"
HERE = Path(__file__).resolve().parent
CHECKS = (
    'identity_one',
    'identity_two',
    'Edits.few_edits',
    'Edits.positive',
    'Edits.comparable',
    'Edits.ratio',
    'Edits.large_q',
    'Edits.paid',
    'Edits.surplus',
    'Edits.no_extra',
    'Edits.no_holes',
    'Edits.many_shared',
    'last_cases',
    'diagonal',
    'second_center',
    'only_center',
    'aligned_center',
    'tangent_scale',
    'tangent_unique',
    'tangent_expands',
    'ninth',
    'nine_order',
    'entire_nine',
    'opposite',
    'Labels.exclude',
    'cap_three_lower',
)

def replay(fc):
    fc = Path(fc).resolve()
    if sp.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip() != PIN:
        raise SystemExit("Incorrect Formal Conjectures revision")
    src = (HERE / 'CapThree.lean').read_bytes()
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
        print("CapThree.lean SHA256", SHA)
        run("lean", "--version")
        (tmp/"CapThree.lean").write_bytes(src)
        run("lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-o", "CapThree.olean", "CapThree.lean")
        (tmp/"Audit.lean").write_text("import CapThree\n/-! # Axiom audit -/\n"+
            "".join("#print axioms _root_.GreenThree."+s+"\n" for s in CHECKS)+
            "".join("#print GreenThree."+s+"\n" for s in (
                "need","room","Edits","catalogue","Budgets","compatible","Labels"))+
            "".join("#check GreenThree."+s+"\n" for s in (
                "Edits.large_q","Edits.no_holes","Edits.no_extra","Edits.many_shared",
                "last_cases","diagonal","only_center","aligned_center","tangent_expands",
                "tangent_unique","ninth","entire_nine","opposite","cap_three_lower")))
        log = run("lean", "Audit.lean")
        for name in CHECKS:
            match = re.search(r"^'GreenThree\."+re.escape(name)+
                              r"' depends on axioms: \[([^\]]*)\]$", log, flags=re.MULTILINE)
            if "'GreenThree."+name+"' does not depend on any axioms" in log.splitlines():
                continue
            if not match or set(s.strip() for s in match[1].split(',')) - {'propext','Classical.choice','Quot.sound'}:
                raise SystemExit("Axiom audit did not pass for "+name)
        print("Checked",len(CHECKS),"declarations")
        run("leanchecker", "-v", "CapThree")
        print("Kernel replay passed")

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I verify-cap.py FORMAL_CONJECTURES_CHECKOUT")
    replay(sys.argv[1])
