"""Reproduce the integer gap arithmetic, its axiom audit and the kernel replay."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess as sp
import sys
import tempfile

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "5cbe5f2c3dab712f30690d7e625ac392399a6ce8173cb6062ab387ad9e40769a"
HERE = Path(__file__).resolve().parent
CHECKS = (
    'exists_shift',
    'shift_le',
    'shift_valid',
    'shift_min',
    'rule',
    'shift_sharp',
    'Near.pos',
    'Near.one',
    'Near.bounds',
    'Near.identity',
    'Near.bound',
    'target_ok',
    'target_bounds',
    'before_target',
    'count_expansion',
    'target_count',
    'Near.margin_pos',
    'Near.slack',
    'growth',
    'small_factor',
    'square_error',
    'Profile.facts',
    "Profile.close'",
    'Profile.second_change',
    'Profile.correction',
    'Profile.expansion',
    'Profile.basic',
    'Profile.ordinary',
    'Profile.first_dev',
    'Profile.second_dev',
    'Profile.both_dev',
    'Profile.discrepancy',
    'Profile.discrepancy_le',
    'Profile.common_small',
    'Profile.cost_small',
    'Profile.discrepancy_pos',
    'full_below',
    'Profile.close_below',
    'gap_law',
    'lattice_step',
    'lattice_law',
    'rational_law',
    'Proportional.interval',
    'Proportional.bounds',
    'Proportional.height',
    'Proportional.near_half',
    'unbounded_den',
    'residue_lift',
    'translated_grid',
    'one_sided',
    'earlier_count',
    'frequent_earlier',
    'first_tail',
    'last_tail',
    'middle_tail',
    'all_masses',
    'mean_tail',
)

def replay(fc):
    fc = Path(fc).resolve()
    if sp.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip() != PIN:
        raise SystemExit("Incorrect Formal Conjectures revision")
    src = (HERE / 'GapLaw.lean').read_bytes()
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
        print("GapLaw.lean SHA256", SHA)
        run("lean", "--version")
        (tmp/"GapLaw.lean").write_bytes(src)
        run("lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-o", "GapLaw.olean", "GapLaw.lean")
        (tmp/"Audit.lean").write_text("import GapLaw\n/-! # Axiom audit -/\n"+
            "".join("#print axioms _root_.GreenGap."+s+"\n" for s in CHECKS)+
            "".join("#print GreenGap."+s+"\n" for s in (
                "oneWay","allowed","shift","Near","addend","threshold","base","target",
                "Profile","internalBound","remainderBound","Proportional","nineNumer",
                "weight","otherNumer","tailNumer"))+
            "".join("#check GreenGap."+s+"\n" for s in (
                "target_ok","target_count","shift_le","shift_sharp","full_below","gap_law",
                "rational_law","Proportional.height","Proportional.near_half","frequent_earlier",
                "first_tail","middle_tail","last_tail","all_masses","mean_tail")))
        log = run("lean", "Audit.lean")
        for name in CHECKS:
            match = re.search(r"^'GreenGap\."+re.escape(name)+
                              r"' depends on axioms: \[([^\]]*)\]$", log, flags=re.MULTILINE)
            if "'GreenGap."+name+"' does not depend on any axioms" in log.splitlines():
                continue
            if not match or set(s.strip() for s in match[1].split(',')) - {'propext','Classical.choice','Quot.sound'}:
                raise SystemExit("Axiom audit did not pass for "+name)
        print("Checked",len(CHECKS),"declarations")
        run("leanchecker", "-v", "GapLaw")
        print("Kernel replay passed")

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I verify-law.py FORMAL_CONJECTURES_CHECKOUT")
    replay(sys.argv[1])
