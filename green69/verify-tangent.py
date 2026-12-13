"""Reproduce the finite classification, its axiom audit and the kernel replay."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess as sp
import sys
import tempfile

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "e05b29b9cc18cd95b32f652304829ea1e28734e6c4df3dee48712f88f40aee2d"
HERE = Path(__file__).resolve().parent
CHECKS = (
    'classified.orders',
    'recorded.recover',
    'grid_rows',
    'found.thirteen',
    'recorded.trim',
    'Side.relabel',
    'Bad.relabel',
    'mem_ord',
    'Rules.mirror',
    'pairs36',
    'lines3',
    'arrows9',
    'arrow_marked',
    'sorted_marked',
    'alternatives',
    'six',
    'eval_add',
    'eval_sub',
    'eval_scale',
    'eval_unit',
    'eval_triple',
    'eval_minus',
    'source_zero',
    'combination',
    'proved',
    'triple_proved',
    'collision',
    'Holds.appendLine',
    'eval_multiple',
    'period_sound',
    'four_impossible',
    'use_imports',
    'use_grid',
    'use_labels',
    'inc_mem',
    'reject_side',
    'tree_sound',
    'verified',
    'small_system',
    'exactCert0',
    'exactCert1',
    'exactCert2',
    'exactCert3',
    'exactCert4',
    'exactCert5',
    'exactCert6',
    'exactCert7',
    'exactCert8',
    'exactCert9',
    'exactCert10',
    'next_sound',
    'nothing_more',
    'grow',
    'stage',
    'start',
    'arithmetic_of_empty',
    'step0',
    'step1',
    'step2',
    'step3',
    'step4',
    'step5',
    'step6',
    'step7',
    'step8',
    'step9',
    'step10',
    'step11',
    'step12',
    'step13',
    'step14',
    'step15',
    'step16',
    'step17',
    'step18',
    'step19',
    'step20',
    'step21',
    'step22',
    'nine_orders',
    'expand4',
    'detL',
    'detR',
    'not_both',
    'left_of_tangents',
    'right_of_tangents',
    'real_grid',
    'full_pattern',
    'tangent_pattern',
    'tangent_orders',
    'det10',
    'det13',
    'unique13',
    'scale_unique',
    'scale10',
    'scale13',
    'Realizes.recover',
    'witnessed13.shape',
    'grid13_only',
    'axis13_facts',
    'force_axis',
    'axis_triple',
    'detOther10',
    'unique11',
    'unique10',
    'scaleTenSquare',
    'scaleElevenSquare',
    'scaleMirrorLeft',
    'scaleMirrorRight',
    'found.mirror',
    'found.square',
    'found.geometry',
    'full_geometry',
    'nine_labels',
)

def replay(fc):
    fc = Path(fc).resolve()
    if sp.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip() != PIN:
        raise SystemExit("Incorrect Formal Conjectures revision")
    src = (HERE / 'TangentOrders.lean').read_bytes()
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
        print("TangentOrders.lean SHA256", SHA)
        run("lean", "--version")
        (tmp/"TangentOrders.lean").write_bytes(src)
        run("lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-o", "TangentOrders.olean", "TangentOrders.lean")
        (tmp/"Audit.lean").write_text("import TangentOrders\n/-! # Axiom audit -/\n"+
            "".join("#print axioms _root_.GreenNine."+s+"\n" for s in CHECKS)+
            "".join("#print GreenNine."+s+"\n" for s in (
                "Side","Rules","grid","special","exceptGrid","point","derivAt","shape",
                "General","Realizes","Charts","admitOne","ordersAllowed","model13","ordinaryOrders",
                "witnessed13","classified","curve10","curve13","Shape13","leading","onAxis","hitsAxis",
                "sizes","additions","extraRows","embedded","found","recorded","Shape10","Shape11",
                "tenSquare","elevenSquare","mirrorLeft","mirrorRight","geometries"))+
            "#check GreenNine.full_pattern\n#check GreenNine.full_geometry\n#check GreenNine.nine_labels\n#check GreenNine.nine_orders\n#check GreenNine.tangent_pattern\n#check GreenNine.grid13_only\n#check GreenNine.axis13_facts\n#check GreenNine.axis_triple\n#check GreenNine.tangent_orders\n")
        log = run("lean", "Audit.lean")
        for name in CHECKS:
            match = re.search(r"^'GreenNine\."+re.escape(name)+
                              r"' depends on axioms: \[([^\]]*)\]$", log, flags=re.MULTILINE)
            if "'GreenNine."+name+"' does not depend on any axioms" in log.splitlines():
                continue
            if not match or set(s.strip() for s in match[1].split(',')) - {'propext','Classical.choice','Quot.sound'}:
                raise SystemExit("Axiom audit did not pass for "+name)
        print("Checked",len(CHECKS),"declarations")
        run("leanchecker", "-v", "TangentOrders")
        print("Kernel replay passed")

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I verify-tangent.py FORMAL_CONJECTURES_CHECKOUT")
    replay(sys.argv[1])
