"""Reproduce the six-point line construction, its axiom audit and the kernel replay."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess as sp
import sys
import tempfile

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
SHA = "e42908caebc4a1465451927ef5624d0ae7285ea044c09132aafa8856e9087785"
HERE = Path(__file__).resolve().parent
CHECKS = (
    'axes_card',
    'axis_pow',
    'axis_ne',
    'higher_pow',
    'Size.twelve',
    'Size.triple_pos',
    'Size.primitive',
    'Size.cube_root',
    'Size.cube_one',
    'Size.cube_ne',
    'Size.cube_nz',
    'Size.h_card',
    'Size.t_card',
    'Size.mem_H',
    'Size.mem_T',
    'Size.t_sub',
    'Size.from_H',
    'Size.from_T',
    'Size.circle',
    'Size.axis_fixed',
    'Size.axis_sub',
    'Size.not_short',
    'Size.no_flex',
    'Size.i_fixed',
    'Size.minus_fixed',
    'Size.neg_mem',
    'Size.rotate_mem',
    'Size.complete_H',
    'Size.complete_T',
    'Size.square_mem',
    'Size.opposite_mem',
    'Size.coprime',
    'Size.move_equation',
    'Size.no_axis_pair',
    'has_chart',
    'ordinate_eq',
    'ordinate_ne',
    'ordinate_star',
    'Chart.show_point',
    'Chart.red_shows',
    'Chart.blue_shows',
    'Chart.white_shows',
    'Shows.first',
    'Shows.equal',
    'on_line',
    'Shows.determinant',
    'Shows.area_iff',
    'Shows.line_iff',
    'chord',
    'chord_iff',
    'chord_flip',
    'against_axis',
    'Chart.red_mem',
    'Chart.blue_mem',
    'Chart.white_mem',
    'Chart.a_sub',
    'Chart.b_sub',
    'Chart.w_sub',
    'Chart.red_inj',
    'Chart.blue_inj',
    'Chart.white_inj',
    'Chart.red_coord',
    'Chart.size_A',
    'Chart.size_B',
    'Chart.size_W',
    'Chart.red_blue',
    'Chart.white_red',
    'Chart.white_blue',
    'Chart.AB',
    'Chart.AW',
    'Chart.BW',
    'Chart.marks_card',
    'Chords.cap',
    'Chart.red_chords',
    'Chart.blue_chords',
    'Chart.one_blue',
    'Chart.one_white',
    'Chart.white_line',
    'Chart.cap_small',
    'Chart.cap_six',
    'edge',
    'Rich.symm',
    'swap_edges',
    'split_edges',
    'partition_edges',
    'sum_edges',
    'small_image',
    'inside',
    'through_test',
    'through_unique',
    'through_red',
    'through_blue',
    'card_three_of_pair',
    'Size.power_gap',
    'Size.first_size',
    'Size.second_size',
    'Size.square_count',
    'Chart.section_mem',
    'Chart.section_size',
    'Chart.long_rich',
    'Chart.sections_disjoint',
    'Chart.long_size',
    'partner_line',
    'partner_not',
    'flex_count',
    'flex_pow',
    'flex_sub',
    'partner_nonflex',
    'three_rich',
    'Chart.mixed',
    'Chart.WB_size',
    'Chart.WA_size',
    'Chart.short_size',
    'Chart.short_rich',
    'Chart.separate',
    'Chart.AB_size',
    'Chart.WW_size',
    'Chart.AA_size',
    'Chart.BB_size',
    'Chart.total_rich',
    'den_pos',
    'Shows.on_graph',
    'Chart.on_A',
    'Chart.off_B',
    'Chart.off_W',
    'Chart.graph_eq',
    'small_quotient',
    'eliminate',
    'den_degree',
    'coprime',
    'along_degree',
    'along_zero',
    'along_rigidity',
    'Ten.add',
    'Ten.mono',
    'ten',
    'repr_cubic',
    'cubic_rigidity',
    'equation_deg',
    'equation_eval',
    'equation_ne',
    'Chart.cubic_A',
    'Chart.cubic_cap',
    'Chart.rich_bound',
    'Chart.line_bound',
    'six_lines',
    'infinite_exception',
)

def replay(fc):
    fc = Path(fc).resolve()
    if sp.check_output(["git", "rev-parse", "HEAD"], cwd=fc, text=True).strip() != PIN:
        raise SystemExit("Incorrect Formal Conjectures revision")
    src = (HERE / 'SixLines.lean').read_bytes()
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
        print("SixLines.lean SHA256", SHA)
        run("lean", "--version")
        (tmp/"SixLines.lean").write_bytes(src)
        run("lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-o", "SixLines.olean", "SixLines.lean")
        (tmp/"Audit.lean").write_text("import SixLines\n/-! # Axiom audit -/\n"+
            "".join("#print axioms _root_.OrchardSix."+s+"\n" for s in CHECKS)+
            "".join("#print OrchardSix."+s+"\n" for s in (
                "axes","Size.H","Size.T","Chart","draw","Chart.red","Chart.blue","Chart.white",
                "Chart.marks","edges","Rich","OnGraph"))+
            "".join("#check OrchardSix."+s+"\n" for s in (
                "Size.no_axis_pair","Chart.cap_six","Chart.long_size","Chart.AB_size",
                "Chart.total_rich","cubic_rigidity","Chart.cubic_cap","six_lines",
                "infinite_exception")))
        log = run("lean", "Audit.lean")
        for name in CHECKS:
            match = re.search(r"^'OrchardSix\."+re.escape(name)+
                              r"' depends on axioms: \[([^\]]*)\]$", log, flags=re.MULTILINE)
            if "'OrchardSix."+name+"' does not depend on any axioms" in log.splitlines():
                continue
            if not match or set(s.strip() for s in match[1].split(',')) - {'propext','Classical.choice','Quot.sound'}:
                raise SystemExit("Axiom audit did not pass for "+name)
        print("Checked",len(CHECKS),"declarations")
        run("leanchecker", "-v", "SixLines")
        print("Kernel replay passed")

if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 -I verify-six.py FORMAL_CONJECTURES_CHECKOUT")
    replay(sys.argv[1])
