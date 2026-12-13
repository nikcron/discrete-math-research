#!/usr/bin/env python3
"""Replay published Lean sources and check every resulting declaration.

The input is a built formal-conjectures checkout. No network calls, repository
updates or package installation are performed. The Lean source hashes are in
verification/lean.sha256. Run from a fresh release for a clean reproduction.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
REDUCTIONS = {
    'SelfMinor': ('self-minors/opg-seymours-self-minor-conjecture.R3.H2.R1.H2.R2.lean',
                  'OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1_H2_R2',
                  'OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R1.H2'),
    'Fourier': ('permutations/arxiv-2604.28116.R2.lean',
                'OMA.R_arxiv_2604_28116_R2', '@OMA.S_arxiv_2604_28116.main'),
    'Sun': ('cubic/oeis-a352356.R1.lean',
            'OMA.R_oeis_a352356_R1', '@OMA.S_oeis_a352356.main')
}
TARGETS = {
    'BinaryOrders': 'disproof OMA.disproof @Erdos60.erdos_60.variants.two_copies',
    'TwoCopies': 'disproof OMA.disproof @Erdos60.erdos_60.variants.two_copies',
    'GreenCandidate': 'proof OMA.solution @Green69.green_69'
}
for mod, (_, ns, target) in REDUCTIONS.items():
    TARGETS[mod] = f'reduction {ns}.main {target} {ns}.H1 {ns}.H2'

# This runs in a separate audit module after the kernel replays. The only
# inputs exempted are the upstream statements and parent reductions. In
# particular a use of one of their open proofs still fails the axiom check.
AUDIT = r"""
open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allow : List Name := [`propext, `Classical.choice, `Quot.sound]
  for mod in (MODULES : List String) do
    let some idx := env.getModuleIdx? mod.toName
      | throwError "Not imported: {mod}"
    let mut count := 0
    let mut thms := 0
    let mut seen : NameSet := {}
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some d := env.find? n | throwError "Declaration not found: {n}"
      count := count + 1
      if d matches .thmInfo _ then thms := thms + 1
      for ax in ← collectAxioms n do
        unless allow.contains ax do
          throwError "Unexpected axiom {ax} in {n}"
        seen := seen.insert ax
    if count == 0 then throwError "No declarations in {mod}"
    IO.println s!"Checked {mod}: {count} constants, {thms} theorem entries, axioms {seen.toList}"
"""


def checked_inputs():
    manifest = ROOT/'verification/lean.sha256'
    rows = (line.split('  ',1) for line in manifest.read_text().splitlines() if line)
    hashes = {name: h for h,name in rows}
    sources = {}
    fixed = {name:mod for mod,(name,_,_) in REDUCTIONS.items()}
    for name,h in hashes.items():
        path = ROOT/name
        if not path.resolve().is_relative_to(ROOT) or path.suffix!='.lean':
            raise SystemExit('Invalid source path '+name)
        if sha256(path.read_bytes()).hexdigest()!=h:
            raise SystemExit('Source digest mismatch for '+name)
        if name=='inputs/oma_guard.lean':
            continue
        if name.startswith('inputs/'):
            mod = '.'.join(Path(name).relative_to('inputs').with_suffix('').parts)
        else:
            mod = fixed.get(name,path.stem)
        if mod in sources or not re.fullmatch(r'[A-Za-z0-9_.]+',mod):
            raise SystemExit('Invalid or duplicate module '+mod)
        sources[mod] = name
    for name in ['inputs/oma_guard.lean',*fixed]:
        if name not in hashes:
            raise SystemExit('Missing required proof input '+name)
    return sources


def imports(src):
    return re.findall(r'^import\s+(\S+)',src,flags=re.MULTILINE)


def run():
    sources = checked_inputs()
    topics = sorted({path.split('/')[0] for path in sources.values()}-{'inputs'})
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkout',type=Path,help='Built Formal Conjectures checkout')
    parser.add_argument('targets',nargs='*',help='Topics ('+', '.join(topics)+') or module names')
    parser.add_argument('--list',action='store_true',help='Show modules without invoking Lean')
    parser.add_argument('--verbose',action='store_true',help='Include compiler diagnostics')
    parser.add_argument('--jobs',type=int,default=2,help='Number of threads within one Lean process')
    args = parser.parse_intermixed_args()
    if args.jobs<1:
        parser.error('Jobs must be positive')
    roots = set()
    for t in args.targets or topics:
        if t in topics:
            roots.update(m for m,p in sources.items() if p.startswith(t+'/'))
        elif t in sources and not sources[t].startswith('inputs/'):
            roots.add(t)
        else:
            parser.error('Unknown target '+t)
    order = []
    waiting = set()
    direct = {}
    def visit(m):
        if m in order:
            return
        if m in waiting:
            raise SystemExit('Cyclic source imports at '+m)
        waiting.add(m)
        direct[m] = []
        for n in imports((ROOT/sources[m]).read_text()):
            if n in sources:
                visit(n)
                direct[m].append(n)
            elif n.split('.')[0] not in {'Mathlib','FormalConjectures'}:
                raise SystemExit('Unexpected import '+n+' from '+m)
        order.append(m)
        waiting.remove(m)
    for m in sorted(roots):
        visit(m)
    if args.list:
        for m in order:
            print(m,sources[m])
        return
    fc = args.checkout.resolve(strict=True)
    head = sp.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip()
    if head!=PIN:
        raise SystemExit('Expected formal-conjectures at '+PIN)
    if (fc/'lean-toolchain').read_text()!=(ROOT/'lean-toolchain').read_text():
        raise SystemExit('Incorrect toolchain')
    pref = Path(sp.check_output(['lean','--print-prefix'],cwd=fc,text=True).strip())
    libs = [fc/'.lake/build/lib/lean',*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    print('Formal Conjectures',PIN,flush=True)
    guard = (ROOT/'inputs/oma_guard.lean').read_text().removeprefix('import Lean\n')
    with tempfile.TemporaryDirectory(prefix='discrete-') as name:
        tmp = Path(name)
        env = dict(PATH=str(pref/'bin')+os.pathsep+os.defpath, LANG='C.UTF-8',
                   LEAN_PATH=os.pathsep.join(map(str,[tmp,*libs])),LEAN_NUM_THREADS=str(args.jobs))
        def execute(*cmd):
            res = sp.run(cmd,cwd=tmp,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            out = res.stdout.replace(str(tmp),'<build>').replace(str(fc),'<formal-conjectures>')
            if res.returncode or args.verbose:
                print(out,end='',flush=True)
            res.check_returncode()
            return out
        lean = ['lean','-j'+str(args.jobs)]
        print(execute('lean','--version').strip())
        to_check = []
        for m in order:
            src = (ROOT/sources[m]).read_bytes()
            upstream = sources[m].startswith('inputs/')
            print('Input' if upstream else 'Build',m,sha256(src).hexdigest(),flush=True)
            f = Path(*m.split('.')).with_suffix('.lean')
            (tmp/f).parent.mkdir(parents=True,exist_ok=True)
            (tmp/f).write_bytes(src)
            opts = [] if upstream else ['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
            execute(*lean,*opts,'-o',str(f.with_suffix('.olean')),str(f))
            if upstream:
                continue
            replay = execute('leanchecker','-v',m)
            if 'replaying '+m not in replay.splitlines():
                raise SystemExit('Missing kernel replay for '+m)
            to_check.append(m)
        # Import each maximal module separately, since some independent
        # variants deliberately use the same namespace and theorem names.
        covered = set()
        for m in reversed(to_check):
            if m in covered:
                continue
            component = {m}
            for n in reversed(order):
                if n in component:
                    component.update(direct[n])
            names = [n for n in to_check if n in component and n not in covered]
            src = 'import '+m+'\n/-! # Check the imported modules -/\n'
            tests = [n for n in names if n in TARGETS]
            if tests:
                src += guard+'\n'
                src += ''.join('#oma_guard '+TARGETS[n]+'\n' for n in tests)
            src += AUDIT.replace('MODULES','['+','.join('"'+n+'"' for n in names)+']')
            (tmp/'CheckPublished.lean').write_text(src)
            out = execute(*lean,'CheckPublished.lean')
            if out.splitlines().count('OMA guard: ok')!=len(tests):
                raise SystemExit('Incorrect number of statement checks at '+m)
            for n in tests:
                print('Statement matches',TARGETS[n])
            for n in names:
                entry = [s for s in out.splitlines() if s.startswith('Checked '+n+': ')]
                if len(entry)!=1:
                    raise SystemExit('Missing axiom report for '+n)
                print(entry[0])
            covered.update(names)
        if covered!=set(to_check):
            raise SystemExit('Incomplete audit')
        print('Kernel replays and axiom checks passed for',len(covered),'result modules.')


if __name__=='__main__':
    run()
