#!/usr/bin/env python3
"""Replay the Green 69 computations and compare every line of their reported data."""
from pathlib import Path
from hashlib import sha256
import difflib
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]/'green69'
LOGS = {
    'cubic-types':'cubic-types',
    'ternary':'ternary-check',
    'two-orders':'two-orders-check',
    'four-fifths':'four-fifths-check','fixed':'fixed-check',
    'residues':'residues-check','fourteen':'fourteen-check',
    'small-caps':'small-caps-check',
    'fractions':'fractions-check','mixing':'mixing-check',
    'ratios':'ratios-check','points':'point-check', 'six':'six-check', 'grid':'grid-check', 'templates':'template-check',
    'gaps':'gap-check', 'law':'law-check', 'galois':'galois-check', 'divisions':'division-check',
    '321':'audit-321', 'ten':'ten-check', 'ten-branches':'ten-branches',
    'thirteen-data':'thirteen-data', 'thirteen':'thirteen-check', 'tangents':'tangents-check',
    'reflection-data':'reflection-data','reflections':'reflection-check'
}


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    scripts = {f.stem.removeprefix('check-') for f in ROOT.glob('check-*.py')}
    if scripts!=set(LOGS):
        raise SystemExit('Check script list discrepancy '+str(scripts.symmetric_difference(LOGS)))
    with tempfile.TemporaryDirectory() as d:
        for name,log in LOGS.items():
            f=ROOT/('check-'+name+'.py')
            args=[sys.executable,'-I',str(f)]
            if name=='points':
                args.append('points.json')
            actual=sp.check_output(args,cwd=d)
            expected=(ROOT/(log+'.log')).read_bytes()
            if actual!=expected:
                print(*list(difflib.unified_diff(expected.decode().splitlines(),
                        actual.decode().splitlines(),'published','replay'))[:30],sep='\n')
                raise SystemExit('Log discrepancy in '+log)
            print('Matched',log+'.log',sha256(actual).hexdigest(),flush=True)
            if name=='points':
                pts=Path(d)/'points.json'
                if pts.read_bytes()!=(ROOT/'69-points.json').read_bytes():
                    raise SystemExit('Incidence file changed')
                print('Matched 69-points.json',sha256(pts.read_bytes()).hexdigest(),flush=True)
    print('All',len(LOGS),'geometry checks matched.')


if __name__=='__main__':
    main()
