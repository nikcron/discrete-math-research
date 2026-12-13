#!/usr/bin/env python3
"""Replay the released coefficient tables and simulations in temporary storage."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def simulations(full):
    cwd = ROOT/'permutations'
    with tempfile.TemporaryDirectory(prefix='moments-') as name:
        tmp = Path(name)
        for p in cwd.iterdir():
            if p.suffix in {'.sh','.cpp','.py'}:
                shutil.copyfile(p,tmp/p.name)
        env = dict(os.environ,OMP_DYNAMIC='false')
        sp.run(['bash','reproduce.sh'] + ([] if full else ['test']),
               cwd=tmp,env=env,check=True)
        if not full:
            print('Pruning, inversion and exact-mask controls completed.')
            return
        for f,seconds in [('series1.log',7),('lower-series.log',10),('upper-series.log',12)]:
            def data(base):
                t = [line.split() for line in (base/f).read_text().splitlines() if line.strip()]
                for row in t:
                    del row[seconds]
                return t
            original, replay = data(cwd),data(tmp)
            if original!=replay:
                for a,b in zip(original,replay):
                    if a!=b:
                        print('First discrepancy',a,b)
                        break
                raise SystemExit('Mismatch after ignoring wall time in '+f)
            print(f,'matched',len(original),'rows after ignoring wall time.')
        if (cwd/'estimates.txt').read_text()!=(tmp/'estimates.txt').read_text():
            raise SystemExit('Summary table mismatch')
        print('Pooled estimates matched.')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all',action='store_true',help='Recompute all coefficients and simulations')
    parser.add_argument('--only',choices=('cubic','permutations'))
    args = parser.parse_args()
    print('Host toolchain',sp.check_output(['g++','--version'],text=True).splitlines()[0],flush=True)
    if args.only!='permutations':
        sp.run([sys.executable,'-I','reproduce.py'] + (['--all'] if args.all else []),
               check=True,cwd=ROOT/'cubic')
    if args.only!='cubic':
        simulations(args.all)
    print('Numerical replay completed.')
