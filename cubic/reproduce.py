"""Recompute both independent count logs. By default verify the two ends of the interval."""
from pathlib import Path
import tempfile
import subprocess as sp
import os, sys
from itertools import chain

ROOT = Path(__file__).resolve().parent
env = dict(os.environ)
env.setdefault('OMP_NUM_THREADS','5')

def expected(a,b):
    window=[]
    out=[]
    for s in chain.from_iterable((ROOT/n).read_text().splitlines(True) for n in ('first100m.txt','next900m.txt')):
        window.append(s)
        if s.startswith('s '):
            l,r=map(int,s.split()[1:3])
            if l>=a and r<=b:out.extend(window)
            window=[]
    return ''.join(out)

def test(full):
    with tempfile.TemporaryDirectory(prefix='a352356-') as name:
        dest=Path(name)
        for f in ('scan','recheck'):
            sp.run(['g++','-Wall','-Wextra','-O3','-march=native','-std=c++20','-fopenmp',
                    str(ROOT/(f+'.cpp')),'-o',str(dest/f)], check=True)
        ranges=[(0,100000000)] if full else [(0,10000000),(997500000,1000000001)]
        if full:
            ranges.extend((i,min(i+100000000,1000000001)) for i in range(100000000,1000000001,100000000))
        for a,b in ranges:
            low=a<100000000
            args={'scan': [a,b,1000000 if low else 2500000,2 if low else 6],
                  'recheck': [b,a]}
            ref=expected(a,b)
            if not ref:raise ValueError((a,b))
            for f,argv in args.items():
                text=sp.check_output([str(dest/f),*map(str,argv)],env=env,text=True)
                if text!=ref:raise ValueError(f'{f} differs in [{a},{b})')
            print(f'Both programs agree with the record in [{a},{b})',flush=True)
    sp.run([sys.executable,'-I',str(ROOT/'audit.py')],check=True)
if __name__=='__main__':
    if sys.argv[1:] not in ([], ['--all']):raise SystemExit('usage: python3 -I reproduce.py [--all]')
    test('--all' in sys.argv)
