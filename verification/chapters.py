#!/usr/bin/env python3
"""Make a chapter-by-chapter reading edition of the Green 69 revision.

The canonical proof is green69/GreenCandidate.lean. This separate local
edition uses imports between chapters, so it is for study and incremental
recompilation. The standalone proof remains the object of the size check.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import subprocess as sp
import tempfile

ROOT=Path(__file__).resolve().parents[1]
VERIFIER=runpy.run_path(str(ROOT/'verify.py'))
SOURCE=ROOT/'green69/GreenCandidate.lean'


def chapters():
    if VERIFIER['checked_inputs']().get('GreenCandidate')!='green69/GreenCandidate.lean':
        raise ValueError('Missing canonical proof')
    code=SOURCE.read_text()
    marks=list(re.finditer(r'^/- (\d+)\. (.+?) -/$',code,re.M))
    if [int(m[1]) for m in marks]!=list(range(1,15)):
        raise ValueError('Unexpected chapter boundaries')
    header=code[:marks[0].start()]
    if 'CongressionalInsights' not in header:
        raise ValueError('Missing original credit')
    chunks={}
    for i,mark in enumerate(marks):
        title=mark[2]
        stop=marks[i+1].start() if i+1<len(marks) else len(code)
        proof=code[mark.start():stop]
        name='GreenChapter%02d'%(i+1)
        if i==0:
            preface=header
        else:
            preface='import GreenChapter%02d\n\n'%i
            preface+=header[header.index('/-!'):].replace("# Green's problem 69, revised proof",
                        '# Green 69, chapter %d. '%(i+1)+title)
        chunks[name]=preface+proof
        print(name,len(chunks[name].encode()),'bytes',title,flush=True)
    # The complete proof bodies can be recovered byte for byte.
    rejoined=header+''.join(body[body.index(mark[0]):] for body,mark in zip(chunks.values(),marks))
    if rejoined!=code:
        raise ValueError('Chapter extraction failed')
    print('Reassembled source SHA-256',sha256(rejoined.encode()).hexdigest(),flush=True)
    return chunks


def audit(chunks,fc,jobs):
    fc=fc.resolve(strict=True)
    head=sp.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip()
    if head!=VERIFIER['PIN'] or (fc/'lean-toolchain').read_bytes()!=(ROOT/'lean-toolchain').read_bytes():
        raise ValueError('Incorrect Formal Conjectures checkout')
    prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=fc,text=True).strip())
    libs=[fc/'.lake/build/lib/lean',*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    with tempfile.TemporaryDirectory(prefix='chapters-') as name:
        d=Path(name)
        env=dict(PATH=str(prefix/'bin')+os.pathsep+os.defpath, LANG='C.UTF-8',
                 LEAN_PATH=os.pathsep.join(map(str,[d,*libs])),LEAN_NUM_THREADS=str(jobs))
        def run(*cmd):
            res=sp.run(cmd,env=env,cwd=d,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            print(res.stdout,end='',flush=True)
            res.check_returncode()
            return res.stdout
        lean=['lean','-j'+str(jobs),'-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        run('lean','--version')
        for mod,body in chunks.items():
            (d/(mod+'.lean')).write_text(body)
            run(*lean,'-o',mod+'.olean',mod+'.lean')
            if 'replaying '+mod not in run('leanchecker','-v',mod).splitlines():
                raise ValueError('No replay for '+mod)
        check='import GreenChapter14\n/-! # Exact conclusion and axiom check -/\n'
        check+=(ROOT/'inputs/oma_guard.lean').read_text().removeprefix('import Lean\n')
        check+='\n#oma_guard proof OMA.solution @Green69.green_69\n'
        check+=VERIFIER['AUDIT'].replace('MODULES','['+','.join('"'+n+'"' for n in chunks)+']')
        (d/'CheckChapters.lean').write_text(check)
        out=run(*lean,'CheckChapters.lean')
        if 'OMA guard: ok' not in out.splitlines() or out.count('Checked GreenChapter')!=len(chunks):
            raise ValueError('Incomplete chapter check')
        print('All chapters replayed, statement and axiom checks passed.')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,help='New directory for reading copies')
    parser.add_argument('--check',type=Path,help='Rebuild against this built Formal Conjectures checkout')
    parser.add_argument('--jobs',type=int,default=3)
    args=parser.parse_args()
    if args.jobs<1:parser.error('Jobs must be positive')
    if args.output and args.output.exists():parser.error('Choose an unused directory')
    chunks=chapters()
    if args.check:audit(chunks,args.check,args.jobs)
    if args.output:
        args.output.mkdir()
        for mod,body in chunks.items():
            (args.output/(mod+'.lean')).write_text(body)
        for file in ('LICENSE','NOTICE','AUTHORS.md','lean-toolchain'):
            (args.output/file).write_bytes((ROOT/file).read_bytes())
        (args.output/'README.md').write_text(
            "# Green 69 reading edition\n\n"
            "Original Lean proof by [@CongressionalInsights](https://github.com/lefttosolve2/open-math-agents/pull/286368). "
            "These chapters contain the body of the credited revision by @nikcron. "
            "The original credits are included in each chapter. Compile the 14 chapters in numerical order. "
            "See the [research archive](https://github.com/nikcron/discrete-math-research) for all accompanying sources, "
            "the single-file proof, complete credit links and the reproduction environment. "
            "The chapters use local imports for incremental study and are outside the project filing workflow.\n")


if __name__=='__main__':
    main()
