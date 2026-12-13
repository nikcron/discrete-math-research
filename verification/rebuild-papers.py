#!/usr/bin/env python3
"""Typeset every paper using the attribution from the original build.

Replaces the accompanying PDF files. Run in a clean, disposable checkout
to keep the public copies untouched.
"""
import os
from pathlib import Path
import subprocess as sp
import sys
import pymupdf as pdf
import typst

ROOT=Path(__file__).resolve().parents[1]
def main():
    agent,model=(os.environ[k] for k in ('OMA_AGENT','OMA_MODEL'))
    if not agent or not model:
        raise SystemExit('Missing original build attribution')
    papers=sorted(ROOT.glob('*/*.typ'))
    inputs=dict(agent=agent,model=model)
    for p in papers:
        target=p.with_suffix('.pdf')
        typst.compile(str(p),output=str(target),sys_inputs=inputs)
        with pdf.open(target) as doc:
            if not all(x in doc.metadata['author'] for x in ('nikcron',agent,model)):
                raise SystemExit('Incorrect attribution for '+target.name)
            print(p.name,doc.page_count,'pages',flush=True)
    sp.run([sys.executable,'-I','build-green.py'],cwd=ROOT/'green69',check=True)
    sp.run([sys.executable,'-I','verification/check-papers.py'],cwd=ROOT,check=True)
    print('Rebuilt',len(papers),'papers and the combined edition.')


if __name__=='__main__':
    main()
