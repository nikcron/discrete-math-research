#!/usr/bin/env python3
"""Check that the supplied kernel reports cover the released result sources.

This is an inventory check. Run verify.py to reproduce the reports in Lean.
"""
from pathlib import Path
from hashlib import sha256
import re
import sys

ROOT=Path(__file__).resolve().parents[1]
def main():
    directory=ROOT/'verification'
    inventory={}
    for line in (directory/'lean.sha256').read_text().splitlines():
        digest,name=line.split('  ',1)
        if sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
            raise SystemExit('Digest mismatch in '+name)
        if not name.startswith('inputs/'):
            if digest in inventory:
                raise SystemExit('Duplicate result digest in '+name)
            inventory[digest]=name
    seen={}
    guards=set()
    for path in sorted(directory.glob('*.log')):
        text=path.read_text()
        if 'Kernel replays and axiom checks passed for' not in text:continue
        builds=dict(re.findall('^Build ([^ ]+) ([0-9a-f]{64})$',text,re.M))
        n=int(re.search(r'passed for (\d+) result modules\.',text).group(1))
        checks=re.findall(r'^Checked (\w+): (\d+) constants, (\d+) theorem entries, axioms \[([^\]]*)\]$',text,re.M)
        if n!=len(builds) or n!=len(checks) or set(builds)!={s[0] for s in checks}:
            raise SystemExit('Inconsistent coverage in '+path.name)
        for mod,cn,th,axs in checks:
            if not set(axs.split(', '))<={'propext','Quot.sound','Classical.choice',''}:
                raise SystemExit('Unexpected axioms for '+mod)
            d=builds[mod]
            if d not in inventory:raise SystemExit('Missing source for '+mod)
            row=(mod,int(cn),int(th))
            if d in seen and row!=seen[d]:
                raise SystemExit('Reports disagree about '+mod)
            seen[d]=row
        guards.update(re.findall('^Statement matches (.+)$',text,re.M))
        print(path.name,n,'modules')
    if set(seen)!=set(inventory):
        print('Missing',sorted(inventory[d] for d in set(inventory)-set(seen)))
        sys.exit(1)
    print('Distinct result modules',len(seen))
    print('Constants',sum(row[1] for row in seen.values()))
    print('Theorem entries including generated helpers',sum(row[2] for row in seen.values()))
    print('Distinct statement types checked',len(guards))
    for target in sorted(guards):
        print(target)
    print('All result modules represented by matching source hashes and reports.')

if __name__=='__main__':
    main()
