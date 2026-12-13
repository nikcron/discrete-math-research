#!/usr/bin/env python3
"""Check PDF structure, local links, and the mathematical source inventory.

This verifies metadata and internal consistency. It cannot certify mathematical
correctness of the papers or the continuing availability of external websites.
"""
from pathlib import Path
from collections import Counter
import re
from urllib.parse import unquote, urlsplit
import pymupdf as pdf

ROOT=Path(__file__).resolve().parents[1]
def main():
    stats=Counter()
    problems=[]
    sources=set()
    expected={line.split('  ',1)[1] for line in (ROOT/'verification/lean.sha256').read_text().splitlines()}

    def link(p,url,page=0):
        target=urlsplit(url)
        if target.scheme in ['http','https']:
            stats['external references']+=1
            return
        dest=(p.parent/unquote(target.path)).resolve()
        if target.scheme or not dest.is_relative_to(ROOT) or not dest.exists():
            problems.append((p.name,page,url))
        else:
            stats['local references']+=1

    for p in sorted(ROOT.rglob('*')):
        if '.git' in p.parts or not p.is_file():continue
        rel=str(p.relative_to(ROOT))
        if p.suffix=='.lean':
            sources.add(rel)
        if p.suffix=='.md':
            stats['Markdown files']+=1
            for match in re.findall(r'\]\(([^)]+)\)',p.read_text()):
                link(p,match)
        if p.suffix=='.typ':
            stats['Typst papers']+=1
            if not p.with_suffix('.pdf').exists():
                problems.append(('no PDF',rel))
        if p.suffix!='.pdf':continue
        stats['PDFs']+=1
        with pdf.open(p) as doc:
            if doc.is_encrypted or doc.is_repaired or not doc.page_count or not doc.metadata['title']:
                problems.append(('PDF structure',rel))
            if 'nikcron' not in doc.metadata['author']:
                problems.append(('author',rel))
            for i,page in enumerate(doc,1):
                stats['pages']+=1
                text=page.get_text().strip()
                if len(text)<100 or '\ufffd' in text or '/home/' in text or '/tmp/' in text:
                    problems.append(('text',rel,i,len(text)))
                words=page.get_text('words')
                if any(x[0]<10 or x[2]>page.rect.width-10 or x[1]<5 or x[3]>page.rect.height-5 for x in words):
                    problems.append(('page edges',rel,i))
                for l in page.get_links():
                    if l.get('kind')==pdf.LINK_GOTO:
                        if not 0<=l['page']<len(doc):
                            problems.append(('destination',rel,i,l.get('page')))
                        stats['internal links']+=1
                    elif l.get('file'):
                        link(p,l['file'],i)
                    elif l.get('uri'):
                        link(p,l['uri'],i)
                    else:
                        problems.append(('PDF link',rel,i,l.get('kind')))
    if sources!=expected:
        problems.append(('Lean inventory',sorted(sources.symmetric_difference(expected))))
    print(len(sources),'Lean sources including checker inputs')
    for k,v in sorted(stats.items()):print(v,k)
    if problems:
        for problem in problems:print(*problem)
        raise SystemExit('Found '+str(len(problems))+' issues')
    print('Paper structure, local file references and Lean inventory passed.')

if __name__=='__main__':
    main()
