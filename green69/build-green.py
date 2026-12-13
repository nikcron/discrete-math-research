"""Rebuild the four companion papers and their bookmarked PDF with internal links."""
from pathlib import Path
import os
import subprocess
import sys
import pymupdf as pdf

ROOT = Path(__file__).parent
PARTS = [
    ('torank', 'Rank-to-plane', 'I', 'Rank geometry and the conclusion'),
    ('witness', 'Local-witness', 'II', 'Erasure in every window'),
    ('strip', 'Strip-averages', 'III', 'Rigidity of the projective lift'),
    ('frames2', 'Arithmetic-frames', 'IV', 'Arithmetic frames and the stationary alternative'),
]
doc = pdf.open()
author = "@nikcron · " + os.environ['OMA_AGENT'] + " · " + os.environ['OMA_MODEL']
toc, starts, labels = [], {}, []
for key, name, ix, title in PARTS:
    subprocess.run([sys.executable,'-I', str(ROOT/('build-'+key+'.py'))],check=True)
    file = name + '.pdf'
    with pdf.open(ROOT/file) as part:
        assert part.metadata['author'] == author
        start = doc.page_count
        starts[file] = start
        labels.append(dict(startpage=start, prefix=ix+'-',style='D',firstpagenum=1))
        toc.append([1,ix+'   '+title,start+1])
        toc.extend([[l+1, t, p+start] for l,t,p in part.get_toc()])
        doc.insert_pdf(part)
        print(ix, file, part.page_count)
doc.set_toc(toc,collapse=1)
doc.set_page_labels(labels)
doc.set_metadata({'title':'Green 69 · Collinear triples and one local witness',
     'author':author,'creator':'Typst and PyMuPDF',
     'subject':'Proposed argument following N. Thrubwell, Hexagon 2612.01655v1. Includes a guide to the finite Lean verifications.'})
nlinks=0
for page in doc:
    for link in page.get_links():
        file=link.get('file','')
        if not file:
            continue
        if file in starts:
            page.update_link({'kind':pdf.LINK_GOTO,'page':starts[file],'to':pdf.Point(0,0),
                            'from':link['from'],'xref':link['xref'],'zoom':0.0})
            nlinks+=1
        else:
            assert (ROOT/file).is_file(),file
path=ROOT/'Green-69.pdf'
doc.save(path,garbage=4, deflate=True)
doc.close()
with pdf.open(path) as verified:
    assert verified.get_toc()==toc
    assert sum(1 for p in verified for k in p.get_links() if k['kind']==pdf.LINK_GOTO and k['page'] in starts.values())==nlinks
    for start in starts.values():
        assert verified[start].get_text().strip()
    print(verified.page_count,'pages,',len(toc),'bookmarks,',nlinks,'links between papers')
