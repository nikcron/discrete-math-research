from pathlib import Path
import os, typst, pymupdf, sys
agent,model=(os.environ[k] for k in ['OMA_AGENT','OMA_MODEL'])
assert agent and model
base='Lower-moments'
typst.compile(base+'.typ', output=base+'.pdf', sys_inputs=dict(agent=agent,model=model))
doc=pymupdf.open(base+'.pdf')
for i,page in enumerate(doc,1):
 text=page.get_text()
 print(f"Page {i} ({len(text)} chars).", text.splitlines()[1:3],text.splitlines()[-4:-1])
