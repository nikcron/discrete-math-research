"""Rebuild the Green 69 input, the sharp consequences and their kernel audits."""
from hashlib import sha256
from pathlib import Path
import re
import runpy
import sys

HERE=Path(__file__).resolve().parent
MODULES = {
    'SharpProfile':'e9e4f1d1c78c27ff3195ad5622ba2296b5db3018f80e7377966eb51d6b3d585c',
    'ProfileFromGreen':'8d365299d8f5dd9f85440a14dc554b7dede2eb76fb9dac97384d46c2f912f7b5',
    'TripleProfile':'721997667a659c8b975c92f3036d3a71f253460f9cfe6a9a58b2d47d7753e05b',
    'CompleteProfile':'cab941b8624422c215bc1732db179c3d3ca6050719f6ea97feac7d130010d7e5'
}

def extension(tmp,run):
    checks=[]
    for mod,digest in MODULES.items():
        name=mod+'.lean'
        src=(HERE/name).read_bytes()
        if sha256(src).hexdigest()!=digest:
            raise SystemExit('Incorrect digest for '+mod)
        print(name,digest,flush=True)
        checks.extend(re.findall(r"^(?:lemma|theorem) ([\w.']+) ",src.decode(),re.MULTILINE))
        (tmp/name).write_bytes(src)
        run('lean','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-o',mod+'.olean',name)
        run('leanchecker','-v',mod)
    if len(checks)!=122 or len(set(checks))!=len(checks):
        raise SystemExit('Incorrect number of checks '+str(len(checks)))
    txt='import CompleteProfile\n/-! # Exact conclusions and dependencies -/\n'
    txt+=''.join('#print axioms _root_.GreenProfile.'+s+'\n' for s in checks)
    for n in ['Arc','Col','Valid','own','full','inside','mass','Attain','guarantee','fraction','blocks','options','beta','second','little','big','carried']:
        txt+='#print _root_.GreenProfile.'+n+'\n'
    for n in ['envelope','point_profile','selected_profile','single_profile','whole_profile','joint','two_dense']:
        txt+='#check _root_.GreenProfile.'+n+'\n'
    (tmp/'AuditProfile.lean').write_text(txt)
    log=run('lean','-j2','AuditProfile.lean')
    for s in checks:
        if "'GreenProfile."+s+"' does not depend on any axioms" in log.splitlines():
            continue
        match=re.search(r"^'GreenProfile\."+re.escape(s)+
                        r"' depends on axioms: \[([^\]]*)\]$",log,flags=re.MULTILINE)
        if not match or set(x.strip() for x in match[1].split(','))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('Invalid or missing axiom list for '+s)
    print("Checked",len(checks),"declarations. All four kernel replays passed.")

if __name__=="__main__":
    replay=runpy.run_path(str(HERE/'verify-candidate.py'))['replay']
    if len(sys.argv)==3: replay(*(Path(x).resolve() for x in sys.argv[1:]),extension=extension)
    else: raise SystemExit('Usage: python3 -I verify-profile.py OMA_CHECKOUT PROOF_PATH')
