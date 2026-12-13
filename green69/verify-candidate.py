"""Locally replay the pinned Green 69 source. This does not submit it to LTS."""
from hashlib import sha256
from pathlib import Path
import os
import subprocess as sp
import sys
import tempfile

FC_PIN="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PROOF="4354f0ee22b3fbff4011ffc3fb82ef7304b04d7ae563eb276e5736c4bd5784cb"
GUARD="026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f"
LINT="645bbcc96e42ac63cff41ed7d66c285e5e08a56fed3b77a5731b5b5557f6f044"
HERE=Path(__file__).resolve().parent

def read_checked(path,digest):
    raw=path.read_bytes()
    if sha256(raw).hexdigest()!=digest:
        raise SystemExit("Incorrect digest for "+path.name)
    return raw

def replay(repo,source,extension=None):
    fc=repo/'.oma/formal-conjectures'
    if sp.check_output(['git','rev-parse','HEAD'],cwd=fc,text=True).strip()!=FC_PIN:
        raise SystemExit("Wrong Formal Conjectures revision")
    guard=read_checked(repo/'tools/oma_guard.lean',GUARD).decode()
    source=read_checked(source,PROOF)
    lint=repo/'tools/lint.py'
    read_checked(lint,LINT)
    prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=fc,text=True).strip())
    libs=[fc/'.lake/build/lib/lean',*sorted((fc/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    if not (libs[0]/'FormalConjectures/GreensOpenProblems/69.olean').exists():
        raise SystemExit("Build FormalConjectures.GreensOpenProblems.«69» first")
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        env=dict(PATH=str(prefix/'bin')+os.pathsep+os.defpath, LANG="C.UTF-8",
                 LEAN_PATH=os.pathsep.join(map(str,[tmp,*libs])),LEAN_NUM_THREADS="2")
        def run(*cmd):
            res=sp.run(cmd,check=False,cwd=tmp,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
            print(res.stdout,end="",flush=True)
            res.check_returncode()
            return res.stdout
        print("CongressionalInsights PR 286368 at e99138c368bd7b6702ca6484add575ac438770d2")
        print("Formal Conjectures", FC_PIN)
        print("Source SHA256",PROOF)
        print("Local mathematical replay only. The project size check is separate.")
        (tmp/'GreenCandidate.lean').write_bytes(source)
        run(sys.executable,'-I',str(lint),'--code','GreenCandidate.lean')
        run('lean','--version')
        run('lean','-j2','-o','GreenCandidate.olean','GreenCandidate.lean')
        names=['OMA.solution','OrchardTriple.Complete.Cut.all','OrchardTriple.Complete.strong']
        (tmp/'CheckGreen.lean').write_text('import GreenCandidate\n'+guard.removeprefix('import Lean\n')+
             '\n#oma_guard proof OMA.solution @Green69.green_69\n'+
             ''.join('#print axioms _root_.'+s+'\n' for s in names)+
             '#print _root_.OrchardRoots.Sections.Strong\n#print _root_.OrchardRoots.Sections.Loaded\n'+
             '#print _root_.OrchardRoots.Sections.Contains\n#check _root_.OMA.solution\n')
        log=run('lean','-j2','CheckGreen.lean')
        if 'OMA guard: ok' not in log.splitlines():
            raise SystemExit('Missing target check')
        for s in names:
            if "'"+s+"' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log.splitlines():
                raise SystemExit('Axiom audit did not pass for '+s)
        run('leanchecker','-v','GreenCandidate')
        print('Kernel replay passed',flush=True)
        if extension is not None:
            extension(tmp,run)

if __name__=="__main__":
    if len(sys.argv)==3: replay(*(Path(x).resolve() for x in sys.argv[1:]))
    else: raise SystemExit('Usage: python3 -I verify-candidate.py OMA_CHECKOUT PROOF_PATH')
