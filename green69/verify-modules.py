"""Replay a long Green 69 proof in smaller modules on the same formal-conjectures pin.

Pass a verification name and the path to the built checkout. By default all modules
are rebuilt in a fresh temporary directory. An optional third argument names a
trusted local cache for prerequisite modules. This reads the same source hashes
and axiom lists as verify-NAME.py. The last module is always rebuilt.
"""
import ast
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

def manifest(label):
    src = Path(__file__).with_name("verify-" + label + ".py")
    defs = {}
    for entry in ast.parse(src.read_text()).body:
        if isinstance(entry, ast.Assign) and isinstance(entry.targets[0], ast.Name):
            defs[entry.targets[0].id] = ast.literal_eval(entry.value)
    hashes = {v for v in defs.values() if isinstance(v, str) and len(v) == 64}
    pins = {}
    for file in src.parent.glob("*.lean"):
        digest = sha256(file.read_bytes()).hexdigest()
        if digest in hashes:
            pins[file.stem] = digest
    if hashes != set(pins.values()) or len(hashes) != len(pins):
        raise SystemExit("Missing or repeated source for " + label)
    nodes = set(pins)
    for name in pins:
        for dep in imports(name):
            nodes.discard(dep)
    if len(nodes) != 1:
        raise SystemExit(f"Expected one final module, got {nodes}")
    order = []
    def visit(name):
        if name in order:
            return
        for dep in imports(name):
            if dep in pins:
                visit(dep)
            elif dep not in ["FormalConjectures.GreensOpenProblems.«69»", "Mathlib"]:
                raise SystemExit("Unexpected import " + dep)
        order.append(name)
    visit(nodes.pop())
    if set(order) != set(pins):
        raise SystemExit("Disconnected prerequisites")
    return defs, [(name, pins[name]) for name in order]

def source(name):
    return Path(__file__).with_name(name + ".lean").read_bytes()

def imports(name):
    return [s[7:].strip() for s in source(name).decode().splitlines() if s.startswith("import ")]

def audit(root, cache, label):
    defs, checked = manifest(label)
    pin = sp.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    if pin != defs["PIN"]:
        raise SystemExit("Wrong formal-conjectures pin")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    if defs["ALLOWED"] != allowed:
        raise SystemExit("Unexpected axiom policy")
    print("formal-conjectures", pin, flush=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(cache) + os.pathsep + sp.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=root, text=True).strip()
    toolchain = sp.check_output(["lean", "--version"], cwd=root, text=True).strip()
    print(toolchain, flush=True)
    parent = ""
    bundle = []
    for pos, (name, check) in enumerate(checked):
        data = source(name)
        if sha256(data).hexdigest() != check:
            raise SystemExit("Source changed during verification")
        print("Verified", name, "SHA-256", check, flush=True)
        chunk = b"\n".join(line for line in data.split(b"\n") if not line.startswith(b"import "))
        bundle.append(chunk.replace(b"/-!", b"/-", 1))
        final = pos + 1 == len(checked)
        if not final and name not in ("Layers", "TwoStars", "RationalHeight", "AlgebraicLabels",
                                      "MiddleSigns", "FifthRoot") and len(checked) - pos > 1:
            if "FifthRoot" not in [x for x, _ in checked[:pos]]:
                continue
        lead = "import " + parent if parent else "import FormalConjectures.GreensOpenProblems.«69»\nimport Mathlib"
        code = lead.encode() + b"\n" + b"\n".join(bundle) + b"\n"
        bundle.clear()
        if final:
            code += "".join("#print axioms " + n + "\n" for n in defs["NAMES"]).encode()
        key = sha256((toolchain + pin).encode() + code).hexdigest()
        stem = "GreenReplay" + key
        path = cache / (stem + ".lean")
        obj = path.with_suffix(".olean")
        meta = path.with_suffix(".sha256")
        parent = stem
        if not final and obj.exists() and meta.exists() and path.exists() and path.read_bytes() == code:
            if meta.read_text() == sha256(obj.read_bytes()).hexdigest():
                print("Verified cached prerequisite ending at", name, flush=True)
                continue
        path.write_bytes(code)
        cmd = ["lean", "--root=" + str(cache), "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        if not final:
            cmd.extend(["-o", str(obj)])
        result = sp.run(cmd + [str(path)], cwd=root, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        output = result.stdout.replace(str(cache) + os.sep, "")
        print(output, end="", flush=True)
        result.check_returncode()
        if not final:
            meta.write_text(sha256(obj.read_bytes()).hexdigest())
            print("Built prerequisite ending at", name, flush=True)
    for name in defs["NAMES"]:
        line = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", output)
        if not line:
            if f"'{name}' does not depend on any axioms" in output.splitlines():
                continue
            raise SystemExit("Missing audit of " + name)
        extra = set(line.group(1).split(", ")) - allowed
        if extra:
            raise SystemExit(f"Unexpected axioms in {name} {extra}")
    print(f"Checked {len(defs['NAMES'])} declarations")

if __name__ == "__main__":
    if len(sys.argv) not in (3, 4):
        raise SystemExit("Pass verification name, built checkout, and optionally trusted local cache")
    project = Path(sys.argv[2]).resolve(strict=True)
    if len(sys.argv) == 3:
        with tempfile.TemporaryDirectory(prefix="green-verify-") as tmp:
            audit(project, Path(tmp), sys.argv[1])
    else:
        directory = Path(sys.argv[3]).resolve()
        directory.mkdir(parents=True, exist_ok=True)
        audit(project, directory, sys.argv[1])
