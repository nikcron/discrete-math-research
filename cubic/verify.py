"""Replay the three formal proofs against a built Left To Solve checkout."""
from hashlib import sha256
from pathlib import Path
import os, re, subprocess as sp, sys, tempfile

ROOT = Path(__file__).resolve().parent
STATEMENT = 'ae02bf06d7fc1606a55dbc20ff453d254cf12f6afa2cd2817b77b4f2f9e73787'
PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FILES = {
    'Local': ('3877c88e4b5b0e6fca87ce51a209520edd34abcf3e1eab6c7b3e5d435d9d0a00',
              'SunLocal', 'nonzero_component prime_large prime_simple lift_quadratic prime_power transport all_moduli local_positive'),
    'Planes': ('3582275b1b7c9e2c065b1d7030b6712a7acbecdeac2ee2505efb5e2bf57725d3',
               'SunBoundary', 'small_multiple norm2 norm5 norm10 positive_iff prime_times_square prime_case boundary_iff'),
    'Singleton': ('3424cb3fb9235a24f3b92e3b223493162f1fc31171f863f725357ba5bb4b2278',
                  'SunCubic', 'tables summary_ok unique_triple one omitted_singleton')
}

def checked(path, expected):
    data = path.read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f'SHA-256 mismatch for {path.name}')
    return data

def main():
    if len(sys.argv) != 2:
        raise SystemExit('Pass the path to the configured open-math-agents checkout')
    repo = Path(sys.argv[1]).resolve(strict=True)
    fc = repo / '.oma/formal-conjectures'
    if sp.check_output(['git', 'rev-parse', 'HEAD'], cwd=fc, text=True).strip() != PIN:
        raise ValueError('Expected formal-conjectures at ' + PIN)
    statement = checked(repo / 'statements/oeis-a352356.lean', STATEMENT)
    paths = sp.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=fc, text=True).strip().split(os.pathsep)
    paths = [str((fc / p).resolve()) for p in paths if p]
    with tempfile.TemporaryDirectory(prefix='sun-check-') as name:
        dest = Path(name)
        (dest / 'lean-toolchain').write_bytes((fc / 'lean-toolchain').read_bytes())
        src = dest / 'OMAStatements/S_oeis_a352356.lean'
        src.parent.mkdir()
        src.write_bytes(statement)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([name] + paths))
        lean = ['lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
        sp.run(lean + ['-o', str(src.with_suffix('.olean')), str(src)], cwd=dest,
               env=env, check=True, stdout=sp.DEVNULL)
        print('Built the original statement module. Only its definition of a is needed.', flush=True)
        n = 0
        for file, (digest, ns, decls) in FILES.items():
            body = checked(ROOT / (file+'.lean'), digest)
            names = [ns+'.'+item for item in decls.split()]
            audit = dest / (file+'Audit.lean')
            audit.write_bytes(body+b'\n'+''.join(f'#print axioms {n}\n' for n in names).encode())
            result = sp.run(lean+[audit.name], cwd=dest, env=env, stdout=sp.PIPE,
                            stderr=sp.STDOUT, text=True)
            print(result.stdout, end='', flush=True)
            result.check_returncode()
            for item in names:
                match = re.search("'" + re.escape(item) + r"' depends on axioms: \[([^\]]*)\]",result.stdout)
                if match is None or set(match.group(1).split(', ')) - ALLOWED:
                    raise ValueError(f'Missing or unexpected dependencies for {item}')
            n += len(names)
        print(f'{n} declarations passed')
if __name__ == '__main__':
    main()
