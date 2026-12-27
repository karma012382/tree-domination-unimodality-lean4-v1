"""Build the complete Lean import graph in a fresh temporary directory."""
import os, re, subprocess, tempfile
from pathlib import Path
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parent
sources = {p.relative_to(root).with_suffix('').as_posix().replace('/', '.'): p
           for p in sorted(root.rglob('*.lean'))}
graph = {m: re.findall(r'^import (\S+)', p.read_text('utf8'), re.M)
         for m,p in sources.items()}
lean = subprocess.check_output(['elan','which','lean'], cwd=root, text=True).strip()
version = subprocess.check_output([lean,'--version'], cwd=root, text=True)
if 'version 4.37.1,' not in version:
    raise RuntimeError(version)
print(version, flush=True)
with tempfile.TemporaryDirectory() as tmp:
    checks = 0
    for i,m in enumerate(TopologicalSorter(graph).static_order(),1):
        f = sources[m].relative_to(root)
        out = Path(tmp) / f.with_suffix('.olean')
        out.parent.mkdir(exist_ok=True,parents=True)
        print(i,m,flush=True)
        proc = subprocess.run([lean,'-j1','-o',str(out),str(f)],cwd=root,
                              env=dict(os.environ,LEAN_PATH=tmp),
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              encoding='utf8',errors='replace')
        print(proc.stdout,flush=True)
        if proc.returncode or 'depends on axioms' in proc.stdout:
            raise RuntimeError(m)
        checks += proc.stdout.count('does not depend on any axioms')
    if not checks:
        raise RuntimeError('No axiom reports')
    print('modules',len(sources),'axiom reports',checks)