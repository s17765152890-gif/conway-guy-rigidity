"""Check the final declaration; use --rebuild for an isolated clean proof replay."""
import argparse
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--rebuild", action="store_true")
args = parser.parse_args()
d = Path(__file__).resolve().parent
root = d.parents[1]
lean = root / ".elan/toolchains/leanprover--lean4---v4.19.0/bin/lean.exe"
out = d / "seven-scale-replay" if args.rebuild else d
out.mkdir(exist_ok=True)
deps = [p/".lake/build/lib/lean" for p in (root/".lake/packages").iterdir() if p.is_dir()]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[out,root/".lake/build/lib/lean",*deps])))
subprocess.run([lean,"--version"],check=True)
seen = set()
def visit(name):
    if name in seen: return
    seen.add(name)
    path = d / (name+".lean")
    source = path.read_text(encoding="utf8")
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b",source):
        raise RuntimeError("forbidden token in "+name)
    for dep in re.findall(r"^import (\w+)\s*$",source,re.M):
        if (d/(dep+".lean")).is_file(): visit(dep)
    if args.rebuild or name=="SevenScaleFinal" or not (out/(name+".olean")).exists():
        print("checking",name,flush=True)
        temp = out/(name+".verify.olean")
        subprocess.run([lean,"-j1","-o",temp,path],cwd=root,env=env,check=True)
        temp.replace(out/(name+".olean"))
visit("SevenScaleFinal")
print("Local proof modules audited:",len(seen))
