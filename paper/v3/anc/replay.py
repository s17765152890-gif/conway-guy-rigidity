from pathlib import Path as P
import argparse, concurrent.futures as cf, hashlib, os, re, subprocess as sp, tempfile
p=argparse.ArgumentParser(description="Replay the paper's Lean proof sources without project .olean files.")
p.add_argument("--repo",type=P,default=P.cwd(),help="checkout at the pinned commit")
p.add_argument("--lean",type=P,help="absolute Lean 4.19.0 executable (optional)")
p.add_argument("--dep-cache",type=P,help="alternate path to .lake/packages (dependencies only)")
p.add_argument("--jobs",type=int,default=1,choices=range(1,5))
p.add_argument("--inventory",action="store_true")
args=p.parse_args()
a=P(__file__).resolve().parent
repo=args.repo.resolve()
src={}
for line in (a/'sources.sha256').read_text(encoding='utf-8').splitlines():
 h,rel=line.split('  ',1)
 f=a/P(rel).name
 if not f.exists(): f=repo/rel
 b=f.read_bytes().replace(b'\r\n',b'\n')
 if hashlib.sha256(b).hexdigest()!=h: raise ValueError(f'hash mismatch: {rel}')
 if re.search(rb'\b(sorry|admit|native_decide|axiom|unsafe|sorryAx)\b',b): raise ValueError(f'forbidden token: {rel}')
 if f.stem in src: raise ValueError(f'duplicate module: {f.stem}')
 src[f.stem]=b
external={'Init','Mathlib','Std','Lean'}
deps={n:{i.decode() for i in re.findall(rb'^import\s+(\w+)',b,re.M)}-external for n,b in src.items()}
entries='Theorem1 RoundedGuide PaperSets SevenScaleFinal SevenTwoSolutions FixedTotal Minimum Entry Persistence SixthWindow SeventhWindow EighthWindow'.split()
def visit(n,seen,trail):
 if n in trail: raise ValueError(f'import cycle: {n}')
 if n in seen:return
 for i in deps[n]:visit(i,seen,trail|{n})
 seen.add(n)
seen=set()
for n in entries: visit(n,seen,set())
if seen!=set(src):raise ValueError(f'unreachable modules: {set(src)-seen}')
print('INVENTORY PASS',len(src),flush=True)
if args.inventory: raise SystemExit(0)
lean=args.lean.resolve() if args.lean else P(sp.check_output(['lean','--print-prefix'],cwd=repo,text=True).strip())/'bin'/('lean.exe' if os.name=='nt' else 'lean')
version=sp.check_output([lean,'--version'],text=True).strip()
if 'version 4.19.0' not in version:raise ValueError(version)
print(version,flush=True)
cache=(args.dep_cache or repo/'.lake/packages').resolve()
checks={
 'SixthWindow':{'Sixth.valid_iff','Sixth.first_collision'},
 'SeventhWindow':{'Seventh.valid_iff','Seventh.first_collision'},
 'EighthWindow':{'Eighth.valid_iff','Eighth.first_collision','Eighth.collision82'},
 'EighthBase':{'Eighth.close_offset'},
}
with tempfile.TemporaryDirectory(prefix='conway-replay-') as tmp:
 c=P(tmp)
 for n,b in src.items():(c/(n+'.lean')).write_bytes(b)
 env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[c,*sorted(cache.glob('*/.lake/build/lib/lean'))])))
 for key in ('LEAN_SRC_PATH','LAKE_HOME'):env.pop(key,None)
 def build(n):
  res=sp.run([lean,'-j1','-o',n+'.olean',n+'.lean'],cwd=c,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,encoding='utf-8',errors='replace')
  res.check_returncode() if res.returncode==0 else None
  if res.returncode:raise RuntimeError(f'{n}:\n{res.stdout}')
  audited=set()
  for line in res.stdout.splitlines():
   if 'depends on axioms:' in line:
    name,words=line.split('depends on axioms:',1)
    if set(re.findall(r'[\w.]+',words))-{'propext','Classical.choice','Quot.sound'}:raise ValueError(line)
    audited.add(name.strip().strip("'"))
  if not checks.get(n,set())<=audited:raise ValueError(f'missing required audit: {n} {audited}')
  return n,res.stdout
 done=set()
 running={}
 with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
  while len(done)<len(deps):
   for n in sorted(deps):
    if len(running)>=args.jobs:break
    if n not in done and n not in running.values() and deps[n]<=done:running[pool.submit(build,n)]=n
   if not running:raise ValueError(f'cannot make progress: {set(deps)-done}')
   for f in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
    n,out=f.result()
    running.pop(f)
    done.add(n)
    print(f'{len(done)}/{len(deps)} {n}',flush=True)
    if out and (n in checks or n in entries):print(out,flush=True)
 print('REPLAY PASS',len(done),flush=True)
