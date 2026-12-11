from pathlib import Path
from itertools import combinations
import ast, csv, os, subprocess, time
import psutil

D = Path(__file__).resolve().parent
root = D.parents[1]
lean = root / '.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean.exe'
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[D,root/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in (root/'.lake/packages').iterdir() if p.is_dir())])))
seed = [285,433,510,550,570,581,587,590,592,593,594]
keys = list(combinations(seed,7))
start = time.monotonic()
print(subprocess.check_output([lean,'--version'],text=True).strip(),flush=True)

def build(name, source):
    path = D/(name+'.lean')
    olean = D/(name+'.olean')
    if path.exists() and path.read_text(encoding='utf8') != source:
        raise RuntimeError('source differs: '+name)
    if olean.exists() and path.exists():
        return 'cached'
    path.write_text(source,encoding='utf8')
    temp = D/(name+'.partial.olean')
    now = time.monotonic()
    peak = 0
    status = 'ok'
    with (D/(name+'.log')).open('wb') as log:
        proc = subprocess.Popen([lean,'-j1','-o',temp,path],cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,creationflags=subprocess.CREATE_NO_WINDOW|subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        observer = psutil.Process(proc.pid)
        try:
            while proc.poll() is None:
                try:
                    info = observer.memory_info()
                    peak = max(peak,info.peak_wset)
                except psutil.NoSuchProcess:
                    break
                if peak > 690*1024**2 or time.monotonic()-now > 90:
                    status = 'memory' if peak > 690*1024**2 else 'timeout'
                    proc.kill()
                    break
                time.sleep(.15)
        finally:
            if proc.poll() is None and status!='ok': proc.kill()
            proc.wait()
    if proc.returncode and status=='ok': status='error'
    if status=='ok': temp.replace(olean)
    with (D/'Serial154.csv').open('a',newline='',encoding='utf8') as out:
        csv.writer(out).writerow([name,status,round(time.monotonic()-now,2),round(peak/1024**2)])
    print(name,status,flush=True)
    return status

def must(name,code):
    if build(name,code) not in ('ok','cached'): raise RuntimeError(name)

must('SerialInventory','import PilotResult\nset_option pp.maxSteps 1000000\nset_option pp.deepTerms true\n#eval IO.println (reprStr SevenProof.afterPilot)\n#print axioms SevenProof.afterPilot_count\n')
raw=(D/'SerialInventory.log').read_text(encoding='utf8').split("'SevenProof")[0]
cores=ast.literal_eval(raw.strip())
assert len(cores)==154
f=(1<<718)-1-sum(1<<x for x in seed)
template=(D/'Pilot311.lean').read_text(encoding='utf8')
def prepare(k):
    i=keys.index(tuple(k))
    m=1
    for a in [718]+k: m |= m<<a | m<<(2*a)
    t=718+sum(k)
    xs=[x for x in range(1,718) if (f & ~(m>>t))>>x & 1]
    chunks=[xs[j:j+8] for j in range(0,len(xs),8)]
    lines=template.split('def k :')[0].replace('Pilot311',f'SerialCore{i}')
    eq=template.split('theorem eqp')[1].split('def g0')[0].replace('4723',str(t)).replace('false',str(592 in k).lower())
    lines+=f'def k : List Nat := {k}\ndef d : Nat := {hex(m)}\ndef f : Nat := {hex(f)}\ndef p := packedRow f d {t} {str(592 in k).lower()}\ntheorem eqp'+eq
    for j,c in enumerate(chunks):
        lines+=f'def g{j} : List Nat := {c}\ntheorem t{j} : g{j}.all p=true := by decide\n'
    lines+='def xs := '+' ++ '.join(f'g{j}' for j in range(len(chunks)))+'\n'
    lines+='theorem ok : check k=true := by\n  apply check_rows (xs:=xs) (by decide)\n  rw [eqp]\n  simp only [xs,List.all_append,Bool.true_and,'+','.join(f't{j}' for j in range(len(chunks)))+f']\n#print axioms ok\nend SevenProof.SerialCore{i}\n'
    return len(xs),i,lines

def checkpoint(ids):
    # Link short batches using a concrete residual at each boundary.
    previous = 'SerialAnchor'
    anchor = 'import PilotResult\nnamespace SevenProof.SerialAnchor\nset_option maxRecDepth 20000\ndef remaining : List (List Nat) := '+str(cores)+'\ntheorem eq_start : afterPilot=remaining := by decide\ntheorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by simpa only [eq_start] using cert\nend SevenProof.SerialAnchor\n'
    must(previous,anchor)
    used=[]
    for begin in range(0,len(ids),12):
        part=ids[begin:begin+12]
        used.extend(part)
        ns='SerialLink'+str(len(used))+'c'+str(part[-1])
        rest=[k for k in cores if keys.index(tuple(k)) not in used]
        src='import '+previous+'\n'+''.join(f'import SerialCore{i}\n' for i in part)+f'namespace SevenProof.{ns}\nset_option maxRecDepth 20000\nset_option Elab.async false\n'
        src+='def passed : List (List Nat) := ['+','.join(f'SerialCore{i}.k' for i in part)+']\n'
        src+='theorem validated : passed.all check=true := by\n  simp only [passed,List.all_cons,List.all_nil,Bool.true_and,'+','.join(f'SerialCore{i}.ok' for i in part)+']\n'
        src+='def remaining : List (List Nat) := '+str(rest)+'\n'
        src+=f'theorem eq_rest : {previous}.remaining.filter (fun k => !passed.contains k)=remaining := by decide\ntheorem count : remaining.length={len(rest)} := by decide\n'
        src+=f'theorem completes (cert : ∀ k∈remaining, check k=true) : ∀ k∈afterPilot, check k=true := by\n  apply {previous}.completes\n  intro k hk\n  by_cases e : k∈passed\n  · exact List.all_eq_true.mp validated k e\n  · apply cert\n    rw [← eq_rest]\n    simp [hk,e]\n#print axioms completes\n#print axioms count\nend SevenProof.{ns}\n'
        must(ns,src)
        previous=ns
    (D/'SerialLatest.txt').write_text(previous+'\n'+str([keys.index(tuple(k)) for k in rest]),encoding='utf8')

order=sorted(map(prepare,cores))
passed=[i for _,i,_ in order if (D/f'SerialCore{i}.olean').exists()]
if passed: checkpoint(passed)
for _,i,src in order:
    if i in passed: continue
    if time.monotonic()-start>1170: break
    status=build(f'SerialCore{i}',src)
    if status=='error': raise RuntimeError(f'SerialCore{i}')
    if status=='ok':
        passed.append(i)
        if len(passed)%12==0: checkpoint(passed)
if passed: checkpoint(passed)
print('remaining',154-len(passed),flush=True)
