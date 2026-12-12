"""Generate signed-difference certificates; Lean verifies each literal and inclusion."""
from itertools import combinations
from pathlib import Path
import os, subprocess, time
import psutil
d = Path(__file__).resolve().parent
root = d.parents[1]
lean = root/'.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean.exe'
env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[d,d.parent,root/'research-718-scale/seven-proof',root/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in (root/'.lake/packages').iterdir() if p.is_dir())])))
seed = [1120,1690,1975,2123,2200,2240,2260,2271,2277,2280,2282,2283,2284]
pairs = list(combinations(seed,2))
def build(name,source):
    src=d/(name+'.lean')
    obj=d/(name+'.olean')
    if src.exists() and src.read_text(encoding='utf8')!=source: raise ValueError(name)
    if src.exists() and obj.exists(): return
    src.write_text(source,encoding='utf8')
    now=time.monotonic()
    with (d/(name+'.log')).open('wb') as log:
        p=subprocess.Popen([lean,'-j1','-o',d/(name+'.tmp.olean'),src],env=env,cwd=root,stdout=log,stderr=subprocess.STDOUT,creationflags=subprocess.CREATE_NO_WINDOW|subprocess.BELOW_NORMAL_PRIORITY_CLASS)
        mon=psutil.Process(p.pid)
        while p.poll() is None:
            try:
                if mon.memory_info().peak_wset>750*1024**2 or time.monotonic()-now>90: p.kill();break
            except psutil.NoSuchProcess: break
            time.sleep(.2)
        p.wait()
    if p.returncode: raise RuntimeError(name)
    (d/(name+'.tmp.olean')).replace(obj)
    print(name,round(time.monotonic()-now,1),flush=True)
def part(i,a,b):
    k=[v for v in seed if v not in (a,b)]
    m=1
    for v in k: m |= m<<v | m<<(2*v)
    m >>= sum(k)
    xs=[v for v in range(2567) if not (m>>v)&1]
    gs=[xs[j:j+32] for j in range(0,len(xs),32)]
    s=f'namespace R{i}\ndef m : Nat := {hex(m)}\ntheorem mask : forbidden (core {a} {b})=m := by decide\n'
    for j,g in enumerate(gs):
        s+=f'def g{j} : List Nat := {g}\ntheorem pass{j} : g{j}.all (covers m {a} {b})=true := by decide\n'
    s+='def xs := '+' ++ '.join(f'g{j}' for j in range(len(gs)))+'\n'
    s+=f'theorem ok : CoreOK {a} {b} := by\n  intro x y lt cap ds\n  apply certify (xs:=xs) _ _ lt cap ds\n  · rw [mask]; decide\n  · rw [mask]; simp only [xs,List.all_append,Bool.true_and,'+','.join(f'pass{j}' for j in range(len(gs)))+']\n'
    return s+f'end R{i}\n'
groups=[]
for j in range(0,len(pairs),3):
    name=f'BoundRows{j}'
    s='import BoundCore\nnamespace JungMinimum\nopen Lower\nset_option maxRecDepth 20000\nset_option exponentiation.threshold 6000\nset_option Elab.async false\nset_option maxHeartbeats 2000000\n'
    for i in range(j,min(j+3,len(pairs))): s+=part(i,*pairs[i])
    build(name,s+'end JungMinimum\n')
    groups.append(name)
s=''.join('import '+name+'\n' for name in groups)+'namespace JungMinimum\nopen FixedTotal.Jung13\nset_option maxRecDepth 20000\n'
s+='def pairs : List (Nat × Nat) := ['+','.join(f'({a},{b})' for a,b in pairs)+']\n'
s+='theorem all_ok {ij : Nat × Nat} (h : ij∈pairs) : CoreOK ij.1 ij.2 := by\n  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h\n  rcases h with '+'|'.join('rfl' for _ in pairs)+'\n'+''.join(f'  · exact R{i}.ok\n' for i in range(78))
s+='theorem coverage : (SevenProof.pick 11 seed).all (fun k => pairs.any (fun ij => decide (core ij.1 ij.2=k)))=true := by decide\n'
s+='theorem pairs_valid : pairs.all (fun ij => decide (ij.1∈seed ∧ ij.2∈seed ∧ ij.1<ij.2))=true := by decide\n#print axioms all_ok\nend JungMinimum\n'
build('BoundTable',s)
