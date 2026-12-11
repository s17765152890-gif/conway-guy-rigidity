"""Finish the last 11 cores, reusing all prior .olean files. Run in seven-proof."""
from pathlib import Path
import re

# Reuse the serial monitor and its 90-second / 690 MiB limits.
runner = Path(__file__).with_name("serial154.py").read_text(encoding="utf8")
exec(compile(runner.split("order=sorted(map(prepare,cores))")[0], "serial154.py", "exec"))
last = [126,130,131,137,183,189,203,209,221,293,314]
modules = []
for i in last:
    ns = f"SerialCore{i}"
    if (D/(ns+".olean")).exists():
        modules.append(ns)
        continue
    _, _, full = prepare(list(keys[i]))
    header, tail = full.split("def g0 ", 1)
    rows, final = ("def g0 "+tail).split("def xs :=", 1)
    base = f"SplitBase{i}"
    must(base, header + f"end SevenProof.{ns}\n")
    parts = re.findall(r"def g\d+ .*?\n.*?\n", rows)
    assert "".join(parts) == rows
    imports = []
    for j in range(0,len(parts),4):
        name = f"SplitPart{i}x{j}"
        def part_source(group):
            return f"import {base}\nnamespace SevenProof.{ns}\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option exponentiation.threshold 4096\n" + "".join(group) + f"end SevenProof.{ns}\n"
        failed_before = any(r[0]==name and r[1] in ("timeout","memory") for r in csv.reader((D/"Serial154.csv").open()))
        if not failed_before and build(name,part_source(parts[j:j+4])) in ("ok","cached"):
            imports.append(name)
        else:
            for off,g in enumerate(parts[j:j+4]):
                small=f"SplitSmall{i}g{j+off}"
                number=j+off
                previous_failure=any(r[0]==small and r[1] in ("timeout","memory") for r in csv.reader((D/"Serial154.csv").open()))
                if not previous_failure and build(small,part_source([g])) in ("ok","cached"):
                    imports.append(small)
                    continue
                sub=ast.literal_eval(g.split(":=",1)[1].splitlines()[0].strip())
                defs=g.split("theorem")[0]
                facts=[]
                for x in sub:
                    fact=f"px{x}"
                    defs+=f"theorem {fact} : p {x}=true := by decide\n"
                    facts.append(fact)
                defs+=f"theorem t{number} : g{number}.all p=true := by simp only [g{number},List.all_cons,List.all_nil,Bool.true_and,"+",".join(facts)+"]\n"
                unit=f"SplitUnits{i}g{number}"
                must(unit,part_source([defs]))
                imports.append(unit)
    trace_name = f"SplitTrace{i}"
    xs = [x for block in re.findall(r"def g\d+ : List Nat := (\[[^\]]*\])", rows) for x in ast.literal_eval(block)]
    masks = [sum(1 << x for x in xs[j:]) for j in range(0,len(xs),24)]+[0]
    tr = f"import SegmentTrace\nimport {base}\nnamespace SevenProof.{ns}\nset_option maxRecDepth 20000\nset_option Elab.async false\nset_option exponentiation.threshold 4096\n"
    tr += f"theorem tail{len(masks)-1} : trace {718-len(xs)} 0=some [] := by decide\n"
    for j in reversed(range(len(masks)-1)):
        a=j*24
        block=xs[a:a+24]
        tr+=f"theorem tail{j} : trace {718-a} {hex(masks[j])}=some {xs[a:]} := by\n  exact trace_glue (n:={len(block)}) (xs:={block}) (by decide) tail{j+1}\n"
    tr+=f"theorem trace_ok : trace 718 (allowed (718::k) 0)=some {xs} := by\n  rw [show allowed (718::k) 0={hex(masks[0])} by decide]\n  exact tail0\nend SevenProof.{ns}\n"
    must(trace_name,tr)
    joined = f"SplitVerified{i}"
    final=final.replace("apply check_rows (xs:=xs) (by decide)","apply check_rows (xs:=xs) trace_ok")
    must(joined, "".join(f"import {m}\n" for m in [trace_name]+imports) + f"namespace SevenProof.{ns}\nset_option maxRecDepth 20000\ndef xs :="+final)
    modules.append(joined)
    print("split certificate complete",i,flush=True)

anchor = "SerialLink143c164"
source = f"import {anchor}\n" + "".join(f"import {m}\n" for m in modules)
source += """namespace SevenProof
open Lower
set_option maxRecDepth 20000
/-- Every enumeration of an eleven-element set of positive integers satisfies
the conclusion if its maximum is 718, exactly seven seed elements occur,
and the sums of its subsets are pairwise distinct. -/
theorem seven_retained_forces_scale {A : List Nat}
    (distinct : A.Nodup) (size : A.length = 11)
    (positive : ∀ a ∈ A, 0 < a)
    (attains : 718 ∈ A) (upper : ∀ a ∈ A, a ≤ 718)
    (retained : (seed.filter A.contains).length = 7)
    (distinct_sums : (sums A).Nodup) :
    148 ∈ A ∧ 296 ∈ A ∧ 592 ∈ A := by
  apply forced_afterPilot _ distinct size attains positive upper retained distinct_sums
  apply SerialLink143c164.completes
  apply List.all_eq_true.mp
  have coverage : SerialLink143c164.remaining = ["""
source += ",".join(f"SerialCore{i}.k" for i in last) + "] := by decide\n"
source += "  simp only [coverage,List.all_cons,List.all_nil,Bool.true_and," + ",".join(f"SerialCore{i}.ok" for i in last)+"]\n#print axioms seven_retained_forces_scale\nend SevenProof\n"
must("SevenScaleFinal",source)
(D/"SerialLatest.txt").write_text("SevenScaleFinal\n[]\n",encoding="utf8")
