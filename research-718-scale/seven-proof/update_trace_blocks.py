from pathlib import Path
p=Path('finish_eleven.py')
s=p.read_text(encoding='utf8')
a=s.index('    joined =')
b=s.index('    modules.append(joined)',a)
s=s[:a]+'''    trace_name = f"SplitTrace{i}"
    xs = [x for block in re.findall(r"def g\\d+ : List Nat := (\\[[^\\]]*\\])", rows) for x in ast.literal_eval(block)]
    masks = [sum(1 << x for x in xs[j:]) for j in range(0,len(xs),24)]+[0]
    tr = f"import SegmentTrace\\nimport {base}\\nnamespace SevenProof.{ns}\\nset_option maxRecDepth 20000\\nset_option Elab.async false\\nset_option exponentiation.threshold 4096\\n"
    tr += f"theorem tail{len(masks)-1} : trace {718-len(xs)} 0=some [] := by decide\\n"
    for j in reversed(range(len(masks)-1)):
        a=j*24
        block=xs[a:a+24]
        tr+=f"theorem tail{j} : trace {718-a} {hex(masks[j])}=some {xs[a:]} := by\\n  exact trace_glue (n:={len(block)}) (xs:={block}) (by decide) tail{j+1}\\n"
    tr+=f"theorem trace_ok : trace 718 (allowed (718::k) 0)=some {xs} := by\\n  rw [show allowed (718::k) 0={hex(masks[0])} by decide]\\n  exact tail0\\nend SevenProof.{ns}\\n"
    must(trace_name,tr)
    joined = f"SplitVerified{i}"
    final=final.replace("apply check_rows (xs:=xs) (by decide)","apply check_rows (xs:=xs) trace_ok")
    must(joined, "".join(f"import {m}\\n" for m in [trace_name]+imports) + f"namespace SevenProof.{ns}\\nset_option maxRecDepth 20000\\ndef xs :="+final)
'''+s[b:]
p.write_text(s,encoding='utf8')
