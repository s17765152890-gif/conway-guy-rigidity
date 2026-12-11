from pathlib import Path
p=Path('finish_eleven.py')
s=p.read_text(encoding='utf8')
a=s.index('        must(name,')
b=s.index('    trace_name',a)
s=s[:a]+'''        def part_source(group):
            return f"import {base}\\nnamespace SevenProof.{ns}\\nset_option Elab.async false\\nset_option maxRecDepth 10000\\nset_option exponentiation.threshold 4096\\n" + "".join(group) + f"end SevenProof.{ns}\\n"
        failed_before = any(r[0]==name and r[1] in ("timeout","memory") for r in csv.reader((D/"Serial154.csv").open()))
        if not failed_before and build(name,part_source(parts[j:j+4])) in ("ok","cached"):
            imports.append(name)
        else:
            for off,g in enumerate(parts[j:j+4]):
                small=f"SplitSmall{i}g{j+off}"
                must(small,part_source([g]))
                imports.append(small)
'''+s[b:]
p.write_text(s,encoding='utf8')
