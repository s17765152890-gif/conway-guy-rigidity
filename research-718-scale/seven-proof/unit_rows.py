from pathlib import Path
p=Path('finish_eleven.py');s=p.read_text(encoding='utf8');a=s.index('                must(small,');b=s.index('    trace_name',a)
s=s[:a]+'''                number=j+off
                previous_failure=any(r[0]==small and r[1] in ("timeout","memory") for r in csv.reader((D/"Serial154.csv").open()))
                if not previous_failure and build(small,part_source([g])) in ("ok","cached"):
                    imports.append(small)
                    continue
                sub=ast.literal_eval(g.split(":=",1)[1].splitlines()[0].strip())
                defs=g.split("theorem")[0]
                facts=[]
                for x in sub:
                    fact=f"px{x}"
                    defs+=f"theorem {fact} : p {x}=true := by decide\\n"
                    facts.append(fact)
                defs+=f"theorem t{number} : g{number}.all p=true := by simp only [g{number},List.all_cons,List.all_nil,Bool.true_and,"+",".join(facts)+"]\\n"
                unit=f"SplitUnits{i}g{number}"
                must(unit,part_source([defs]))
                imports.append(unit)
'''+s[b:];p.write_text(s,encoding='utf8')
