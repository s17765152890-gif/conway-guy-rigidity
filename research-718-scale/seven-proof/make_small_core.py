from pathlib import Path
from itertools import combinations
import sys
d = Path(__file__).resolve().parent
seed = [285,433,510,550,570,581,587,590,592,593,594]
f = (1 << 718) - 1 - sum(1 << x for x in seed)
cores = list(combinations(seed,7))
for arg in sys.argv[1:]:
    i = int(arg)
    k = list(cores[i])
    b = [718]+k
    m = 1
    for x in b:
        m |= (m << x) | (m << (2*x))
    h = f & ~(m >> sum(b))
    xs = [x for x in range(1,718) if (h >> x) & 1]
    chunks = [xs[j:j+8] for j in range(0,len(xs),8)]
    lines = ['import Rows','namespace SevenProof',f'namespace Core{i}','set_option Elab.async false','set_option maxRecDepth 10000','set_option exponentiation.threshold 4096',f'def k : List Nat := {k}']
    for j,c in enumerate(chunks):
        lines += [f'def part{j} : List Nat := {c}',
                  f'theorem pass{j} : part{j}.all (row k)=true := by decide']
    parts = ' ++ '.join(f'part{j}' for j in range(len(chunks))) or '[]'
    facts = ','.join(f'pass{j}' for j in range(len(chunks)))
    lines += [f'def xs := {parts}',
              'theorem ok : check k=true := by',
              '  apply check_rows (xs:=xs) (by decide)',
              f'  simp only [xs,List.all_append,{facts},Bool.true_and]',
              '#print axioms ok',f'end Core{i}','end SevenProof']
    (d/f'Core{i}.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8')
