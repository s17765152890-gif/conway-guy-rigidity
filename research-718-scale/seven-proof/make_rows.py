from pathlib import Path
import sys

d = Path(__file__).resolve().parent
seed = [285,433,510,550,570,581,587,590,592,593,594]
base = [718,570,581,587,590,592,593,594]
f = (1 << 718) - 1 - sum(1 << s for s in seed)
m = 1
for a in base:
    m = m | (m << a) | (m << (2*a))
t = sum(base)
xs = [x for x in range(1,718) if f >> x & 1 and not (m >> (t+x) & 1)]
def make(i):
    rowxs = xs[i*8:(i+1)*8]
    lines = ['import CachedRow','namespace SevenProof','set_option Elab.async false','set_option maxRecDepth 10000','set_option exponentiation.threshold 4096']
    for x in rowxs:
        mx = m | (m << x) | (m << (2*x))
        allowed = f & ~((mx >> (t+x)) | ((1 << (x+1))-1))
        ys = [y for y in range(718) if allowed >> y & 1]
        lines.extend([f'theorem fast_{x} : row heavy {x}=true := by',
            f'  apply cached_row (m:=0x{mx:x}) (t:={t+x}) (a:=0x{allowed:x}) (special:={str(x==148).lower()}) fresh_lit (by decide) (by decide) (by decide) (by decide)',
            f'  rw [trace_all _ _ _ {ys} (by decide)]',
            '  decide'])
    lines.append('end SevenProof')
    (d / f'Fast{i}.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8')
for arg in sys.argv[1:]:
    make(int(arg))
