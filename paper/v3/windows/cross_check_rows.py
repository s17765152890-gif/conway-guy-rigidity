"""Check the literal output of ExportRows.lean against an independent generator."""
from pathlib import Path
import hashlib
import sys
from gap_profile_check import T, starts, sequence, verify

def check(path):
    if not __debug__:
        raise RuntimeError('Assertions required')
    rows = {m: set() for m in range(1,9)}
    seq = sequence(82)
    for line in path.read_text(encoding='utf-8-sig').splitlines():
        m, s = line.split()
        m = int(m)
        n = 20 if m==1 else T(m+4)+4
        K = T(m+3)
        assert len(s)==n and set(s)<={'0','1','2'} and s[0]==s[2]=='1'
        f = tuple(int(c)-1 for c in s)
        assert f not in rows[m]
        assert sum(f)==1
        assert sum(a*(seq[n]-seq[i]) for i,a in enumerate(f))==-(2*seq[K]-50)
        rows[m].add(f)
    for m, got in rows.items():
        want = set(starts(m))
        assert got==want, (m,len(got-want),len(want-got))
        nrows, pairs, _ = verify(m)
        assert nrows==len(got)
        assert pairs==sum(2**(f.count(0)-2) for f in got)
        canonical = '\n'.join(sorted(''.join(str(x+1) for x in f) for f in got))
        print(f'm={m} nrows={nrows} pairs={pairs} SHA256={hashlib.sha256(canonical.encode()).hexdigest()}')
    print('LEAN-PYTHON ROWS PASS:',sum(map(len,rows.values())),
          'full signed words with exact support, value, bias and uniqueness')

if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("GapRows.txt"))

