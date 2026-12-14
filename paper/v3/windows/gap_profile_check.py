"""Independent exact checks of the *generated* first-collision rows only.
No subset search and no scan across dimensions. Python 3.9+.
The three seeds below are digits 1-t, in increasing order, with 0 and 2 blank.
The final f=-t uses the y-minus-x orientation (coefficient sum +1).
"""
from math import comb, isqrt
from itertools import combinations
from collections import Counter


def T(r):
    return r * (r+1) // 2


def sequence(n):
    # Least k with T(k) >= j-1, i.e. T(k-1)+2 <= j <= T(k)+1.
    u = [0, 1]
    for j in range(2, n+1):
        k = (isqrt(8*(j-2)+1)-1)//2 + 1
        assert T(k-1)+2 <= j <= T(k)+1
        u.append(2*u[-1]-u[j-k-1])
    return u


def root(s):
    return tuple(0 if i in (0, 2) else 1-int(x) for i, x in enumerate(s))


A, B, C = map(root, ('0001020002', '0000020202', '0001020012'))
single = (0,-1,0,0,-1,1,-1,-1,-1,1,-1,-1,-1,1,1,1,1,1,1,1)


def generate(r, i):
    """Backtracking in the ordered pivot index i=K-z."""
    if i <= 0 or i >= r:
        return
    if r == 4:
        if i == 2:
            yield A
        if i == 1:
            yield B
            yield C
        return
    for j in range(1, min(i, r-2)+1):
        # j=K-b is the next i. b gives a unique pivot in this block.
        h, k, z, b = T(r-1), T(r), T(r)-i, T(r)-j
        assert h < z <= b < k
        tail = (1,) + (0,)*(z-h-1) + (1,)*(b-z) + (-1,) + (0,)*(k-1-b)
        for word in generate(r-1, j):
            yield word + tail


def starts(m):
    if m == 1:
        yield single
        return
    r = m+3
    for t in generate(r, r-1):
        yield tuple(-x for x in t) + (-1,-1) + (1,)*(r+3)


def reflected(k, c):
    return comb(2*k+c,k) - (comb(2*k+c,k-2) if k>=2 else 0)


def verify(m):
    K = T(m+3)
    n = 20 if m==1 else T(m+4)+4
    u = sequence(n)
    delta = u[K]-24
    x, y = u[n]-delta, u[n]-2+delta
    held = [j for j in range(n) if j not in (0,2)]
    seen, counts = set(), Counter()
    nz = Counter()
    classes = Counter()
    actual = Counter()
    pair_set = set()
    sums_seen = set()
    pairs = 0
    for f in starts(m):
        assert len(f)==n and f[0]==f[2]==0 and set(f)<={-1,0,1}
        assert sum(f)==1
        assert sum(f[i]*u[i] for i in held)==u[n]+2*u[K]-50
        left = y + sum(u[n]-u[i] for i in held if f[i]==1)
        right = x + sum(u[n]-u[i] for i in held if f[i]==-1)
        assert left==right and f not in seen
        seen.add(f)
        z = sum(f[i]==0 for i in held)
        nz[z] += 1
        reduced = (f.count(1)+1, f.count(-1)+1)
        assert reduced[0]==reduced[1]+1
        if m==1:
            assert reduced==(10,9)
        else:
            assert reduced[1]==2*m+(8 if tuple(-v for v in f[:10])==B else 7)
        for common in range(z+1):
            classes[common,reduced[1]]+=comb(z,common)
        if m<=4:
            # Enumerate just the shared part of each certified code, never all subsets.
            core = [u[n]-u[i] for i in held]
            assert len(set(core+[x,y]))==n
            l0 = {y} | {u[n]-u[i] for i in held if f[i]==1}
            r0 = {x} | {u[n]-u[i] for i in held if f[i]==-1}
            free = [u[n]-u[i] for i in held if f[i]==0]
            for k in range(z+1):
                for sel in combinations(free,k):
                    l, r = frozenset(l0.union(sel)), frozenset(r0.union(sel))
                    assert sum(l)==sum(r) and len(l&r)==k
                    assert len(l)==len(r)+1 and y in l-r and x in r-l
                    assert (l,r) not in pair_set and sum(l) not in sums_seen
                    pair_set.add((l,r))
                    sums_seen.add(sum(l))
                    actual[k,len(r)-k]+=1
        pairs += 1 << z
        if m>=2:
            w = tuple(-v for v in f[:10])
            assert w in (A,B,C)
            assert z==T(m)-(3 if w==B else 1)
            counts[w]+=1
    if m==1:
        assert len(seen)==1 and pairs==2
    else:
        a, b = reflected(m-2,1), reflected(m-2,2)
        assert (counts[A],counts[B],counts[C])==(a,b,b)
        assert len(seen)==a+2*b
        assert pairs==(1<<(T(m)-3))*(4*a+5*b)
        expected = Counter()
        for q,count,cap in ((7,a+b,T(m)-1),(8,b,T(m)-3)):
            for k in range(cap+1):
                expected[k,2*m+q]=count*comb(cap,k)
        assert classes==expected
    if m<=4:
        assert actual==classes and len(pair_set)==len(sums_seen)==pairs
    assert sum(classes.values())==pairs
    return len(seen), pairs, dict(sorted(nz.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for m in range(1,9):
        rows, pairs, free = verify(m)
        print(f'm={m}: rows={rows}, pairs={pairs}, free-slot histogram={free}')
    print('PASS: actual subset pairs and doubled values m=1..4, joint profile m=1..8')
    print('PASS: full words, pinned slots, signed count +1, exact value, uniqueness, root classes, pair formula')

