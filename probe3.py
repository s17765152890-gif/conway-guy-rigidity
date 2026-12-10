"""Three-replacement probe (n=11, 165 eight-element cores) & Conway-Guy double-band check (n=5..15).
Deterministic, dual-verified, budget 30 CPU seconds.
"""
from itertools import combinations
from time import process_time

S = (285, 433, 510, 550, 570, 581, 587, 590, 592, 593, 594)
A005318 = (0, 1, 2, 4, 7, 13, 24, 44, 84, 161, 309, 594, 1164, 2284, 4484, 8807, 17305, 34301)
LIMIT = 718
start = process_time()


def diff_mask(core):
    m = 1
    tot = 0
    for a in core:
        m = m | (m << a) | (m << (2 * a))
        tot += a
    return m >> tot


def triples_bitset(core, cap):
    bits = 1
    for a in core:
        assert not (bits & (bits << a))
        bits |= bits << a
    avail = [x for x in range(1, cap + 1) if not (bits & (bits << x))]
    out = set()
    na = len(avail)
    for i in range(na):
        x = avail[i]
        b1 = bits | (bits << x)
        ys = [avail[j] for j in range(i + 1, na) if not (b1 & (b1 << avail[j]))]
        ny = len(ys)
        for j in range(ny):
            y = ys[j]
            b2 = b1 | (b1 << y)
            for k in range(j + 1, ny):
                z = ys[k]
                if not (b2 & (b2 << z)):
                    out.add((x, y, z))
    return out


def triples_diff(core, cap):
    m = diff_mask(core)
    free = [x for x in range(1, cap + 1) if not ((m >> x) & 1)]
    out = set()
    nf = len(free)
    for i in range(nf):
        x = free[i]
        # Differences of core + {x}
        mx = m | (m << x) | (m >> x)
        # Positive differences x - d for d in m with d < x:
        # Equivalently compute via bitmask of shifted signed sums of core+{x}
        # Keep it dead-simple and independent: use diff_mask(core + (x,))
        mx = diff_mask((*core, x))
        ys = [free[j] for j in range(i + 1, nf) if not ((mx >> free[j]) & 1)]
        ny = len(ys)
        for j in range(ny):
            y = ys[j]
            for k in range(j + 1, ny):
                z = ys[k]
                if not ((mx >> z) & 1) and not ((mx >> (z - y)) & 1) and not ((mx >> (y + z)) & 1):
                    out.add((x, y, z))
    return out


def main():
    answers = set()
    for core in combinations(S, 8):
        if process_time() - start > 30:
            raise TimeoutError("Incomplete run")
        t1 = triples_bitset(core, LIMIT)
        t2 = triples_diff(core, LIMIT)
        assert t1 == t2, f"Mismatch on core {core}"
        answers.update(tuple(sorted((*core, *p))) for p in t1)
    assert S in answers
    answers.remove(S)
    min_max = min(max(a) for a in answers)
    overlap8 = sorted(a for a in answers if len(set(a) & set(S)) == 8)
    print(f"cores=165; cap={LIMIT}; non_seed={len(answers)}; min_max={min_max}; overlap8_new={len(overlap8)}")
    for a in overlap8:
        dropped = sorted(set(S) - set(a))
        added = sorted(set(a) - set(S))
        print(f"  overlap=8: {a} | drop={dropped} -> add={added}")

    print("\nConway-Guy C_{n-2} double forbidden-band check (n=5..15):")
    for n in range(5, 16):
        un = A005318[n]
        Sn = sorted(un - A005318[k] for k in range(n))
        a0, a1 = Sn[0], Sn[1]
        m = diff_mask(Sn[2:])
        b1_ok = all((m >> d) & 1 for d in range(1, a1 - a0))
        b2_ok = all((m >> d) & 1 for d in range(a1 + 1, a0 + a1))
        hole_ok = not ((m >> (a0 + a1)) & 1)
        assert b1_ok and b2_ok and hole_ok
        print(f"  n={n:2d}: u_n={un:4d}, a0={a0:4d}, a1={a1:4d}, a0+a1={a0+a1:5d}, 3(a1-a0)-a1={3*(a1-a0)-a1:3d}")
    print(f"elapsed={process_time() - start:.2f}s")


if __name__ == "__main__":
    main()
