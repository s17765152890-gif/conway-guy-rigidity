"""Height 718, exactly seven entries from S. No randomized or external inputs."""
from itertools import combinations

S = (285, 433, 510, 550, 570, 581, 587, 590, 592, 593, 594)
FRESH = ((1 << 718) - 2) & ~sum(1 << x for x in S)

def extend(mask, offset, x):
    # The bit at offset+t marks t in the signed difference set.
    return mask | (mask << x) | (mask << (2*x)), offset + x

def allowed(mask, offset, lower):
    return FRESH & ~(mask >> offset) & ~((1 << (lower+1)) - 1)

def elements(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def search():
    results = []
    viable = 0
    for core in combinations(S, 7):
        mask, offset = 1, 0
        for x in core:
            mask, offset = extend(mask, offset, x)
        if (mask >> (offset+718)) & 1:
            continue
        viable += 1
        m, o = extend(mask, offset, 718)
        for x in elements(allowed(m, o, 0)):
            mx, ox = extend(m, o, x)
            for y in elements(allowed(mx, ox, x)):
                my, oy = extend(mx, ox, y)
                for z in elements(allowed(my, oy, y)):
                    values = tuple(sorted((*core, x, y, z, 718)))
                    sums = {0}
                    for v in values:
                        sums |= {t+v for t in sums}
                    assert len(sums) == 2048
                    results.append(values)
    print("cores=330 viable_with_718=", viable, "solutions=", len(results))
    for values in sorted(results):
        print(values)

if __name__ == "__main__":
    search()
