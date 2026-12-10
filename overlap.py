"""Exact two-replacement experiment. Deterministic, budget 60 CPU seconds."""
from itertools import combinations
from time import process_time

S = (285, 433, 510, 550, 570, 581, 587, 590, 592, 593, 594)
LIMIT = 718
start = process_time()

def insertions(core):
    sums = [0]
    for a in core:
        sums += [t + a for t in sums]
    assert len(set(sums)) == 512
    differences = {a - b for a in sums for b in sums}
    free = [a for a in range(1, LIMIT + 1) if a not in differences]
    return {(x, y) for x, y in combinations(free, 2)
            if y - x not in differences and x + y not in differences}

def independent(core):
    # Each bit marks an attained subset sum. Reject duplicate sums on insertion.
    bits = 1
    for a in core:
        assert not bits & (bits << a)
        bits |= bits << a
    available = [x for x in range(1, LIMIT + 1) if not bits & (bits << x)]
    result = set()
    for i, x in enumerate(available):
        extended = bits | (bits << x)
        for y in available[i + 1:]:
            if not extended & (extended << y):
                result.add((x, y))
    return result

answers = set()
for core in combinations(S, 9):
    if process_time() - start > 60:
        raise TimeoutError("Incomplete run")
    pairs = insertions(core)
    assert pairs == independent(core)
    answers.update(tuple(sorted((*core, *p))) for p in pairs)
assert S in answers
answers.remove(S)
assert answers
for a in sorted(answers):
    print(a)
print("cores=55; cap=", LIMIT, "distinct alternatives=", len(answers),
      "minimum=", min(max(a) for a in answers))
