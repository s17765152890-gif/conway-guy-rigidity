from itertools import combinations, product

seed = (285, 433, 510, 550, 570, 581, 587, 590, 592, 593, 594)

def distinct(values):
    bits = 1
    for x in values:
        extra = bits << x
        if bits & extra:
            return False
        bits |= extra
    return True

assert distinct(seed) and distinct([3, 5, 6, 7]) and not distinct([1, 2, 3])
tested = hits = 0
base = tuple(x - 1 for x in seed)
for count in range(4):
    for indices in combinations(range(len(seed)), count):
        for offsets in product((-2, -1, 1, 2), repeat=count):
            values = list(base)
            for i, offset in zip(indices, offsets):
                values[i] += offset
            if max(values) >= 594 or sorted(set(values)) != values:
                continue
            tested += 1
            if distinct(values):
                hits += 1
                print("witness", values)
print(f"11 elements; seed translated by -1; at most 3 changed; radius 2; maximum < 594; tested={tested}; hits={hits}")

