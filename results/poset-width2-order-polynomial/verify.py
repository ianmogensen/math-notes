import json
from itertools import combinations
from math import factorial
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prefixes(chain):
    masks = [0]
    for x in chain:
        masks.append(masks[-1] | (1 << x))
    return masks


def verify(w):
    a, b = w['increasing_chains']
    n = len(a) + len(b)
    require(a and b and all(type(x) is int for x in a + b) and sorted(a + b) == list(range(n)), 'invalid ground set or chain partition')
    rel = set()
    pred = [0] * n
    for x, y in w['strict_comparabilities_lower_first']:
        require(type(x) is int and type(y) is int and 0 <= x < n and 0 <= y < n and x != y, 'invalid strict pair')
        rel.add((x, y))
        pred[y] |= 1 << x
    require(a == list(range(24)) and b == list(range(24, 56)), 'wrong chains')
    expected = set(combinations(a, 2)) | set(combinations(b, 2))
    expected.update((u, v) for u in a[:2] for v in b[20:])
    expected.add((a[2], b[31]))
    require(rel == expected, 'relation differs from the poset in the note')
    for x, y in rel:
        require(pred[x] & ~pred[y] == 0, 'strict relation fails transitivity')
    for chain in (a, b):
        require(all(pair in rel for pair in combinations(chain, 2)), 'invalid increasing chain')
    x, y = w['incomparable_pair']
    require(type(x) is int and type(y) is int and 0 <= x < n and 0 <= y < n and x != y and (x,y) not in rel and (y,x) not in rel, 'invalid antichain')

    # Every lower ideal intersects each chain in a prefix. Test downward closure.
    ideals = []
    for left in prefixes(a):
        for right in prefixes(b):
            mask = left | right
            if all(not (mask >> x & 1) or pred[x] & ~mask == 0 for x in range(n)):
                ideals.append(mask)
    require(len(ideals) == 800, 'wrong ideal count')
    sub = [[j for j, small in enumerate(ideals) if small & ~large == 0] for large in ideals]
    full = ideals.index((1 << n) - 1)
    ways = [int(mask == 0) for mask in ideals]
    values = [ways[full]]
    for _ in range(n):
        # Append the sublevel ideal at the next alphabet value. Equality is allowed.
        ways = [sum(ways[j] for j in row) for row in sub]
        values.append(ways[full])
    require(values == w['weak_map_counts_from_alphabet_size_zero'], 'weak-map count mismatch')

    # Newton interpolation in the falling-factorial basis, scaled by n!.
    scaled = [0] * (n + 1)
    basis = [1]
    differences = values
    for k in range(n + 1):
        weight = differences[0] * (factorial(n) // factorial(k))
        for d, coefficient in enumerate(basis):
            scaled[d] += weight * coefficient
        differences = [v - u for u, v in zip(differences, differences[1:])]
        basis = [u - k * v for u, v in zip([0] + basis, basis + [0])]
    require(scaled == w['factorial_scaled_coefficients_ascending'], 'scaled polynomial mismatch')
    require(scaled[1] == -2158285243283184631434406910583851405166215869910533275648000000000000,
            'linear coefficient differs from the note')
    return f'Width 2, {n} elements, {len(ideals)} ideals, scaled linear coefficient {scaled[1]}. All counts and coefficients agree.'


if __name__ == "__main__":
    path = Path(__file__).with_name("witness.json")
    print(verify(json.loads(path.read_text(encoding="utf-8-sig"))))
