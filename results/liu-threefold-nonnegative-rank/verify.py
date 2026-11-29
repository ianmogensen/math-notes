"""Check the 41-generator nonnegative factorization using integers."""
from itertools import product

L = 10**6
LABELS = range(3)
VERTICES = tuple(product(range(6), range(2)))
EDGES = tuple(
    (j, (j, a), ((j + 1) % 6, b))
    for j, a, b in product(range(6), range(2), range(2))
)
WIDTH = len(EDGES)
BLOCKS = range(3)


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def expected_block(t, shifted_vertex):
    """Generate a source column directly from Liu's formula (3.1)."""
    return tuple(
        int((kind - 2 * t) % 6 in (2, 3, 4))
        + L * int(shifted_vertex == left or shifted_vertex == right)
        for kind, left, right in EDGES
    )


def support_in_blocks(values, blocks):
    return tuple(
        block * WIDTH + row
        for block in blocks
        for row in values
    )


def dictionary_supports():
    """Each generator is a zero-one vector, stored by its support."""
    stars = {
        v: tuple(row for row, (_, left, right) in enumerate(EDGES) if v in (left, right))
        for v in VERTICES
    }
    parts = {
        s: tuple(row for row, (kind, _, _) in enumerate(EDGES) if kind == 2 * s)
        for s in LABELS
    }
    generators = {
        ("star", b, v): support_in_blocks(stars[v], (b,))
        for b, v in product(BLOCKS, VERTICES)
    }
    generators.update({("shared", s): support_in_blocks(parts[s], (0, 1)) for s in LABELS})
    generators.update({("last", s): support_in_blocks(parts[s], (2,)) for s in (0, 1)})
    return generators


def coefficients(key):
    labels = tuple(t for t, _ in key)
    shared = next(s for s in LABELS if s not in labels[:2])
    last = next(s for s in (0, 1) if s != labels[2])
    yield ("shared", shared), 1
    yield ("last", last), 1
    for b, ((t, shift), s) in enumerate(zip(key, (shared, shared, last))):
        cluster = (2 * t + (4 if s == (t + 1) % 3 else 3)) % 6
        for twin in (0, 1):
            yield ("star", b, (cluster, twin)), 1
        if shift is not None:
            yield ("star", b, shift), L


def main():
    columns = {key: expected_block(*key) for key in product(LABELS, (None,) + VERTICES)}
    generators = dictionary_supports()
    require(WIDTH == 24 and len(set(columns.values())) == 39, "Wrong source matrix shape")
    require(len(generators) == len(set(generators.values())) == 41, "Wrong dictionary size")
    for count, selection in enumerate(product(columns, repeat=3), start=1):
        expected = sum((columns[key] for key in selection), ())
        actual = [0] * (3 * WIDTH)
        for generator, coefficient in coefficients(selection):
            require(coefficient >= 0, f"Negative factor entry for {selection}")
            for row in generators[generator]:
                actual[row] += coefficient
        require(tuple(actual) == expected, f"Factorization mismatch at {selection}")
    require(count == 59_319, "Wrong product column count")
    print(f"Verified all {count:,} columns ({3 * WIDTH} rows) with {len(generators)} generators.")


if __name__ == "__main__":
    main()
