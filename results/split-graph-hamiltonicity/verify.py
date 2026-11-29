"""Exact finite checks for the three split graphs in the note."""
from itertools import combinations
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def mask_of(vertices):
    return sum(1 << v for v in vertices)


def connected(adj, remaining):
    seen = pending = remaining & -remaining
    while pending:
        bit = pending & -pending
        pending ^= bit
        new = adj[bit.bit_length() - 1] & remaining & ~seen
        seen |= new
        pending |= new
    return seen == remaining


def has_spanning_path(adj, start, finish):
    """Subset DP, used only on the 20-vertex graph."""
    full = (1 << len(adj)) - 1
    endpoints = [0] * (full + 1)
    endpoints[1 << start] = 1 << start
    finish_bit = 1 << finish
    for visited in range(1 << start, full):
        if visited & finish_bit or not endpoints[visited]:
            continue
        remaining = full ^ visited
        if remaining != finish_bit:
            remaining &= ~finish_bit
        for last in bits(endpoints[visited]):
            for nxt in bits(adj[last] & remaining):
                nxt_bit = 1 << nxt
                endpoints[visited | nxt_bit] |= nxt_bit
    return bool(endpoints[full] & finish_bit)


def difference_rows(n, offsets, difference):
    return tuple(
        tuple(n + j for j in range(n) if difference(i, j) in offsets)
        for i in range(n)
    )


def cyclic_witness():
    rows = difference_rows(10, range(6), lambda i, j: (j - i) % 10)
    data = json.loads(Path(__file__).with_name("witness.json").read_text(encoding="utf-8"))
    require(data["clique_vertices"] == list(range(10)), "Saved clique differs")
    require(data["independent_vertices"] == list(range(10, 20)), "Saved independent set differs")
    require(data["connectivity_parameter"] == 6, "Saved parameter differs")
    require(data["prescribed_path_endpoints"] == [0, 1], "Saved endpoints differ")
    saved_rows = data["independent_neighbors_by_clique_vertex"]
    require(set(saved_rows) == {str(i) for i in range(10)}, "Saved row keys differ")
    require(tuple(tuple(sorted(saved_rows[str(i)])) for i in range(10)) == rows,
            "Saved adjacency differs from the cyclic construction")
    return rows


def check_witness(name, r, rows, exact_intersection=None, check_path_by_dp=False):
    n = len(rows)
    vertices = range(2 * n)
    clique = mask_of(range(n))
    independent = mask_of(range(n, 2 * n))
    full = clique | independent
    adj = [0] * (2 * n)
    for u, row in enumerate(rows):
        require(len(row) == r and len(set(row)) == r, f"{name}: invalid cross degree")
        require(all(n <= v < 2 * n for v in row), f"{name}: invalid cross edge")
        adj[u] = (clique ^ (1 << u)) | mask_of(row)
        for v in row:
            adj[v] |= 1 << u

    for v in range(n, 2 * n):
        require(adj[v].bit_count() == r and not (adj[v] & independent),
                f"{name}: invalid independent vertex {v}")
    for u, v in combinations(range(n), 2):
        common = (adj[u] & adj[v] & independent).bit_count()
        if exact_intersection is not None:
            require(common == exact_intersection, f"{name}: wrong difference-set intersection")
        require(common >= 2, f"{name}: failed common-neighbor condition")

    cuts = 0
    for size in range(r):
        for cut in combinations(vertices, size):
            require(connected(adj, full ^ mask_of(cut)), f"{name}: disconnecting cut {cut}")
            cuts += 1

    leaf_sets = 0
    for c in vertices:
        for leaves in combinations(bits(adj[c]), r + 1):
            leaf_mask = mask_of(leaves)
            # Each edge contributes two to the sum of induced degrees.
            degree_sum = sum((adj[v] & leaf_mask).bit_count() for v in leaves)
            if degree_sum < 4:
                raise AssertionError(f"{name}: forbidden induced star at {c}, leaves {leaves}")
            leaf_sets += 1

    # A spanning path from 0 to 1 would place every independent vertex in a
    # distinct gap between clique vertices. This checks the obstruction for
    # all orders of the vertices, even when subset DP is too large.
    require(0 != 1 and all(clique & (1 << v) for v in (0, 1)), f"{name}: invalid endpoints")
    require(independent.bit_count() > clique.bit_count() - 1, f"{name}: no gap obstruction")
    if check_path_by_dp:
        require(not has_spanning_path(adj, 0, 1), f"{name}: spanning 0-to-1 path found")
    order_note = "meets conjecture order" if len(vertices) >= 2 * r + 7 else "threshold bound only"
    print(f"{name}: {len(vertices)} vertices, r={r}, {cuts:,} cuts, {leaf_sets:,} leaf sets, "
          f"no spanning 0-to-1 path ({order_note}).")


def main():
    fano = difference_rows(7, {0, 3, 5, 6}, lambda i, j: (j - i) % 7)
    biplane = difference_rows(16, {0, 8, 4, 2, 1, 15}, lambda i, j: i ^ j)
    check_witness("Fano complement", 4, fano, exact_intersection=2)
    check_witness("Cyclic witness", 6, cyclic_witness(), check_path_by_dp=True)
    check_witness("Binary biplane", 6, biplane, exact_intersection=2)


if __name__ == "__main__":
    main()
