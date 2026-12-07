"""Finite cross-checks for the proof that every graph with n vertices and c cut vertices minimising the
number of connected induced subgraphs is a chain (Conjecture 1 of arXiv:2612.00029).

The written proof covers all n and c. This script checks its ingredients on small cases with exact
integer counts. It needs only the Python standard library and prints one JSON object.
"""
from itertools import combinations, permutations
import json


# ---------------------------------------------------------------- graphs and counts

def T(j):
    return j * (j + 1) // 2


class Graph:
    def __init__(self):
        self.adj = []

    def add(self):
        self.adj.append(set())
        return len(self.adj) - 1

    def edge(self, u, v):
        if u != v:
            self.adj[u].add(v)
            self.adj[v].add(u)

    @property
    def n(self):
        return len(self.adj)

    def masks(self):
        return [sum(1 << w for w in nbrs) for nbrs in self.adj]


def connected_sets(adj_masks, allowed=None):
    """Every nonempty vertex set (as a bitmask) inducing a connected subgraph, each listed once."""
    n = len(adj_masks)
    allowed = (1 << n) - 1 if allowed is None else allowed
    found = []

    def grow(current, frontier, forbidden):
        found.append(current)
        candidates = frontier & ~forbidden
        while candidates:
            w = candidates & -candidates
            candidates ^= w
            i = w.bit_length() - 1
            grow(current | w, (frontier | adj_masks[i]) & ~(current | w) & allowed, forbidden)
            forbidden |= w

    for v in range(n):
        if not allowed >> v & 1:
            continue
        low = (1 << (v + 1)) - 1  # v is the least vertex of the set
        grow(1 << v, adj_masks[v] & allowed & ~low, low)
    return found


def N(g):
    return len(connected_sets(g.masks()))


def is_connected(adj_masks, allowed):
    if not allowed:
        return False
    start = allowed & -allowed
    seen, frontier = start, start
    while frontier:
        nxt = 0
        for i in range(len(adj_masks)):
            if frontier >> i & 1:
                nxt |= adj_masks[i]
        frontier = nxt & allowed & ~seen
        seen |= frontier
    return seen == allowed


def cut_vertices(adj_masks):
    full = (1 << len(adj_masks)) - 1
    return [v for v in range(len(adj_masks)) if not is_connected(adj_masks, full & ~(1 << v))]


def canonical(adj_masks):
    """Canonical form under vertex relabelling (brute force; only used on graphs with at most 6 vertices)."""
    n = len(adj_masks)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if adj_masks[u] >> v & 1]
    best = None
    for perm in permutations(range(n)):
        form = tuple(sorted(tuple(sorted((perm[u], perm[v]))) for u, v in edges))
        if best is None or form < best:
            best = form
    return best


# ---------------------------------------------------------------- gadgets, arms and chains

def gadget(g, root, a):
    """Glue E_a at root: E_1 nothing, E_2 a pendant edge, E_3 a fork, E_a (a >= 4) a cycle C_a."""
    if a == 2:
        g.edge(root, g.add())
    elif a == 3:
        g.edge(root, g.add())
        g.edge(root, g.add())
    elif a >= 4:
        previous = root
        for _ in range(a - 1):
            v = g.add()
            g.edge(previous, v)
            previous = v
        g.edge(previous, root)


def arm(g, root, k, p):
    """Attach at root a path of k edges carrying E_{p+1} at its far end."""
    end = root
    for _ in range(k):
        v = g.add()
        g.edge(end, v)
        end = v
    gadget(g, end, p + 1)


def chain(a, c, b):
    g = Graph()
    path = [g.add() for _ in range(c)]
    for u, v in zip(path, path[1:]):
        g.edge(u, v)
    gadget(g, path[0], a)
    gadget(g, path[-1], b)
    return g


def chain_formula(a, c, b):
    X = lambda j: j * (j - 1) // 2
    d = lambda j: 1 if j == 3 else 0
    return (c - 1) * (c - 2) // 2 + 2 * c - 1 + (c + 1) * (X(a) + X(b)) + X(a) * X(b) - d(a) - d(b)


def M(n, c):
    s = n - c + 2
    return min(chain_formula(a, c, s - a) for a in range(2, s // 2 + 1))


def rooted_counts(g, root):
    sets = connected_sets(g.masks())
    h = sum(1 for s in sets if s >> root & 1)
    return h, len(sets) - h


# ---------------------------------------------------------------- checks

def check_chain_formula():
    count = 0
    for c in range(1, 7):
        for a in range(2, 9):
            for b in range(a, 9):
                g = chain(a, c, b)
                assert N(g) == chain_formula(a, c, b), (a, c, b)
                assert len(cut_vertices(g.masks())) == c and g.n == a + b + c - 2, (a, c, b)
                count += 1
    reference = {(12, 6): [N(chain(a, 6, 8 - a)) for a in (2, 3, 4)],
                 (13, 7): [N(chain(a, 7, 8 - a)) for a in (2, 3, 4)]}
    assert reference[(12, 6)] == [148, 141, 141] and reference[(13, 7)] == [171, 161, 160], reference
    return count, reference


def check_arm_counts():
    count = 0
    for k in range(0, 7):
        for p in range(1, 8):
            g = Graph()
            root = g.add()
            arm(g, root, k, p)
            h, D = rooted_counts(g, root)
            assert h == 1 + k + T(p), (k, p, h)
            assert D == T(k) + (k + 1) * T(p) - (1 if p == 2 else 0), (k, p, D)
            count += 1
    return count


BLOCKS = {}


def two_connected_graphs(b):
    """All 2-connected graphs on b vertices, one per isomorphism class."""
    if b not in BLOCKS:
        BLOCKS[b] = _two_connected_graphs(b)
    return BLOCKS[b]


def _two_connected_graphs(b):
    pairs = list(combinations(range(b), 2))
    seen = {}
    for bits in range(1 << len(pairs)):
        masks = [0] * b
        for i, (u, v) in enumerate(pairs):
            if bits >> i & 1:
                masks[u] |= 1 << v
                masks[v] |= 1 << u
        full = (1 << b) - 1
        if not is_connected(masks, full) or cut_vertices(masks):
            continue
        key = canonical(masks) if b <= 6 else bits
        seen.setdefault(key, masks)
    return list(seen.values())


def check_block_bounds():
    count = 0
    for b in range(3, 7):
        A = T(b - 1)
        for masks in two_connected_graphs(b):
            sets = connected_sets(masks)
            assert len(sets) >= 1 + 2 * A, (b, masks)
            for u in range(b):
                assert sum(1 for s in sets if s >> u & 1) >= 1 + A, (b, masks, u)
            for u, v in combinations(range(b), 2):
                assert sum(1 for s in sets if s >> u & 1 and s >> v & 1) >= b - 1, (b, masks, u, v)
            count += 1
    return count


def block_graph(masks, root_arm, child_arms):
    """Block with an outside arm at vertex 0 and child arms (vertex, k, p) at other vertices."""
    g = Graph()
    for _ in masks:
        g.add()
    for u in range(len(masks)):
        for v in range(u + 1, len(masks)):
            if masks[u] >> v & 1:
                g.edge(u, v)
    arm(g, 0, *root_arm)
    for vertex, k, p in child_arms:
        arm(g, vertex, k, p)
    return g


def check_block_compression():
    """Lemma: if H - 1 >= max T(p_i), replacing the block and its child arms by one arm at the
    outside attachment strictly decreases N, keeping the order and the number of cut vertices."""
    blocks = [masks for b in (3, 4, 5) for masks in two_connected_graphs(b)]
    count = 0
    for masks in blocks:
        b = len(masks)
        others = list(range(1, b))
        for s in range(1, len(others) + 1):
            for ports in combinations(others, s):
                for params in arm_choices(len(ports)):
                    child = [(v, k, p) for v, (k, p) in zip(ports, params)]
                    need = max(T(p) for _, _, p in child)
                    for root_arm in ((0, 1), (0, 2), (1, 2), (0, 3), (2, 3), (0, 4)):
                        H = 1 + root_arm[0] + T(root_arm[1])
                        if H - 1 < need:
                            continue
                        old = block_graph(masks, root_arm, child)
                        K = s + sum(k for _, k, _ in child)
                        Q = b - 1 + sum(p - 1 for _, _, p in child)
                        new = Graph()
                        r = new.add()
                        arm(new, r, *root_arm)
                        arm(new, r, K, Q)
                        assert old.n == new.n, (masks, child, root_arm)
                        assert len(cut_vertices(old.masks())) == len(cut_vertices(new.masks())), (masks, child, root_arm)
                        assert N(old) > N(new), (masks, child, root_arm, N(old), N(new))
                        count += 1
    return count


def arm_choices(s):
    options = [(0, 1), (1, 1), (0, 2), (2, 1), (1, 2), (0, 3)]
    if s == 1:
        return [(o,) for o in options]
    if s == 2:
        return [(o1, o2) for o1 in options for o2 in options]
    mixed = [(0, 1), (1, 2), (0, 3), (2, 1)]
    return [tuple([o] * s) for o in options[:3]] + [tuple(mixed[i % len(mixed)] for i in range(s))]


def check_cut_merge():
    """Lemma: two arms (k,p), (l,q) at a root whose outside part has rooted count H with
    H - 1 >= max(T(p), T(q)) can be merged into (k+l, p+q) without increasing N; equality only in
    the cases named in the proof."""
    count = equal = 0
    for k in range(0, 4):
        for p in range(1, 5):
            for l in range(0, 4):
                for q in range(1, 5):
                    for root_arm in ((0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (2, 4)):
                        H = 1 + root_arm[0] + T(root_arm[1])
                        if H - 1 < max(T(p), T(q)):
                            continue
                        old, new = Graph(), Graph()
                        r = old.add()
                        arm(old, r, *root_arm)
                        arm(old, r, k, p)
                        arm(old, r, l, q)
                        r = new.add()
                        arm(new, r, *root_arm)
                        arm(new, r, k + l, p + q)
                        assert old.n == new.n
                        assert len(cut_vertices(old.masks())) == len(cut_vertices(new.masks()))
                        before, after = N(old), N(new)
                        assert before >= after, (k, p, l, q, root_arm)
                        if before == after:
                            assert p == q == 1 and (k == l == 0 or (H == 2 and min(k, l) == 0)), (k, p, l, q, root_arm)
                            equal += 1
                        count += 1
    return count, equal


def check_small_graphs(max_n=6):
    """Exhaustive: for n <= max_n and 1 <= c <= n-2, the least N over connected graphs with exactly c
    cut vertices is M(n,c), and every minimiser is a chain attaining it."""
    results = {}
    for n in range(3, max_n + 1):
        pairs = list(combinations(range(n), 2))
        best = {}
        for bits in range(1 << len(pairs)):
            masks = [0] * n
            for i, (u, v) in enumerate(pairs):
                if bits >> i & 1:
                    masks[u] |= 1 << v
                    masks[v] |= 1 << u
            if not is_connected(masks, (1 << n) - 1):
                continue
            c = len(cut_vertices(masks))
            if c == 0:
                continue
            value = len(connected_sets(masks))
            if c not in best or value < best[c][0]:
                best[c] = (value, {canonical(masks)})
            elif value == best[c][0]:
                best[c][1].add(canonical(masks))
        for c in range(1, n - 1):
            value, minimisers = best[c]
            assert value == M(n, c), (n, c, value, M(n, c))
            s = n - c + 2
            chains = {canonical(chain(a, c, s - a).masks()) for a in range(2, s // 2 + 1)
                      if chain_formula(a, c, s - a) == value}
            assert minimisers == chains, (n, c)
            results[f"{n},{c}"] = value
    return results


def main():
    chains, reference = check_chain_formula()
    arms = check_arm_counts()
    blocks = check_block_bounds()
    compressions = check_block_compression()
    merges, merge_ties = check_cut_merge()
    small = check_small_graphs()
    print(json.dumps({
        "confirmed": True,
        "chain_formula_cases": chains,
        "chain_counts": {"n=12,c=6 (a=2,3,4)": reference[(12, 6)], "n=13,c=7 (a=2,3,4)": reference[(13, 7)]},
        "arm_count_cases": arms,
        "two_connected_blocks_checked": blocks,
        "block_compressions_checked": compressions,
        "cut_merges_checked": merges,
        "cut_merge_ties": merge_ties,
        "exhaustive_minimum_by_n_c": small,
    }))


if __name__ == "__main__":
    main()
