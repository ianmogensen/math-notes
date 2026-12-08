"""Finite cross-checks for the theorem that no connected well-ve-covered graph with minimum degree at least two
has girth eight (Conjecture 5.5 of arXiv:2612.08962).

A set I vertex-edge dominates if every edge xy has a member of I in N[x] or N[y]; G is well-ve-covered if all
its minimal independent vertex-edge dominating sets have the same size. The written proof covers all graphs.
This script checks every small graph in the class with the Python standard library only and prints one JSON
object.

Generation. Every connected graph of minimum degree at least two that contains an 8-cycle and has girth at least
eight is built from that 8-cycle by the three operations below, each keeping minimum degree two:
  open ear    a new path of length t >= 1 between distinct vertices x, y (girth needs t + dist(x, y) >= 8);
  closed ear  a new cycle of length >= 8 through one vertex x;
  lollipop    a new path of length t >= 1 from a vertex x to a new cycle of length >= 8.
(Order the blocks along the block-cutvertex tree; each 2-connected block has an open ear decomposition, and a
maximal chain of bridges leaving the graph built so far ends at a vertex of a new block with a cycle.)
"""
from itertools import combinations
import json

MAX_ORDER = 18


def distances_from(adj, s):
    d = [-1] * len(adj)
    d[s] = 0
    queue = [s]
    for u in queue:
        for v in adj[u]:
            if d[v] < 0:
                d[v] = d[u] + 1
                queue.append(v)
    return d


def girth(adj):
    best = None
    for s in range(len(adj)):
        d = [-1] * len(adj)
        parent = [-1] * len(adj)
        d[s] = 0
        queue = [s]
        for u in queue:
            for v in adj[u]:
                if d[v] < 0:
                    d[v], parent[v] = d[u] + 1, u
                    queue.append(v)
                elif v != parent[u]:
                    length = d[u] + d[v] + 1
                    best = length if best is None else min(best, length)
    return best


def cycle(n):
    return [sorted({(i - 1) % n, (i + 1) % n}) for i in range(n)]


def add_path(adj, x, t, y=None):
    """Add a path of length t from x; it ends at y, or at a new vertex if y is None. Returns the end."""
    adj = [list(nb) for nb in adj]
    prev = x
    for step in range(t):
        if step == t - 1 and y is not None:
            nxt = y
        else:
            nxt = len(adj)
            adj.append([])
        adj[prev].append(nxt)
        adj[nxt].append(prev)
        prev = nxt
    return adj, prev


def add_cycle_at(adj, x, length):
    adj, end = add_path(adj, x, length - 1)
    adj[end].append(x)
    adj[x].append(end)
    return adj


def colours(adj):
    """Colour refinement (1-dimensional Weisfeiler-Leman), returning stable vertex colours."""
    col = [len(nb) for nb in adj]
    for _ in range(len(adj)):
        sig = [(col[v], tuple(sorted(col[w] for w in adj[v]))) for v in range(len(adj))]
        names = {s: j for j, s in enumerate(sorted(set(sig)))}
        new = [names[s] for s in sig]
        if len(set(new)) == len(set(col)):
            return new
        col = new
    return col


def key(adj):
    col = colours(adj)
    return (len(adj), sum(len(nb) for nb in adj) // 2,
            tuple(sorted((col[v], tuple(sorted(col[w] for w in adj[v]))) for v in range(len(adj)))))


def isomorphic(a, b):
    ca, cb = colours(a), colours(b)
    if sorted(ca) != sorted(cb):
        return False
    n = len(a)
    sa = [set(nb) for nb in a]
    sb = [set(nb) for nb in b]
    order = sorted(range(n), key=lambda v: (sum(1 for c in ca if c == ca[v]), v))
    image = [-1] * n
    used = [False] * n

    def extend(i):
        if i == n:
            return True
        v = order[i]
        for w in range(n):
            if used[w] or cb[w] != ca[v]:
                continue
            if all((image[u] in sb[w]) == (u in sa[v]) for u in order[:i]):
                image[v], used[w] = w, True
                if extend(i + 1):
                    return True
                image[v], used[w] = -1, False
        return False

    return extend(0)


def generate(max_order):
    """All connected graphs with minimum degree >= 2, girth exactly 8 and at most max_order vertices."""
    found = {}
    stack = [cycle(8)]

    def remember(adj):
        bucket = found.setdefault(key(adj), [])
        if any(isomorphic(adj, other) for other in bucket):
            return False
        bucket.append(adj)
        return True

    remember(stack[0])
    while stack:
        adj = stack.pop()
        n = len(adj)
        children = []
        for x in range(n):
            dist = distances_from(adj, x)
            for y in range(x + 1, n):
                for t in range(max(1, 8 - dist[y]), max_order - n + 2):
                    if t == 1 and y in adj[x]:
                        continue
                    children.append(add_path(adj, x, t, y)[0])
            for length in range(8, max_order - n + 2):
                children.append(add_cycle_at(adj, x, length))
            for t in range(1, max_order - n - 7 + 1):
                for length in range(8, max_order - n - t + 2):
                    child, end = add_path(adj, x, t)
                    children.append(add_cycle_at(child, end, length))
        for child in children:
            if len(child) <= max_order and girth(child) == 8 and remember(child):
                stack.append(child)
    return [g for bucket in found.values() for g in bucket]


def minimal_ive_sizes(adj):
    """Sizes of all minimal independent vertex-edge dominating sets."""
    n = len(adj)
    closed = [(1 << v) | sum(1 << w for w in adj[v]) for v in range(n)]
    edges = [(x, y) for x in range(n) for y in adj[x] if x < y]
    reach = [closed[x] | closed[y] for x, y in edges]  # vertices that vertex-edge dominate the edge
    sizes = set()

    def visit(v, chosen, blocked):
        if v == n:
            if all(r & chosen for r in reach):
                for s in range(n):
                    if chosen >> s & 1 and not any(r & chosen == 1 << s for r in reach):
                        return
                sizes.add(bin(chosen).count("1"))
            return
        visit(v + 1, chosen, blocked)
        if not blocked >> v & 1:
            visit(v + 1, chosen | 1 << v, blocked | closed[v])

    visit(0, 0, 0)
    return sizes


def main():
    sizes_c9 = minimal_ive_sizes(cycle(9))
    sizes_c8 = minimal_ive_sizes(cycle(8))
    graphs = generate(MAX_ORDER)
    by_order = {}
    well_covered = []
    for adj in graphs:
        assert min(len(nb) for nb in adj) >= 2 and girth(adj) == 8
        assert all(d >= 0 for d in distances_from(adj, 0))
        by_order[len(adj)] = by_order.get(len(adj), 0) + 1
        sizes = minimal_ive_sizes(adj)
        if len(sizes) == 1:
            well_covered.append([sorted(nb) for nb in adj])
    print(json.dumps({
        "confirmed": sizes_c9 == {3} and len(sizes_c8) > 1 and not well_covered,
        "C9_minimal_independent_ve_dominating_sizes": sorted(sizes_c9),
        "C8_minimal_independent_ve_dominating_sizes": sorted(sizes_c8),
        "girth_8_min_degree_2_graphs_checked": len(graphs),
        "by_order": {str(k): by_order[k] for k in sorted(by_order)},
        "well_ve_covered_among_them": len(well_covered),
    }))


if __name__ == "__main__":
    main()
