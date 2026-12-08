"""Check that the graph in data.json has no clique of order 8 and no independent set of order 10.
It also checks the description in README.md (edges, graph6, differences from the circulant, trivial
automorphism group).

Run from this directory with `python verify.py` (Python standard library only, about one minute).
`python verify.py --full` also counts every clique of order 7 and every independent set of order 9
and compares the totals with FULL_COUNTS (several more minutes).
Prints one JSON object with "confirmed": true or false.
"""
import json
import sys
import time
from pathlib import Path

N = 346
CLIQUE = 8          # G has no clique of this order
INDEPENDENT = 10    # G has no independent set of this order
EDGES = 26218
CIRCULANT_DIFFERENCES = 2059
# --full: exact counts of cliques one below each forbidden order, as computed independently
FULL_COUNTS = {"cliques_of_order_7": 2433233, "independent_sets_of_order_9": 6384899}


def decode_graph6(s):
    """Adjacency bitmasks from a graph6 string (n >= 63 uses the 4-byte size header)."""
    data = [ord(ch) - 63 for ch in s.strip()]
    if data[0] == 63:
        n = (data[1] << 12) | (data[2] << 6) | data[3]
        body = data[4:]
    else:
        n, body = data[0], data[1:]
    bits = []
    for b in body:
        bits.extend((b >> (5 - k)) & 1 for k in range(6))
    adj = [0] * n
    t = 0
    for j in range(1, n):
        for i in range(j):
            if bits[t]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            t += 1
    return n, adj


def color_order(adj, cand):
    """Greedy colouring of cand by independent sets: (vertex, class number), class by class."""
    out = []
    k = 0
    while cand:
        k += 1
        q = cand
        while q:
            low = q & -q
            x = low.bit_length() - 1
            q &= ~low & ~adj[x]
            cand &= ~low
            out.append((x, k))
    return out


def count_cliques(adj, cand, need, cap):
    """Number of cliques of order `need` inside the vertex set cand; stops once the count exceeds cap.

    Branch-and-bound: colour cand greedily, branch on vertices from the last colour class down, and
    stop as soon as the remaining vertices use fewer than `need` classes (a properly k-coloured set
    has no clique of order k + 1). Each clique is counted once, at its last vertex in that order.
    """
    if need == 0:
        return 1
    if need == 1:
        return bin(cand).count("1")
    if need == 2:
        t, rest = 0, cand
        while rest:
            low = rest & -rest
            rest &= ~low
            t += bin(rest & adj[low.bit_length() - 1]).count("1")
            if t > cap:
                return t
        return t
    order = color_order(adj, cand)
    if not order or order[-1][1] < need:
        return 0
    t, rest = 0, cand
    for i in range(len(order) - 1, -1, -1):
        x, c = order[i]
        if c < need:
            break
        rest &= ~(1 << x)
        t += count_cliques(adj, rest & adj[x], need - 1, cap - t)
        if t > cap:
            return t
    return t


def colour_refinement(adj, n):
    """Colour refinement: start with one class and split every class by how many neighbours its vertices
    have in each class, until no class splits. Returns (number of classes, number of rounds).

    Every automorphism maps each class onto itself, so if every class is a single vertex, the
    automorphism group is trivial."""
    cls, rounds = [0] * n, 0
    while True:
        sigs = []
        for v in range(n):
            cnt, a = {}, adj[v]
            while a:
                low = a & -a
                a ^= low
                c = cls[low.bit_length() - 1]
                cnt[c] = cnt.get(c, 0) + 1
            sigs.append((cls[v], tuple(sorted(cnt.items()))))
        order = {s: i for i, s in enumerate(sorted(set(sigs)))}
        new = [order[s] for s in sigs]
        if len(order) == len(set(cls)):
            return len(order), rounds
        cls, rounds = new, rounds + 1


def brute_force_cliques(adj, n, need):
    """Plain enumeration over increasing vertex lists, for the small cross-checks."""
    def rec(cand_list, need_left):
        if need_left == 0:
            return 1
        return sum(rec([w for w in cand_list[i + 1:] if adj[v] >> w & 1], need_left - 1)
                   for i, v in enumerate(cand_list))
    return rec(list(range(n)), need)


def self_test():
    """The counter against plain enumeration on pseudo-random graphs (fixed seed)."""
    import random
    rng = random.Random(20261205)
    checks = 0
    for n in (10, 14, 18, 22):
        for p in (0.3, 0.5, 0.7):
            adj = [0] * n
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < p:
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
            for need in (3, 4, 5, 6):
                if count_cliques(adj, (1 << n) - 1, need, float("inf")) != brute_force_cliques(adj, n, need):
                    return False, checks
                checks += 1
    return True, checks


def main():
    start = time.time()
    full = "--full" in sys.argv
    data = json.loads(Path(__file__).with_name("data.json").read_text(encoding="utf-8"))
    report = {}
    ok = True

    rows = data["adjacency"]
    n = len(rows)
    shape = (n == N == data["n"] and all(len(r) == n for r in rows)
             and all(r[u] == "0" for u, r in enumerate(rows))
             and all(rows[u][v] == rows[v][u] and rows[u][v] in "01" for u in range(n) for v in range(n)))
    report["symmetric_0_1_matrix_zero_diagonal"] = shape
    ok &= shape
    adj = [int(r[::-1], 2) for r in rows]
    edges = sum(bin(a).count("1") for a in adj) // 2
    report["vertices"], report["edges"] = n, edges
    ok &= edges == EDGES == data["edges"]

    gn, gadj = decode_graph6(data["graph6"])
    report["graph6_matches_adjacency"] = gn == n and gadj == adj
    ok &= report["graph6_matches_adjacency"]

    degrees = [bin(a).count("1") for a in adj]
    report["degree_range"] = [min(degrees), max(degrees)]

    circ = data["reference_circulant"]
    m, dist = circ["modulus"], set(circ["distances"])
    diff = sum(1 for u in range(m) for v in range(u + 1, m)
               if (adj[u] >> v & 1) != (min((v - u) % m, (u - v) % m) in dist))
    report["pairs_differing_from_reference_circulant"] = diff
    ok &= diff == CIRCULANT_DIFFERENCES

    classes, rounds = colour_refinement(adj, n)
    report["automorphism_group_trivial"] = classes == n
    report["colour_refinement_rounds"] = rounds
    ok &= classes == n

    everyone = (1 << n) - 1
    comp = [everyone & ~a & ~(1 << u) for u, a in enumerate(adj)]
    t = time.time()
    report["has_clique_of_order_8"] = count_cliques(adj, everyone, CLIQUE, 0) > 0
    report["seconds_clique_search"] = round(time.time() - t, 1)
    t = time.time()
    report["has_independent_set_of_order_10"] = count_cliques(comp, everyone, INDEPENDENT, 0) > 0
    report["seconds_independent_set_search"] = round(time.time() - t, 1)
    ok &= not report["has_clique_of_order_8"] and not report["has_independent_set_of_order_10"]

    # The search does find cliques that exist: one order below each bound, both are present.
    report["has_clique_of_order_7"] = count_cliques(adj, everyone, CLIQUE - 1, 0) > 0
    report["has_independent_set_of_order_9"] = count_cliques(comp, everyone, INDEPENDENT - 1, 0) > 0
    ok &= report["has_clique_of_order_7"] and report["has_independent_set_of_order_9"]

    passed, checks = self_test()
    report["counter_vs_plain_enumeration"] = f"{checks} random graphs, {'all agree' if passed else 'MISMATCH'}"
    ok &= passed

    if full:
        c7 = count_cliques(adj, everyone, CLIQUE - 1, float("inf"))
        i9 = count_cliques(comp, everyone, INDEPENDENT - 1, float("inf"))
        report["cliques_of_order_7"], report["independent_sets_of_order_9"] = c7, i9
        ok &= c7 == FULL_COUNTS["cliques_of_order_7"] and i9 == FULL_COUNTS["independent_sets_of_order_9"]

    report["seconds"] = round(time.time() - start, 1)
    print(json.dumps({"confirmed": bool(ok), **report}))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
