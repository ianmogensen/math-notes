"""Finite cross-checks for the theorem that a finite connected r-regular graph with a medico vertex is the
hypercube Q_r (an affirmative answer to Problem 5.1 of arXiv:2612.06800).

A vertex o is medico if, for all vertices u, v, exactly one vertex lies on shortest paths between each pair
of o, u, v. The written proof covers all graphs. This script checks the statement on small graphs with the
Python standard library only and prints one JSON object.
"""
from itertools import combinations
import json


def distances(adj):
    n = len(adj)
    dist = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        queue = [s]
        for u in queue:
            for v in adj[u]:
                if d[v] < 0:
                    d[v] = d[u] + 1
                    queue.append(v)
        dist.append(d)
    return dist


def connected(adj):
    return all(x >= 0 for x in distances(adj)[0]) if adj else True


def is_medico(dist, o):
    n = len(dist)
    do = dist[o]
    for u in range(n):
        du = dist[u]
        for v in range(u + 1, n):
            dv = dist[v]
            duv = du[v]
            count = 0
            for w in range(n):
                if do[w] + dist[w][u] == do[u] and do[w] + dist[w][v] == do[v] and du[w] + dv[w] == duv:
                    count += 1
                    if count > 1:
                        return False
            if count != 1:
                return False
    return True


def medico_vertices(adj):
    dist = distances(adj)
    return [o for o in range(len(adj)) if is_medico(dist, o)]


def hypercube(r):
    return [[v ^ (1 << i) for i in range(r)] for v in range(1 << r)]


def isomorphic(adj1, adj2):
    """Backtracking isomorphism test for small graphs."""
    n = len(adj1)
    if n != len(adj2) or sorted(map(len, adj1)) != sorted(map(len, adj2)):
        return False
    s1 = [set(a) for a in adj1]
    s2 = [set(a) for a in adj2]
    mapping, used = [-1] * n, [False] * n

    def extend(i):
        if i == n:
            return True
        for j in range(n):
            if used[j] or len(s2[j]) != len(s1[i]):
                continue
            if all((mapping[k] in s2[j]) == (k in s1[i]) for k in range(i)):
                mapping[i], used[j] = j, True
                if extend(i + 1):
                    return True
                mapping[i], used[j] = -1, False
        return False

    return extend(0)


def regular_graphs(n, r):
    """Every labelled r-regular graph on n vertices (as adjacency lists), by edge backtracking."""
    if (n * r) % 2 or r >= n:
        return
    adj = [[] for _ in range(n)]

    def fill(u):
        while u < n and len(adj[u]) == r:
            u += 1
        if u == n:
            yield [list(a) for a in adj]
            return
        need = r - len(adj[u])
        start = max(adj[u]) + 1 if adj[u] and max(adj[u]) > u else u + 1
        for choice in combinations([v for v in range(start, n) if len(adj[v]) < r], need):
            for v in choice:
                adj[u].append(v)
                adj[v].append(u)
            yield from fill(u + 1)
            for v in choice:
                adj[u].pop()
                adj[v].pop()

    yield from fill(0)


def bipartite_regular_graphs(m, r):
    """r-regular bipartite graphs with both sides of size m, one or more per isomorphism class: rows of the
    biadjacency matrix in non-increasing lexicographic order, the first row 1^r 0^(m-r)."""
    rows = sorted((tuple(1 if j in c else 0 for j in range(m)) for c in combinations(range(m), r)), reverse=True)
    first = rows[0]

    def fill(chosen, colsum):
        if len(chosen) == m:
            if all(c == r for c in colsum):
                yield list(chosen)
            return
        left = m - len(chosen)
        for row in rows:
            if row > chosen[-1]:
                continue
            new = [c + x for c, x in zip(colsum, row)]
            if any(c > r or c + left - 1 < r for c in new):  # each remaining row adds at most 1 per column
                continue
            chosen.append(row)
            yield from fill(chosen, new)
            chosen.pop()

    yield from fill([first], list(first))


def biadjacency_graph(matrix):
    m = len(matrix)
    adj = [[] for _ in range(2 * m)]
    for i, row in enumerate(matrix):
        for j, x in enumerate(row):
            if x:
                adj[i].append(m + j)
                adj[m + j].append(i)
    return adj


def check_hypercubes():
    for r in range(1, 6):
        q = hypercube(r)
        assert connected(q) and all(len(a) == r for a in q)
        assert len(medico_vertices(q)) == 2 ** r, r
    return list(range(1, 6))


def check_source_examples():
    """K_{2,3} and Q_3 minus a vertex have medico vertices but are not regular (source, Figure 1)."""
    k23 = [[2, 3, 4], [2, 3, 4], [0, 1], [0, 1], [0, 1]]
    q3 = hypercube(3)
    q3minus = [[v - 1 for v in q3[u] if v != 0] for u in range(1, 8)]
    counts = {"K_{2,3}": len(medico_vertices(k23)), "Q_3 minus a vertex": len(medico_vertices(q3minus))}
    assert counts["K_{2,3}"] >= 2 and counts["Q_3 minus a vertex"] >= 4, counts
    return counts


def check_all_regular(max_n=8):
    """Every connected labelled r-regular graph with n <= max_n vertices and r >= 2."""
    checked = with_medico = 0
    for n in range(3, max_n + 1):
        for r in range(2, n):
            for adj in regular_graphs(n, r):
                if not connected(adj):
                    continue
                checked += 1
                if medico_vertices(adj):
                    with_medico += 1
                    assert n == 2 ** r and isomorphic(adj, hypercube(r)), (n, r, adj)
    return checked, with_medico


def check_bipartite_regular(max_m=7):
    """Connected r-regular bipartite graphs with sides of size m <= max_m (up to 14 vertices)."""
    checked = with_medico = 0
    for m in range(2, max_m + 1):
        for r in range(2, m + 1):
            for matrix in bipartite_regular_graphs(m, r):
                adj = biadjacency_graph(matrix)
                if not connected(adj):
                    continue
                checked += 1
                if medico_vertices(adj):
                    with_medico += 1
                    assert 2 * m == 2 ** r and isomorphic(adj, hypercube(r)), (m, r, matrix)
    return checked, with_medico


def main():
    cubes = check_hypercubes()
    examples = check_source_examples()
    regular, regular_medico = check_all_regular()
    bipartite, bipartite_medico = check_bipartite_regular()
    print(json.dumps({
        "confirmed": True,
        "hypercubes_all_vertices_medico_r": cubes,
        "medico_vertices_in_source_examples": examples,
        "connected_regular_graphs_n_le_8": {"checked": regular, "with_a_medico_vertex": regular_medico},
        "connected_bipartite_regular_graphs_n_le_14": {"checked": bipartite, "with_a_medico_vertex": bipartite_medico},
    }))


if __name__ == "__main__":
    main()
