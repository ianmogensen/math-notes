#!/usr/bin/env python3
"""Checks for the note "Four-colorings of near-triangulations in which every vertex sees
min{deg v, 3} colors" (Conjecture 1 of arXiv:2205.06464).

The script runs the construction from the proof, step by step, on every near-triangulation in a
large finite family. At each step it asserts the claims the proof makes there: the reductions
produce near-triangulations, the matching lemma's hypotheses hold and its exchanges behave as
stated, the structure of exceptional vertices is as described, the low-vertex color rule never
runs out of colors, and the final map qualifies. Wherever the proof applies the Four Color
Theorem to an auxiliary planar graph, the script finds a proper 4-coloring by exhaustive search.

Standard library only. Prints one JSON object; "confirmed" is true when every check passed.
"""
import json
import random
import sys
import time
from collections import Counter
from itertools import count, permutations

sys.setrecursionlimit(20000)
COLORS = (1, 2, 3, 4)
STATS = Counter()
_fresh = count(10 ** 6)


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


def pair(u, v):
    return frozenset((u, v))


def norm(t):
    """Rotate an oriented triangle so its smallest vertex comes first (orientation kept)."""
    i = t.index(min(t))
    return t[i:] + t[:i]


def neighbours(V, E):
    nb = {v: set() for v in V}
    for e in E:
        u, v = tuple(e)
        nb[u].add(v)
        nb[v].add(u)
    return nb


def components(V, nb):
    seen, comps = set(), []
    for s in V:
        if s in seen:
            continue
        comp, stack = {s}, [s]
        seen.add(s)
        while stack:
            x = stack.pop()
            for y in nb[x]:
                if y not in seen:
                    seen.add(y)
                    comp.add(y)
                    stack.append(y)
        comps.append(comp)
    return comps


def third_vertices(T):
    """Map each directed edge (a, b) of a bounded triangle (a, b, c) to c."""
    out = {}
    for t in T:
        for i in range(3):
            out[(t[i], t[(i + 1) % 3])] = t[(i + 2) % 3]
    return out


def validate(V, E, T):
    """G = (V, E) with bounded faces T (oriented triangles, interior on the left) is a near-triangulation."""
    for e in E:
        check(len(e) == 2 and e <= V, "edge with a missing endpoint")
    directed = set()
    for t in T:
        check(len(set(t)) == 3 and set(t) <= V, "degenerate triangle")
        for i in range(3):
            a, b = t[i], t[(i + 1) % 3]
            check(pair(a, b) in E, "triangle side is not an edge")
            check((a, b) not in directed, "inconsistent orientation")
            directed.add((a, b))
    c = len(components(V, neighbours(V, E)))
    check(len(T) == len(E) - len(V) + c, "bounded faces are not exactly the listed triangles")


def qualifies(V, E, col):
    nb = neighbours(V, E)
    return all(len({col[w] for w in nb[v]}) >= min(len(nb[v]), 3) for v in V)


def permute(col, fixed):
    """Apply a permutation of the palette that sends each key of `fixed` to its value."""
    perm = dict(fixed)
    rest_src = [k for k in COLORS if k not in perm]
    rest_dst = [k for k in COLORS if k not in perm.values()]
    perm.update(zip(rest_src, rest_dst))
    check(sorted(perm.values()) == list(COLORS), "not a permutation")
    return {v: perm[k] for v, k in col.items()}


# ----------------------------------------------------------------------------------------------
# Maximum matching (Edmonds' blossom algorithm), cross-checked against brute force at start-up.

def maximum_matching(vertices, edges):
    idx = {v: i for i, v in enumerate(vertices)}
    n = len(vertices)
    adj = [[] for _ in range(n)]
    for e in edges:
        u, v = tuple(e)
        adj[idx[u]].append(idx[v])
        adj[idx[v]].append(idx[u])
    match = [-1] * n

    def find_path(root):
        used = [False] * n
        p = [-1] * n
        base = list(range(n))
        used[root] = True
        q = [root]
        qi = 0

        def lca(a, b):
            seen = [False] * n
            while True:
                a = base[a]
                seen[a] = True
                if match[a] == -1:
                    break
                a = p[match[a]]
            while True:
                b = base[b]
                if seen[b]:
                    return b
                b = p[match[b]]

        def mark(v, b, child, blossom):
            while base[v] != b:
                blossom[base[v]] = blossom[base[match[v]]] = True
                p[v] = child
                child = match[v]
                v = p[match[v]]

        while qi < len(q):
            v = q[qi]
            qi += 1
            for to in adj[v]:
                if base[v] == base[to] or match[v] == to:
                    continue
                if to == root or (match[to] != -1 and p[match[to]] != -1):
                    cb = lca(v, to)
                    blossom = [False] * n
                    mark(v, cb, to, blossom)
                    mark(to, cb, v, blossom)
                    for i in range(n):
                        if blossom[base[i]]:
                            base[i] = cb
                            if not used[i]:
                                used[i] = True
                                q.append(i)
                elif p[to] == -1:
                    p[to] = v
                    if match[to] == -1:
                        return to, p
                    used[match[to]] = True
                    q.append(match[to])
        return -1, p

    for i in range(n):
        if match[i] == -1:
            v, p = find_path(i)
            while v != -1:
                pv = p[v]
                ppv = match[pv]
                match[v] = pv
                match[pv] = v
                v = ppv
    return {vertices[i]: vertices[match[i]] for i in range(n) if match[i] != -1}


def brute_matching_size(edges):
    edges = list(edges)

    def rec(i, used):
        if i == len(edges):
            return 0
        best = rec(i + 1, used)
        if not (edges[i] & used):
            best = max(best, 1 + rec(i + 1, used | edges[i]))
        return best

    return rec(0, frozenset())


def self_test_matching(rng):
    for _ in range(300):
        n = rng.randint(2, 9)
        edges = {pair(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < 0.4}
        m = maximum_matching(list(range(n)), edges)
        check(all(m[m[v]] == v and pair(v, m[v]) in edges for v in m), "matching is invalid")
        check(len(m) // 2 == brute_matching_size(edges), "matching is not maximum")
    return 300


# ----------------------------------------------------------------------------------------------
# Lemma 1 (choosing the edges to replace).

def matching_lemma(faces, all_pairs, S, F):
    """Return N in F covering S with at most one edge in each triangular face, following the proof."""
    faces_at = {}
    for f in faces:
        for i in range(3):
            faces_at.setdefault(pair(f[i], f[(i + 1) % 3]), []).append(f[(i + 2) % 3])
    nbH = {}
    for e in all_pairs:
        u, v = tuple(e)
        nbH.setdefault(u, set()).add(v)
        nbH.setdefault(v, set()).add(u)
    nbF = {}
    for e in F:
        u, v = tuple(e)
        nbF.setdefault(u, set()).add(v)
        nbF.setdefault(v, set()).add(u)
    link = {}
    for u in S:  # hypotheses on S
        nbrs = nbH.get(u, set())
        check(len(nbrs) >= 3, "Lemma 1: a vertex of S has fewer than three neighbours")
        succ = {}
        for f in faces:
            if u in f:
                i = f.index(u)
                check(f[(i + 1) % 3] not in succ, "Lemma 1: link of a vertex of S is not a cycle")
                succ[f[(i + 1) % 3]] = f[(i + 2) % 3]
        check(set(succ) == nbrs and set(succ.values()) == nbrs, "Lemma 1: a face at S is not triangular")
        cyc, x = [], next(iter(nbrs))
        while x not in cyc:
            cyc.append(x)
            x = succ[x]
        check(len(cyc) == len(nbrs), "Lemma 1: link of a vertex of S is not one cycle")
        link[u] = cyc
        for x in nbrs:
            th = faces_at.get(pair(u, x), [])
            check(len(th) == 2 and th[0] != th[1], "Lemma 1: an edge at S is not in two distinct triangles")
    for e in F:
        check(e & S, "Lemma 1: an edge of F misses S")
    for e in all_pairs:
        if e <= S:
            check(e in F, "Lemma 1: an edge inside S is not in F")
    for u in S:
        if any(pair(u, x) not in F for x in nbH[u]):
            check(any(x not in S for x in nbF.get(u, ())), "Lemma 1: hypothesis on protected edges fails")

    if not S:
        return set(), faces_at
    for u in S:
        check(nbF.get(u), "Lemma 1: a vertex of S has no edge in F")
    m = maximum_matching(sorted(set().union(*F)) if F else [], F)
    size = len(m) // 2

    def trapped(u):
        for x in nbF[u]:
            check(x in m, "Lemma 1: a matching is not maximum")
            if m[x] not in faces_at[pair(u, x)]:
                return False
        return True

    def n_trapped():
        return sum(1 for u in S if u not in m and trapped(u))

    while True:
        bad = [u for u in S if u not in m and trapped(u)]
        if not bad:
            break
        before = len(bad)
        u = bad[0]
        outside = [q for q in nbF[u] if q not in S]
        if outside:
            q = outside[0]
            p = m[q]
            check(p in faces_at[pair(u, q)] and p in S and pair(u, p) in F, "Lemma 1, first exchange")
            STATS["lemma_exchange_outside"] += 1
        else:
            check(nbH[u] <= S and all(pair(u, x) in F for x in nbH[u]), "Lemma 1, second case hypotheses")
            cyc = link[u]
            k = len(cyc)
            check(k % 2 == 0 and k >= 4, "Lemma 1: neighbours of a trapped vertex are not paired")
            check(all(m[cyc[i]] in (cyc[i - 1], cyc[(i + 1) % k]) for i in range(k)),
                  "Lemma 1: matching is not along the link")
            g = next(i for i in range(k) if m[cyc[i]] != cyc[(i + 1) % k])
            x2, x3 = cyc[g], cyc[(g + 1) % k]
            x1, x4 = m[x2], m[x3]
            w = [t for t in faces_at[pair(x2, x3)] if t != u]
            check(len(w) == 1, "Lemma 1: face beyond the gap")
            w = w[0]
            if w == x4:
                x1, x2, x3, x4 = x4, x3, x2, x1
            check(w != x4, "Lemma 1: both orientations blocked")
            p, q = x1, x2
            STATS["lemma_exchange_inside"] += 1
        del m[p], m[q]
        m[u], m[p] = p, u
        check(len(m) // 2 == size, "Lemma 1: matching size changed")
        check(n_trapped() < before, "Lemma 1: exchange did not reduce the number of trapped vertices")

    M = {pair(v, m[v]) for v in m}
    N = set(M)

    def covered():
        return set().union(*N) if N else set()

    def face_ok():
        return all(sum(1 for i in range(3) if pair(f[i], f[(i + 1) % 3]) in N) <= 1 for f in faces)

    while True:
        unc = [u for u in S if u not in covered()]
        if not unc:
            break
        u = unc[0]
        check(u not in m and not trapped(u), "Lemma 1: an uncovered vertex is matched or trapped")
        x = next(x for x in nbF[u] if m[x] not in faces_at[pair(u, x)])
        y, z = faces_at[pair(u, x)]
        before = len(covered() & S)
        N.discard(pair(x, y))
        N.discard(pair(x, z))
        N.add(pair(u, x))
        check(M <= N and face_ok(), "Lemma 1: extension step broke a face or the matching")
        check(len(covered() & S) > before, "Lemma 1: extension step did not cover more of S")
        STATS["lemma_extension_steps"] += 1
    check(N <= F and S <= covered() and face_ok(), "Lemma 1: conclusion fails")
    return N, faces_at


def four_color(adj):
    """Proper 4-coloring of a loopless planar graph by exhaustive search (stands in for the 4CT)."""
    col = {}
    verts = list(adj)

    def pick():
        best, key = None, None
        for v in verts:
            if v not in col:
                k = (len({col[w] for w in adj[v] if w in col}), len(adj[v]))
                if key is None or k > key:
                    best, key = v, k
        return best

    def rec():
        v = pick()
        if v is None:
            return True
        used = {col[w] for w in adj[v] if w in col}
        for k in COLORS:
            if k not in used:
                col[v] = k
                if rec():
                    return True
                del col[v]
        return False

    check(rec(), "no proper 4-coloring of the auxiliary graph")
    check(all(col[u] != col[v] for u in adj for v in adj[u]), "auxiliary coloring is improper")
    return col


def auxiliary_coloring(vertices, pairs, replacements):
    adj = {v: set() for v in vertices}
    for e in pairs:
        u, v = tuple(e)
        adj[u].add(v)
        adj[v].add(u)
    for e, _ in replacements:
        u, v = tuple(e)
        adj[u].discard(v)
        adj[v].discard(u)
    for _, (y, z) in replacements:
        check(y != z, "replacement diagonal is a loop")
        adj[y].add(z)
        adj[z].add(y)
    return four_color(adj)


def at_most_one_per_face(faces, selected):
    return all(sum(1 for e in selected if e <= set(f)) <= 1 for f in faces)


# ----------------------------------------------------------------------------------------------
# The induction.

def solve(V, E, T):
    validate(V, E, T)
    col = _solve(V, E, T)
    check(set(col) == set(V) and all(k in COLORS for k in col.values()), "not a map to {1,2,3,4}")
    check(qualifies(V, E, col), "the map does not qualify")
    return col


def _solve(V, E, T):
    if len(V) <= 2:
        STATS["base_case"] += 1
        return {v: i + 1 for i, v in enumerate(sorted(V))}
    nb = neighbours(V, E)
    comps = components(V, nb)
    if len(comps) > 1:
        STATS["disconnected"] += 1
        col = {}
        for comp in comps:
            col.update(solve(comp, {e for e in E if e <= comp}, {t for t in T if t[0] in comp}))
        return col
    on_triangles = Counter(pair(t[i], t[(i + 1) % 3]) for t in T for i in range(3))
    bridges = [e for e in E if on_triangles[e] == 0]
    if bridges:
        return bridge_step(V, E, T, nb, min(bridges, key=sorted))
    for v in sorted(V):
        rest = V - {v}
        sub = {x: nb[x] - {v} for x in rest}
        if len(components(rest, sub)) > 1:
            return cut_vertex_step(V, E, T, nb, v, sub)
    return two_connected_step(V, E, T, nb, on_triangles)


def bridge_step(V, E, T, nb, e):
    STATS["bridge"] += 1
    u, v = sorted(e)
    E2 = E - {e}
    comps = components(V, neighbours(V, E2))
    check(len(comps) == 2, "an edge on no bounded face is not a bridge")
    Cu = next(c for c in comps if u in c)
    Cv = V - Cu
    cu = solve(Cu, {f for f in E2 if f <= Cu}, {t for t in T if t[0] in Cu})
    cv = solve(Cv, {f for f in E2 if f <= Cv}, {t for t in T if t[0] in Cv})

    def align(col, x, own, other):
        seen = {col[w] for w in nb[x] if w in col}
        fixed = {col[x]: own}
        if len(seen) < 3:
            free = [k for k in COLORS if k not in seen and k != col[x]]
            check(free, "bridge step: no free color")
            fixed[free[0]] = other
        return permute(col, fixed)

    cu = align(cu, u, 1, 2)
    cv = align(cv, v, 2, 1)
    return {**cu, **cv}


def cut_vertex_step(V, E, T, nb, v, sub):
    STATS["cut_vertex"] += 1
    K = min(components(V - {v}, sub), key=min)
    V1, V2 = K | {v}, V - K
    E1, E2 = {e for e in E if e <= V1}, {e for e in E if e <= V2}
    T1, T2 = {t for t in T if set(t) <= V1}, {t for t in T if set(t) <= V2}
    check(E1 | E2 == E and T1 | T2 == T, "cut vertex step: pieces do not partition G")
    check(len(nb[v] & V1) >= 2 and len(nb[v] & V2) >= 2, "cut vertex step: a side gives v one neighbour")
    c1, c2 = solve(V1, E1, T1), solve(V2, E2, T2)
    c2 = permute(c2, {c2[v]: c1[v]})
    S1 = {c1[w] for w in nb[v] & V1}
    S2 = {c2[w] for w in nb[v] & V2}
    if len(S1) < 3 and len(S2) < 3:
        check(len(S1) == 2 and len(S2) == 2, "cut vertex step: a side gives fewer than two colors")
        for p in permutations(COLORS):
            pm = dict(zip(COLORS, p))
            if pm[c1[v]] == c1[v] and {pm[k] for k in S2} != S1:
                c2 = {x: pm[k] for x, k in c2.items()}
                break
        else:
            check(False, "cut vertex step: no separating permutation")
    return {**c1, **c2}


def two_connected_step(V, E, T, nb, on_triangles):
    succ = {}
    for t in T:
        for i in range(3):
            a, b = t[i], t[(i + 1) % 3]
            if on_triangles[pair(a, b)] == 1:
                check(a not in succ, "boundary is not a simple cycle")
                succ[a] = b
    pred = {b: a for a, b in succ.items()}
    check(len(pred) == len(succ), "boundary is not a simple cycle")
    cycle = [min(succ)]
    while succ[cycle[-1]] != cycle[0]:
        cycle.append(succ[cycle[-1]])
    check(len(cycle) == len(succ), "boundary is not one cycle")
    deg = {v: len(nb[v]) for v in V}
    if len(cycle) == 3:
        if len(V) == 3:
            STATS["triangle"] += 1
            return dict(zip(cycle, COLORS))
        STATS["triangulation"] += 1
        faces = set(T) | {norm((cycle[0], cycle[2], cycle[1]))}
        N, faces_at = matching_lemma(faces, E, set(V), set(E))
        reps = [(e, tuple(faces_at[e])) for e in N]
        return auxiliary_coloring(V, E, reps)
    high = {v for v in cycle if deg[v] >= 4}
    low = set(cycle) - high
    third = third_vertices(T)
    for a in cycle:
        if a in high and succ[a] in high:
            STATS["delete_high_high_edge"] += 1
            e = pair(a, succ[a])
            t = norm((a, succ[a], third[(a, succ[a])]))
            return solve(V, E - {e}, T - {t})
    for a in cycle:
        if a in low and succ[a] in low:
            return low_low_step(V, E, T, nb, succ, pred, deg, third, a, succ[a])
    return alternating_step(V, E, T, nb, succ, pred, deg, third, cycle, high, low)


def contract(V, E, T, gone, keep_edges_to, new_triangles):
    s = next(_fresh)
    V2 = (V - set(gone)) | {s}
    E2 = {e for e in E if not (e & set(gone))} | {pair(s, x) for x in keep_edges_to}
    T2 = {t for t in T if not (set(t) & set(gone))} | {norm(tuple(s if x == "s" else x for x in t))
                                                      for t in new_triangles}
    return s, V2, E2, T2


def low_low_step(V, E, T, nb, succ, pred, deg, third, v, w):
    """Boundary edge v -> w joining two low vertices."""
    check(not (deg[v] == 2 and deg[w] == 2), "two adjacent boundary vertices of degree two")
    if deg[v] == 3 and deg[w] == 3:
        STATS["contract_3_3"] += 1
        a, b, z = pred[v], succ[w], third[(v, w)]
        check(nb[v] == {a, w, z} and nb[w] == {v, b, z} and len({a, b, z}) == 3, "3-3 contraction: neighbours")
        check(pair(a, z) in E and pair(b, z) in E and nb[v] & nb[w] == {z}, "3-3 contraction: faces")
        check({t for t in T if v in t or w in t} == {norm((a, v, z)), norm((v, w, z)), norm((w, b, z))},
              "3-3 contraction: faces at v, w")
        s, V2, E2, T2 = contract(V, E, T, (v, w), (a, b, z), [(a, "s", z), ("s", b, z)])
        c = solve(V2, E2, T2)
        check(len({c[a], c[b], c[z]}) == 3, "3-3 contraction: s does not see three colors")
        c = permute(c, {c[a]: 1, c[b]: 2, c[z]: 3})
        sig = c.pop(s)
        if sig == 1:
            c[v] = 1
            seen_b = {c[x] for x in nb[b] - {w}}
            c[w] = 2 if 2 not in seen_b else 4
        elif sig == 2:
            c[w] = 2
            seen_a = {c[x] for x in nb[a] - {v}}
            c[v] = 1 if 1 not in seen_a else 4
        else:
            c[v] = c[w] = 4
        return c
    if deg[v] == 2:
        STATS["contract_2_3"] += 1
        two, three, a, b = v, w, pred[v], succ[w]
        old = {norm((a, v, w)), norm((w, b, a))}
        new = [("s", b, a)]
    else:
        STATS["contract_3_2"] += 1
        two, three, a, b = w, v, succ[w], pred[v]
        old = {norm((v, w, a)), norm((b, v, a))}
        new = [(b, "s", a)]
    check(nb[two] == {a, three} and nb[three] == {two, a, b} and a != b and pair(a, b) in E,
          "2-3 contraction: neighbours")
    check({t for t in T if two in t or three in t} == old, "2-3 contraction: faces")
    s, V2, E2, T2 = contract(V, E, T, (two, three), (a, b), new)
    c = solve(V2, E2, T2)
    check(c[a] != c[b], "2-3 contraction: s does not see two colors")
    c = permute(c, {c[a]: 1, c[b]: 2})
    sig = c.pop(s)
    if sig in (3, 4):
        c[three], c[two] = sig, 7 - sig
    elif sig == 2:
        c[three], c[two] = 2, 3
    else:
        c[two], c[three] = 3, 4
    return c


def alternating_step(V, E, T, nb, succ, pred, deg, third, cycle, high, low):
    STATS["alternating"] += 1
    check(all((v in high) != (succ[v] in high) for v in cycle), "boundary does not alternate")
    check(all(not (nb[l] & low) for l in low), "low vertices are not independent")
    info = {}
    for l in low:
        A, B = pred[l], succ[l]
        if deg[l] == 2:
            check(nb[l] == {A, B} and third[(A, l)] == B, "degree-two low vertex")
            info[l] = (A, B, None)
        else:
            Tn = third[(A, l)]
            check(third[(l, B)] == Tn and nb[l] == {A, B, Tn}, "degree-three low vertex")
            info[l] = (A, B, Tn)
    VH = V - low
    facesH = {t for t in T if not (set(t) & low)}
    new_pairs = set()
    for A, B, Tn in info.values():
        if Tn is not None:
            facesH.add(norm((A, B, Tn)))
            new_pairs.add(pair(A, B))
    pairsH = {e for e in E if e <= VH} | new_pairs
    thirds = {Tn for (_, _, Tn) in info.values() if Tn is not None}

    TA, DA = {}, {}
    for A in high:
        l = succ[A]
        check(l in low, "a high vertex is not followed by a low vertex")
        t1 = third[(A, l)]
        x2 = third[(A, t1)]
        if x2 in low:
            check(deg[x2] == 3 and info[x2][2] == A, "a low vertex inside a fan is not as described")
            D = third[(A, x2)]
            check(D not in low, "two low vertices consecutive in a fan")
        else:
            D = x2
        check(norm((A, t1, D)) in facesH, "A, T, D is not a bounded face of the core")
        TA[A], DA[A] = t1, D

    protected = set()
    for A, B, Tn in info.values():
        protected.add(pair(A, B))
        if Tn is not None:
            protected |= {pair(A, Tn), pair(B, Tn)}
    for A in high:
        protected.add(pair(TA[A], DA[A]))

    R0 = VH - high - thirds
    for d in R0:
        check(not (nb[d] & low) and d not in succ, "a vertex of R0 is on the boundary or next to a low vertex")

    replacements, exceptional = [], set()
    for d in sorted(R0):
        if not any(pair(d, x) in protected for x in nb[d]):
            continue
        if all(pair(d, x) in protected for x in nb[d] if x not in R0):
            exceptional.add(d)
            STATS["exceptional_vertex"] += 1
            rot = {}
            for t in T:
                if d in t:
                    i = t.index(d)
                    rot[t[(i + 1) % 3]] = t[(i + 2) % 3]
            for X in nb[d]:
                check(X in high and TA[X] == rot[X] and DA[X] == d,
                      "an exceptional vertex is not surrounded by marked high vertices")
            t = min(nb[d])
            A = next(x for x in nb[d] if rot[x] == t)
            replacements.append((pair(d, t), (A, rot[t])))
    R = R0 - exceptional
    F = {e for e in pairsH if (e & R) and e not in protected}
    N, faces_at = matching_lemma(facesH, pairsH, R, F) if R else (set(), {})
    for e in N:
        check(e not in protected, "a protected edge was selected")
        replacements.append((e, tuple(faces_at[e])))
    selected = [e for e, _ in replacements]
    check(len(set(selected)) == len(selected) and at_most_one_per_face(facesH, selected),
          "two selected edges share a face")
    for e in selected:  # parallel edges of the core join two high vertices, never a vertex of R0
        check(e & R0, "a selected edge has no end in R0")

    c = auxiliary_coloring(VH, pairsH, replacements)
    kappa = {v: {c[w] for w in nb[v] if w in VH} for v in VH}
    for d in R0:
        check(len(kappa[d]) >= 3, "a vertex of R0 sees fewer than three colors")
    for A in high:
        check(len(kappa[A]) >= 2, "a high vertex sees fewer than two core colors")
        if pair(TA[A], DA[A]) in selected:
            STATS["pair_edge_replaced"] += 1
    for A, B, Tn in info.values():
        check(c[A] != c[B] and (Tn is None or len({c[A], c[B], c[Tn]}) == 3), "a low vertex is not satisfied")
    for l in sorted(low):
        A, B, Tn = info[l]
        X = {c[A], c[B]} if Tn is not None and len(kappa[Tn]) < 3 else set()
        Y = kappa[A] if len(kappa[A]) < 3 and A not in thirds else set()
        if X and Y:
            STATS["low_with_two_duties"] += 1
        check(len(X | Y) <= 3, "the low-vertex rule ran out of colors")
        c[l] = min(set(COLORS) - X - Y)
    return c


# ----------------------------------------------------------------------------------------------
# The test family.

def k4():
    return {0: [1, 3, 2], 1: [2, 3, 0], 2: [0, 3, 1], 3: [2, 0, 1]}


def faces_of(rot):
    seen, faces = set(), []
    for u in rot:
        for v in rot[u]:
            if (u, v) in seen:
                continue
            face, a, b = [], u, v
            while (a, b) not in seen:
                seen.add((a, b))
                face.append(a)
                L = rot[b]
                a, b = b, L[(L.index(a) - 1) % len(L)]
            faces.append(tuple(face))
    return faces


def check_triangulation(rot):
    n = len(rot)
    f = faces_of(rot)
    check(all(len(x) == 3 for x in f) and len(f) == 2 * n - 4, "generated graph is not a triangulation")
    check(all(len(set(L)) == len(L) for L in rot.values()), "generated graph is not simple")


def split(rot, v, i, j, u):
    nb = rot[v]
    d = len(nb)
    arc1 = [nb[(i + k) % d] for k in range((j - i) % d + 1)]
    arc2 = [nb[(j + k) % d] for k in range((i - j) % d + 1)]
    new = {x: list(L) for x, L in rot.items()}
    new[v] = arc1 + [u]
    new[u] = arc2 + [v]
    for w in arc2[1:-1]:
        L = new[w]
        L[L.index(v)] = u
    L = new[nb[i]]
    L.insert(L.index(v) + 1, u)
    L = new[nb[j]]
    L.insert(L.index(v), u)
    return new


def canonical(rot):
    deg = {v: len(L) for v, L in rot.items()}
    darts = [(a, b) for a in rot for b in rot[a]]
    key = min((deg[a], deg[b]) for a, b in darts)
    best = None
    for R in (rot, {v: L[::-1] for v, L in rot.items()}):
        for a, b in darts:
            if (deg[a], deg[b]) != key:
                continue
            label, order, first, code, i = {a: 0}, [a], {a: b}, [], 0
            while i < len(order):
                x = order[i]
                i += 1
                L = R[x]
                k = L.index(first[x])
                for t in range(len(L)):
                    y = L[(k + t) % len(L)]
                    if y not in label:
                        label[y] = len(order)
                        order.append(y)
                        first[y] = x
                    code.append(label[y])
                code.append(-1)
            code = tuple(code)
            if best is None or code < best:
                best = code
    return best


def triangulations(nmax):
    levels = {4: [k4()]}
    for n in range(4, nmax):
        seen = {}
        for rot in levels[n]:
            for v in rot:
                d = len(rot[v])
                for i in range(d):
                    for j in range(d):
                        if i != j:
                            new = split(rot, v, i, j, n)
                            key = canonical(new)
                            if key not in seen:
                                check_triangulation(new)
                                seen[key] = new
        levels[n + 1] = list(seen.values())
    return levels


def from_triangulation(rot, removed=None):
    faces = [norm(f) for f in faces_of(rot)]
    V = set(rot)
    E = {pair(u, v) for u in rot for v in rot[u]}
    if removed is None:  # the triangulation itself, one face outside
        return V, E, set(faces[1:])
    return (V - {removed}, {e for e in E if removed not in e}, {f for f in faces if removed not in f})


def boundary_vertices(V, E, T):
    on = Counter(pair(t[i], t[(i + 1) % 3]) for t in T for i in range(3))
    inner = set()
    for t in T:
        for x in t:
            inner.add(x)
    bd = set()
    for e in E:
        if on[e] < 2:
            bd |= e
    return bd | (V - inner)


def delete_vertex(G, x):
    V, E, T = G
    return V - {x}, {e for e in E if x not in e}, {t for t in T if x not in t}


def delete_boundary_edge(G, e):
    V, E, T = G
    return V, E - {e}, {t for t in T if not e <= set(t)}


def run(G):
    V, E, T = G
    solve(set(V), set(E), set(T))


def main():
    t0 = time.time()
    rng = random.Random(20261202)
    report = {"confirmed": False}
    try:
        report["matching_self_tests"] = self_test_matching(rng)
        nmax = 11
        levels = triangulations(nmax)
        known = {4: 1, 5: 1, 6: 2, 7: 5, 8: 14, 9: 50, 10: 233, 11: 1249}
        counts = {n: len(levels[n]) for n in levels}
        check(all(counts[n] == known[n] for n in counts), "triangulation counts differ from OEIS A000109")
        report["triangulations_by_order"] = counts

        n_tri = n_disk = n_derived = 0
        for n in sorted(levels):
            for rot in levels[n]:
                run(from_triangulation(rot))
                n_tri += 1
                for x in sorted(rot):
                    G = from_triangulation(rot, x)
                    run(G)
                    n_disk += 1
                    if n <= 10:  # one more boundary deletion: covers non-2-connected inputs
                        V, E, T = G
                        bd = boundary_vertices(V, E, T)
                        on = Counter(pair(t[i], t[(i + 1) % 3]) for t in T for i in range(3))
                        for y in sorted(bd):
                            run(delete_vertex(G, y))
                            n_derived += 1
                        for e in sorted((e for e in E if on[e] == 1), key=sorted):
                            run(delete_boundary_edge(G, e))
                            n_derived += 1
        report["exhaustive"] = {
            "triangulations_up_to_order": nmax,
            "triangulations_checked": n_tri,
            "vertex_deleted_triangulations_checked": n_disk,
            "one_further_boundary_deletion_checked": n_derived,
        }

        n_rand, sizes = 0, []
        for _ in range(1000):
            n = rng.randint(12, 60)
            rot = k4()
            while len(rot) < n:
                v = rng.choice(sorted(rot))
                d = len(rot[v])
                i, j = rng.sample(range(d), 2)
                rot = split(rot, v, i, j, len(rot))
            check_triangulation(rot)
            G = from_triangulation(rot, rng.choice(sorted(rot)))
            for _ in range(rng.randint(0, n // 3)):
                V, E, T = G
                bd = sorted(boundary_vertices(V, E, T))
                if len(V) <= 4 or not bd:
                    break
                if rng.random() < 0.5:
                    G = delete_vertex(G, rng.choice(bd))
                else:
                    on = Counter(pair(t[i], t[(i + 1) % 3]) for t in T for i in range(3))
                    edges = sorted((e for e in E if on[e] <= 1), key=sorted)
                    G = delete_boundary_edge(G, rng.choice(edges))
            run(G)
            n_rand += 1
            sizes.append(len(G[0]))
        report["random"] = {"instances": n_rand, "orders": [min(sizes), max(sizes)]}
        report["steps_exercised"] = dict(sorted(STATS.items()))
        report["confirmed"] = True
    except CheckError as exc:
        report["failure"] = str(exc)
        report["steps_exercised"] = dict(sorted(STATS.items()))
    report["seconds"] = round(time.time() - t0, 1)
    print(json.dumps(report))
    return 0 if report["confirmed"] else 1


if __name__ == "__main__":
    sys.exit(main())
