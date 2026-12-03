#!/usr/bin/env python3
"""Finite cross-check for the note on Chapoton's facet F-triangle conjecture for unary-binary arbors
(Conjecture 5.3 of arXiv:2503.04247).

For every plane unary-binary arbor t with at most NMAX vertices and every orientation of the edges
that the source leaves free, the script
  1. builds the gentle quiver-with-relations G_t of the source (Section 5) and its blossoming quiver,
     lists all walks (maximal strings between blossoms, up to reversal) and decides kissing directly
     from the definitions of Palu, Pilaud and Plamondon (arXiv:1707.07574);
  2. forms the reduced non-kissing complex (pairwise non-kissing sets of bending walks), checks that
     it is pure of dimension n-1, and computes its F-triangle with respect to the facet C of the note
     (the bending walks that end at the blossom p_r at the root);
  3. independently computes the poset P_t (lattice points of Q_t, componentwise order), its
     M-triangle from the Moebius function, the transmuted M-triangle (source, eq. (26)) and the
     associated F-triangle by the conversion formula (source, eq. (56)), all in exact rational
     arithmetic, and checks that the two F-triangles agree;
  4. checks the number of facets against |P_t| (Conjecture 5.2 of the source) and the closed formula
     sum_a X^nz(a) (1+X)^(h(a)-nz(a)) (1+Y)^(n-h(a)) of the note.
It also checks the n = 4 example printed in the source (Section 5).

Standard library only. Prints one JSON object; "confirmed" is true when every check passed.
"""
import json
import time
from fractions import Fraction
from itertools import product

NMAX = 6


class CheckError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise CheckError(msg)


# ---------------------------------------------------------------------------------------------
# Plane unary-binary trees: a tree is a tuple of children subtrees (at most two, ordered).

def plane_trees(n):
    if n == 1:
        return [()]
    out = [(c,) for c in plane_trees(n - 1)]
    for k in range(1, n - 1):
        out += [(a, b) for a in plane_trees(k) for b in plane_trees(n - 1 - k)]
    return out


def flatten(tree):
    """Vertices 0..n-1 in preorder; returns parent list and children lists."""
    parent, children = [], []

    def visit(t, p):
        v = len(parent)
        parent.append(p)
        children.append([])
        if p is not None:
            children[p].append(v)
        for c in t:
            visit(c, v)

    visit(tree, None)
    return parent, children


# ---------------------------------------------------------------------------------------------
# The poset side.

def poset(parent, children):
    n = len(parent)
    down = [None] * n
    for v in reversed(range(n)):
        down[v] = [v] + [u for c in children[v] for u in down[c]]
    pts = []
    for x in product(range(n + 1), repeat=n):
        if all(sum(x[u] for u in down[v]) <= len(down[v]) for v in range(n)):
            pts.append(x)
    return pts


def m_triangle(pts):
    """Coefficients {(i, j): c} of M(X,Y) = sum_{a<=b} mu(a,b) X^h(a) Y^h(b)."""
    pts = sorted(pts, key=sum)
    le = lambda a, b: all(p <= q for p, q in zip(a, b))
    coeff = {}
    for a in pts:
        above = [b for b in pts if le(a, b)]
        mu = {}
        for b in above:  # increasing height
            mu[b] = 1 if b == a else -sum(mu[c] for c in above if c != b and le(c, b) and c in mu)
            key = (sum(a), sum(b))
            coeff[key] = coeff.get(key, 0) + mu[b]
    return coeff


def evaluate(coeff, x, y):
    return sum(c * x ** i * y ** j for (i, j), c in coeff.items())


def f_from_poset(coeff, n, x, y):
    """F(X,Y) = Mbar(Y/(Y-X), (Y-X)/(1+Y)) (1+Y)^n (eq. (56)), Mbar(X,Y) = M((1-Y)/(1-XY), 1-XY) (eq. (25))."""
    u, v = y / (y - x), (y - x) / (1 + y)
    return evaluate(coeff, (1 - v) / (1 - u * v), 1 - u * v) * (1 + y) ** n


def f_closed_form(pts, n):
    """Coefficients of sum_a X^nz (1+X)^(h-nz) (1+Y)^(n-h), the formula proved in the note."""
    from math import comb
    coeff = {}
    for a in pts:
        s, h = sum(1 for c in a if c), sum(a)
        for i in range(h - s + 1):
            for j in range(n - h + 1):
                key = (s + i, j)
                coeff[key] = coeff.get(key, 0) + comb(h - s, i) * comb(n - h, j)
    return coeff


# ---------------------------------------------------------------------------------------------
# The quiver side, following Palu-Pilaud-Plamondon.

def gentle_quiver(parent, children, free_orientation):
    """Arrows (src, tgt) of G_t and its relations (pairs of arrow ids (a, b) with a b = 0)."""
    n = len(parent)
    arrows, relations = [], []
    k = 0
    for v in range(n):
        ch = children[v]
        if len(ch) == 2:
            top, bottom = ch
            alpha = len(arrows)
            arrows.append((top, v))         # alpha_v oriented towards v
            beta = len(arrows)
            arrows.append((v, bottom))      # beta_v oriented away from v
            relations.append((alpha, beta))
        else:
            for c in ch:
                arrows.append((c, v) if free_orientation[k] else (v, c))
                k += 1
    check(k == len(free_orientation), "orientation length")
    return arrows, relations


def free_edge_count(children):
    return sum(len(ch) for ch in children if len(ch) == 1)


def blossom(n, arrows, relations):
    """Complete each vertex to two in- and two out-arrows; extend relations to a perfect matching
    between in- and out-arrows at every vertex. Returns arrows, rel (in-arrow -> out-arrow at v)."""
    arrows = list(arrows)
    rel = {}
    for a, b in relations:
        check(arrows[a][1] == arrows[b][0], "relation not composable")
        rel[a] = b
    nxt = n  # blossom vertices are numbered from n
    for v in range(n):
        ins = [i for i, (s, t) in enumerate(arrows) if t == v]
        outs = [i for i, (s, t) in enumerate(arrows) if s == v]
        check(len(ins) <= 2 and len(outs) <= 2, "quiver is not gentle")
        while len(ins) < 2:
            arrows.append((nxt, v)); ins.append(len(arrows) - 1); nxt += 1
        while len(outs) < 2:
            arrows.append((v, nxt)); outs.append(len(arrows) - 1); nxt += 1
        free_in = [a for a in ins if a not in rel]
        free_out = [b for b in outs if b not in rel.values()]
        # Pair remaining arrows; an original in-arrow must not be paired with an original out-arrow
        # that it composes with legally, so prefer pairing original arrows with blossom arrows.
        original = lambda i: i < len(arrows) and arrows[i][0] < n and arrows[i][1] < n
        free_in.sort(key=lambda a: not original(a))
        free_out.sort(key=lambda b: original(b))
        for a, b in zip(free_in, free_out):
            check(not (original(a) and original(b)), "blossoming would add a relation between "
                  "original arrows")
            rel[a] = b
    return arrows, rel, nxt


def walks(n, arrows, rel):
    inc = {}
    for i, (s, t) in enumerate(arrows):
        inc.setdefault(s, []).append(i)
        inc.setdefault(t, []).append(i)
    found = set()

    def other(i, v):
        s, t = arrows[i]
        return t if s == v else s

    def allowed(a, b, v):
        a_in, b_in = arrows[a][1] == v, arrows[b][1] == v
        if a_in and not b_in:
            return rel[a] != b
        if b_in and not a_in:
            return rel[b] != a
        return True

    def extend(path, v):
        if v >= n:
            found.add(min(tuple(path), tuple(reversed(path))))
            return
        for b in inc[v]:
            if b != path[-1] and allowed(path[-1], b, v):
                extend(path + [b], other(b, v))

    for bl in range(n, max(max(a) for a in arrows) + 1):
        for a in inc.get(bl, []):
            extend([a], other(a, bl))
    return sorted(found)


def vertex_sequence(walk, arrows):
    """The vertices visited by a walk, starting at the blossom end of its first arrow."""
    check(len(walk) >= 2, "a walk has at least two arrows")
    s, t = arrows[walk[0]]
    seq = [s, t] if t in arrows[walk[1]] else [t, s]
    for a in walk[1:]:
        x, y = arrows[a]
        seq.append(y if x == seq[-1] else x)
    return seq


def straight(walk, arrows):
    seq = vertex_sequence(walk, arrows)
    forward = [arrows[a] == (seq[i], seq[i + 1]) for i, a in enumerate(walk)]
    return all(forward) or not any(forward)


def kiss(w1, w2, arrows, n):
    s1, s2 = vertex_sequence(w1, arrows), vertex_sequence(w2, arrows)

    def flanks(walk, seq, i, j):
        """For the factor seq[i..j] of original vertices: True if both flanking arrows point in,
        False if both point out, None otherwise."""
        before, after = arrows[walk[i - 1]], arrows[walk[j]]
        into = (before[1] == seq[i], after[1] == seq[j])
        return True if all(into) else False if not any(into) else None

    for i in range(1, len(s1) - 1):
        for j in range(i, len(s1) - 1):
            seg = s1[i:j + 1]
            for seq2, walk2 in ((s2, w2), (list(reversed(s2)), tuple(reversed(w2)))):
                for k in range(1, len(seq2) - 1 - (j - i)):
                    if seq2[k:k + j - i + 1] == seg:
                        f1, f2 = flanks(w1, s1, i, j), flanks(walk2, seq2, k, k + j - i)
                        if f1 is not None and f2 is not None and f1 != f2:
                            return True
    return False


def complex_faces(items, compatible):
    m = len(items)
    faces = []

    def grow(face, start):
        faces.append(face)
        for i in range(start, m):
            if all(compatible[i][j] for j in face):
                grow(face + [i], i + 1)

    grow([], 0)
    return faces


def analyse(tree, orientation):
    parent, children = flatten(tree)
    n = len(parent)
    arrows0, relations = gentle_quiver(parent, children, orientation)
    arrows, rel, _ = blossom(n, arrows0, relations)
    W = walks(n, arrows, rel)
    bending = [w for w in W if not straight(w, arrows)]
    check(len(W) - len(bending) == n + 1, "number of straight walks is not n+1")
    m = len(bending)
    compatible = [[i == j or not kiss(bending[i], bending[j], arrows, n) for j in range(m)]
                  for i in range(m)]
    faces = complex_faces(bending, compatible)
    maximal = [f for f in faces if not any(all(compatible[i][j] for j in f) and i not in f
                                           for i in range(m))]
    check(all(len(f) == n for f in maximal), "complex is not pure of dimension n-1")
    # The facet C: bending walks ending at the root blossom p_r, the in-blossom at the root whose
    # relation partner is a blossom arrow.
    root = 0
    p_r = next(a for a, b in rel.items() if arrows[a][1] == root and arrows[a][0] >= n and arrows[b][1] >= n)
    blossom_vertex = arrows[p_r][0]
    C = {i for i, w in enumerate(bending) if blossom_vertex in (vertex_sequence(w, arrows)[0],
                                                              vertex_sequence(w, arrows)[-1])}
    check(len(C) == n and any(set(f) == C for f in maximal), "C is not a facet")
    F = {}
    for f in faces:
        key = (sum(1 for i in f if i not in C), sum(1 for i in f if i in C))
        F[key] = F.get(key, 0) + 1
    pts = poset(parent, children)
    check(len(maximal) == len(pts), "number of facets differs from |P_t|")
    check(F == f_closed_form(pts, n), "F-triangle differs from the closed formula")
    M = m_triangle(pts)
    # n+1 values per variable determine a polynomial of degree at most n in each variable.
    # Negative X and positive Y keep every denominator (Y-X, 1+Y, 1-UV) nonzero.
    grid_x = [Fraction(-1 - i, 7) for i in range(n + 1)]
    grid_y = [Fraction(2 + j, 5) for j in range(n + 1)]
    for x in grid_x:
        for y in grid_y:
            check(evaluate(F, x, y) == f_from_poset(M, n, x, y),
                  "F-triangle differs from the transmuted M-triangle of P_t")
    return n, len(maximal), len(faces), F


def source_example():
    """Section 5 of the source: root a with children c (top, alpha) and b (bottom, beta), d -> c."""
    tree = (((),), ())  # a -> (c -> (d)), b ; preorder a=0, c=1, d=2, b=3
    n, facets, faces, F = analyse(tree, (1,))  # free edge c-d oriented d -> c
    printed = [[1], [4, 4], [6, 14, 8], [4, 17, 23, 10], [1, 8, 22, 25, 10]]
    # Entry (i, j) of the printed matrix is the coefficient of X^j Y^(n-i).
    ours = [[F.get((j, n - i), 0) for j in range(i + 1)] for i in range(n + 1)]
    check(facets == 33 and ours == printed, "the printed n=4 example is not reproduced")
    return ours


def main():
    t0 = time.time()
    report = {"confirmed": False}
    try:
        report["source_example_n4"] = source_example()
        counts = {}
        for n in range(1, NMAX + 1):
            trees = plane_trees(n)
            cases = 0
            for tree in trees:
                _, children = flatten(tree)
                for orientation in product((0, 1), repeat=free_edge_count(children)):
                    analyse(tree, orientation)
                    cases += 1
            counts[n] = {"plane_trees": len(trees), "quivers_checked": cases}
        report["checked"] = counts
        report["confirmed"] = True
    except CheckError as error:
        report["failure"] = str(error)
    report["seconds"] = round(time.time() - t0, 1)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
