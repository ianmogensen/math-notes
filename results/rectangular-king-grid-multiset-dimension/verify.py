#!/usr/bin/env python3
"""Finite cross-check for the note "Three landmarks never resolve a rectangular king grid".

For every board [0,W] x [0,H] with 4 <= H <= W in a finite range (the king grid P_{W+1} x P_{H+1}),
it checks by exhaustive search that every set of three landmarks has a collision: two distinct
vertices with the same multiset of distances (Chebyshev metric) to the landmarks. As a control it
also finds a resolving set of four landmarks on the 5 x 5 king grid, so the search does detect
resolving sets when they exist.

Standard library only. Prints one JSON object; "confirmed" is true when every check passed.
"""
import json
import time
from itertools import combinations
from operator import add

BOARDS = [(W, H) for H in range(4, 10) for W in range(H, 2 * H + 3) if (W + 1) * (H + 1) <= 120]


def vertices(W, H):
    return [(x, y) for x in range(W + 1) for y in range(H + 1)]


def encodings(V):
    # A multiset of at most three distances is determined by the sum of 4**d over its elements.
    return [[4 ** max(abs(x - a), abs(y - b)) for (x, y) in V] for (a, b) in V]


def resolving_triples(W, H):
    """Number of three-landmark sets with no collision."""
    V = vertices(W, H)
    P = encodings(V)
    n = len(V)
    bad = 0
    for i in range(n):
        for j in range(i + 1, n):
            Pij = list(map(add, P[i], P[j]))
            for k in range(j + 1, n):
                if len(set(map(add, Pij, P[k]))) == n:
                    bad += 1
    return bad


def resolving_set_of_size_four(W, H):
    V = vertices(W, H)
    for S in combinations(V, 4):
        reps = {tuple(sorted(max(abs(x - a), abs(y - b)) for (a, b) in S)) for (x, y) in V}
        if len(reps) == len(V):
            return S
    return None


def main():
    t0 = time.time()
    report = {"confirmed": False}
    checked, triples = [], 0
    ok = True
    for W, H in BOARDS:
        n = (W + 1) * (H + 1)
        triples += n * (n - 1) * (n - 2) // 6
        if resolving_triples(W, H):
            ok = False
            report["failure"] = f"a resolving three-landmark set exists for W={W}, H={H}"
            break
        checked.append(f"{W + 1}x{H + 1}")
    S = resolving_set_of_size_four(4, 4)
    report.update({
        "king_grids_checked": checked,
        "three_landmark_sets_checked": triples,
        "control_resolving_set_5x5": [list(p) for p in S] if S else None,
        "confirmed": ok and S is not None,
        "seconds": round(time.time() - t0, 1),
    })
    print(json.dumps(report))


if __name__ == "__main__":
    main()
