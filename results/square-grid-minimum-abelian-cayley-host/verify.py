"""Checks for eta(P_r x P_r) = r(r+2) (Fokam Souop-Bitjoka, arXiv:2611.38607v1, Section 9, Problem 6).

Standard library only. Run with `python verify.py`; prints one JSON object with "confirmed".
"""
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------- finite abelian groups

def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield []
        return
    for first in range(min(n, largest), 0, -1):
        for rest in partitions(n - first, first):
            yield [first] + rest


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def abelian_groups(n):
    """Every abelian group of order n, once, as a list of cyclic factor orders (prime powers)."""
    per_prime = [[[p ** e for e in part] for part in partitions(a)] for p, a in factor(n).items()]
    for combo in itertools.product(*per_prime):
        yield [m for block in combo for m in block]


class Group:
    def __init__(self, mods):
        self.mods = mods
        self.n = 1
        for m in mods:
            self.n *= m
        elems = list(itertools.product(*[range(m) for m in mods])) if mods else [()]
        index = {e: i for i, e in enumerate(elems)}
        self.add = [[index[tuple((a + b) % m for a, b, m in zip(x, y, mods))] for y in elems] for x in elems]
        self.neg = [index[tuple((-a) % m for a, m in zip(x, mods))] for x in elems]
        self.zero = index[tuple(0 for _ in mods)]

    def symmetric_sets(self, d):
        classes, seen = [], set()
        for x in range(self.n):
            if x != self.zero and x not in seen:
                pair = {x, self.neg[x]}
                seen |= pair
                classes.append(sorted(pair))
        def rec(i, size, chosen):
            if size == d:
                yield frozenset(chosen)
                return
            if i == len(classes) or size > d:
                return
            c = classes[i]
            if size + len(c) <= d:
                yield from rec(i + 1, size + len(c), chosen + c)
            yield from rec(i + 1, size, chosen)
        yield from rec(0, 0, [])


def grid(r):
    verts = [(i, j) for j in range(r) for i in range(r)]
    adj = {v: set() for v in verts}
    for (i, j) in verts:
        for (a, b) in ((i + 1, j), (i, j + 1)):
            if a < r and b < r:
                adj[(i, j)].add((a, b))
                adj[(a, b)].add((i, j))
    return verts, adj


def embeds(G, S, r):
    """Is there an induced embedding of P_r x P_r into Cay(G, S)? Backtracking, f(0,0) = 0."""
    verts, adj = grid(r)
    inS = [False] * G.n
    for s in S:
        inS[s] = True
    Slist = sorted(S)
    neg, add = G.neg, G.add
    order = verts  # row-major: every vertex after the first has a placed neighbour (left or below)
    label = {}
    used = [False] * G.n

    def ok(v, x):
        if used[x]:
            return False
        for u, y in label.items():
            if inS[add[x][neg[y]]] != (u in adj[v]):
                return False
        return True

    def rec(t):
        if t == len(order):
            return True
        v = order[t]
        i, j = v
        anchor = (i - 1, j) if i > 0 else (i, j - 1)
        base = label[anchor]
        for s in Slist:
            x = add[base][s]
            if ok(v, x):
                label[v] = x
                used[x] = True
                if rec(t + 1):
                    return True
                del label[v]
                used[x] = False
        return False

    label[order[0]] = G.zero
    used[G.zero] = True
    return rec(1)


def degree_allowed(r, N, d):
    """Edge count between the grid image and the rest: d r^2 - 4r(r-1) <= d (N - r^2); parity of regular graphs."""
    return d >= 4 and d <= N - 1 and d * r * r - 4 * r * (r - 1) <= d * (N - r * r) and (N * d) % 2 == 0


# ---------------------------------------------------------------- checks

def check_host(r):
    M = r * (r + 2)
    verts, adj = grid(r)
    lab = {(i, j): (i + (r + 1) * j) % M for (i, j) in verts}
    S = {1, M - 1, r + 1, M - r - 1}
    assert len(set(lab.values())) == r * r
    for u in verts:
        for v in verts:
            if u != v:
                assert (((lab[u] - lab[v]) % M) in S) == (v in adj[u])
    return True


def check_counting(rmax=200):
    """Below r(r+2), the edge count leaves only degree 4, except the listed small cases."""
    exceptions = {}
    for r in range(3, rmax + 1):
        M = r * (r + 2)
        assert M < 2 * r * r
        for N in range(r * r, M):
            # d r^2 - 4r(r-1) <= d (N - r^2)  <=>  d (2r^2 - N) <= 4r(r-1), and 2r^2 - N > 0 here
            dmax = min(N - 1, (4 * r * (r - 1)) // (2 * r * r - N))
            for d in range(5, dmax + 1):
                assert degree_allowed(r, N, d) == ((N * d) % 2 == 0)
                if (N * d) % 2 == 0:
                    exceptions.setdefault(r, []).append((N, d))
            if degree_allowed(r, N, 4):
                assert N >= r * r + r
            assert not degree_allowed(r, N, dmax + 1) if dmax + 1 < N else True
    assert exceptions == {3: [(14, 5), (14, 6)], 5: [(34, 5)]}, exceptions
    return {str(r): v for r, v in exceptions.items()}


def check_exhaustive(r):
    M = r * (r + 2)
    searched = []
    for N in range(r * r, M):
        for mods in abelian_groups(N):
            G = None
            for d in range(4, N):
                if not degree_allowed(r, N, d):
                    continue
                G = G or Group(mods)
                count = 0
                for S in G.symmetric_sets(d):
                    count += 1
                    assert not embeds(G, S, r), (r, N, mods, sorted(S))
                searched.append({"order": N, "group": mods, "degree": d, "connection_sets": count})
    # sanity: the search does find the known host of order r(r+2)
    G = Group([M]) if r != 2 else None
    assert embeds(G, frozenset({1, M - 1, r + 1, M - r - 1}), r)
    return searched


def cyclic_like_K():
    """Z/3 x (Z/2)^2 with (z, v) encoded as 4z + v."""
    n = 12
    add = [[4 * ((x // 4 + y // 4) % 3) + ((x % 4) ^ (y % 4)) for y in range(n)] for x in range(n)]
    neg = [4 * ((-(x // 4)) % 3) + (x % 4) for x in range(n)]
    autos = []
    for sz in (1, 2):
        for perm in itertools.permutations([1, 2, 3]):
            pv = [0] + list(perm)
            autos.append([4 * ((sz * (x // 4)) % 3) + pv[x % 4] for x in range(n)])
    return n, add, neg, list(range(1, 8)), autos


def cyclic(n):
    add = [[(x + y) % n for y in range(n)] for x in range(n)]
    neg = [(-x) % n for x in range(n)]
    units = [u for u in range(1, n) if all((u * x) % n for x in range(1, n))]
    autos = [[(u * x) % n for x in range(n)] for u in units]
    return n, add, neg, list(range(1, n // 2 + 1)), autos


def r3_table(spec, degree):
    n, add, neg, reps, autos = spec
    canon = set()
    for size in range(1, len(reps) + 1):
        for R in itertools.combinations(reps, size):
            S = set(R) | {neg[x] for x in R}
            if len(S) != degree:
                continue
            canon.add(min(tuple(sorted(a[x] for x in S)) for a in autos))
    rows = []
    for S in sorted(canon, key=lambda s: (len([x for x in s if x in reps]), tuple(x for x in s if x in reps))):
        Sset = set(S)
        best, best_pairs = None, None
        for X in itertools.combinations(sorted(S), 4):
            if any(add[a][neg[b]] in Sset for a in X for b in X if a != b):
                continue
            pairs = []
            for y in range(n):
                if y == 0 or y in Sset:
                    continue
                m = sum(1 << i for i, x in enumerate(X) if add[y][neg[x]] in Sset)
                if m in (3, 5, 6, 9, 10, 12):
                    pairs.append((y, m))
            count = len({m for _, m in pairs})
            if best is None or count > best:
                best, best_pairs = count, pairs
        rows.append((tuple(x for x in S if x in reps), best, best_pairs, Sset, add, neg))
    return rows


def check_r3_tables(w):
    specs = {(12,): cyclic(12), (2, 6): cyclic_like_K(), (13,): cyclic(13), (14,): cyclic(14)}
    computed = {}
    for entry in w["r3_orbit_table"]:
        rows = r3_table(specs[tuple(entry["group"])], entry["degree"])
        got_R = [list(row[0]) for row in rows]
        got_max = [row[1] for row in rows]
        assert got_R == entry["R"], (entry["group"], entry["degree"], got_R)
        assert got_max == entry["maxima"], (entry["group"], entry["degree"], got_max)
        for row in rows:
            computed[(tuple(entry["group"]), row[0])] = row
    for entry in w["r3_mask_rows"]:
        R, pairs, Sset, add, neg = computed[(tuple(entry["group"]), tuple(entry["R"]))][0:1] + \
            computed[(tuple(entry["group"]), tuple(entry["R"]))][2:]
        assert [list(p) for p in pairs] == entry["pairs"], (entry, pairs)
        masks = {m: y for y, m in pairs}
        missing = {3, 5, 6, 9, 10, 12} - set(masks)
        complement = {3: 12, 12: 3, 5: 10, 10: 5, 6: 9, 9: 6}
        # the two unused masks must be a complementary pair, so the missing masks determine it
        assert missing and missing | {complement[m] for m in missing} == missing | {complement[next(iter(missing))]}
        omit = missing | {complement[next(iter(missing))]}
        assert len(omit) == 2
        forced = [masks[m] for m in sorted({3, 5, 6, 9, 10, 12} - omit)]
        a, b = entry["adjacent_corners"]
        assert a in forced and b in forced and add[a][neg[b]] in Sset
        assert len([y for y, m in pairs if m not in omit]) == 4  # each required mask at a unique label
    return True


def main():
    w = json.loads((HERE / "WITNESS.json").read_text(encoding="utf-8"))
    report = {}
    lo, hi = w["host_r_range"]
    report["host_checked_r"] = [lo, hi] if all(check_host(r) for r in range(lo, hi + 1)) else None
    report["counting_exceptions_r_le_200"] = check_counting()
    report["exhaustive"] = {}
    for r in w["exhaustive_r"]:
        searched = check_exhaustive(r)
        report["exhaustive"][str(r)] = {"orders": [r * r + r, r * r + 2 * r - 1],
                                        "group_degree_cases": len(searched),
                                        "connection_sets": sum(s["connection_sets"] for s in searched)}
    report["r3_tables"] = check_r3_tables(w)
    print(json.dumps({"confirmed": True, **report}))


if __name__ == "__main__":
    try:
        main()
    except AssertionError as error:
        print(json.dumps({"confirmed": False, "error": repr(error)[:2000]}))
        raise SystemExit(1)
