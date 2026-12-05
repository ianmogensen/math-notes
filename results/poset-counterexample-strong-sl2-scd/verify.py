"""Independent verifier for the 18-element counterexample to Conjecture 1.2 of arXiv:2610.24148."""

from collections import deque
from fractions import Fraction
import json

RANK_SIZES = [1, 3, 5, 5, 3, 1]
COVERS = [
    (0, 1, Fraction(1), Fraction(8)),
    (0, 2, Fraction(1), Fraction(-3)),
    (1, 4, Fraction(1), Fraction(55, 9)),
    (1, 5, Fraction(1), Fraction(8, 9)),
    (1, 6, Fraction(1), Fraction(-3, 2)),
    (1, 7, Fraction(1), Fraction(-8)),
    (1, 8, Fraction(1), Fraction(27, 2)),
    (2, 6, Fraction(-1), Fraction(-4)),
    (2, 8, Fraction(-1, 3), Fraction(12)),
    (3, 4, Fraction(1), Fraction(3)),
    (3, 6, Fraction(-55, 27), Fraction(3, 2)),
    (3, 8, Fraction(-55, 81), Fraction(-9, 2)),
    (4, 11, Fraction(1), Fraction(10, 9)),
    (4, 12, Fraction(1), Fraction(9)),
    (5, 9, Fraction(1), Fraction(-3)),
    (5, 11, Fraction(4, 5), Fraction(55, 9)),
    (6, 9, Fraction(1, 2), Fraction(8, 9)),
    (7, 9, Fraction(-9), Fraction(-3)),
    (7, 10, Fraction(1), Fraction(9, 11)),
    (7, 11, Fraction(-63, 11), Fraction(175, 36)),
    (7, 12, Fraction(-2, 11), Fraction(5, 4)),
    (7, 13, Fraction(1), Fraction(-27, 4)),
    (8, 9, Fraction(12), Fraction(-64, 27)),
    (8, 11, Fraction(81, 10), Fraction(110, 27)),
    (8, 13, Fraction(-3, 2), Fraction(-6)),
    (9, 15, Fraction(-4, 9), Fraction(45, 4)),
    (10, 14, Fraction(-81, 55), Fraction(-11, 3)),
    (10, 15, Fraction(-36, 55), Fraction(27, 4)),
    (10, 16, Fraction(-36, 55), Fraction(16, 9)),
    (11, 14, Fraction(1), Fraction(-12, 5)),
    (11, 15, Fraction(1), Fraction(2187, 220)),
    (11, 16, Fraction(1), Fraction(144, 55)),
    (12, 15, Fraction(-1), Fraction(-27, 22)),
    (12, 16, Fraction(9, 2), Fraction(16, 11)),
    (13, 15, Fraction(-1), Fraction(-5, 4)),
    (16, 17, Fraction(1), Fraction(5)),
]

SET_A = {0, 2, 3, 5, 6, 10, 12, 13, 14, 17}
SET_B = {1, 4, 7, 8, 9, 11, 15, 16}


def matmul(a, b, n):
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def main():
    n = sum(RANK_SIZES)
    rk = [r for r, sz in enumerate(RANK_SIZES) for _ in range(sz)]
    omega = [2 * r - 5 for r in rk]

    # 1. Validate cover edges, exact rank step, nonzero coefficients, and connectedness.
    edge_set = set()
    adj = [[] for _ in range(n)]
    up = [[] for _ in range(n)]
    for u, v, ev, fv in COVERS:
        assert 0 <= u < n and 0 <= v < n
        assert (u, v) not in edge_set
        assert rk[v] - rk[u] == 1 and omega[v] - omega[u] == 2
        assert ev != 0 and fv != 0
        edge_set.add((u, v))
        adj[u].append(v)
        adj[v].append(u)
        up[u].append(v)

    seen = {0}
    queue = deque([0])
    while queue:
        cur = queue.popleft()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    assert len(seen) == n

    # 2. Build E, F, H over Q and check all three sl_2 relations exactly.
    E = [[Fraction(0)] * n for _ in range(n)]
    F = [[Fraction(0)] * n for _ in range(n)]
    H = [[Fraction(omega[i]) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for u, v, ev, fv in COVERS:
        E[v][u] = ev
        F[u][v] = fv

    for i in range(n):
        for j in range(n):
            if (j, i) not in edge_set:
                assert E[i][j] == 0
            if (i, j) not in edge_set:
                assert F[i][j] == 0

    EF = matmul(E, F, n)
    FE = matmul(F, E, n)
    HE = matmul(H, E, n)
    EH = matmul(E, H, n)
    HF = matmul(H, F, n)
    FH = matmul(F, H, n)
    for i in range(n):
        for j in range(n):
            assert EF[i][j] - FE[i][j] == H[i][j]
            assert HE[i][j] - EH[i][j] == 2 * E[i][j]
            assert HF[i][j] - FH[i][j] == -2 * F[i][j]

    # 3. Enumerate all saturated symmetric chains and verify the A/B Farkas certificate.
    chains = []
    for r in range(3):
        for start in [x for x in range(n) if rk[x] == r]:
            stack = [[start]]
            while stack:
                path = stack.pop()
                if rk[path[-1]] == 5 - r:
                    chains.append(tuple(path))
                else:
                    for nxt in up[path[-1]]:
                        stack.append(path + [nxt])

    assert SET_A | SET_B == set(range(n)) and not (SET_A & SET_B)
    assert len(SET_A) == 10 and len(SET_B) == 8
    min_b_minus_a = min(sum(1 for x in ch if x in SET_B) - sum(1 for x in ch if x in SET_A) for ch in chains)
    assert min_b_minus_a >= 0

    # 4. Independently confirm zero integral SCDs by exhaustive backtracking.
    used = [False] * n
    scd_count = 0

    def search_scd():
        nonlocal scd_count
        start = next((x for x in range(n) if not used[x]), None)
        if start is None:
            scd_count += 1
            return
        target_rk = 5 - rk[start]
        if target_rk < rk[start]:
            return

        def extend(cur):
            if rk[cur] == target_rk:
                search_scd()
                return
            for nxt in up[cur]:
                if not used[nxt]:
                    used[nxt] = True
                    extend(nxt)
                    used[nxt] = False

        used[start] = True
        extend(start)
        used[start] = False

    search_scd()
    assert scd_count == 0

    print(json.dumps({
        "confirmed": True,
        "details": (
            f"Connected 18-element poset with rank vector {RANK_SIZES} and {len(COVERS)} cover relations "
            f"(all E, F nonzero): exact rational [E,F]=H, [H,E]=2E, [H,F]=-2F verified; "
            f"all {len(chains)} saturated symmetric chains satisfy |c cap A| <= |c cap B| with |A|=10 > |B|=8 "
            f"(no fractional SCD); exhaustive backtracking found {scd_count} SCDs."
        ),
    }))


if __name__ == "__main__":
    main()
