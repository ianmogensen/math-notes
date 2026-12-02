"""Checks for gamma_5^-(k) = k(4k-1)(4k^2-2k+1) (Finch, arXiv:2607.07688v4, Addendum I).

Standard library only. Run with `python verify.py`; prints one JSON object with "confirmed".
"""
import itertools
import json
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------- polynomials in k (coefficient lists, low first)

def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def pneg(p):
    return [-c for c in p]


def psub(p, q):
    return padd(p, pneg(q))


def pmul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def peval(p, k):
    return sum(c * k ** i for i, c in enumerate(p))


def pshift2(p):
    """Coefficients of p(j + 2) in j."""
    out = [0]
    for c in reversed(p):  # Horner: out = out*(j+2) + c
        out = padd(pmul(out, [2, 1]), [c])
    return out


def positive_for_k_ge_2(p):
    """Sufficient test: every coefficient of p(j+2) is >= 0 and p(2) > 0."""
    s = pshift2(p)
    return all(c >= 0 for c in s) and s[0] > 0


def sign(perm):
    s, seen = 1, [False] * len(perm)
    for i in range(len(perm)):
        if not seen[i]:
            j, length = i, 0
            while not seen[j]:
                seen[j] = True
                j = perm[j]
                length += 1
            if length % 2 == 0:
                s = -s
    return s


def pdet(mat):
    n = len(mat)
    total = [0]
    for perm in itertools.permutations(range(n)):
        term = [sign(perm)]
        for i in range(n):
            term = pmul(term, mat[i][perm[i]])
        total = padd(total, term)
    return total


def idet(mat):
    """Exact integer determinant (Bareiss)."""
    m = [row[:] for row in mat]
    n, s, prev = len(m), 1, 1
    for i in range(n - 1):
        if m[i][i] == 0:
            for r in range(i + 1, n):
                if m[r][i] != 0:
                    m[i], m[r] = m[r], m[i]
                    s = -s
                    break
            else:
                return 0
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                m[r][c] = (m[r][c] * m[i][i] - m[r][i] * m[i][c]) // prev
        prev = m[i][i]
    return s * m[n - 1][n - 1]


def minor(mat, r, c):
    return [row[:c] + row[c + 1:] for i, row in enumerate(mat) if i != r]


# ---------------------------------------------------------------- checks

def check_witness(w, F, kmax=300):
    M = [[trim(e) for e in row] for row in w["M_k"]]
    detM = pdet(M)
    assert detM == [w["det_M_k"]] == [-1], f"det M_k = {detM}"
    A = [[M[i][j] for j in w["A_k_cols"]] for i in w["A_k_rows"]]
    detA = pdet(A)
    assert detA == F, f"det A_k = {detA}, F = {F}"
    # every entry is c0 + c1 k with |c0 + c1 k| <= k for all k >= 2 (c1 in {-1,0,1}, small c0)
    for row in M:
        for e in row:
            e = e + [0] * (2 - len(e))
            c0, c1 = e[0], e[1]
            assert c1 in (-1, 0, 1)
            if c1 == 0:
                assert abs(c0) <= 2
            else:
                assert -4 <= c1 * c0 <= 0
    assert any(trim(e) in ([0, 1], [0, -1]) for row in M for e in row), "no entry equal to +-k"
    for k in range(w["k_min"], kmax + 1):
        Mk = [[peval(e, k) for e in row] for row in M]
        assert max(abs(x) for row in Mk for x in row) == k
        assert idet(Mk) == -1
        cof = [[(-1) ** (r + c) * idet(minor(Mk, r, c)) for c in range(5)] for r in range(5)]
        # inverse = adj / det = -adj^T; its max-norm is the largest |cofactor|
        assert max(abs(x) for row in cof for x in row) == peval(F, k)
        assert -cof[4][4] == -peval(F, k)  # (M^-1)_{55} = C_55 / det M
    return kmax


def check_identities(F):
    k = [0, 1]
    N0 = [0, 0, 4]
    N1 = [1, -2, 4]
    N2 = [4, -4, 4]
    c = [0, -2, 2]
    assert F == pmul(pmul(k, [-1, 4]), N1) == [0, -1, 6, -12, 16]
    assert F == pmul(k, padd(pmul(pmul([-1, 2], [-1, 2]), [-1, 2]), [0, 0, 0, 8]))  # k((2k-1)^3+(2k)^3)
    F2 = pmul(F, F)
    # Section 1: three touched rows (2,1,1) and four touched rows (1,1,1,1)
    gap3 = psub(F2, pmul(pmul(N0, N2), pmul(N1, N1)))
    assert gap3 == pmul(pmul([0, 0, 1], [-15, 8]), pmul(N1, N1))
    assert positive_for_k_ge_2(gap3)
    assert psub(pmul(k, [-1, 4]), N1) == [-1, 1]  # k(4k-1) - N1 = k - 1 > 0
    # Section 2(a): Fischer bound
    assert psub(pmul(N0, N1), pmul(c, c)) == [0, 0, 0, 0, 12]
    gapa = psub(pmul([0, 0, 1], pmul([-1, 4], [-1, 4])), [0, 0, 0, 0, 12])
    assert gapa == pmul([0, 0, 1], [1, -8, 4]) and positive_for_k_ge_2(gapa)
    assert psub(N0, N1) == [-1, 2]
    # Section 2(b): F minus each Hadamard value, for (m, det T') in the allowed list
    values = {(0, 0): [0, 0, 0, -12, 16], (0, -4): [0, 1, 0, -12, 16], (1, 0): [0, 0, 2, -12, 16],
              (2, 0): [0, 0, 4, -12, 16], (2, 4): [0, -1, 4, -12, 16], (3, 4): [0, -1, 6, -12, 16]}
    for (m, dt), v in values.items():
        assert v == trim([0, Fraction(-dt, 4), 2 * m, -12, 16])
        gap = psub(F, v)
        assert gap == [0] if (m, dt) == (3, 4) else positive_for_k_ge_2(gap)
    return True


def check_section1(F, kmax=15):
    """All deficit matrices with total 4 touching >= 3 rows: product of row norms < F^2."""
    worst = {}
    cells = [(i, j) for i in range(4) for j in range(4)]
    for k in range(2, kmax + 1):
        best = 0
        for combo in itertools.combinations_with_replacement(range(16), 4):
            delta = [[0] * 4 for _ in range(4)]
            for idx in combo:
                i, j = cells[idx]
                delta[i][j] += 1
            if any(x > k for row in delta for x in row):
                continue
            if sum(1 for row in delta if any(row)) < 3:
                continue
            prod = 1
            for row in delta:
                prod *= sum((k - x) ** 2 for x in row)
            best = max(best, prod)
        Fk = peval(F, k)
        assert best < Fk * Fk, (k, best, Fk * Fk)
        assert best == 4 * k * k * (4 * k * k - 4 * k + 4) * (4 * k * k - 2 * k + 1) ** 2
        worst[k] = best
    return kmax


def interpolate(xs, ys):
    """Integer-coefficient polynomial through the points (exact Lagrange)."""
    poly = [Fraction(0)]
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        basis, denom = [Fraction(1)], Fraction(1)
        for j, xj in enumerate(xs):
            if j != i:
                basis = [a - xj * b for a, b in zip([Fraction(0)] + basis, basis + [Fraction(0)])]
                denom *= xi - xj
        poly = [a + yi * b / denom for a, b in itertools.zip_longest(poly, basis, fillvalue=Fraction(0))]
    assert all(c.denominator == 1 for c in poly)
    return trim([int(c) for c in poly])


def check_section2(F, kmax=400):
    """D = 3: every S in {+-1}^{4x4} (normalized) and three unit deficits in distinct rows and columns."""
    configs, hadamard, equality, polys = 0, 0, 0, {}
    placements = []
    for rows in itertools.combinations(range(4), 3):
        for cols in itertools.permutations(range(4), 3):
            placements.append(tuple(zip(rows, cols)))
    assert len(placements) == 96
    for bits in range(1 << 9):
        S = [[1] * 4] + [[1] + [1 if bits >> (3 * (i - 1) + (j - 1)) & 1 else -1 for j in range(1, 4)]
                         for i in range(1, 4)]
        is_h = all(sum(S[a][j] * S[b][j] for j in range(4)) == (4 if a == b else 0)
                   for a in range(4) for b in range(4))
        for place in placements:
            E = [[0] * 4 for _ in range(4)]
            for (i, j) in place:
                E[i][j] = S[i][j]
            ys = [idet([[k * S[i][j] - E[i][j] for j in range(4)] for i in range(4)]) for k in range(5)]
            p = interpolate(list(range(5)), ys)
            configs += 1
            if is_h:
                hadamard += 1
                (r1, c1), (r2, c2), (r3, c3) = place
                s = [S[r][c] for r, c in place]
                pi = {}
                for a, b in ((0, 1), (0, 2), (1, 2)):
                    ra, ca = place[a]
                    rb, cb = place[b]
                    pi[(a, b)] = S[ra][ca] * S[ra][cb] * S[rb][ca] * S[rb][cb]
                m = sum(1 for v in pi.values() if v == -1)
                T = [[s[a] * S[place[a][0]][place[b][1]] for b in range(3)] for a in range(3)]
                dT = idet(T)
                assert dT == 2 * m - 2 + (T[0][1] * T[1][2] * T[2][0]) * (1 + (-1) ** m)
                pred = trim([0, Fraction(-dT, 4), 2 * m, -12, 16])
                assert p == pred or p == pneg(pred), (S, place, p, pred)
                if m == 3:
                    equality += 1
            else:
                m = None
            extremal = is_h and m == 3
            polys[tuple(p)] = polys.get(tuple(p), True) and extremal
    for p, all_extremal in polys.items():
        for k in range(2, kmax + 1):
            v, Fk = abs(peval(p, k)), peval(F, k)
            assert v <= Fk
            if v == Fk:
                assert all_extremal, (p, k)
    return {"configurations": configs, "hadamard_configurations": hadamard, "extremal_configurations": equality,
            "distinct_det_polynomials": len(polys), "k_range": [2, kmax]}


def main():
    w = json.loads((HERE / "WITNESS.json").read_text(encoding="utf-8"))
    F = trim(w["F_coefficients"])
    report = {}
    report["witness_k_checked"] = [w["k_min"], check_witness(w, F)]
    report["polynomial_identities"] = check_identities(F)
    report["section1_exhaustive_k_max"] = check_section1(F)
    report["section2_exhaustive"] = check_section2(F)
    report["confirmed"] = True
    report["details"] = ("det M_k = -1 and det A_k = 16k^4-12k^3+6k^2-k as polynomials; ||M_k|| = k and "
                         "||M_k^-1|| = F(k) for k = 2..300; all inequalities of the proof hold as polynomial "
                         "identities with nonnegative shifted coefficients; exhaustive finite cross-checks passed")
    print(json.dumps({"confirmed": True, **{k: v for k, v in report.items() if k != "confirmed"}}))


if __name__ == "__main__":
    try:
        main()
    except AssertionError as error:
        print(json.dumps({"confirmed": False, "error": repr(error)[:2000]}))
        raise SystemExit(1)
