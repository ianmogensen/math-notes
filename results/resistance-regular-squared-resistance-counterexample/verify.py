"""Independent verifier for the counterexample to Conjecture 7.6 of arXiv:2611.21670."""

from fractions import Fraction
import json

M = 6655065639936
FULL_0 = (1, 3, 5, 7, 9)
FULL_1 = (1, 3, 17, 33)
EVEN_BASE_CLEAR = 4159013398
EVEN_BASE_SET = 15647729578
EVEN_ADD_16_32_48 = 237680915712
EVEN_ADD_4 = 3327532819968
CROSS_CLEAR = 12775550533
CROSS_SET = 7031192443


def parity(x):
    return bin(x).count("1") & 1


def invert_rational(mat):
    n = len(mat)
    aug = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(mat)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        d = aug[col][col]
        aug[col] = [v / d for v in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][k] - f * aug[col][k] for k in range(2 * n)]
    return [row[n:] for row in aug]


def toy_transfer_crosscheck():
    """Verify the W_0 cancellation and 1/m^2, 1/m^3 quotient formulas directly on a 48-vertex toy graph."""
    tm = 6
    tn = 2 * 4 * tm

    def idx(layer, x, z):
        return (layer * 4 + x) * tm + z

    adj = [[0] * tn for _ in range(tn)]
    for x in range(4):
        for z1 in range(tm):
            for z2 in range(tm):
                if z1 != z2:
                    adj[idx(1, x, z1)][idx(1, x, z2)] = 1
                adj[idx(0, x, z1)][idx(0, x ^ 1, z2)] = 1
                if (z2 - z1) % tm in (1, tm - 1):
                    adj[idx(0, x, z1)][idx(0, x ^ 2, z2)] = 1
                    adj[idx(1, x, z1)][idx(1, x ^ 2, z2)] = 1
            for y in range(4):
                adj[idx(0, x, z1)][idx(1, y, z1)] = 1
                adj[idx(1, y, z1)][idx(0, x, z1)] = 1

    assert all(adj[i][j] == adj[j][i] and adj[i][i] == 0 for i in range(tn) for j in range(tn))
    L = [[Fraction(sum(adj[i]) if i == j else -adj[i][j]) for j in range(tn)] for i in range(tn)]
    inv = invert_rational([[L[i][j] + Fraction(1, tn) for j in range(tn)] for i in range(tn)])
    Lp = [[inv[i][j] - Fraction(1, tn) for j in range(tn)] for i in range(tn)]

    u0, u1 = idx(0, 0, 0), idx(1, 0, 0)
    lp0, lp1 = Lp[u0][u0], Lp[u1][u1]
    lp2_0 = sum(Lp[u0][k] ** 2 for k in range(tn))
    lp2_1 = sum(Lp[u1][k] ** 2 for k in range(tn))

    tD0, tD1 = Fraction(tm + 2 + 4, tm), Fraction(2 + 4, tm)
    tb0 = tb1 = tb20 = tb21 = Fraction(0)
    for j in range(4):
        s0 = (-1 if parity(j & 1) else 1) * Fraction(1) + (-1 if parity(j & 2) else 1) * Fraction(2, tm)
        s1 = (-1 if parity(j & 2) else 1) * Fraction(2, tm)
        sc = sum((-1 if parity(j & x) else 1) * Fraction(1, tm) for x in range(4))
        a, b, c = tD0 - s0, tD1 - s1, sc
        if j == 0:
            tb0 += Fraction(1, 4 * c)
            tb1 += Fraction(1, 4 * c)
            tb20 += Fraction(1, 8 * c * c)
            tb21 += Fraction(1, 8 * c * c)
        else:
            det = a * b - c * c
            tb0 += b / det
            tb1 += a / det
            tb20 += (b * b + c * c) / (det * det)
            tb21 += (a * a + c * c) / (det * det)
    tb0 /= 4
    tb1 /= 4
    tb20 /= 4
    tb21 /= 4
    assert lp0 - lp1 == (tb0 - tb1) / (tm ** 2)
    assert lp2_0 - lp2_1 == (tb20 - tb21) / (tm ** 3)


def main():
    # 1. Validate simplicity, symmetry, and connectivity parameters.
    assert M % 2 == 0 and M > 0
    assert len(set(FULL_0)) == 5 and all(1 <= x <= 63 and x % 2 == 1 for x in FULL_0)
    assert len(set(FULL_1)) == 4 and all(1 <= x <= 63 and x % 2 == 1 for x in FULL_1)

    w0 = [0] * 64
    w1 = [0] * 64
    wc = [0] * 64
    for x in FULL_0:
        w0[x] = M
    for x in FULL_1:
        w1[x] = M
    for x in range(2, 64, 2):
        cnt = EVEN_BASE_SET if (x & 8) else EVEN_BASE_CLEAR
        if x in (16, 32, 48):
            cnt += EVEN_ADD_16_32_48
        if x == 4:
            cnt += EVEN_ADD_4
        assert 0 < cnt < M and cnt % 2 == 0
        w0[x] = w1[x] = cnt
    for x in range(64):
        cnt = CROSS_SET if (x & 8) else CROSS_CLEAR
        assert 0 < cnt < M and cnt % 2 == 1
        wc[x] = cnt

    # 2. Exact degrees.
    d0 = sum(w0) + sum(wc)
    d1 = (M - 1) + sum(w1) + sum(wc)
    assert d0 == 38262468416234 and d1 == 38262468416233 and d0 == d1 + 1

    # 3. Exact 2x2 Walsh-Hadamard blocks of the 128-vertex quotient weighted Laplacian B.
    D0 = Fraction(sum(w0) + sum(wc), M)
    D1 = Fraction(sum(w1) + sum(wc), M)
    blocks_inv = []
    diag_b0 = diag_b1 = diag_b20 = diag_b21 = Fraction(0)

    for j in range(64):
        s0 = sum((-1 if parity(j & x) else 1) * Fraction(w0[x], M) for x in range(1, 64))
        s1 = sum((-1 if parity(j & x) else 1) * Fraction(w1[x], M) for x in range(1, 64))
        sc = sum((-1 if parity(j & x) else 1) * Fraction(wc[x], M) for x in range(64))
        a, b, c = D0 - s0, D1 - s1, sc
        if j == 0:
            assert a == c and b == c and c == Fraction(2, 21)
            bp0 = bp1 = Fraction(1, 4 * c)
            bpc = Fraction(-1, 4 * c)
            bp20 = bp21 = Fraction(1, 8 * c * c)
        else:
            det = a * b - c * c
            assert a > 0 and b > 0 and det > 0
            bp0, bp1, bpc = b / det, a / det, c / det
            bp20 = (b * b + c * c) / (det * det)
            bp21 = (a * a + c * c) / (det * det)
        blocks_inv.append((bp0, bp1, bpc))
        diag_b0 += bp0
        diag_b1 += bp1
        diag_b20 += bp20
        diag_b21 += bp21

    diag_b0 /= 64
    diag_b1 /= 64
    diag_b20 /= 64
    diag_b21 /= 64

    # 4. Independently verify B * B^+ = I - J/128 on the explicit 128-vertex quotient.
    # By Z_2^6 translation symmetry, checking columns (0, 0) and (1, 0) verifies all 128 columns.
    bp_col0 = [[Fraction(0)] * 64, [Fraction(0)] * 64]
    bp_col1 = [[Fraction(0)] * 64, [Fraction(0)] * 64]
    for x in range(64):
        v00 = v10 = v01 = v11 = Fraction(0)
        for j in range(64):
            sgn = -1 if parity(j & x) else 1
            bp0, bp1, bpc = blocks_inv[j]
            v00 += sgn * bp0
            v10 += sgn * bpc
            v01 += sgn * bpc
            v11 += sgn * bp1
        bp_col0[0][x], bp_col0[1][x] = v00 / 64, v10 / 64
        bp_col1[0][x], bp_col1[1][x] = v01 / 64, v11 / 64

    assert sum(bp_col0[0]) + sum(bp_col0[1]) == 0
    assert sum(bp_col1[0]) + sum(bp_col1[1]) == 0

    for col_layer, col in ((0, bp_col0), (1, bp_col1)):
        for row_layer in (0, 1):
            w_same = w0 if row_layer == 0 else w1
            D_row = D0 if row_layer == 0 else D1
            for y in range(64):
                val = D_row * col[row_layer][y]
                for delta in range(1, 64):
                    if w_same[delta]:
                        val -= Fraction(w_same[delta], M) * col[row_layer][y ^ delta]
                for delta in range(64):
                    val -= Fraction(wc[delta], M) * col[1 - row_layer][y ^ delta]
                expected = Fraction(1 if (row_layer == col_layer and y == 0) else 0) - Fraction(1, 128)
                assert val == expected

    # Cross-check squared diagonal directly from the explicit 128-vector column norms.
    norm2_0 = sum(v * v for v in bp_col0[0]) + sum(v * v for v in bp_col0[1])
    norm2_1 = sum(v * v for v in bp_col1[0]) + sum(v * v for v in bp_col1[1])
    assert norm2_0 == diag_b20 and norm2_1 == diag_b21

    # 5. Resistance-regularity and strict reversal of Conjecture 7.6.
    assert diag_b0 == diag_b1
    diff_b2 = diag_b20 - diag_b21
    diff_s2 = Fraction(4, M ** 3) * diff_b2
    assert diff_b2 < 0 and diff_s2 < 0

    # 6. Brute-force 48-vertex toy cross-check of the fiber-subspace transfer formulas.
    toy_transfer_crosscheck()

    print(json.dumps({
        "confirmed": True,
        "details": (
            f"Connected simple graph on n={128 * M} vertices with d0={d0} > d1={d1}: "
            f"exact quotient B^+ diagonal equals {diag_b0} in both layers (confirmed against explicit 128x128 B*B^+=I-J/128), "
            f"exact S_2(u_0)-S_2(u_1)={diff_s2} < 0, and 48-vertex brute-force transfer cross-check passed."
        ),
    }))


if __name__ == "__main__":
    main()
