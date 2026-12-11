#!/usr/bin/env python3
"""stone_kit.py: exact checker for linear-complementarity witnesses. Standard library only.

This single file is meant to be handed to a solver together with a problem statement.
It contains definitions and checks, no results.

Definitions
  For a real n x n matrix M and q in R^n:
    q is FEASIBLE    if some z >= 0 has q + M z >= 0.
    LCP(q, M) is SOLVABLE if some z >= 0 has w = q + M z >= 0 and z.w = 0.
    q is a WITNESS   (against M being in Q0) if q is feasible and LCP(q, M) is not solvable.
  Equivalently: q feasible  <=>  q in pos[I, -M];
                solvable     <=>  q in pos C_a for some a subset of {0..n-1},
                where column j of C_a is -M[:, j] if j in a, else e_j.

Parametrised vectors
  Entries of q may be affine in a parameter t, written like "t", "-t", "2t+1", "1/2-3t", "5/3".
  For such q the kit decides EXACTLY whether q(t) is a witness FOR ALL SUFFICIENTLY LARGE t
  (each relevant set is a finite union of closed polyhedral cones, so membership of the ray
  a + t b is eventually constant; it is decided by lexicographic signs).

Canonical block form (m, p, n = m + p), indices 0..m-1 form the block "alpha":
  M = [[B, C], [R, D]], B[i][(i+1) mod m] = s_i in {+1, -1}, all other entries of B are 0.
  `e0f` decides full semimonotonicity (E0^f): every principal pivot transform M^b with
  det M_bb != 0 (b empty included) is semimonotone, i.e. no principal submatrix A_SS has x > 0 with
  A_SS x < 0 entrywise.
  The kit's `member` command also reports a cheaper necessary condition:
    LOW(m): for every b with det M_bb != 0 and every d with 1 <= |d| < m,
            det M_{b xor d} * det M_bb >= 0.
  (By the Jacobi identity det M_{b xor d} / det M_bb is the d-principal minor of the
   principal pivot transform of M on b, so LOW(m) says: every principal pivot transform has
   all principal minors of order < m nonnegative.)

Usage
  python stone_kit.py member    X.json
  python stone_kit.py witness   X.json  "q0,q1,...,q_{n-1}"      (or a JSON file with a list)
  python stone_kit.py templates X.json  T.json
  python stone_kit.py e0f       X.json        (fully semimonotone? exact; prints a checkable certificate)
  python stone_kit.py selftest
X.json is {"matrix": [[...]]} or {"s": [...], "C": [[...]], "R": [[...]], "D": [[...]]}.
Entries may be integers or strings like "3/4".
T.json is {"templates": [{"name": "...", "q": ["-1", "1", ..., "t"]}, ...]}.
"""
from __future__ import annotations

import itertools
import json
import re
import sys
from fractions import Fraction as Fr

ZERO, ONE = Fr(0), Fr(1)


# ---------------------------------------------------------------- input
def F(x):
    return x if isinstance(x, Fr) else Fr(str(x).strip())


def affine(x):
    """Parse 'a + b t' into (a, b)."""
    if isinstance(x, (list, tuple)):
        return F(x[0]), F(x[1])
    if isinstance(x, (int, Fr)):
        return Fr(x), ZERO
    s = str(x).replace(" ", "").replace("*", "")
    if not s:
        raise ValueError("empty entry")
    a = b = ZERO
    pos = 0
    for sign, body in re.findall(r"([+-]?)([^+-]+)", s):
        pos += len(sign) + len(body)
        c = -1 if sign == "-" else 1
        if body.endswith("t"):
            coef = body[:-1]
            b += c * (Fr(coef) if coef else ONE)
        else:
            a += c * Fr(body)
    if pos != len(s):
        raise ValueError(f"cannot parse {x!r}")
    return a, b


def show_affine(a, b):
    if b == 0:
        return str(a)
    tb = "t" if b == 1 else "-t" if b == -1 else f"{b}t"
    if a == 0:
        return tb
    return f"{tb}{'+' if a > 0 else '-'}{abs(a)}"


def build(s, C, R, D):
    m, p = len(s), len(D)
    n = m + p
    M = [[ZERO] * n for _ in range(n)]
    for i in range(m):
        M[i][(i + 1) % m] = F(s[i])
        for k in range(p):
            M[i][m + k] = F(C[i][k])
    for k in range(p):
        for i in range(m):
            M[m + k][i] = F(R[k][i])
        for l in range(p):
            M[m + k][m + l] = F(D[k][l])
    return M


def load_matrix(path_or_obj):
    obj = path_or_obj
    if isinstance(obj, str):
        with open(obj) as f:
            obj = json.load(f)
    if isinstance(obj, list):
        return [[F(x) for x in row] for row in obj], None
    if "matrix" in obj:
        return [[F(x) for x in row] for row in obj["matrix"]], obj.get("m")
    return build(obj["s"], obj["C"], obj["R"], obj["D"]), len(obj["s"])


# ---------------------------------------------------------------- linear algebra
def det(A):
    n = len(A)
    if n == 0:
        return ONE
    A = [row[:] for row in A]
    d = ONE
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            return ZERO
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] / A[c][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return d


def solve_cols(cols, rhss, n):
    """Columns cols (k vectors of length n), right-hand sides rhss.
    Returns None if the columns are linearly dependent; else a list with, per rhs,
    the unique coefficient vector or None if the rhs is outside the column span."""
    k = len(cols)
    A = [[cols[j][i] for j in range(k)] + [r[i] for r in rhss] for i in range(n)]
    row = 0
    for c in range(k):
        pr = next((i for i in range(row, n) if A[i][c] != 0), None)
        if pr is None:
            return None
        A[row], A[pr] = A[pr], A[row]
        inv = ONE / A[row][c]
        A[row] = [x * inv for x in A[row]]
        for i in range(n):
            if i != row and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[row])]
        row += 1
    out = []
    for r in range(len(rhss)):
        if any(A[i][k + r] != 0 for i in range(row, n)):
            out.append(None)
        else:
            out.append([A[i][k + r] for i in range(k)])
    return out


def rank(cols, n):
    A = [[cols[j][i] for j in range(len(cols))] for i in range(n)]
    r = 0
    for c in range(len(cols)):
        pr = next((i for i in range(r, n) if A[i][c] != 0), None)
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        for i in range(r + 1, n):
            if A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
    return r


def _eventually_nonneg(xa, xb):
    return all(vb > 0 or (vb == 0 and va >= 0) for va, vb in zip(xa, xb))


def in_pos_eventually(cols, a, b, n):
    """For linearly independent cols: is a + t b in pos(cols) for all large t?
    Returns (None if dependent | False | coefficient pair)."""
    sol = solve_cols(cols, [a, b], n)
    if sol is None:
        return None
    xa, xb = sol
    if xa is None or xb is None:
        return False
    return (xa, xb) if _eventually_nonneg(xa, xb) else False


# ---------------------------------------------------------------- LCP
def generators(M):
    n = len(M)
    e = [[ONE if i == j else ZERO for i in range(n)] for j in range(n)]
    mcol = [[-M[i][j] for i in range(n)] for j in range(n)]
    return e, mcol


def feasible(M, a, b):
    """Is q(t) = a + t b feasible for all large t? Returns (bool, certificate).
    Certificate: (basis labels, coefficients a-part, t-part)."""
    n = len(M)
    e, mcol = generators(M)
    gens = e + mcol
    labels = [f"e{j}" for j in range(n)] + [f"-M{j}" for j in range(n)]
    # pos[I,-M] spans R^n, so Caratheodory + zero padding: q is in the pos of some basis.
    for T in itertools.combinations(range(2 * n), n):
        r = in_pos_eventually([gens[t] for t in T], a, b, n)
        if r:
            return True, ([labels[t] for t in T], r[0], r[1])
    return False, None


def solvable(M, a, b):
    """Is LCP(q(t), M) solvable for all large t? Returns (bool, certificate (a, cols, coeffs))."""
    n = len(M)
    e, mcol = generators(M)
    for size in range(n + 1):
        for al in itertools.combinations(range(n), size):
            aset = set(al)
            cols = [mcol[j] if j in aset else e[j] for j in range(n)]
            r = in_pos_eventually(cols, a, b, n)
            if r is None:
                rk = rank(cols, n)
                for T in itertools.combinations(range(n), rk):
                    r2 = in_pos_eventually([cols[t] for t in T], a, b, n)
                    if r2:
                        return True, (sorted(aset), list(T), r2)
            elif r:
                return True, (sorted(aset), list(range(n)), r)
    return False, None


def witness(M, q):
    """q: list of affine entries. Returns dict with exact verdict for all large t."""
    ab = [affine(x) for x in q]
    a = [x[0] for x in ab]
    b = [x[1] for x in ab]
    fe, fcert = feasible(M, a, b)
    so, scert = solvable(M, a, b) if fe else (None, None)
    return {"feasible": fe, "solvable": so, "witness": bool(fe and not so),
            "feasible_cert": fcert, "solvable_cert": scert,
            "parametric": any(x != 0 for x in b)}


# ---------------------------------------------------------------- E0 / E0^f (exact simplex)
def lp_feasible(A, b):
    """Exact Phase-1 simplex (Bland's rule): some y >= 0 with A y <= b? Returns y or None."""
    r, k = len(A), len(A[0]) if A else 0
    art_rows = [i for i in range(r) if b[i] < 0]
    na = len(art_rows)
    ncol = k + r + na
    T, basis = [], []
    for i in range(r):
        sg = -1 if b[i] < 0 else 1
        row = [sg * A[i][j] for j in range(k)] + [ZERO] * (r + na) + [sg * b[i]]
        row[k + i] = Fr(sg)
        if sg < 0:
            a = k + r + art_rows.index(i)
            row[a] = ONE
            basis.append(a)
        else:
            basis.append(k + i)
        T.append(row)
    obj = [ZERO] * (ncol + 1)
    for j in range(k + r, ncol):
        obj[j] = ONE
    for i in art_rows:
        obj = [o - x for o, x in zip(obj, T[i])]
    while True:
        e = next((j for j in range(ncol) if obj[j] < 0), None)
        if e is None:
            break
        best = None
        for i in range(r):
            if T[i][e] > 0:
                ratio = T[i][-1] / T[i][e]
                if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                    best = (ratio, i)
        if best is None:          # unbounded direction cannot occur in phase 1 (objective >= 0)
            break
        i = best[1]
        piv = T[i][e]
        T[i] = [x / piv for x in T[i]]
        for h in range(r):
            if h != i and T[h][e] != 0:
                f = T[h][e]
                T[h] = [x - f * y for x, y in zip(T[h], T[i])]
        f = obj[e]
        obj = [x - f * y for x, y in zip(obj, T[i])]
        basis[i] = e
    if obj[-1] != 0:
        return None
    y = [ZERO] * k
    for i, bv in enumerate(basis):
        if bv < k:
            y[bv] = T[i][-1]
    return y


def e0_violation(A):
    """None if A is semimonotone (E0); else (S, x) with x > 0 and A_SS x < 0 entrywise."""
    n = len(A)
    for size in range(1, n + 1):
        for S in itertools.combinations(range(n), size):
            AS = [[A[i][j] for j in S] for i in S]
            # x = 1 + y, y >= 0:  A_SS x <= -1  <=>  A_SS y <= -1 - A_SS 1
            b = [-ONE - sum(row) for row in AS]
            y = lp_feasible(AS, b)
            if y is not None:
                return list(S), [ONE + v for v in y]
    return None


def inverse(A):
    n = len(A)
    X = [row[:] + [ONE if i == j else ZERO for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next(i for i in range(c, n) if X[i][c] != 0)
        X[c], X[p] = X[p], X[c]
        inv = ONE / X[c][c]
        X[c] = [x * inv for x in X[c]]
        for i in range(n):
            if i != c and X[i][c] != 0:
                f = X[i][c]
                X[i] = [x - f * y for x, y in zip(X[i], X[c])]
    return [row[n:] for row in X]


def ppt(M, b):
    """Principal pivot transform of M on the index set b (det M_bb != 0)."""
    n = len(M)
    b = list(b)
    c = [i for i in range(n) if i not in b]
    if not b:
        return [row[:] for row in M]
    Bi = inverse([[M[i][j] for j in b] for i in b])
    out = [[ZERO] * n for _ in range(n)]
    for x, i in enumerate(b):
        for y, j in enumerate(b):
            out[i][j] = Bi[x][y]
        for j in c:
            out[i][j] = -sum(Bi[x][z] * M[b[z]][j] for z in range(len(b)))
    for i in c:
        row = [sum(M[i][b[z]] * Bi[z][y] for z in range(len(b))) for y in range(len(b))]
        for y, j in enumerate(b):
            out[i][j] = row[y]
        for j in c:
            out[i][j] = M[i][j] - sum(row[y] * M[b[y]][j] for y in range(len(b)))
    return out


def e0f_violation(M):
    """None if M is fully semimonotone (E0^f): every PPT M^b with det M_bb != 0 (b = {} included)
    is E0. Else (b, S, x): the PPT on b has x > 0 with (M^b)_SS x < 0 entrywise."""
    n = len(M)
    for size in range(n + 1):
        for b in itertools.combinations(range(n), size):
            if size and det([[M[i][j] for j in b] for i in b]) == 0:
                continue
            v = e0_violation(ppt(M, b))
            if v is not None:
                return list(b), v[0], v[1]
    return None


# ---------------------------------------------------------------- class conditions
def minor_table(M):
    n = len(M)
    T = {}
    for k in range(n + 1):
        for S in itertools.combinations(range(n), k):
            T[frozenset(S)] = det([[M[i][j] for j in S] for i in S])
    return T


def low_order_ok(M, m, T=None):
    """LOW(m). Returns (True, None) or (False, (b, d))."""
    T = T or minor_table(M)
    valid = [bb for bb, v in T.items() if v != 0]
    for d in T:
        if not d or len(d) >= m:
            continue
        for bb in valid:
            if T[bb ^ d] * T[bb] < 0:
                return False, (sorted(bb), sorted(d))
    return True, None


def member(M, m):
    T = minor_table(M)
    neg = sorted((S for S, v in T.items() if v < 0), key=lambda S: (len(S), sorted(S)))
    out = {"n": len(M), "P0": not neg,
           "smallest_negative_minor": (sorted(neg[0]), str(T[neg[0]])) if neg else None}
    if m:
        ok, viol = low_order_ok(M, m, T)
        out["LOW(m)"] = ok
        out["LOW_violation"] = viol
        out["m"] = m
    return out


# ---------------------------------------------------------------- CLI
def _fmt_cert(c):
    return json.loads(json.dumps(c, default=str))


def selftest():
    fails = 0

    def check(name, cond):
        nonlocal fails
        print(("ok   " if cond else "FAIL ") + name)
        fails += not cond

    M = [[ZERO, ONE], [ZERO, ZERO]]
    check("[[0,1],[0,0]]: q=(-1,1) is a witness", witness(M, ["-1", "1"])["witness"])
    I2 = [[ONE, ZERO], [ZERO, ONE]]
    check("identity: q=(-1,-1) solvable", witness(I2, ["-1", "-1"])["solvable"])
    check("identity: q=(-t,1) solvable", witness(I2, ["-t", "1"])["solvable"])
    # a 4-cycle with all signs +, plus two extra coordinates (a recorded example)
    M6 = build([1, 1, 1, 1], [[0, 0], [0, 1], [0, 1], [0, 1]], [[0, 1, 0, -1], [0, 0, 0, 0]],
               [[1, 2], [0, 0]])
    check("example: q=(1,-1,-1,-1,-1,1) is a witness",
          witness(M6, ["1", "-1", "-1", "-1", "-1", "1"])["witness"])
    check("example: q=(-1,1,1,1,t,t) is a witness for large t",
          witness(M6, ["-1", "1", "1", "1", "t", "t"])["witness"])
    check("example: LOW(4) holds", member(M6, 4)["LOW(m)"])
    check("example: not P0", not member(M6, 4)["P0"])
    Mbad = build([1, 1, 1, 1], [[0, 0], [0, 1], [0, 0], [2, 0]], [[0, 0, 0, -1], [0, Fr(-3, 2), 0, 0]],
                 [[0, 0], [0, 0]])
    check("LOW(4) but not E0^f example", member(Mbad, 4)["LOW(m)"] and e0f_violation(Mbad) is not None)
    check("example M6 is E0^f", e0f_violation(M6) is None)
    check("affine parse", affine("1/2-3t") == (Fr(1, 2), Fr(-3)) and affine("t") == (ZERO, ONE))
    print("selftest:", "PASS" if not fails else f"{fails} FAILED")
    return fails


def main(argv):
    if len(argv) < 2 or argv[1] in ("-h", "--help"):
        print(__doc__)
        return 0
    cmd = argv[1]
    if cmd == "selftest":
        return 1 if selftest() else 0
    M, m = load_matrix(argv[2])
    if cmd == "member":
        print(json.dumps(_fmt_cert(member(M, m)), indent=1))
    elif cmd == "witness":
        arg = argv[3]
        q = json.load(open(arg)) if arg.endswith(".json") else arg.split(",")
        r = witness(M, q)
        print(json.dumps(_fmt_cert(r), indent=1))
        print("WITNESS" if r["witness"] else "NOT A WITNESS",
              "(for all large t)" if r["parametric"] else "")
    elif cmd == "e0f":
        v = e0f_violation(M)
        if v is None:
            print("E0^f: YES (every principal pivot transform is semimonotone; checked exactly by an LP "
                  "for every valid pivot set and every principal submatrix)")
        else:
            b, S, x = v
            P = ppt(M, b)
            y = [sum(P[i][j] * xj for j, xj in zip(S, x)) for i in S]
            print(json.dumps({"E0f": False, "pivot_set": b, "S": S, "x": [str(v) for v in x],
                              "PPT_SS_times_x": [str(v) for v in y]}, indent=1))
            print("NOT E0^f: x > 0 and (M^b)_SS x < 0 entrywise" if all(v < 0 for v in y) and
                  all(v > 0 for v in x) else "INTERNAL ERROR: certificate does not check")
    elif cmd == "templates":
        T = json.load(open(argv[3]))["templates"]
        hits = []
        for tpl in T:
            r = witness(M, tpl["q"])
            hits.append(tpl["name"]) if r["witness"] else None
            print(f"{tpl['name']:>12}  {'WITNESS' if r['witness'] else '-':8}  "
                  f"feasible={r['feasible']} solvable={r['solvable']}")
        print("witnesses:", hits if hits else "NONE (escape)")
    else:
        print(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
