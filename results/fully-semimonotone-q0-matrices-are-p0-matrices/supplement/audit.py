"""Audit every internal claim of Part 2 on one block matrix, exactly.
usage: python audit.py M.json [eta rho]
Checks: genericity (all listed l nonzero on q_J(t) for large t), per-basis case split,
(G^-1)_{k,E}=0 on Z, (G^-1)_{k,i}=0 on Z, i in V, case (b) bases = {}, alpha,
count of invertible cones containing q_J(t) <= 1 (interior uniqueness), and agreement
of sum_S c_S(J) with the kit's independent solvability verdict."""
import itertools, json, sys, os
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stone_kit as K
import parity as PY


def nullvec_left(G):
    n = len(G)
    # left null vector: l G = 0  <=> G^T l^T = 0
    A = [[G[j][i] for j in range(n)] for i in range(n)]  # A = G^T
    # row reduce A to find null space
    A = [r[:] for r in A]
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, n) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv][0]
    v = [F(0)] * n
    v[free] = F(1)
    for i, c in enumerate(piv):
        v[c] = -A[i][free]
    return v


def main(argv):
    M, m = PY.load(argv[0])
    eta = F(argv[1]) if len(argv) > 1 else F(11, 10)
    rho = F(argv[2]) if len(argv) > 2 else F(13, 12)
    n = len(M); p = n - m
    s = [1 if M[i][(i + 1) % m] > 0 else -1 for i in range(m)]
    P = [i for i in range(m) if s[i] == 1]
    N, H = PY.H_set(M, m, s)
    V = sorted(set(P) | set(H))
    d = [eta ** k for k in range(p)]
    Js = [J for k in range(len(V) + 1) for J in itertools.combinations(V, k)]
    A = {J: [(-1 if i in J else 1) * rho ** i for i in range(m)] for J in Js}
    problems = []
    cS = {J: [] for J in Js}
    counts = {"neg": 0, "a": 0, "b": 0, "singular": 0}
    for size in range(n + 1):
        for S in itertools.combinations(range(n), size):
            G = [[(-M[r][j] if j in S else (F(1) if r == j else F(0))) for j in range(n)] for r in range(n)]
            if K.det(G) == 0:
                counts["singular"] += 1
                l = nullvec_left(G)
                assert all(sum(l[r] * G[r][j] for r in range(n)) == 0 for j in range(n))
                lE = sum(l[m + k] * d[k] for k in range(p))
                if lE == 0:
                    if any(x != 0 for x in l[m:]):
                        problems.append(("eta nongeneric (singular)", S))
                    for J in Js:
                        if sum(l[i] * A[J][i] for i in range(m)) == 0:
                            problems.append(("rho nongeneric (singular)", S, J))
                continue
            Gi = K.inverse(G)
            lam = [sum(Gi[k][m + e] * d[e] for e in range(p)) for k in range(n)]
            for k in range(n):
                if lam[k] == 0:
                    if any(Gi[k][m + e] != 0 for e in range(p)):
                        problems.append(("eta nongeneric", S, k))
                    for J in Js:
                        if sum(Gi[k][i] * A[J][i] for i in range(m)) == 0:
                            problems.append(("rho nongeneric", S, k, J))
            if any(x < 0 for x in lam):
                counts["neg"] += 1
                continue
            Z = [k for k in range(n) if lam[k] == 0]
            c = {J: all(sum(Gi[k][i] * A[J][i] for i in range(m)) > 0 for k in Z) for J in Js}
            for J in Js:
                if c[J]:
                    cS[J].append(S)
            pos_core = [j for j in range(m) if lam[j] > 0]
            if pos_core:
                counts["a"] += 1
                j = pos_core[0]
                i = j if j not in S else (j - 1) % m
                if i not in V:
                    problems.append(("i not in V", S, j, i))
                    continue
                if any(Gi[k][i] != 0 for k in Z):
                    problems.append(("(G^-1)_{k,i} != 0", S, j, i))
                for J in Js:
                    J2 = tuple(sorted(set(J) ^ {i}))
                    if c[J] != c[J2]:
                        problems.append(("involution breaks", S, J))
            else:
                counts["b"] += 1
                if set(S) not in (set(), set(range(m))):
                    problems.append(("case b with S not in {0, alpha}", S))
                cov = [J for J in Js if c[J]]
                want = [()] if not S else [tuple(P)]
                if cov != want:
                    problems.append(("case b coverage", S, cov))
    alt = 0
    for J in Js:
        if len(cS[J]) > 1:
            problems.append(("two interior cones", J, cS[J]))
        q = [str(x) for x in A[J]] + [f"{x}t" for x in d]
        r = K.witness(M, q)
        kit = bool(r["solvable"])
        if not r["feasible"]:
            problems.append(("infeasible", J))
        if kit != (len(cS[J]) >= 1):
            problems.append(("count vs kit mismatch", J, cS[J], kit))
        alt += (-1) ** len(J) * (len(cS[J]) >= 1)
    print(json.dumps({"s": s, "V": V, "H": H, "bases": counts, "alt_sum": alt,
                      "witnesses": sum(1 for J in Js if not cS[J]),
                      "problems": [str(x) for x in problems], "n_problems": len(problems)}))


if __name__ == "__main__":
    main(sys.argv[1:])
