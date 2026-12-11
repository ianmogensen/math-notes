"""Exact checks of every example stated in the paper (Section 5).

For each example: E0^f status, the vertex set V, and for every J in 2^V the exact eventual verdict of
q_J(t) = (a^(J,rho), t d) together with the list of complementary cones C_S containing q_J(t) for all
large t (nonsingular S marked plain, singular S marked with *).
usage: python examples.py
"""
import itertools, os, sys
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import stone_kit as K
import parity as PAR


def cones_containing(M, a, b):
    n = len(M)
    e, mcol = K.generators(M)
    out = []
    for size in range(n + 1):
        for S in itertools.combinations(range(n), size):
            cols = [mcol[j] if j in S else e[j] for j in range(n)]
            singular = K.rank(cols, n) < n
            hit = False
            if not singular:
                hit = bool(K.in_pos_eventually(cols, a, b, n))
            else:
                rk = K.rank(cols, n)
                for T in itertools.combinations(range(n), rk):
                    sub = [cols[t] for t in T]
                    if K.rank(sub, n) == rk and K.in_pos_eventually(sub, a, b, n):
                        hit = True; break
            if hit:
                out.append(("{" + ",".join(map(str, S)) + "}") + ("*" if singular else ""))
    return out


def run(name, M, m, eta, rho, V=None):
    n = len(M); p = n - m
    s = [1 if M[i][(i + 1) % m] > 0 else -1 for i in range(m)]
    P = [i for i in range(m) if s[i] == 1]
    N, H = PAR.H_set(M, m, s)
    V = V if V is not None else sorted(set(P) | set(H))
    viol = K.e0f_violation(M)
    print(f"== {name}: n={n} m={m} s={s} P={P} H={H} V={V} eta={eta} rho={rho}")
    print(f"   E0^f: {'yes' if viol is None else 'NO, violation ' + str(viol)}")
    print(f"   det B = {K.det([r[:m] for r in M[:m]])}")
    tot = 0
    for k in range(len(V) + 1):
        for J in itertools.combinations(V, k):
            a = [(-1 if i in J else 1) * rho ** i for i in range(m)] + [F(0)] * p
            b = [F(0)] * m + [eta ** j for j in range(p)]
            fe, _ = K.feasible(M, a, b)
            cones = cones_containing(M, a, b)
            so = bool(cones)
            tot += (-1) ** k * so
            v = "I" if not fe else ("S" if so else "W")
            print(f"   J={list(J)}: {v}  cones={cones}")
    print(f"   alternating sum = {tot}")


def mat(rows):
    return [[F(x) for x in r] for r in rows]


if __name__ == "__main__":
    # Example A: outside-class control (not E0^f)
    A = mat([[0, 1, 1], [1, 0, 0], [-1, 0, 0]])
    run("control 3x3", A, 2, F(11, 10), F(13, 12))
    # Example B: genericity example, m=4, p=2
    s = [1, 1, 1, 1]
    C = [[1, 1], [0, 0], [0, 0], [0, 0]]
    R = [[-1, 0, 0, 0], [-1, 0, 0, 0]]
    D = [[0, 0], [0, 0]]
    Bm = K.build(s, C, R, D)
    for eta in (F(1), F(11, 10), F(1, 2)):
        run(f"genericity example eta={eta}", Bm, 4, eta, F(13, 12))
    # Example C: X8
    X8, m = PAR.load(os.path.join(HERE, "data", "examples", "x8.json"))
    run("X8", X8, 4, F(11, 10), F(13, 12))
    # explicit instance for X8, J={0,2}, t=2
    rho, eta = F(13, 12), F(11, 10)
    q = [-1, rho, -rho ** 2, rho ** 3] + [2 * eta ** k for k in range(4)]
    z = [F(0), F(1), F(0), rho ** 2, F(0), F(0), F(0), F(0)]
    w = [q[i] + sum(X8[i][j] * z[j] for j in range(8)) for i in range(8)]
    print("X8 J={0,2}, t=2: q =", [str(x) for x in q])
    print("   z =", [str(x) for x in z], " w = q+Mz =", [str(x) for x in w], " feasible:", all(x >= 0 for x in w))
    print("   solvable at t=2:", bool(cones_containing(X8, q, [F(0)] * 8)))
