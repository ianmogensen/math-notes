"""Exact check of the parity identity for one matrix in canonical block form.

usage: python parity.py M.json [eta rho]      (eta, rho as 'p/q' or integers; defaults 11/10 and 13/12)

M.json: {"s": [...], "C": [[...]], "R": [[...]], "D": [[...]]}  or  {"matrix": [[...]], "m": m}
Prints N, H, V, the exact verdict (S = solvable, W = witness, I = infeasible) of q_J(t) = (a^(J,rho), t d)
for every J in 2^V, with d_k = eta^k and a_i = -rho^i (i in J), +rho^i (i not in J), and the alternating sum
sum_J (-1)^|J| [solvable], which the claimed proof says equals 2.
"""
import itertools, json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stone_kit as K


def load(path):
    o = json.load(open(path))
    if "matrix" in o:
        return [[F(x) for x in r] for r in o["matrix"]], int(o["m"])
    return K.build(o["s"], o["C"], o["R"], o["D"]), len(o["s"])


def H_set(M, m, s):
    p = len(M) - m
    N = [i for i in range(m) if s[i] == -1]
    H = []
    for i in N:   # exists y >= 0 with C_N y >= 0 and (C y)_i >= 1  (A y <= b form)
        A = [[-M[r][m + k] for k in range(p)] for r in N] + [[-M[i][m + k] for k in range(p)]]
        b = [F(0)] * len(N) + [F(-1)]
        if p and K.lp_feasible(A, b) is not None:
            H.append(i)
    return N, H


def verdict(M, m, a, d):
    q = [str(x) for x in a] + [f"{x}t" for x in d]
    r = K.witness(M, q)
    return "I" if not r["feasible"] else ("W" if r["witness"] else "S")


def main(argv):
    M, m = load(argv[0])
    eta = F(argv[1]) if len(argv) > 1 else F(11, 10)
    rho = F(argv[2]) if len(argv) > 2 else F(13, 12)
    n = len(M); p = n - m
    s = [1 if M[i][(i + 1) % m] > 0 else -1 for i in range(m)]
    P = [i for i in range(m) if s[i] == 1]
    N, H = H_set(M, m, s)
    V = sorted(set(P) | set(H))
    d = [eta ** k for k in range(p)]
    print(f"s = {s}, P = {P}, N = {N}, H = {H}, V = {V}, eta = {eta}, rho = {rho}")
    total = 0; odd = even = 0
    for k in range(len(V) + 1):
        for J in itertools.combinations(V, k):
            a = [(-1 if i in J else 1) * rho ** i for i in range(m)]
            v = verdict(M, m, a, d)
            total += (-1) ** k * (v == "S")
            if v == "W":
                odd += k % 2; even += 1 - k % 2
            print(f"  J = {list(J)}: {v}", flush=True)
    print(f"alternating sum = {total};  odd witnesses - even witnesses = {odd - even}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__); sys.exit(1)
    main(sys.argv[1:])
