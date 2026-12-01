import json, sys, itertools
from math import comb
from fractions import Fraction

def padd(p, q, s=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v != 0}

def pmul(p, q):
    r = {}
    for (a1, b1), v1 in p.items():
        for (a2, b2), v2 in q.items():
            k = (a1 + a2, b1 + b2)
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}

def set_partitions(lst):
    if not lst:
        yield []
        return
    first, rest = lst[0], lst[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p

def connected(block, adj):
    block = set(block)
    start = next(iter(block))
    seen = {start}; stack = [start]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w in block and w not in seen:
                seen.add(w); stack.append(w)
    return seen == block

def brute_psi2(vertices, edges):
    # Psi_G(x,y,0,...) from the primary definition: Mobius function of Pi^2_G (2-weighted bond poset)
    adj = {v: set() for v in vertices}
    for u, v in edges:
        adj[u].add(v); adj[v].add(u)
    elems = []
    for p in set_partitions(list(vertices)):
        if not all(connected(B, adj) for B in p):
            continue
        choices = [[(frozenset(B), a, len(B) - 1 - a) for a in range(len(B))] for B in p]
        for combo in itertools.product(*choices):
            elems.append(tuple(sorted(combo, key=lambda t: (sorted(t[0]), t[1]))))
    def rank(e):
        return sum(len(B) - 1 for B, a, b in e)
    def leq(al, be):
        for B, a, b in be:
            inside = [(A, x, y) for A, x, y in al if A <= B]
            if set().union(*[A for A, _, _ in inside]) != set(B):
                return False
            if sum(x for _, x, _ in inside) > a or sum(y for _, _, y in inside) > b:
                return False
        for A, _, _ in al:
            if not any(A <= B for B, _, _ in be):
                return False
        return True
    elems.sort(key=rank)
    mu = {}
    zero = None
    for e in elems:
        if rank(e) == 0:
            zero = e
            mu[e] = 1
            continue
        mu[e] = -sum(mu[z] for z in mu if z != e and leq(z, e))
    psi = {}
    for e, m in mu.items():
        k = (sum(a for _, a, _ in e), sum(b for _, _, b in e))
        psi[k] = psi.get(k, 0) + m
    return {k: v for k, v in psi.items() if v != 0}

def star_mobius(n):
    # m(a,b) = mu(0hat, centre block of a+b leaves with weight (a,b)), from the order relation
    m = {(0, 0): 1}
    for s in range(1, n + 1):
        for a in range(s + 1):
            b = s - a
            tot = 0
            for a2 in range(a + 1):
                for b2 in range(b + 1):
                    if (a2, b2) != (a, b):
                        tot += comb(s, a2 + b2) * m[(a2, b2)]
            m[(a, b)] = -tot
    return m

def star_psi(n):
    m = star_mobius(n)
    return {k: comb(n, k[0] + k[1]) * v for k, v in m.items() if v != 0}

def star_egf_M(nmax):
    # eq (5.5): sum M_{St_{k+1}} z^k/k! = (sum h_k z^k/k!)^{-1}, two variables
    h = [{(i, k - i): 1 for i in range(k + 1)} for k in range(nmax + 1)]
    g = []
    for k in range(nmax + 1):
        acc = {(0, 0): 1} if k == 0 else {}
        for j in range(1, k + 1):
            acc = padd(acc, {kk: comb(k, j) * v for kk, v in pmul(h[j], g[k - j]).items()}, -1)
        g.append(acc)
    return g

def chrom_count(vertices, edges, t):
    cnt = 0
    for col in itertools.product(range(t), repeat=len(vertices)):
        c = dict(zip(vertices, col))
        if all(c[u] != c[v] for u, v in edges):
            cnt += 1
    return cnt

def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "WITNESS.json"
    W = json.load(open(path))
    notes = []
    ok = True
    # --- sanity: primary-definition brute force on small graphs ---
    P3 = ([0, 1, 2], [(0, 1), (1, 2)])
    psiP3 = brute_psi2(*P3)
    expP3 = {(0, 0): 1, (1, 0): -2, (0, 1): -2, (2, 0): 1, (1, 1): 3, (0, 2): 1}
    if psiP3 != expP3:
        ok = False; notes.append("P3 brute force mismatch with eq (7.2)")
    for k in range(1, 5):
        V = list(range(k + 1)); E = [(0, i) for i in range(1, k + 1)]
        if brute_psi2(V, E) != star_psi(k):
            ok = False; notes.append("star recursion mismatch St_%d" % (k + 1))
    for V, E in [(list(range(4)), [(0, 1), (1, 2), (2, 3), (3, 0)]),
                 (list(range(4)), [(i, j) for i in range(4) for j in range(i + 1, 4)]),
                 (list(range(4)), [(0, 1), (1, 2), (2, 0), (2, 3)])]:
        ps = brute_psi2(V, E); N = len(V)
        one = {}
        for (a, b), v in ps.items():
            if b == 0:
                one[a] = one.get(a, 0) + v
        for s in range(N + 2):
            if sum(v * s ** (N - a) for a, v in one.items()) != chrom_count(V, E, s):
                ok = False; notes.append("one-variable specialization != chromatic polynomial")
                break
    # Example 7.4 at d=1 for P3: 3 s_2 + 2 s_11 (both nonnegative)
    # --- witness graph ---
    V = W["graph"]["vertices"]; E = [tuple(e) for e in W["graph"]["edges"]]
    Vs = set(V)
    Es = set(frozenset(e) for e in E)
    if len(Vs) != len(V) or len(Es) != len(E) or any(len(e) != 2 or not e <= Vs for e in Es):
        print(json.dumps({"confirmed": False, "details": "malformed graph"})); return
    N = len(V)
    centre = None
    for c in V:
        if Es == set(frozenset((c, v)) for v in V if v != c):
            centre = c; break
    if centre is None:
        print(json.dumps({"confirmed": False, "details": "verifier only handles star graphs; witness is not a star"})); return
    n = N - 1
    d = W["degree"]
    psi = star_psi(n)
    # independent cross-check against EGF (5.5) and Prop 5.4 / Psi = sum_pi M_{G|pi}
    g = star_egf_M(n)
    psi2 = {}
    for k in range(n + 1):
        for kk, v in g[k].items():
            psi2[kk] = psi2.get(kk, 0) + comb(n, k) * v
    psi2 = {k: v for k, v in psi2.items() if v != 0}
    if psi != psi2:
        ok = False; notes.append("EGF (5.5) cross-check failed")
    # one-variable: Psi(t,0) = t^N chi(1/t), chi = t(t-1)^n for a tree
    for k in range(n + 1):
        if psi.get((k, 0), 0) != (-1) ** k * comb(n, k):
            ok = False; notes.append("one-variable check failed at %d" % k)
    def F(k):
        return {kk: v for kk, v in psi.items() if kk[0] + kk[1] == k}
    for ent in W["homogeneous_component_coefficients"]:
        k = ent["degree"]; Fk = F(k)
        if Fk.get((k, 0), 0) != ent["coefficient_with_second_variable_exponent_zero"] or \
           Fk.get((k - 1, 1), 0) != ent["coefficient_with_second_variable_exponent_one"]:
            ok = False; notes.append("component coefficient mismatch at degree %d" % k)
    D = padd(pmul(F(d), F(d)), pmul(F(d - 1), F(d + 1)), -1)
    # Jacobi-Trudi check that s_(a,b)(x,y) has coefficient 1 on x^{a+b-j}y^j for b<=j<=a
    def h2(k):
        return {(i, k - i): 1 for i in range(k + 1)} if k >= 0 else {}
    for j in range(d + 1):
        a, b = 2 * d - j, j
        s = padd(pmul(h2(a), h2(b)), pmul(h2(a + 1), h2(b - 1)), -1)
        exp = {(a + b - t, t): 1 for t in range(b, a + 1)}
        if s != exp:
            ok = False; notes.append("Jacobi-Trudi check failed")
    p = [D.get((2 * d - j, j), 0) for j in range(d + 1)]
    cs = [p[j] - (p[j - 1] if j > 0 else 0) for j in range(d + 1)]
    shape = W["schur_shape"]
    if len(shape) > 2 or shape[0] + (shape[1] if len(shape) > 1 else 0) != 2 * d:
        ok = False; notes.append("bad shape")
    j = shape[1] if len(shape) > 1 else 0
    cval = cs[j]
    if cval != W["schur_coefficient"]:
        ok = False; notes.append("schur coefficient mismatch: computed %d" % cval)
    if not cval < 0:
        ok = False; notes.append("coefficient not negative")
    details = "star K_1,%d, d=%d, two-row Schur coeffs %s; coeff of s_%s = %d. %s" % (
        n, d, cs, shape, cval, "; ".join(notes) if notes else "all cross-checks passed")
    print(json.dumps({"confirmed": bool(ok), "details": details}))

main()
