"""Independent machine checks for proofs/02-motzkin-formula.md.

Pure Python 3 standard library; no third-party imports.

R1  end-to-end: Z(M_lambda) by brute force (lattice of flats + KL recursion) ==
    Alexandersson's right-hand side  sum_P y^U(P) W_B(E(P)),  W_B(E) := #{eta subset B : corners(eta) subset E}
R2  ribbon theorem (Lemma 3): every connected ribbon a <= S <= a+1 is a connected matroid with Z = Narayana N_{r+1}
R3  deletion step of Lemma 3: for the simplified fan graph of each ribbon, every chord e and every F with F, F+e flats
    has tau(M/(F+e)) = 0, and M/(F+e) has >= 2 components of positive rank
R4  Lemmas 1-2: independent face enumeration (all boxes A, dedup by vertex set, interior test from the definition)
    == {R(a,D)}, codim |D|, and the valuation sum with brute-force Z of each face == Z(M_lambda)
C7  gamma(N_{r+1}) == Mot_r  (Coker's identity, input C7)

Usage:
    python verify_motzkin_formula.py          # fast default run
    python verify_motzkin_formula.py --full   # the referee's ranges (several minutes)
Exit code 0 iff every check passes.
"""
import argparse, sys, itertools, random, time
from math import comb
from functools import lru_cache


# ------------------------------------------------------------------ polynomials (lists, low degree first)
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def padd(a, b, s=1):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)])


def pmul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return trim(out)


def shift(a, k):
    return trim([0] * k + list(a))


# ------------------------------------------------------------------ matroid from a path region
def region_rank_table(N, lo, hi):
    """rank(X) = max over lattice paths S (steps 0/1, S_0=0, lo<=S<=hi, S_N = lo_N = hi_N) of |X cap basis(S)|."""
    NEG = -10 ** 9
    # backward feasibility
    feas = [set() for _ in range(N + 1)]
    feas[N] = {lo[N]} if lo[N] == hi[N] else set()
    for k in range(N - 1, -1, -1):
        feas[k] = {h for h in range(lo[k], hi[k] + 1) if h in feas[k + 1] or h + 1 in feas[k + 1]}
    assert 0 in feas[0]
    table = [0] * (1 << N)
    for X in range(1 << N):
        f = {0: 0}
        for k in range(1, N + 1):
            w = (X >> (k - 1)) & 1
            g = {}
            for h, v in f.items():
                for d in (0, 1):
                    nh = h + d
                    if nh in feas[k]:
                        nv = v + (w if d else 0)
                        if g.get(nh, NEG) < nv:
                            g[nh] = nv
            f = g
        table[X] = f[lo[N]]
    return table


def graphic_rank_table(edges):
    m = len(edges)
    table = [0] * (1 << m)
    for X in range(1 << m):
        parent = {}

        def find(v):
            while parent.get(v, v) != v:
                v = parent[v]
            return v
        r = 0
        for i in range(m):
            if X >> i & 1:
                u, v = edges[i]
                ru, rv = find(u), find(v)
                if ru != rv:
                    parent[ru] = rv
                    r += 1
        table[X] = r
    return table


class Mat:
    def __init__(self, n, rank):
        self.n, self.rank = n, rank
        self.full = (1 << n) - 1
        self.r = rank[self.full]
        self.flats = [X for X in range(1 << n)
                      if all(rank[X | (1 << e)] > rank[X] for e in range(n) if not X >> e & 1)]
        self._P = None

    def P_contractions(self):
        """dict flat F -> KL polynomial of the interval [F, E] (lattice of flats of M/F)."""
        if self._P is not None:
            return self._P
        fl = sorted(self.flats, key=lambda F: -self.rank[F])
        P = {}
        for F in fl:
            m = self.r - self.rank[F]
            if m == 0:
                P[F] = [1]
                continue
            R = [0]
            for G in fl:
                if G != F and (G & F) == F:
                    R = padd(R, shift(P[G], self.rank[G] - self.rank[F]))
            R = R + [0] * (m + 1 - len(R))
            p = [R[m - i] - R[i] for i in range((m + 1) // 2)]   # i < m/2
            P[F] = trim(p) if p else [0]
        self._P = P
        return P

    def Z(self):
        P = self.P_contractions()
        Z = [0]
        for F in self.flats:
            Z = padd(Z, shift(P[F], self.rank[F]))
        return Z

    def loopless(self):
        return all(self.rank[1 << e] == 1 for e in range(self.n))


def components(rank, ground, G=0):
    """connected components of (M/G)|ground via minimal separators; returns list of (mask, rank)."""
    elems = [j for j in range(ground.bit_length()) if ground >> j & 1]
    def rc(X):
        return rank[X | G] - rank[G]
    total = rc(ground)
    subs = []
    for bits in range(1 << len(elems)):
        X = 0
        for t, j in enumerate(elems):
            if bits >> t & 1:
                X |= 1 << j
        if rc(X) + rc(ground ^ X) == total:
            subs.append(X)
    comps = []; seen = 0
    for j in elems:
        if seen >> j & 1:
            continue
        c = ground
        for X in subs:
            if X >> j & 1:
                c &= X
        comps.append((c, rc(c))); seen |= c
    return comps


def narayana(m):
    return [comb(m, k) * comb(m, k + 1) // m for k in range(m)]


def gamma_to_Z(gam, r):
    Z = [0]
    for i, g in enumerate(gam):
        if g:
            Z = padd(Z, [g * c for c in shift([comb(r - 2 * i, j) for j in range(r - 2 * i + 1)], i)])
    return Z


def Z_to_gamma(Z, r):
    Z = list(Z) + [0] * (r + 1 - len(Z))
    gam = []
    rem = Z[:]
    for i in range(r // 2 + 1):
        g = rem[i]
        gam.append(g)
        rem = padd(rem, [g * c for c in shift([comb(r - 2 * i, j) for j in range(r - 2 * i + 1)], i)], -1)
        rem = rem + [0] * (r + 1 - len(rem))
    assert all(c == 0 for c in rem), "Z not gamma-expandable (not palindromic?)"
    return trim(gam)


# ------------------------------------------------------------------ Schubert matroid data
def U_of(lam):
    n, l1 = len(lam), lam[0]
    N = n + l1
    thr = [a + 1 + l1 - lam[a] for a in range(n)]
    return [sum(1 for t in thr if t <= k) for k in range(N + 1)]


def all_partitions(n, l1):
    """all lambda with n parts, lambda_1 = l1, lambda_n >= 1."""
    def rec(k, prev):
        if k == n:
            yield ()
            return
        for v in range(1, prev + 1):
            for rest in rec(k + 1, v):
                yield (v,) + rest
    for rest in rec(1, l1):
        yield (l1,) + rest


# ------------------------------------------------------------------ Alexandersson RHS (independent)
def motzkin_by_E(n):
    """dict frozenset(E) -> poly in y: sum over Motzkin paths of length n with {j<n : h_j>0} = E of y^U."""
    st = {(0, frozenset()): [1]}
    for j in range(1, n + 1):
        nx = {}
        for (h, E), p in st.items():
            for mv in (-1, 0, 1):
                nh = h + mv
                if nh < 0 or nh > n - j:
                    continue
                E2 = E | {j} if (j < n and nh > 0) else E
                q = shift(p, 1) if mv == 1 else p
                key = (nh, E2)
                nx[key] = padd(nx.get(key, [0]), q)
        st = nx
    return {E: p for (h, E), p in st.items() if h == 0}


def W_count(w, E):
    """#{eta: eta_1>=...>=eta_{n-1}>=0, eta_j<=w_j, eta_j>eta_{j+1} only for j in E} (eta_n = 0)."""
    m = len(w)
    cnt = {0: 1}          # value of eta_{j+1} -> count
    for j in range(m, 0, -1):
        nc = {}
        for v, c in cnt.items():
            if j in E:
                for u in range(v, w[j - 1] + 1):
                    nc[u] = nc.get(u, 0) + c
            elif v <= w[j - 1]:
                nc[v] = nc.get(v, 0) + c
        cnt = nc
    return sum(cnt.values())


def alex_gamma(lam):
    n = len(lam)
    w = [lam[j] - 1 for j in range(1, n)]
    G = [0]
    for E, p in motzkin_by_E(n).items():
        G = padd(G, [c * W_count(w, E) for c in p])
    return G


def R1(maxN, extra_random=0, maxN_rand=13, seed=1):
    t0 = time.time()
    cnt = bad = 0
    lams = []
    for N in range(2, maxN + 1):
        for n in range(1, N):
            lams += list(all_partitions(n, N - n))
    rng = random.Random(seed)
    for _ in range(extra_random):
        N = rng.randint(maxN + 1, maxN_rand)
        n = rng.randint(2, N - 2)
        l1 = N - n
        lam = sorted([l1] + [rng.randint(1, l1) for _ in range(n - 1)], reverse=True)
        lam[0] = l1
        lams.append(tuple(lam))
    for lam in lams:
        n = len(lam); N = n + lam[0]; U = U_of(lam)
        M = Mat(N, region_rank_table(N, [0] * N + [n], U[:N] + [n]))
        assert M.r == n and M.loopless()
        Zb = M.Z()
        Za = gamma_to_Z(alex_gamma(lam), n)
        cnt += 1
        if Zb != Za:
            bad += 1
            if bad <= 3:
                print("R1 FAIL", lam, Zb, Za)
    print(f"R1 brute Z(M_lambda) == Alexandersson RHS: {cnt - bad}/{cnt} partitions "
          f"(all with N <= {maxN}; +{extra_random} random up to N = {maxN_rand})  [{time.time() - t0:.0f}s]")
    return bad


# ------------------------------------------------------------------ ribbons
def ribbons(N):
    for n in range(1, N):
        for mid in itertools.combinations(range(2, N - 1), n - 1):
            a = [0, 0]
            for k in range(2, N):
                a.append(a[-1] + (1 if k in mid else 0))
            a.append(n)
            if a[N - 1] != n - 1:
                continue
            yield n, a


def R2(maxN):
    t0 = time.time()
    cnt = bad = 0
    for N in range(2, maxN + 1):
        for n, a in ribbons(N):
            lo = list(a); hi = [a[k] + 1 for k in range(N + 1)]; hi[0] = 0; hi[N] = n
            M = Mat(N, region_rank_table(N, lo, hi))
            ok = M.r == n and M.loopless() and M.Z() == narayana(n + 1)
            # connectedness: no proper nonempty separator  (r(X) + r(E-X) == r)
            sep = any(M.rank[X] + M.rank[M.full ^ X] == M.r for X in range(1, M.full))
            ok = ok and not sep
            cnt += 1
            if not ok:
                bad += 1
                if bad <= 3:
                    print("R2 FAIL", a, M.Z(), sep)
    print(f"R2 connected ribbon: connected matroid and Z == N_(r+1): {cnt - bad}/{cnt} ribbons (N <= {maxN})  "
          f"[{time.time() - t0:.0f}s]")
    return bad


def simple_fan(N, a):
    """simplified fan graph of the ribbon (own construction from the run structure)."""
    alpha = [a[k] - a[k - 1] for k in range(1, N + 1)]
    runs = []
    for v in alpha:
        if runs and runs[-1][0] == v:
            runs[-1][1] += 1
        else:
            runs.append([v, 1])
    s = len(runs) // 2
    qs = [runs[2 * i + 1][1] for i in range(s)]
    edges = set()
    y = [("y", i) for i in range(s)] + ["h"]
    for i in range(s):
        edges.add(frozenset(("h", y[i])))                         # spoke u_{i+1}
        vs = [y[i]] + [("p", i, t) for t in range(qs[i] - 1)] + [y[i + 1]]
        for t in range(qs[i]):
            edges.add(frozenset((vs[t], vs[t + 1])))
    edges = [tuple(e) for e in edges]
    return edges, y


def R3(maxN):
    t0 = time.time()
    pairs = bad = chords_total = 0
    for N in range(3, maxN + 1):
        for n, a in ribbons(N):
            edges, y = simple_fan(N, a)
            m = len(edges)
            rank = graphic_rank_table(edges)
            M = Mat(m, rank)
            flats = set(M.flats)
            Pc = M.P_contractions()
            for i, e in enumerate(edges):
                if "h" not in e:
                    continue
                other = [v for v in e if v != "h"][0]
                if other == y[0]:
                    continue          # u_1 is on the outer cycle
                deg = sum(1 for f in edges if other in f)
                if deg < 3:
                    continue          # merged u_s || V_s
                if rank[M.full ^ (1 << i)] < M.r:
                    bad += 1; print("chord is a coloop?!", a, e); continue
                chords_total += 1
                for F in M.flats:
                    if F >> i & 1 or (F | 1 << i) not in flats:
                        continue
                    G = F | 1 << i
                    rk = M.r - rank[G]
                    P = Pc[G]
                    tau = P[(rk - 1) // 2] if rk % 2 == 1 and (rk - 1) // 2 < len(P) else 0
                    # number of positive-rank connected components of M/G (minimal separators)
                    pos = sum(1 for c, rk_c in components(rank, M.full ^ G, G) if rk_c > 0)
                    pairs += 1
                    if tau != 0 or pos < 2:
                        bad += 1
                        if bad <= 3:
                            print("R3 FAIL", a, e, bin(F), tau, pos)
    print(f"R3 chord steps: {chords_total} chords, {pairs} (chord, F) pairs, tau = 0 and >= 2 positive-rank "
          f"components in all but {bad}  (N <= {maxN})  [{time.time() - t0:.0f}s]")
    return bad


# ------------------------------------------------------------------ R4: independent face enumeration
def paths_in(N, n, lo, hi):
    res = []
    def rec(k, S):
        if k == N:
            if S[-1] == n:
                res.append(tuple(S))
            return
        h = S[-1]
        for d in (0, 1):
            v = h + d
            if lo[k + 1] <= v <= hi[k + 1] and v <= n and v + (N - k - 1) >= n:
                S.append(v); rec(k + 1, S); S.pop()
    rec(0, [0])
    return res


def R4(maxN):
    t0 = time.time()
    shapes = bad = nfaces = 0
    for N in range(3, maxN + 1):
        for n in range(1, N):
            for lam in all_partitions(n, N - n):
                U = U_of(lam)
                Lk = [max(0, k - lam[0]) for k in range(N + 1)]
                # all boxes: I_k = [c,c+1] or {c}; enumerate via product, prune by path existence
                opts = []
                for k in range(1, N):
                    opts.append([(c, c + 1) for c in range(Lk[k], U[k])] + [(c, c) for c in range(Lk[k], U[k] + 1)])
                faces = {}
                for box in itertools.product(*opts):
                    lo = [0] + [b[0] for b in box] + [n]
                    hi = [0] + [min(b[1], U[k + 1]) for k, b in enumerate(box)] + [n]
                    ps = paths_in(N, n, lo, hi)
                    if ps:
                        faces.setdefault(frozenset(ps), None)
                # interior test from the definition
                interior = []
                for ps in faces:
                    pts = list(ps)
                    xconst = any(len({S[k] - S[k - 1] for S in pts}) == 1 for k in range(1, N + 1))
                    tight = any(all(S[k] == U[k] for S in pts) for k in range(1, N))
                    if not xconst and not tight:
                        interior.append(ps)
                # predicted
                pred = {}
                for a in paths_in(N, n, [0, 0] + [0] * (N - 3) + [n - 1, n] if N >= 3 else [0] * (N + 1),
                                  [0, 0] + [U[k] - 1 for k in range(2, N - 1)] + [n - 1, n]):
                    pk = [k for k in range(1, N) if a[k] - a[k - 1] == 1 and a[k + 1] - a[k] == 0]
                    for mm in range(len(pk) + 1):
                        for D in itertools.combinations(pk, mm):
                            lo = list(a); hi = [a[k] + 1 for k in range(N + 1)]; hi[0] = 0; hi[N] = n
                            for k in D:
                                hi[k] = a[k]
                            ps = frozenset(paths_in(N, n, lo, hi))
                            pred[ps] = len(D)
                ok = set(interior) == set(pred)
                # valuation sum with brute-force Z of each face, codim from the face's own rank-function dimension
                M = Mat(N, region_rank_table(N, [0] * N + [n], U[:N] + [n]))
                acc = [0]
                for ps in interior:
                    bases = [sum(1 << (k - 1) for k in range(1, N + 1) if S[k] - S[k - 1] == 1) for S in ps]
                    rank = [max(bin(X & B).count("1") for B in bases) for X in range(1 << N)]
                    Mf = Mat(N, rank)
                    # number of connected components c => dim = N - c
                    comps = len(components(rank, (1 << N) - 1))
                    codim = comps - 1
                    if ps in pred and pred[ps] != codim:
                        ok = False
                    acc = padd(acc, Mf.Z(), (-1) ** codim)
                ok = ok and acc == M.Z()
                shapes += 1; nfaces += len(interior)
                if not ok:
                    bad += 1
                    if bad <= 3:
                        print("R4 FAIL", lam, len(interior), len(pred), acc, M.Z())
    print(f"R4 independent face enumeration == R(a,D), codim, valuation sum == Z(M): {shapes - bad}/{shapes} "
          f"partitions (N <= {maxN}), {nfaces} interior faces  [{time.time() - t0:.0f}s]")
    return bad


def C7(maxr):
    bad = 0
    for r in range(0, maxr + 1):
        Mot = [comb(r, 2 * k) * comb(2 * k, k) // (k + 1) for k in range(r // 2 + 1)]
        if gamma_to_Z(Mot, r) != narayana(r + 1):
            bad += 1
    print(f"C7 gamma(N_(r+1)) == Mot_r: {maxr + 1 - bad}/{maxr + 1} (r <= {maxr})")
    return bad


def main():
    parser = argparse.ArgumentParser(description="Machine checks for the Motzkin and non-nesting rook formula.")
    parser.add_argument("--full", action="store_true",
                        help="run the referee's ranges: R1 N<=11 (+80 random N<=13), R2 N<=12, R3 N<=11, R4 N<=9")
    args = parser.parse_args()
    t0 = time.time()
    if args.full:
        plan = [(R1, (11,), {"extra_random": 80, "maxN_rand": 13}), (R2, (12,), {}), (R3, (11,), {}),
                (R4, (9,), {}), (C7, (200,), {})]
    else:
        plan = [(R1, (10,), {}), (R2, (10,), {}), (R3, (10,), {}), (R4, (7,), {}), (C7, (200,), {})]
    failures = 0
    for check, a, kw in plan:
        failures += check(*a, **kw)
    mode = "full" if args.full else "default"
    if failures:
        print(f"FAILED: {failures} failure(s) in {mode} mode  [{time.time() - t0:.0f}s total]")
        return 1
    print(f"ALL CHECKS PASSED ({mode} mode)  [{time.time() - t0:.0f}s total]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
