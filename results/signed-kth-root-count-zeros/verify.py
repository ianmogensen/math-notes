"""Checks for the zeros of the signed k-th root count T_k(c) (Rivera, arXiv:2611.38356v1, Conjecture 1.4).

Standard library only. Run with `python verify.py`; prints one JSON object with "confirmed".
"""
import itertools
import json
from fractions import Fraction
from math import factorial, gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def T_table(k, cmax):
    """T_k(0..cmax) from c*a_c = sum_{g|k, g<=c} (-1)^(g+1) a_{c-g}, with a_c = T_k(c)/c!."""
    gs = [g for g in range(1, cmax + 1) if k % g == 0]
    T = [1]
    for c in range(1, cmax + 1):
        total = 0
        for g in gs:
            if g > c:
                break
            fall = factorial(c - 1) // factorial(c - g)
            total += (1 if g % 2 else -1) * fall * T[c - g]
        T.append(total)
    return T


def T_brute(k, c):
    total = 0
    for perm in itertools.permutations(range(c)):
        seen, ok, sgn = [False] * c, True, 1
        for i in range(c):
            if not seen[i]:
                j, length = i, 0
                while not seen[j]:
                    seen[j] = True
                    j = perm[j]
                    length += 1
                if k % length:
                    ok = False
                    break
                if length % 2 == 0:
                    sgn = -sgn
        if ok:
            total += sgn
    return total


def vp(n, p):
    if n == 0:
        return None
    n, v = abs(n), 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(x, p):
    return vp(x.numerator, p) - vp(x.denominator, p)


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]


def lcm_upto(n):
    L = 1
    for i in range(1, n + 1):
        L = L * i // gcd(L, i)
    return L


def predicted(k, c, p):
    """The theorem's valuation, or None when its hypotheses fail."""
    f = vp(k, p)
    q = p ** (f + 1)
    if c < q or c % q not in (0, 1):
        return None
    N = c // q
    return vp(factorial(c), p) - (f + 1) * N - vp(factorial(N), p)


# ---------------------------------------------------------------- power series over Q, truncated

def ser_exp(L, n):
    """exp of a series with zero constant term: m*w_m = sum_i i*l_i*w_{m-i}."""
    w = [Fraction(1)] + [Fraction(0)] * n
    for m in range(1, n + 1):
        w[m] = sum(i * L[i] * w[m - i] for i in range(1, m + 1)) / m
    return w


def ser_mul(a, b, n):
    out = [Fraction(0)] * (n + 1)
    for i, x in enumerate(a[:n + 1]):
        if x:
            for j, y in enumerate(b[:n + 1 - i]):
                out[i + j] += x * y
    return out


def binom_frac(alpha, i):
    out = Fraction(1)
    for j in range(i):
        out = out * (alpha - j) / (j + 1)
    return out


def check_factorization(k, p, n):
    """Build W and C as in the proof, check exp(A_k) = W(t) C(t^q), W integral with W = 1 + t + ...,
    and v_p([u^m]C) = -h(m)."""
    f = vp(k, p)
    m_part = k // p ** f
    q = p ** (f + 1)
    if p == 2:
        B = {d: Fraction(1, d) for d in divisors(m_part)}
    else:
        B = {d: Fraction(1 if d % 2 else -1, d) for d in divisors(m_part)}

    def B_at_power(P, scale, into):
        for d, coef in B.items():
            if d * P <= n:
                into[d * P] += coef * scale

    logW = [Fraction(0)] * (n + 1)
    logX = [Fraction(0)] * (n + 1)  # log E (p odd) or log V (p = 2), in the variable u
    j = 0
    while p ** j <= n:
        P = p ** j
        if p == 2:
            B_at_power(P, Fraction(1) if j == 0 else Fraction(-1, P), logW)
        else:
            B_at_power(P, Fraction(1, P), logW)
        B_at_power(P, Fraction(1, P), logX)
        j += 1
    W = ser_exp(logW, n)
    E = ser_exp(logX, n)
    alpha = Fraction(1, q) if p == 2 else Fraction(-1, q)
    X = E[:]
    X[0] = Fraction(0)
    nu = n // q
    C = [Fraction(0)] * (nu + 1)
    Xi = [Fraction(1)] + [Fraction(0)] * nu
    for i in range(nu + 1):
        b = binom_frac(alpha, i)
        for mm in range(nu + 1):
            C[mm] += b * Xi[mm]
        Xi = ser_mul(Xi, X, nu)
    assert all(vp(w.denominator, p) == 0 for w in W), "W not p-integral"
    assert W[0] == 1 and W[1] == 1
    assert all(vp(x.denominator, p) == 0 for x in X) and X[1] == 1
    for mm in range(nu + 1):
        h = (f + 1) * mm + vp(factorial(mm), p)
        assert vp_frac(C[mm], p) == -h
    Ct = [Fraction(0)] * (n + 1)
    for mm in range(nu + 1):
        Ct[mm * q] = C[mm]
    lhs = ser_mul(W, Ct, n)
    A = [Fraction(0)] * (n + 1)
    for g in divisors(k):
        if g <= n:
            A[g] += Fraction(1 if g % 2 else -1, g)
    rhs = ser_exp(A, n)
    assert lhs == rhs, "exp(A_k) != W(t) C(t^q)"
    T = T_table(k, n)
    assert all(rhs[c] * factorial(c) == T[c] for c in range(n + 1))
    return True


def main():
    w = json.loads((HERE / "WITNESS.json").read_text(encoding="utf-8"))
    report = {}
    # 1. recurrence against brute-force enumeration of S_c
    brute = 0
    for k in range(1, 13):
        T = T_table(k, 7)
        for c in range(8):
            assert T[c] == T_brute(k, c), (k, c)
            brute += 1
    report["brute_force_pairs"] = brute
    # 2. values stated in the source
    for item in w["source_values"]:
        assert T_table(item["k"], item["c"])[item["c"]] == item["T"], item
    for k in range(2, 400, 2):
        T = T_table(k, 3)
        assert T[2] == 0 and ((T[3] == 0) == (k % 6 == 0))
    report["source_values"] = len(w["source_values"])
    # 3. exhaustive over all k dividing lcm(1..cmax): T_k(c) for c <= cmax depends only on gcd(k, lcm(1..c))
    cmax = w["exhaustive_c_max"]
    L = lcm_upto(cmax)
    ks = divisors_fast(L)
    ps = primes_upto(cmax)
    zeros, valuations, zero_list = 0, 0, set()
    for k in ks:
        T = T_table(k, cmax)
        for c in range(2, cmax + 1):
            if T[c] == 0:
                zeros += 1
                assert (k % (c * (c - 1))) == 0, ("Conjecture 1.4 fails", k, c)
                zero_list.add(c)
            for p in ps:
                v = predicted(k, c, p)
                if v is not None:
                    assert T[c] != 0 and vp(T[c], p) == v, (k, c, p, T[c], v)
                    valuations += 1
    report["exhaustive"] = {"c_range": [2, cmax], "k_divisors_of_lcm": len(ks), "zeros_found": zeros,
                            "c_values_with_zeros": sorted(zero_list), "valuation_identities_checked": valuations}
    # 4. the factorization exp(A_k) = W(t) C(t^q) and the valuations of its pieces
    sc = w["series_checks"]
    count = 0
    for k in sc["k_values"]:
        for p in sc["primes"]:
            check_factorization(k, p, sc["degree"])
            count += 1
    report["factorization_checks"] = count
    print(json.dumps({"confirmed": True, **report}))


def divisors_fast(n):
    fac, m, d = {}, n, 2
    while d * d <= m:
        while m % d == 0:
            fac[d] = fac.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    out = [1]
    for p, e in fac.items():
        out = [x * p ** i for x in out for i in range(e + 1)]
    return sorted(out)


if __name__ == "__main__":
    try:
        main()
    except AssertionError as error:
        print(json.dumps({"confirmed": False, "error": repr(error)[:2000]}))
        raise SystemExit(1)
