"""Finite cross-checks for the theorem that, for every permutation pi containing the pattern 312,
G_pi = sum over sigma <= pi in Bruhat order of F_{n,Des(sigma)} has a negative coefficient in the
type-I quasisymmetric power-sum basis (Alexandersson's conjecture conjBruhatIntervalPsiPositive on
symmetricfunctions.com).

The written proof covers all n. This script checks it for small n in exact arithmetic, using only the
Python standard library, and prints one JSON object.
"""
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
import json


# ---------------------------------------------------------------- compositions and bases

def compositions(n):
    """All compositions of n, as tuples."""
    if n == 0:
        return [()]
    return [(first,) + rest for first in range(1, n + 1) for rest in compositions(n - first)]


def cuts(alpha):
    """Set of partial sums of alpha, excluding n: the descent-set encoding of a composition."""
    out, s = set(), 0
    for part in alpha[:-1]:
        s += part
        out.add(s)
    return frozenset(out)


def z(alpha):
    counts = {}
    for part in alpha:
        counts[part] = counts.get(part, 0) + 1
    return prod(i ** m * factorial(m) for i, m in counts.items())


def coarsening_weight(gamma, beta):
    """1/pi(gamma, beta) if beta is a coarsening of gamma, else None. pi is the product, over the groups
    of parts of gamma merged into the parts of beta, of the successive partial sums within the group."""
    weight, i = Fraction(1), 0
    for part in beta:
        total = 0
        while total < part:
            if i == len(gamma):
                return None
            total += gamma[i]
            weight /= total
            i += 1
        if total != part:
            return None
    return weight


def psi_in_monomials(gamma, n):
    """Psi_gamma = z_gamma * sum over coarsenings beta of M_beta / pi(gamma, beta)."""
    out = {}
    for beta in compositions(n):
        w = coarsening_weight(gamma, beta)
        if w is not None:
            out[beta] = z(gamma) * w
    return out


def fundamental_in_monomials(descents, n):
    """F_{n,D} = sum of M_beta over the compositions beta whose cut set contains D."""
    return {beta: 1 for beta in compositions(n) if cuts(beta) >= descents}


def to_psi(monomial, n, psi_table):
    """Solve for the Psi expansion of a quasisymmetric function given in the monomial basis."""
    comps = sorted(compositions(n), key=len, reverse=True)  # finest first
    coeff = {}
    for beta in comps:
        rest = Fraction(monomial.get(beta, 0))
        for gamma, c in coeff.items():
            if c:
                rest -= c * psi_table[gamma].get(beta, 0)
        coeff[beta] = rest / psi_table[beta][beta]
    return {k: v for k, v in coeff.items() if v}


# ---------------------------------------------------------------- permutations and Bruhat order

def descents(w):
    return frozenset(i + 1 for i in range(len(w) - 1) if w[i] > w[i + 1])


def lower_interval(pi):
    """All sigma <= pi in strong Bruhat order: close pi under swapping an inverted pair of entries."""
    seen, stack, n = {pi}, [pi], len(pi)
    while stack:
        w = stack.pop()
        for i in range(n):
            for j in range(i + 1, n):
                if w[i] > w[j]:
                    v = list(w)
                    v[i], v[j] = v[j], v[i]
                    v = tuple(v)
                    if v not in seen:
                        seen.add(v)
                        stack.append(v)
    return seen


def tableau_leq(sigma, pi):
    """The sorted-prefix criterion for sigma <= pi (used only as a cross-check)."""
    return all(all(a <= b for a, b in zip(sorted(sigma[:k]), sorted(pi[:k]))) for k in range(1, len(pi)))


def contains_312(w):
    n = len(w)
    return any(w[j] < w[k] < w[i] for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n))


def proof_descent(pi):
    """The descent p chosen in the proof (1-indexed): take a 312 occurrence i<j<k with b = pi_k least,
    r the last position before j with entry > b, s the first position after r with entry >= b; p = s-2."""
    n = len(pi)
    occurrences = [(pi[k], i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
                   if pi[j] < pi[k] < pi[i]]
    b, i, j, k = min(occurrences)
    r = max(t for t in range(j) if pi[t] > b)
    s = next(t for t in range(r + 1, n) if pi[t] >= b)
    p = s - 1  # 0-indexed s is s+1 in 1-indexed terms, so p = (s+1) - 2
    assert pi[p - 1] > pi[p], "p must be a descent"
    return p


def central_block(n, p):
    """alpha = (1^{p-1}, 3, 1^{n-p-2})."""
    return (1,) * (p - 1) + (3,) + (1,) * (n - p - 2)


def uncanceled(interval, p):
    """Words with local pattern 312 at positions p, p+1, p+2 whose swap at p+1, p+2 leaves the interval."""
    count = 0
    for w in interval:
        a, b, c = w[p - 1], w[p], w[p + 1]
        if b < c < a:
            v = list(w)
            v[p], v[p + 1] = v[p + 1], v[p]
            if tuple(v) not in interval:
                count += 1
    return count


# ---------------------------------------------------------------- checks

def check_source_examples(psi_tables):
    def g(pi):
        n = len(pi)
        total = {}
        for sigma in lower_interval(pi):
            for beta, c in fundamental_in_monomials(descents(sigma), n).items():
                total[beta] = total.get(beta, 0) + c
        return to_psi(total, n, psi_tables[n])
    g312, g213 = g((3, 1, 2)), g((2, 1, 3))
    assert g312 == {(1, 1, 1): Fraction(2, 3), (1, 2): 1, (3,): Fraction(-1, 3)}, g312
    assert g213 == {(1, 1, 1): Fraction(1, 3), (1, 2): 1}, g213
    return {"G_312": {"".join(map(str, k)): str(v) for k, v in sorted(g312.items())}}


def check_full_expansions(max_n, psi_tables):
    """For every pi in S_n, n <= max_n: G_pi has a negative Psi coefficient iff pi contains 312; the
    coefficient at the proof's alpha is negative and z_alpha times it is minus the uncanceled count."""
    counted = {}
    for n in range(1, max_n + 1):
        containing = 0
        for pi in permutations(range(1, n + 1)):
            interval = lower_interval(pi)
            if n <= 5:
                assert interval == {s for s in permutations(range(1, n + 1)) if tableau_leq(s, pi)}
            total = {}
            for sigma in interval:
                for beta, c in fundamental_in_monomials(descents(sigma), n).items():
                    total[beta] = total.get(beta, 0) + c
            psi = to_psi(total, n, psi_tables[n])
            negative = any(v < 0 for v in psi.values())
            assert negative == contains_312(pi), pi
            if negative:
                containing += 1
                p = proof_descent(pi)
                alpha = central_block(n, p)
                assert psi.get(alpha, 0) < 0, (pi, alpha)
                assert z(alpha) * psi[alpha] == -uncanceled(interval, p), pi
        counted[n] = containing
    return counted


def functional_value(interval, p):
    """L(G_pi) = z_alpha [Psi_alpha] G_pi from the local patterns at p, p+1, p+2."""
    weight = {(0, 1, 2): 1, (2, 1, 0): 1, (1, 0, 2): -1, (2, 0, 1): -1}
    total = 0
    for w in interval:
        triple = (w[p - 1], w[p], w[p + 1])
        order = tuple(sorted(triple).index(x) for x in triple)
        total += weight.get(order, 0)
    return total


def check_functional(max_n):
    """For larger n, check the proof's coefficient through the local-pattern functional, which the
    full expansions above confirm for n <= the full range."""
    counted, worst = {}, None
    for n in range(3, max_n + 1):
        containing = 0
        for pi in permutations(range(1, n + 1)):
            if not contains_312(pi):
                continue
            containing += 1
            interval = lower_interval(pi)
            p = proof_descent(pi)
            value = functional_value(interval, p)
            assert value == -uncanceled(interval, p) and value <= -1, pi
            worst = value if worst is None else max(worst, value)
        counted[n] = containing
    return counted, worst


def main(full_n=6, functional_n=7):
    psi_tables = {n: {g: psi_in_monomials(g, n) for g in compositions(n)} for n in range(1, full_n + 1)}
    examples = check_source_examples(psi_tables)
    for n in range(1, full_n + 1):  # the functional agrees with the full expansion
        for pi in permutations(range(1, n + 1)):
            if contains_312(pi):
                interval = lower_interval(pi)
                p = proof_descent(pi)
                total = {}
                for sigma in interval:
                    for beta, c in fundamental_in_monomials(descents(sigma), n).items():
                        total[beta] = total.get(beta, 0) + c
                alpha = central_block(n, p)
                assert z(alpha) * to_psi(total, n, psi_tables[n]).get(alpha, 0) == functional_value(interval, p)
    full = check_full_expansions(full_n, psi_tables)
    functional, worst = check_functional(functional_n)
    print(json.dumps({
        "confirmed": True,
        "source_example": examples,
        "full_psi_expansions_n_le_%d" % full_n: {"permutations_containing_312": full},
        "proof_coefficient_n_le_%d" % functional_n: {"permutations_containing_312": functional,
                                                     "largest_scaled_coefficient": worst},
    }))


if __name__ == "__main__":
    main()
