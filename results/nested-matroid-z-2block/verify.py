"""Exact checks for the two-block nested-matroid Z-polynomial identities.

Uses only the Python standard library. Matroids are reconstructed from their
bases; ranks, flats, contractions, Kazhdan-Lusztig polynomials, and
Z-polynomials are then computed from the ranked flat lattice.
"""
from functools import lru_cache
from itertools import combinations
from fractions import Fraction
from math import comb


def trim(poly):
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


def add(a, b):
    out = [0] * max(len(a), len(b))
    for i, value in enumerate(a):
        out[i] += value
    for i, value in enumerate(b):
        out[i] += value
    return trim(out)


def shifted_add(dst, src, shift):
    if len(dst) < len(src) + shift:
        dst.extend([0] * (len(src) + shift - len(dst)))
    for i, value in enumerate(src):
        dst[i + shift] += value


def matroid_z_from_bases(rank_m, ground_size, bases):
    """Return (KL polynomial, Z polynomial) from the bases of a loopless matroid."""
    full = (1 << ground_size) - 1
    rank_table = [0] * (full + 1)
    for subset in range(full + 1):
        rank_table[subset] = max((subset & base).bit_count() for base in bases)

    flats = []
    for subset in range(full + 1):
        current_rank = rank_table[subset]
        if all(
            rank_table[subset | (1 << element)] > current_rank
            for element in range(ground_size)
            if not (subset >> element) & 1
        ):
            flats.append(subset)

    @lru_cache(None)
    def interval(flat):
        residual_rank = rank_table[full] - rank_table[flat]
        if residual_rank == 0:
            return (1,), (1,)

        z_partial = [0] * (residual_rank + 1)
        for larger in flats:
            if larger != flat and (larger & flat) == flat:
                shift = rank_table[larger] - rank_table[flat]
                contraction_kl, _ = interval(larger)
                shifted_add(z_partial, contraction_kl, shift)

        # The defining KL degree bound determines the low half; palindromicity
        # of Z then supplies the complementary coefficients.
        kl = tuple(
            z_partial[residual_rank - i] - z_partial[i]
            for i in range((residual_rank + 1) // 2)
        )
        z = list(z_partial)
        for i, coefficient in enumerate(kl):
            z[i] += coefficient
        if z != z[::-1]:
            raise ArithmeticError("flat-lattice recurrence did not give palindromic Z")
        return kl, tuple(z)

    return interval(0)


def two_block_bases(rank_m, block_size):
    """Bases with at most two elements from D; A has size rank_m - 1."""
    a_size = rank_m - 1
    n = a_size + block_size
    bases = []
    for chosen in combinations(range(n), rank_m):
        if sum(element >= a_size for element in chosen) <= 2:
            bases.append(sum(1 << element for element in chosen))
    if not bases:
        raise ValueError("the supplied parameters do not give a rank-r matroid")
    return n, tuple(bases)


def family_polynomials(rank_m, block_size):
    n, bases = two_block_bases(rank_m, block_size)
    return matroid_z_from_bases(rank_m, n, bases)


def catalan(h):
    return comb(2 * h, h) // (h + 1)


def shift(poly):
    return [0] + list(poly)


def uniform_kl(rank_m):
    n = rank_m + 1
    bases = tuple(
        sum(1 << element for element in chosen)
        for chosen in combinations(range(n), rank_m)
    )
    kl, _ = matroid_z_from_bases(rank_m, n, bases)
    return list(kl)


def predicted_kl(rank_m, block_size, uniform_ks):
    # P_{j,m} = K_j + (m-2)L_j, where
    # T_j = sum_{2h<=j} C(j-1,2h-1) Cat_h t^h and
    # L_j = T_j - t K_{j-1}; K_0 is the zero sentinel.
    t_terms = [0] * (rank_m + 1)
    for h in range(1, rank_m // 2 + 1):
        t_terms[h] = comb(rank_m - 1, 2 * h - 1) * catalan(h)
    k_previous = [0] if rank_m == 1 else uniform_ks[rank_m - 1]
    l_terms = add(t_terms, [-x for x in shift(k_previous)])
    return add(uniform_ks[rank_m], [(block_size - 2) * x for x in l_terms])


def predicted_z(rank_m, block_size):
    # (1+t)^r (G(x) + a*x*G'(x)), with
    # x=t/(1+t)^2, a=2(m-2)/r.
    out = [Fraction(0) for _ in range(rank_m + 1)]
    for h in range(rank_m // 2 + 1):
        coefficient = Fraction(
            comb(rank_m, 2 * h) * catalan(h) * (rank_m + 2 * (block_size - 2) * h),
            rank_m,
        )
        # coefficient * t^h * (1+t)^(r-2h)
        for k in range(rank_m - 2 * h + 1):
            out[h + k] += coefficient * comb(rank_m - 2 * h, k)
    if any(value.denominator != 1 for value in out):
        raise ArithmeticError("the claimed gamma expression did not have integer coefficients")
    return [int(value) for value in out]


def main():
    max_rank = 6
    max_block = 6
    uniform_ks = {0: [0]}
    for rank_m in range(1, max_rank + 1):
        uniform_ks[rank_m] = uniform_kl(rank_m)

    checked = 0
    for rank_m in range(3, max_rank + 1):
        for block_size in range(2, max_block + 1):
            actual_kl, actual_z = family_polynomials(rank_m, block_size)
            expected_kl = predicted_kl(rank_m, block_size, uniform_ks)
            expected_z = predicted_z(rank_m, block_size)
            if list(actual_kl) != expected_kl:
                raise AssertionError(
                    f"P identity failed at (r,m)=({rank_m},{block_size}): "
                    f"{list(actual_kl)} != {expected_kl}"
                )
            if list(actual_z) != expected_z:
                raise AssertionError(
                    f"Z identity failed at (r,m)=({rank_m},{block_size}): "
                    f"{list(actual_z)} != {expected_z}"
                )
            checked += 1

    print(f"{checked} exact Z and KL identity checks passed (r=3..6, m=2..6).")


if __name__ == "__main__":
    main()
