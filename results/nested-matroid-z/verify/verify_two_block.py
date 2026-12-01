"""Machine checks for proofs/01-two-block-rank3.md (two-block nested matroids, first-block rank 2 or 3).

Requires Python >= 3.10 and python-flint (pip install python-flint). No other third-party imports.

Shapes are tuples ((a_1, c_1), ..., (a_k, c_k)) of (rank increment, nullity increment) per block.
The reference oracle is the flat-type recursion `polynomials`; `self_check` compares it with an
independent brute-force basis/flat-lattice computation.

Usage:
    python verify_two_block.py          # fast default run
    python verify_two_block.py --full   # the referee-audited ranges
Exit code 0 iff every check passes.
"""

import argparse
from functools import cache
from itertools import accumulate, combinations, product
from math import comb, factorial
from random import Random
import sys
import time

from flint import fmpq, fmpq_poly, fmpz_poly


X = fmpz_poly([0, 1])


def size(shape):
    return sum(r + s for r, s in shape)


def rank(shape):
    return sum(r for r, _ in shape)


def rank_at(shape, occupancy):
    """Rank of a subset with a given count in each block."""
    bound = sum(occupancy)
    result = bound
    for (r, _), count in zip(shape, occupancy):
        bound += r - count
        result = min(result, bound)
    return result


def from_rank_increments(increments):
    """Encode runs in the left-greedy basis word, including loops and coloops."""
    shape = []
    for r, s in increments:
        if not (r or s):
            continue
        if shape and (not shape[-1][1] or not r):
            previous_r, previous_s = shape.pop()
            r += previous_r
            s += previous_s
        shape.append((r, s))
    return tuple(shape)


def restriction(shape, occupancy):
    increments = []
    residual_capacity = 0
    for (r, _), count in zip(shape, occupancy):
        gain = min(count, residual_capacity + r)
        increments.append((gain, count - gain))
        residual_capacity += r - gain
    return from_rank_increments(increments)


def deletion(shape, block):
    occupancy = [r + s for r, s in shape]
    occupancy[block] -= 1
    return restriction(shape, occupancy)


def contraction(shape, occupancy):
    """Contract a subset, with loops retained in the resulting shape."""
    caps = list(accumulate(r - count for (r, _), count in zip(shape, occupancy)))
    for i in range(len(caps) - 2, -1, -1):
        caps[i] = min(caps[i], caps[i + 1])
    previous = min(0, caps[0]) if caps else 0
    increments = []
    for (r, s), count, cap in zip(shape, occupancy, caps):
        gain = cap - previous
        increments.append((gain, r + s - count - gain))
        previous = cap
    return from_rank_increments(increments)


def flats(shape):
    """Yield (occupancy, rank, multiplicity), including bottom and top."""
    sizes = tuple(r + s for r, s in shape)
    capacities = (0, *accumulate(r for r, _ in shape))

    def tails(index, slack, counts, multiplicity):
        if index == len(shape):
            yield counts, multiplicity
            return
        available = slack + shape[index][0]
        for count in range(min(sizes[index] + 1, available)):
            yield from tails(
                index + 1, available - count, (*counts, count),
                multiplicity * comb(sizes[index], count),
            )

    for prefix in range(len(shape) + 1):
        for tail, multiplicity in tails(prefix, 0, (), 1):
            yield sizes[:prefix] + tail, capacities[prefix] + sum(tail), multiplicity


def gamma_from_z(z):
    r = len(z) - 1
    residual = list(z)
    gamma = []
    for j in range(r // 2 + 1):
        coefficient = residual[j]
        gamma.append(coefficient)
        for i in range(r - 2 * j + 1):
            residual[j + i] -= coefficient * comb(r - 2 * j, i)
    if any(residual):
        raise ArithmeticError("Z is not palindromic")
    return tuple(int(c) for c in fmpz_poly(gamma).coeffs())


def z_from_gamma(gamma, r):
    polynomial = fmpz_poly()
    for j, coefficient in enumerate(gamma):
        polynomial += coefficient * X**j * (1 + X)**(r - 2 * j)
    return tuple(map(int, polynomial.coeffs()))


@cache
def polynomials(shape):
    """Return (P, Z, gamma) as ascending integer coefficient tuples."""
    r = rank(shape)
    if r == 0:
        return (1,), (1,), (1,)
    if shape[0][0] == 0:
        return polynomials(shape[1:])
    if shape[-1][1] == 0:
        coloops = shape[-1][0]
        kl, z, gamma = polynomials(shape[:-1])
        lifted_z = fmpz_poly(list(z)) * (1 + X)**coloops
        return kl, tuple(map(int, lifted_z.coeffs())), gamma

    z = [0] * (r + 1)
    for occupancy, flat_rank, multiplicity in flats(shape):
        if flat_rank:
            kl = polynomials(contraction(shape, occupancy))[0]
            for i, coefficient in enumerate(kl, flat_rank):
                z[i] += multiplicity * coefficient
    kl = [z[r - i] - z[i] for i in range((r + 1) // 2)]
    for i, coefficient in enumerate(kl):
        z[i] += coefficient
    return tuple(map(int, fmpz_poly(kl).coeffs())), tuple(z), gamma_from_z(z)


def gamma(shape):
    return fmpz_poly(list(polynomials(shape)[2]))


def sturm_sequence(poly):
    """Exact rational Sturm sequence for the squarefree part of a nonzero polynomial."""
    poly = fmpq_poly(poly)
    if not poly:
        raise ValueError("the zero polynomial has no finite root count")
    if poly.degree() == 0:
        return [poly]
    poly //= poly.gcd(poly.derivative())
    sequence = [poly, poly.derivative()]
    while remainder := -(sequence[-2] % sequence[-1]):
        sequence.append(remainder)
    return sequence


def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def sturm_variations(sequence, point):
    if point in ("-inf", "+inf"):
        return variations(
            (-1 if point == "-inf" and p.degree() % 2 else 1) * p.leading_coefficient()
            for p in sequence
        )
    return variations(p(point) for p in sequence)


def distinct_roots(poly, left="-inf", right="+inf"):
    """Number of distinct roots in (left, right], with infinite endpoints allowed."""
    sequence = sturm_sequence(poly)
    return sturm_variations(sequence, left) - sturm_variations(sequence, right)


def all_negative_roots(poly, *, allow_zero=False):
    poly = fmpz_poly(poly)
    if not poly or (not allow_zero and not poly[0]):
        return False
    return sum(power * distinct_roots(factor, right=0)
               for factor, power in poly.factor_squarefree()[1]) == poly.degree()


def nonnegative_on_real_line(poly):
    return not poly or (
        poly.leading_coefficient() > 0 and poly.degree() % 2 == 0
        and all(not power % 2 or not distinct_roots(factor)
                for factor, power in poly.factor_squarefree()[1])
    )


def interlaces(f, g, *, oriented=False, allow_zero=False):
    """Weak interlacing. Oriented means f lies to the left of g in proper position."""
    if not f or not g or abs(f.degree() - g.degree()) > 1:
        return False
    if oriented and f.degree() > g.degree():
        return False
    if not all_negative_roots(f, allow_zero=allow_zero) or not all_negative_roots(g, allow_zero=allow_zero):
        return False
    common = f.gcd(g)
    f, g = f // common, g // common
    if f.gcd(f.derivative()).degree() > 0 or g.gcd(g.derivative()).degree() > 0:
        return False
    wronskian = f.derivative() * g - f * g.derivative()
    return nonnegative_on_real_line(-wronskian) or (
        not oriented and nonnegative_on_real_line(wronskian)
    )


@cache
def common_interlacer(f_coefficients, g_coefficients):
    """Check overlap of consecutive root intervals using exact Sturm isolation."""
    f, g = fmpz_poly(list(f_coefficients)), fmpz_poly(list(g_coefficients))
    if not all_negative_roots(f, allow_zero=True) or not all_negative_roots(g, allow_zero=True):
        return False
    degree = max(f.degree(), g.degree())
    if degree <= 1:
        return True

    joint = f * g
    sequence = sturm_sequence(joint)
    left = fmpq(-1 - max(abs(c) for c in joint.coeffs()))
    right = fmpq(0)
    pending = [(left, right, sturm_variations(sequence, left), sturm_variations(sequence, right))]
    intervals = []
    while pending:
        left, right, left_variations, right_variations = pending.pop()
        count = left_variations - right_variations
        if count == 1:
            intervals.append((left, right))
        elif count > 1:
            mid = (left + right) / 2
            middle_variations = sturm_variations(sequence, mid)
            pending.append((mid, right, middle_variations, right_variations))
            pending.append((left, mid, left_variations, middle_variations))

    roots = []
    for polynomial in (f, g):
        # Pad by roots at minus infinity to compare the same number of intervals.
        positions = [-1] * (degree - polynomial.degree())
        for factor, power in polynomial.factor_squarefree()[1]:
            factor_sequence = sturm_sequence(factor)
            for index, (left, right) in enumerate(intervals):
                if sturm_variations(factor_sequence, left) > sturm_variations(factor_sequence, right):
                    positions.extend([index] * power)
        roots.append(sorted(positions))

    return all(max(roots[0][i], roots[1][i]) <= min(roots[0][i + 1], roots[1][i + 1])
               for i in range(degree - 1))



def compositions(n, length):
    for cuts in combinations(range(1, n), length - 1):
        boundaries = (0, *cuts, n)
        yield tuple(b - a for a, b in zip(boundaries, boundaries[1:]))


def exhaustive_shapes(max_n, min_n=4, min_blocks=2):
    for n in range(min_n, max_n + 1):
        shapes = []
        for k in range(min_blocks, n // 2 + 1):
            shapes.extend(tuple(zip(parts[::2], parts[1::2]))
                          for parts in compositions(n, 2 * k))
        yield from sorted(shapes)


def sample_shapes(seed=20261130):
    """Sample by first block and size. Forty strata entries have two coloops."""
    rng = Random(seed)
    specimens = set()
    for category in range(4):
        for index in range(100):
            lift = index < 10
            n = 14 + index % 11
            while True:
                k = rng.randint(3, 5 if lift else 6)
                core_size = n - 2 * lift
                cuts = sorted(rng.sample(range(1, core_size), 2 * k - 1))
                boundaries = (0, *cuts, core_size)
                parts = tuple(b - a for a, b in zip(boundaries, boundaries[1:]))
                if (category == 0 and parts[0] != 1 or
                    category == 1 and parts[0] != 2 or
                    category == 2 and parts[1] != 1):
                    continue
                shape = tuple(zip(parts[::2], parts[1::2])) + (((2, 0),) if lift else ())
                if shape not in specimens:
                    specimens.add(shape)
                    break
    return tuple(sorted(specimens, key=lambda shape: (size(shape), shape)))


def brute_polynomials(shape):
    """Independent check using bases and individual subsets, suitable for small n."""
    sizes = tuple(r + s for r, s in shape)
    n, r = size(shape), rank(shape)
    block_masks = tuple(((1 << b) - 1) << end - b for b, end in zip(sizes, accumulate(sizes)))
    prefixes = tuple((1 << end) - 1 for end in accumulate(sizes))
    caps = tuple(accumulate(a for a, _ in shape))
    ground = (1 << n) - 1
    bases = [sum(chosen) for chosen in combinations((1 << i for i in range(n)), r)
             if all((sum(chosen) & prefix).bit_count() <= cap
                    for prefix, cap in zip(prefixes, caps))]
    ranks = [max((base & subset).bit_count() for base in bases) for subset in range(1 << n)]
    flat_masks = [subset for subset in range(1 << n)
                  if all(ranks[subset | bit] > ranks[subset] for bit in (1 << i for i in range(n))
                         if not (bit & subset))]
    expected_flats = {}
    for subset in flat_masks:
        occupancy = tuple((subset & block).bit_count() for block in block_masks)
        key = occupancy, ranks[subset]
        expected_flats[key] = expected_flats.get(key, 0) + 1
    if dict(((a, j), m) for a, j, m in flats(shape)) != expected_flats:
        raise ArithmeticError(f"flat enumeration differs at {shape}")

    @cache
    def interval(bottom):
        degree = r - ranks[bottom]
        if not degree:
            return (1,), (1,)
        z = [0] * (degree + 1)
        for upper in flat_masks:
            if upper != bottom and upper & bottom == bottom:
                for i, c in enumerate(interval(upper)[0], ranks[upper] - ranks[bottom]):
                    z[i] += c
        kl = [z[degree - i] - z[i] for i in range((degree + 1) // 2)]
        for i, c in enumerate(kl):
            z[i] += c
        return tuple(map(int, fmpz_poly(kl).coeffs())), tuple(z)

    return interval(min(flat_masks))


def self_check(max_n):
    checked = 0
    for shape in exhaustive_shapes(max_n, min_n=2, min_blocks=1):
        if polynomials(shape)[:2] != brute_polynomials(shape):
            raise ArithmeticError(f"basis oracle differs at {shape}")
        checked += 1
    repeated = (1 + X)**2 * (2 + X)**3
    assert all_negative_roots(repeated) and distinct_roots(repeated, right=0) == 2
    assert not all_negative_roots(repeated * X)
    assert not all_negative_roots(repeated * (X**2 + 1))
    assert interlaces((1 + X)**2, (1 + X)**2 * (2 + X))
    assert not interlaces((1 + X)**3, (2 + X)**3)
    assert common_interlacer((5, 6, 1), (6, 5, 1))
    assert not common_interlacer((2, 3, 1), (12, 7, 1))
    print(f"Independent basis and flat-lattice oracle agrees on {checked} shapes", flush=True)


def rank_two_correction(r, s):
    coefficients = [0]
    for h in range(1, r // 2 + 1):
        kl = polynomials(((2 * h - 1, s),))[0]
        tau = kl[h - 1] if len(kl) >= h else 0
        coefficients.append(comb(r + s - 2, r - 2 * h) * tau)
    return fmpz_poly(coefficients)


def rank_two_operator(r, s):
    rising = fmpz_poly([1])
    base = fmpz_poly()
    for j in range(s):
        base += factorial(s - j) * comb(r + s, j) * rising
        if j + 1 < s:
            rising *= X + j
    return base, (2 * X + s - 1) * rising


def poisson(poly):
    """Poisson transform by conversion from falling factorials."""
    falling = fmpz_poly([1])
    basis = []
    for j in range(poly.degree() + 1):
        basis.append(falling)
        falling *= X - j
    transformed = [0] * len(basis)
    for j in reversed(range(len(basis))):
        transformed[j] = poly[j]
        poly -= transformed[j] * basis[j]
    return fmpz_poly(transformed)


def eval_operator(r, s, operator):
    coefficients = [
        fmpq(operator(i) * factorial(r), factorial(r - 2 * i) * factorial(i) * factorial(s + i))
        for i in range(r // 2 + 1)
    ]
    return fmpq_poly(coefficients)



def verify_rank_two(benchmark, P):
    # For the proof, verify the entire residue cone on a domain independent
    # of the first block size and of the rank-dependent coefficients.
    cone_checks = 0
    for s in range(1, P["cone_s"]):
        rising = fmpz_poly([1])
        for j in range(s):
            rising *= X + j
        a = poisson(rising)
        _, correction = rank_two_operator(3, s)
        b = poisson(correction)
        assert s * b == s * a + X * a.derivative(), s
        assert a.gcd(a.derivative()).degree() == 0, s
        assert interlaces(a // X, b // X, oriented=True), s
        assert (a // X).gcd(b // X).degree() == 0, s
        for j in range(s):
            basis = poisson(rising // (X + j))
            # j > 0 gives a common zero at the origin, all other
            # residues have strictly positive sign by the gcd check.
            assert interlaces(basis, b, oriented=True, allow_zero=True), (s, j)
            assert basis.gcd(b) == (X if j else 1), (s, j)
            cone_checks += 1

    identity_checks = 0
    for shape in exhaustive_shapes(P["rank2_n"]):
        if len(shape) != 2 or shape[0][0] != 2:
            continue
        (first_rank, first_nullity), (_, s) = shape
        r = rank(shape)
        block_size = first_rank + first_nullity
        tail_size = r - 2 + s
        flat_ranks = {occupancy: flat_rank for occupancy, flat_rank, _ in flats(shape)}
        paired_flats = {
            occupancy for occupancy in flat_ranks
            if occupancy[0] < block_size and (occupancy[0] + 1, occupancy[1]) in flat_ranks
        }
        assert paired_flats == {(0, j) for j in range(r - 1)}, shape
        for j in range(r - 1):
            for u, v in product(range(block_size), range(tail_size - j + 1)):
                actual = rank_at(shape, (1 + u, j + v)) - (j + 1)
                assert actual == min(r - j - 1, min(u, 1) + v), (shape, j, u, v)
            assert restriction(shape, (0, j)) == (((j, 0),) if j else ()), (shape, j)
        delta = rank_two_correction(r, s)
        uniform = gamma(((r, s),))
        previous_uniform = gamma(((r, s - 1),))
        difference = uniform - previous_uniform
        assert (r + s - 1) * delta == 2 * X * difference.derivative() + (s - 1) * difference, shape
        assert gamma(shape) - gamma(deletion(shape, 0)) == delta, shape
        assert gamma(shape) == uniform + first_nullity * delta, shape
        base, correction = rank_two_operator(r, s)
        weight = fmpq(comb(r + s - 1, s - 1), r + s - 1)
        assert eval_operator(r, s, base) == fmpq_poly(uniform), shape
        assert eval_operator(r, s, correction) * weight == fmpq_poly(delta), shape
        identity_checks += 1

    multiplier_checks = 0
    for r in range(3, P["mult2_r"]):
        for s in range(1, P["mult2_s"]):
            base, correction = rank_two_operator(r, s)
            f = eval_operator(r, s, fmpz_poly([1])).numer()
            assert all_negative_roots(f), (r, s)
            a, b = poisson(base), poisson(correction)
            assert interlaces(a, b, oriented=True, allow_zero=True), (r, s)
            for first_nullity in (1, 7, 100):
                operator = (r + s - 1) * base + first_nullity * comb(r + s - 1, s - 1) * correction
                transformed = poisson(operator)
                assert all_negative_roots(transformed), (r, s, first_nullity)
                jensen = fmpz_poly([comb(r // 2, i) * operator(i) for i in range(r // 2 + 1)])
                assert all_negative_roots(jensen), (r, s, first_nullity)
                assert all_negative_roots(eval_operator(r, s, operator).numer()), (r, s, first_nullity)
                multiplier_checks += 1

    print(f"Rank-two proof gates passed on {cone_checks} residue-cone comparisons, "
          f"{identity_checks} matroid shapes and {multiplier_checks} multiplier evaluations", flush=True)
    two_block_reductions = three_block_checks = 0
    for shape, z in benchmark:
            core = shape[:-1] if shape[-1][1] == 0 else shape
            if len(core) == 2 and core[0][0] == 1:
                simplified = ((1 + core[1][0], core[1][1]), *shape[len(core):])
                assert polynomials(simplified)[1] == z, (shape, simplified)
                two_block_reductions += 1
            if len(core) == 3 and core[0][0] == core[1][0] == 1:
                simplified = ((2, core[1][1]), core[2], *shape[len(core):])
                assert polynomials(simplified)[1] == z, (shape, simplified)
                three_block_checks += 1
    print(f"Parallel-class reduction agrees on {three_block_checks} three-block shapes", flush=True)
    print(f"Parallel-class reduction agrees on {two_block_reductions} two-block shapes", flush=True)


def verify_rank_three_all_tails(benchmark, P):
    """Exact gates for first rank three with arbitrary positive tail nullity."""
    def terms(r, s):
        base, c = rank_two_operator(r, s)
        p = c // (2 * X + s - 1)
        c1 = (2 * r + s - 2 - 2 * X) * c
        c2 = p * (-X**2 + (2 * r - 3) * X + (r - 2) * (s - 1))
        return base, c, c1, c2, p

    def tau(h, s):
        return comb(2 * h + s - 1, h - 1) * comb(h + s - 2, s - 1) // h

    kl_checks = 0
    for h in range(2, 13):
        for s in range(1, 9):
            weight = h * comb(h + s - 3, s - 1)
            if s > 1:
                weight += (h - 2) * comb(h + s - 3, s - 2)
            even_kl = weight * comb(2 * h + s - 2, h - 2) // h
            increment = (2 * h + s - 3) * tau(h - 1, s) - even_kl
            assert polynomials(((2 * h - 1, s),))[0][h - 1] == tau(h, s), (h, s)
            assert polynomials(((2 * h - 2, s),))[0][h - 2] == even_kl, (h, s)
            assert ((2 * h + s - 1) * (2 * h + s - 2) * increment
                    == (h - 1) * (3 * h + 2 * s - 2) * tau(h, s)), (h, s)
            for b in (1, 2, 8):
                actual = polynomials(((2, b), (2 * h - 3, s)))[0][h - 1]
                assert actual == tau(h, s) + b * increment, (h, s, b)
                kl_checks += 1

    identities = 0
    for n in range(6, P["rank3_n"]):
        for r in range(4, n - 1):
            for s in range(1, n - r):
                b = n - r - s
                shape = ((3, b), (r - 3, s))
                flat_counts = {occupancy for occupancy, _, _ in flats(shape)}
                paired_flats = {(u, v) for u, v in flat_counts if (u + 1, v) in flat_counts}
                assert paired_flats == {(u, v) for u in (0, 1) for v in range(r - 1 - u)}, shape
                for u, v in paired_flats:
                    residual_rank = r - u - v - 1
                    assert restriction(shape, (u, v)) == (((u + v, 0),) if u + v else ()), shape
                    for w, j in product(range(3 + b - u), range(r - 2 + s - v)):
                        actual = rank_at(shape, (u + 1 + w, v + j)) - (u + 1 + v)
                        assert actual == min(residual_rank, min(w, 2 - u) + j), (shape, u, v, w, j)
                base, _, c1, c2, _ = terms(r, s)
                scale = (r + s - 1) * (r + s - 2)
                coefficient = comb(r + s - 1, s - 1)
                correction = scale * (gamma(shape) - gamma(deletion(shape, 0)))
                assert eval_operator(r, s, coefficient * (c1 + b * c2)) == fmpq_poly(correction), shape
                operator = scale * base + coefficient * (b * c1 + comb(b + 1, 2) * c2)
                assert eval_operator(r, s, operator) == fmpq_poly(scale * gamma(shape)), shape
                assert gamma(shape) == motzkin_gamma(shape), shape
                identities += 1

    residue_checks = 0
    for s in range(1, 25):
        for r in (4, 7, 25):
            _, c, c1, c2, p = terms(r, s)
            a, b = poisson(p * (X + s - 1)), poisson(c)
            assert 4 * c2 == (-2 * X + 4 * r + s - 7) * c - (s*s - 1) * p, (r, s)
            modulus = fmpq_poly(b // X)
            assert not fmpq_poly(X * b.derivative() - (2 * X - s - 1) * a) % modulus, (r, s)
            assert not fmpq_poly(poisson(c1) + 2 * X * b.derivative()) % modulus, (r, s)
            assert not fmpq_poly(poisson(c2) + X * a) % modulus, (r, s)
            assert c1[0] == c2[0] == 0 and c1.leading_coefficient() == -4 and c2.leading_coefficient() == -1
            residue_checks += 1

    factors = 0
    for r in range(4, P["mult3_r"]):
        degree = r // 2
        for s in range(1, P["mult3_s"]):
            base, _, c1, c2, _ = terms(r, s)
            scale = (r + s - 1) * (r + s - 2)
            coefficient = comb(r + s - 1, s - 1)
            for b in (1, 7, 100):
                operator = scale * base + coefficient * (b * c1 + comb(b + 1, 2) * c2)
                transformed = poisson(operator)
                assert distinct_roots(transformed, right=0) == s, (r, s, b)
                assert distinct_roots(transformed, left=0) == 1, (r, s, b)
                jensen = fmpz_poly([comb(degree, i) * operator(i) for i in range(degree + 1)])
                assert all(c > 0 for c in jensen) and all_negative_roots(jensen), (r, s, b)
                assert all_negative_roots(eval_operator(r, s, operator).numer()), (r, s, b)
                factors += 1

    reductions = 0
    for shape, z in benchmark:
            core = shape[:-1] if shape[-1][1] == 0 else shape
            if len(core) == 3 and core[0][0] == 1 and core[1][0] == 2:
                reduced = ((3, core[1][1]), core[2], *shape[len(core):])
                assert polynomials(reduced)[1] == z, (shape, reduced)
                reductions += 1
    print(f"Rank-three general gates passed on {kl_checks} KL comparisons, {identities} matroid identities, "
          f"{residue_checks} residue identities, {factors} multiplier evaluations and {reductions} parallel reductions", flush=True)


def motzkin_row_lengths(shape):
    board = []
    remaining = sum(s for _, s in shape)
    for r, s in shape:
        board.extend([remaining - 1] * r)
        remaining -= s
    return (*board[1:], 0)


def motzkin_states(shape, column_weights=None):
    """Yield the row DP for Alexandersson's Motzkin formula.

    A state is (height, most recent rook column). Zero is the sentinel
    for a path with no rooks. The polynomial variable counts down-steps.
    """
    states = {(0, 0): fmpz_poly([1])}
    for step, row_length in enumerate(motzkin_row_lengths(shape), 1):
        next_states = {}
        for (height, column), poly in states.items():
            for new_height in range(max(0, height - 1), min(step, height + 1) + 1):
                value = X * poly if new_height < height else poly
                key = new_height, column
                next_states[key] = next_states.get(key, 0) + value
                if new_height:
                    limit = min(row_length, column - 1) if column else row_length
                    for rook in range(1, limit + 1):
                        key = new_height, rook
                        weighted = value if column_weights is None else column_weights[rook - 1] * value
                        next_states[key] = next_states.get(key, 0) + weighted
        states = {key: p for key, p in next_states.items() if p}
        yield states


def motzkin_gamma(shape, column_weights=None):
    if not rank(shape):
        return fmpz_poly([1])
    for states in motzkin_states(shape, column_weights):
        pass
    return sum((p for (h, _), p in states.items() if h == 0), fmpz_poly())


def benchmark_shapes(max_n, with_random):
    """Benchmark shapes as (shape, Z): every shape with >= 2 blocks and n <= max_n, optionally the
    400 seeded random shapes with 14 <= n <= 24 (some with two trailing coloops)."""
    shapes = list(exhaustive_shapes(max_n))
    if with_random:
        shapes += list(sample_shapes())
    return [(shape, polynomials(shape)[1]) for shape in shapes]


DEFAULT = dict(self_n=8, cone_s=25, rank2_n=14, mult2_r=33, mult2_s=13, rank3_n=17, mult3_r=31, mult3_s=13,
               bench_n=11, bench_random=False)
FULL = dict(self_n=9, cone_s=25, rank2_n=16, mult2_r=41, mult2_s=17, rank3_n=19, mult3_r=31, mult3_s=13,
            bench_n=13, bench_random=True)


def main():
    parser = argparse.ArgumentParser(description="Machine checks for the two-block rank-two/three theorems.")
    parser.add_argument("--full", action="store_true", help="run the referee-audited ranges")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Verification requires Python assertions. Run without -O.")
    P = FULL if args.full else DEFAULT
    start = time.time()
    self_check(P["self_n"])
    benchmark = benchmark_shapes(P["bench_n"], P["bench_random"])
    print(f"Benchmark: {len(benchmark)} shapes (exhaustive n <= {P['bench_n']}"
          f"{', plus 400 seeded random shapes' if P['bench_random'] else ''})", flush=True)
    verify_rank_two(benchmark, P)
    verify_rank_three_all_tails(benchmark, P)
    mode = "full" if args.full else "default"
    print(f"ALL CHECKS PASSED ({mode} mode)  [{time.time() - start:.0f}s total]", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
