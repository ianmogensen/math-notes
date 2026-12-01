"""Machine checks for proofs/03-residue-families.md (Theorems A-E and the common interlacer).

Requires Python >= 3.10 and python-flint >= 0.7 (pip install python-flint). No other third-party imports.

Shapes are tuples ((a_1, c_1), ..., (a_k, c_k)) of (rank increment, nullity increment) per block.
Polynomial coefficients are low degree first. G_r = circuit_gamma(r); H_{r,e} = column_monomial(r, e).

Usage:
    python verify_residue_families.py          # fast default run
    python verify_residue_families.py --full   # exhaustive certificates: height <= 14, r <= 799
Exit code 0 iff every check passes.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations, product
from math import comb, factorial, prod
import sys
import time

from flint import fmpq, fmpq_poly, fmpz_mpoly_ctx, fmpz_poly


X = fmpz_poly([0, 1])
ONE = fmpz_poly([1])


def size(shape):
    return sum(a + c for a, c in shape)


def rank(shape):
    return sum(a for a, _ in shape)



def compositions(total, parts):
    for cuts in combinations(range(1, total), parts - 1):
        edges = (0, *cuts, total)
        yield tuple(right - left for left, right in zip(edges, edges[1:]))


def exhaustive_shapes(max_n, min_blocks=2):
    for n in range(2 * min_blocks, max_n + 1):
        for r in range(min_blocks, n - min_blocks + 1):
            shapes = []
            for k in range(min_blocks, min(r, n - r) + 1):
                shapes.extend(
                    tuple(zip(a, c))
                    for a in compositions(r, k)
                    for c in compositions(n - r, k)
                )
            yield from sorted(shapes)


def canonical_shape(block_sizes, capacities):
    """Canonicalize prefix-cap data as (cyclic blocks, trailing coloops)."""
    effective = tuple(reversed(tuple(accumulate(reversed(capacities), min))))
    blocks = []
    previous = 0
    pending_rank = pending_nullity = 0
    for width, capacity in zip(block_sizes, effective):
        jump = capacity - previous
        nullity = width - jump
        assert 0 <= jump <= width
        if jump and pending_nullity:
            if pending_rank:
                blocks.append((pending_rank, pending_nullity))
            pending_rank = pending_nullity = 0
        pending_rank += jump
        pending_nullity += nullity
        previous = capacity
    if pending_nullity:
        if pending_rank:
            blocks.append((pending_rank, pending_nullity))
        pending_rank = 0
    return tuple(blocks), pending_rank


def flat_counts(shape, prefix):
    """Yield suffix count vectors of flats with this full cyclic prefix."""
    suffix = shape[prefix:]

    def visit(i, slack, counts):
        if i == len(suffix):
            yield counts
            return
        a, c = suffix[i]
        for count in range(min(a + c, slack + a - 1) + 1):
            yield from visit(i + 1, slack + a - count, (*counts, count))

    yield from visit(0, 0, ())


def contracted_shape(suffix, counts):
    sizes = [a + c - f for (a, c), f in zip(suffix, counts)]
    caps = list(accumulate(a - f for (a, _), f in zip(suffix, counts)))
    return canonical_shape(sizes, caps)


@lru_cache(maxsize=None)
def flat_polynomials(shape):
    """Return (P, Z) from flat symmetry classes and the KL degree bound."""
    if not shape:
        return ONE, ONE
    r = rank(shape)
    partial = [0] * (r + 1)
    for p in range(len(shape) + 1):
        prefix_rank = rank(shape[:p])
        suffix = shape[p:]
        for counts in flat_counts(shape, p):
            flat_rank = prefix_rank + sum(counts)
            if flat_rank == 0:
                continue
            multiplicity = prod(comb(a + c, f) for (a, c), f in zip(suffix, counts))
            contracted, _ = contracted_shape(suffix, counts)
            p_contracted, _ = flat_polynomials(contracted)
            for degree, coefficient in enumerate(p_contracted):
                partial[flat_rank + degree] += multiplicity * int(coefficient)
    low = [partial[r - i] - partial[i] for i in range((r + 1) // 2)]
    z = fmpz_poly(partial) + fmpz_poly(low)
    assert list(z) == list(reversed(list(z)))
    return fmpz_poly(low), z


def board(shape):
    widths = []
    remaining_nullity = sum(c for _, c in shape)
    for a, c in shape:
        widths.extend([remaining_nullity - 1] * a)
        remaining_nullity -= c
    return tuple(widths[1:])


@lru_cache(maxsize=None)
def motzkin_rows(widths):
    """Gamma via the Motzkin path and non-nesting rook placement formula."""
    r = len(widths) + 1
    max_width = max(widths, default=0)
    states = {(0, max_width + 1): ONE}
    for j, width in enumerate((*widths, 0), start=1):
        next_states = {}
        for (height, last_column), poly in states.items():
            for move, weight in ((-1, ONE), (0, ONE), (1, X)):
                new_height = height + move
                if not 0 <= new_height <= r - j:
                    continue
                weighted = weight * poly
                key = new_height, last_column
                next_states[key] = next_states.get(key, 0) + weighted
        for height in range(1, min(j, r - j) + 1):
            running = next_states.get((height, max_width + 1), 0)
            for column in range(max_width, 0, -1):
                key = height, column
                previous = next_states.get(key, 0)
                if running and column <= width:
                    next_states[key] = previous + running
                running = running + previous
        states = next_states
    return sum(states.values(), fmpz_poly())


def gamma(shape):
    return motzkin_rows(board(shape)) if shape else ONE


@lru_cache(maxsize=32768)
def column_monomial(r, cutoffs):
    """Coefficient of a fixed column-set monomial in the weighted gamma."""
    states = {(0, 0): ONE}
    for j in range(1, r + 1):
        next_states = {}
        for (height, placed), poly in states.items():
            for move, weight in ((-1, ONE), (0, ONE), (1, X)):
                new_height = height + move
                if not 0 <= new_height <= r - j:
                    continue
                weighted = poly * weight
                key = new_height, placed
                next_states[key] = next_states.get(key, 0) + weighted
                if new_height and placed < len(cutoffs) and j <= cutoffs[placed]:
                    key = new_height, placed + 1
                    next_states[key] = next_states.get(key, 0) + weighted
        states = next_states
    return states.get((0, len(cutoffs)), fmpz_poly())


@lru_cache(maxsize=None)
def circuit_gamma(r):
    return fmpz_poly([comb(r, 2*h) * (comb(2*h, h) // (h + 1))
                     for h in range(r // 2 + 1)])


def to_z(g, r):
    return sum((coefficient * X**i * (1 + X)**(r - 2*i)
                for i, coefficient in enumerate(g)), fmpz_poly())


def signed_remainder(p, q):
    """A positive rescaling of -(p mod q) preserves all Sturm endpoint signs."""
    remainder = -(p % q)
    if not remainder:
        return remainder
    numerator = remainder.numer()
    return fmpq_poly(numerator // numerator.content())


def sturm_variations(poly, at):
    """Signs of a rational Sturm sequence at -infinity, zero, or +infinity."""
    p = fmpq_poly(poly)
    q = p.derivative()
    signs = []
    while p:
        if at == 0:
            value = p[0]
        else:
            value = p.leading_coefficient() * (at ** p.degree())
        if value:
            signs.append(value > 0)
        if not q:
            break
        p, q = q, signed_remainder(p, q)
    return sum(a != b for a, b in zip(signs, signs[1:]))


def root_count(poly, lo=-1, hi=1):
    """Count distinct real roots. Endpoints -1, 0, 1 encode -inf, 0, +inf."""
    if poly.degree() <= 0:
        return 0
    square_free = poly // poly.gcd(poly.derivative())
    return sturm_variations(square_free, lo) - sturm_variations(square_free, hi)


def negative_real_rooted(poly):
    if not poly or not poly[0]:
        return False
    square_free = poly // poly.gcd(poly.derivative())
    return root_count(square_free, hi=0) == square_free.degree()


def interlaces(f, g):
    """Undirected weak interlacing, including equal degrees and common roots."""
    if not f or not g or abs(f.degree() - g.degree()) > 1:
        return False
    if not negative_real_rooted(f) or not negative_real_rooted(g):
        # This predicate is also used on x-multiples and signed test polynomials.
        if any(root_count(p) != (p // p.gcd(p.derivative())).degree() for p in (f, g)):
            return False
    common = f.gcd(g)
    a, b = f // common, g // common
    if any(p.gcd(p.derivative()).degree() > 0 for p in (a, b)):
        return False
    wronskian = a.derivative() * b - a * b.derivative()
    if not wronskian:
        return True
    return all(multiplicity % 2 == 0 or root_count(factor) == 0
               for factor, multiplicity in wronskian.factor_squarefree()[1])


def nonnegative_residues(f, g):
    """Sturm check of f(alpha)/g'(alpha) >= 0 for simple real-rooted g."""
    assert f.degree() < g.degree()
    p, q = fmpq_poly(g), fmpq_poly(f)
    signs_at_minus = []
    signs_at_plus = []
    while p:
        positive = p.leading_coefficient() > 0
        signs_at_plus.append(positive)
        signs_at_minus.append(positive ^ bool(p.degree() % 2))
        if not q:
            break
        p, q = q, signed_remainder(p, q)
    minus = sum(a != b for a, b in zip(signs_at_minus, signs_at_minus[1:]))
    plus = sum(a != b for a, b in zip(signs_at_plus, signs_at_plus[1:]))
    return minus - plus == g.degree() - p.degree()


def normalized_cutoffs(cutoffs):
    effective = [cutoffs[-1]]
    for bound in reversed(cutoffs[:-1]):
        effective.append(min(bound, effective[-1] - 1))
    return tuple(reversed(effective)) if effective[-1] > 0 else ()


def cutoff_vectors(height):
    """The distinct strictly increasing cutoff bounds ending at height."""
    for q in range(height):
        for prefix in combinations(range(1, height), q):
            yield (*prefix, height)


@lru_cache(maxsize=None)
def cut_masks(height):
    slots = ((),)
    for j in range(1, height + 1):
        slots += tuple((*cuts, j) for cuts in slots)
    return slots


def covering_polynomials(forced_zero, height):
    """Transform enumerators for all cuts being zero to all being positive."""
    coverage = list(forced_zero)
    for j in range(height):
        bit = 1 << j
        for mask in range(len(coverage)):
            if mask & bit:
                coverage[mask] = coverage[mask ^ bit] - coverage[mask]
    return coverage


def sum_within_cutoffs(coverage, height):
    """Sum over row tuples componentwise below each increasing cutoff tuple."""
    sums = list(coverage)
    groups = [[] for _ in range(height + 1)]
    for mask, cuts in enumerate(cut_masks(height)):
        groups[len(cuts)].append((mask, cuts))
    for length, group in enumerate(groups):
        for index in range(length - 1, -1, -1):
            for mask, cuts in group:
                previous = cuts[index - 1] if index else 0
                if cuts[index] > previous + 1:
                    neighbor = mask - (1 << (cuts[index] - 2))
                    sums[mask] += sums[neighbor]
    return sums


def cutoff_mask(cutoffs):
    return sum(1 << (j - 1) for j in cutoffs)


def board_cutoff_types(widths):
    column_heights = Counter(sum(w >= c for w in widths)
                             for c in range(max(widths, default=0), 0, -1))
    groups = sorted(column_heights.items())
    for picks in product(*(range(min(height, count) + 1) for height, count in groups)):
        if not any(picks):
            continue
        cutoffs = tuple(height for (height, _), pick in zip(groups, picks) for _ in range(pick))
        weight = prod(comb(count, pick) for (_, count), pick in zip(groups, picks))
        yield cutoffs, weight


def shortened_circuit_numerators(height, first_rank):
    """Common-denominator numerators of G_(r-j)/(D G_r) at roots of G_r."""
    ctx = fmpz_mpoly_ctx.get(("R", "y"), "lex")
    R, y = ctx.gens()
    r = R + first_rank
    d = 1 + 4*y
    u = (4*r - 2)*y - 1
    v = -r*(r - 1)*y
    a, b = [ctx.constant(0), ctx.constant(0)], [ctx.constant(0), ctx.constant(1)]
    for m in range(1, height):
        a.append(d*y*a[m].derivative(1) - (m - 1)*4*y*a[m] + v*b[m])
        b.append(d*a[m] + d*y*b[m].derivative(1) - (m - 1)*4*y*b[m] + u*b[m])

    falling = [ctx.constant(1)]
    tails = [ctx.constant(0)]
    for j in range(1, height + 1):
        falling = [(r - j + 1)*p - 2*q for p, q in
                   zip((*falling, ctx.constant(0)), (ctx.constant(0), *falling))]
        tails.append(d**(height - j) * prod(r - i for i in range(j, height))
                     * sum(falling[m]*b[m]*d**(j - m) for m in range(1, j + 1)))

    segments = [sum(c*(-y)**i for i, c in enumerate(circuit_gamma(j)))
                for j in range(height + 1)]
    return ctx, r, y, tails, segments


def cutoff_numerators(height, first_rank):
    """Numerators of H/(D G_r) at roots of G_r, with r=first_rank+R and y=-x."""
    ctx, _, _, tails, segments = shortened_circuit_numerators(height, first_rank)
    split_at = [ctx.constant(0)]
    for cuts in cut_masks(height)[1:]:
        result = tails[cuts[-1]]
        for left, right in zip((0, *cuts), cuts):
            result *= segments[right - left]
        split_at.append(result)
    sums = sum_within_cutoffs(covering_polynomials(split_at, height), height)
    for cutoffs in cutoff_vectors(height):
        yield cutoffs, sums[cutoff_mask(cutoffs)]


def positive_on_positive_axis(poly):
    if not poly:
        return False
    while not poly[0]:
        poly = poly // X
    return poly[0] > 0 and root_count(poly, lo=0) == 0


def rank_coefficients(numerator):
    """Return coefficients of R as univariate FLINT polynomials in y."""
    terms = numerator.to_dict()
    rank_degree = max((i for i, _ in terms), default=0)
    y_degree = max((j for _, j in terms), default=0)
    values = [[0] * (y_degree + 1) for _ in range(rank_degree + 1)]
    for (i, j), coefficient in terms.items():
        values[i][j] = coefficient
    return tuple(fmpz_poly(row) for row in values)


def specialize_in_x(powers, rank_offset):
    specialized = fmpz_poly()
    for coefficient in powers:
        specialized = specialized * rank_offset + coefficient
    return specialized


def positive_rank_expansion(numerator, label):
    powers = rank_coefficients(numerator)
    for i, poly in enumerate(powers):
        if poly and not positive_on_positive_axis(poly):
            raise ValueError((label, i, poly))
    assert powers[0], label
    return tuple(poly(-X) for poly in reversed(powers))


def verify_circuit_identities(r, max_height):
    g = circuit_gamma(r)
    assert g == motzkin_rows((0,) * (r - 1)), r
    dg = X*g.derivative()
    assert not ((1 - 4*X)*X*dg.derivative() + (1 + (4*r-2)*X)*dg - r*(r-1)*X*g), r
    tail, multiplier = g, 1
    for j in range(1, min(r, max_height + 1)):
        tail = (r - j + 1)*tail - 2*X*tail.derivative()
        multiplier *= r - j + 1
        assert tail == multiplier*circuit_gamma(r-j), (r, j)


@lru_cache(maxsize=128)
def polynomials_by_cutoff(r, height):
    """Compute H for all cutoff tuples using zero-cut products and inclusion–exclusion."""
    split_at = []
    for cuts in cut_masks(height):
        ends = (*cuts, r)
        split_at.append(prod(circuit_gamma(b-a) for a, b in zip((0, *cuts), ends)))
    return sum_within_cutoffs(covering_polynomials(split_at, height), height)


@lru_cache(maxsize=None)
def verify_one_column_identities(r):
    g = circuit_gamma(r)
    d = 1 - 4*X
    assert negative_real_rooted(g) and g.gcd(g.derivative()).degree() == 0
    for rank_m in (r, r+1):
        assert ((rank_m+3)*circuit_gamma(rank_m+1)
                == (2*rank_m+3)*circuit_gamma(rank_m)
                - rank_m*d*circuit_gamma(rank_m-1)), rank_m
    prefixes = tuple(accumulate((g-circuit_gamma(j)*circuit_gamma(r-j)
                                 for j in range(1, r)), initial=fmpz_poly()))
    assert X*prefixes[-1] == (r+1)*X*g-circuit_gamma(r+2)+circuit_gamma(r+1), r
    return g, d, prefixes


def verify_cutoff_certificate(max_height, ranks, min_height=1):
    """Verify positivity symbolically in rank, then check the reduction on exact DPs."""
    for height in range(min_height, max_height + 1):
        first_rank = 2*height + 1
        checked_ranks = sorted(set(range(height + 1, first_rank)) | {r for r in ranks if r > height})
        references = {r: circuit_gamma(r) for r in checked_ranks}
        for r, g in references.items():
            verify_circuit_identities(r, height)
            assert negative_real_rooted(g) and g.gcd(g.derivative()).degree() == 0
        coverage = {r: polynomials_by_cutoff(r, height) for r in checked_ranks}
        verified_ranks = {
            r: (g, prod(r - i for i in range(height)) * (1 - 4*X)**(height - 1),
                X*g.derivative())
            for r, g in references.items()
        }
        count = 0
        for cutoffs, numerator in cutoff_numerators(height, first_rank):
            powers = positive_rank_expansion(numerator, (height, cutoffs))
            mask = cutoff_mask(cutoffs)
            for r, (g, denom, dg) in verified_ranks.items():
                h = coverage[r][mask]
                if len(cutoffs) in (1, height):
                    assert h == column_monomial(r, cutoffs), (r, cutoffs, h)
                residue = specialize_in_x(powers, r - first_rank) * dg
                assert not (denom*h - residue) % g, (r, cutoffs, h, g)
                assert not h[0] and h.degree() == g.degree() and h.leading_coefficient() > 0
                assert nonnegative_residues(h // X, g), (r, cutoffs, h, g)
            count += 1
        print(f"Height {height}: {count} cutoff vectors certified for every rank r >= {height + 1}.", flush=True)


def spectral_prefixes(r):
    """A_h at the roots of the normalized Gegenbauer polynomial, as a polynomial in z."""
    z = fmpq_poly([0, 1])
    p = [2*fmpq_poly.legendre_p(j+1).derivative()/((j+1)*(j+2)) for j in range(r+1)]
    back, prev = fmpq_poly([1]), fmpq_poly()
    prefix = raw = fmpq_poly()
    for j in range(1,(r-1)//2+1):
        assert not (back*p[r-1]-p[r-j]) % p[r]
        prefix += p[j]*back
        raw += p[j]*p[r-j]
        assert not (prefix*p[r-1]-raw) % p[r]
        yield j, prefix
        m = r-j
        prev, back = back, ((2*m+3)*z*back-(m+3)*prev)/m


def fejer_data(poly, h):
    z = fmpq_poly([0, 1])
    u = [fmpq_poly([1]),2*z]
    for _ in range(2,2*h):
        u.append(2*z*u[-1]-u[-2])
    c = [fmpq(0)]*(h+2)
    rem = poly
    for k in range(h,0,-1):
        basis = u[2*k-1]
        c[k-1] = rem[2*k-1]/basis[2*k-1]
        rem -= c[k-1]*basis
    assert not rem
    differences = [c[k]-2*c[k+1]+c[k+2] for k in range(h)]
    return differences, 2*c[0]-c[1]


def laurent_prefix_certificates(r, forced=False):
    """Use v=w^2 and shift each Laurent polynomial to lowest exponent zero."""
    v = fmpq_poly([0,1])
    p0, p1 = fmpq_poly([1]), (1+v)/2
    back, previous = p0, fmpq_poly()
    prefix = fmpq_poly()
    for h in range(1,(r-1)//2+1):
        m = r-h
        next_back = ((2*m+3)*(1+v)*back-2*(m+3)*v*previous)/(2*m)
        term = p0*next_back if forced else p1*back
        prefix = v*prefix + term
        integer = prefix.numer()
        denom = prefix.denom()
        c = [integer[h+k-1]-integer[h+k] for k in range(1,h+1)] + [0,0]
        ds = [c[k]-2*c[k+1]+c[k+2] for k in range(h)]
        yield h, ds, 2*c[0]-c[1], denom
        p0, p1 = p1, ((2*h+3)*(1+v)*p1-2*h*v*p0)/(2*(h+3))
        previous, back = back, next_back


def check_short_rank_bridge(height, forced=False):
    """Newton certificates in R=r-2h-1 for each h up to height."""
    rows = [[] for _ in range(height+1)]
    for r in range(3,3*height+4):
        for h, ds, mass, denom in laurent_prefix_certificates(r,forced):
            if h>height:
                break
            if r>3*h+2:
                continue
            scale = 2**(3*h)*factorial(h+2)*prod(range(r-h+(0 if forced else 1),r))
            assert scale % denom == 0
            scale //= denom
            slack = 4*denom-mass if forced else 4*r*(r+1)*denom-(r+3)*(r+4)*mass
            rows[h].append([scale*u for u in [*ds,slack]])
    for h in range(1,height+1):
        for i, values in enumerate(zip(*rows[h])):
            degree = h if forced else (h+1 if i==h else h-1)
            assert len(values)==h+2
            # After convolution coefficient j is (h+1)!^2 / j! times
            # the j-th forward difference of these specialized values.
            weights = [factorial(h+1)//factorial(j) for j in range(h+2)]
            forward = fmpz_poly([b*a for a,b in zip(weights,values)]) * fmpz_poly(
                [(-1)**j*w for j,w in enumerate(weights)])
            assert all(forward[j]==0 for j in range(degree+1,h+2))
            if forward[0]<=0 or any(forward[j]<0 for j in range(1,degree+1)):
                order = next(j for j in range(degree+1) if forward[j]<0 or (not j and not forward[j]))
                msg=f"With forced={forced}, h={h}, coordinate {i+1} (slack is h+1), Newton order {order} fails."
                raise AssertionError(msg)
    print(f"All-rank Newton certificates through shorter height {height} passed.",flush=True)


def nonnegative_coefficients(poly):
    return all(c >= 0 for c in poly.coeffs())


def check_uniform_estimates():
    """Rational margins for the angular cover (Theorem B); exact recurrence and identity checks."""
    q=fmpq
    t=fmpq_poly([0,1])
    # monotonicity of nu_m^2 (m+1/2) and nu_m^2 (m+1/4): differences of the two cubics have nonnegative coefficients
    assert nonnegative_coefficients((t+1)**2*(t+q(1,2))-(t+q(1,2))**2*(t+q(3,2)))
    assert nonnegative_coefficients((t+q(1,2))**2*(t+q(5,4))-(t+1)**2*(t+q(1,4)))
    r=t+800
    assert nonnegative_coefficients(4*r*(r+1)-q(397,100)*(r+3)*(r+4))      # C_r > 3.97 for r >= 800
    v=q(comb(100,50),4**50)
    assert v*v*(50+q(1,2))<q(8,25) and v*v*(50+q(1,4))>q(563,1000)**2
    assert (2*q(563,1000))**2*2>((q(158,100)*(1+q(2,800))*(1+q(3,1600)))**2)*(1+q(1,1600))
    assert (q(397,100)*q(158,100))**2*(1-3/(4*q(62,5)**2))>q(624,100)**2
    assert (q(397,100)*q(158,100))**2*(1-3/(4*q(31,5)**2))>36
    def Qproduct(x,y):
        return (1-3/(4*x*x))*(1-3/(4*y*y))
    assert Qproduct(q(31,10),q(31,5))*q(211,200)**2>1
    assert (4*q(64,25)*q(211,200))**2 < (q(624,100)*q(99,100))**2*q(31,10)
    assert min(Qproduct(q(31,20),q(62,15)),Qproduct(q(31,15),q(31,10)))*q(31,25)**2>1
    assert (q(64,25)*q(31,25)*8)**2<3*(6*q(99,100))**2*q(31,5)
    assert Qproduct(q(14),q(14))*q(101,100)**2>1
    assert (4*q(64,25)*q(101,100))**2<(6*q(1,2))**2*14
    assert q(25,4)/(1+q(3,1600))*(1-q(49,6*800**2))>q(31,5)
    assert q(21,20)/(6*q(9,10))*((q(85,100)+q(5,8))*q(256,25)
           +(2+q(4,100))*q(29,4)*q(5,4))<7
    assert q(64,25)**2*8<q(29,4)**2
    assert q(31,10)*(1+q(1,100))/q(999,1000)<q(314,100)
    assert q(154,100)/q(99,100)*(2+q(31,10)/19)<q(397,100)
    assert q(3,8)*q(101,100)/9<q(1,20)
    assert 1-q(99,100)**2>q(14,101)**2
    assert q(22,21)<q(21,20)
    assert (q(3,2)+q(2,800))/2+q(4,100)+q(1,2500)<q(85,100)
    assert 1-q(31,1000)**2>q(999,1000)**2 and q(154,100)**2>q(4,3)**3
    assert q(154,100)/q(99,100)*(2+q(31,10)**2*(1+q(1,100))/142)<q(33,10)
    # Convexity/antiderivative facts for (t(1-t))^(-3/2), reduced to polynomial identities with g = t(1-t):
    #   d/dt [2(2t-1) g^(-1/2)] = g^(-3/2) (4g + (2t-1)^2)   and   4g + (2t-1)^2 = 1;
    #   (g^(-3/2))'' = g^(-7/2) ((15/4) g'^2 - (3/2) g g''),  g' = 1-2t, g'' = -2,  = g^(-7/2)(3g + (15/4)(1-2t)^2).
    g=t*(1-t)
    assert 4*g+(2*t-1)**2==1
    assert q(15,4)*g.derivative()**2-q(3,2)*g*g.derivative().derivative()==3*g+q(15,4)*(1-2*t)**2
    # Duhamel expansion F_j = U_j + sum eta_i F_(i-2) U_(j-i) for the normalized backward and forward families
    z=fmpq_poly([0,1])
    u=[fmpq_poly([1]),2*z]
    for j in range(2,121):
        u.append(2*z*u[-1]-u[-2])
    for r in (25,121,801):
        end=min((r-1)//2,110)
        bprev,back=fmpq_poly(),fmpq_poly([1])
        leading=q(1)
        bn=[back]
        pn=[back]
        for j in range(1,end+1):
            m=r-j
            bprev,back=back,((2*m+3)*z*back-(m+3)*bprev)/m
            leading*=q(2*m+3,2*m)
            bn.append(back/leading)
            p=2*fmpq_poly.legendre_p(j+1).derivative()/((j+1)*(j+2))
            pn.append(p*(2**j)/p.leading_coefficient())
            for array,defect in ((bn,lambda i:q(3,(2*(r-i)+3)*(2*(r-i)+5))),
                                 (pn,lambda i:q(3,(2*i-1)*(2*i+1)))):
                assert array[j]==u[j]+sum(defect(i)*array[i-2]*u[j-i] for i in range(2,j+1))
    # geometric sum identity behind the Chebyshev reduction (polynomial in w; all exponents >= 0 since k >= 1)
    w=fmpz_poly([0,1])
    for k in range(1,10):
        for m in range(k,15):
            lhs=(1+w**2)*sum(((-1)**j*w**(2*j) for j in range(k,m+1)),fmpz_poly())
            assert lhs==(-1)**k*w**(2*k)-(-1)**(m+1)*w**(2*m+2)
    # the Laurent computation of (c_k) agrees with a direct Chebyshev expansion of A_h
    for r in range(3,30):
        for (h,a),(j,ds,m,d) in zip(spectral_prefixes(r),laurent_prefix_certificates(r)):
            diff,mass=fejer_data(a,h)
            assert h==j and [q(v,d) for v in ds]==diff and q(m,d)==mass
    print("Theorem B: rational margins, Duhamel expansions and Chebyshev identities passed.",flush=True)


def check_shifted_estimates():
    """Rational margins for Theorem C (shifted constants) and the forced-prefix identities."""
    q=fmpq
    ratio=q(798,800)
    assert q(25,4)*ratio/(1+q(3,1600))*(1-q(49,6*800**2))>q(31,5)
    for bound,angle in ((q(624,100),q(62,5)),(q(6),q(31,5))):
        assert (4*q(158,100))**2*(1-3/(4*angle**2))*ratio**3>bound**2
    assert (q(1,2)+q(2,800))/2+q(4,100)+q(1,2500)<q(85,100)
    assert 2+q(5,201)<q(204,100)
    assert (1/(1-q(1,4)-q(2,800)))**3<q(156,100)**2
    assert q(3,8)*(1+q(1,200))*(q(1,4)+q(1,800))**2/(1-q(1,4)-q(1,800))**2<q(1,20)
    assert q(31,10)*(1+q(1,200))<q(3116,1000)
    assert q(156,100)/q(99,100)*(2+q(3116,1000)/19)<4
    z=fmpq_poly([0,1])
    for r in range(3,35):
        p=[2*fmpq_poly.legendre_p(i+1).derivative()/((i+1)*(i+2)) for i in range(r+1)]
        prev,back=fmpq_poly(),fmpq_poly([1])
        prefix=raw=fmpq_poly()
        for m,ds,mass,denom in laurent_prefix_certificates(r,True):
            j=r-m
            prev,back=back,((2*j+3)*z*back-(j+3)*prev)/j
            prefix+=p[m-1]*back
            raw+=p[m-1]*p[r-m-1]
            assert not (prefix*p[r-1]-raw)%p[r]
            diffs,M=fejer_data(prefix,m)
            assert [q(v,denom) for v in ds]==diffs and q(mass,denom)==M
    print("Theorem C: shifted rational margins and forced-prefix identities passed.",flush=True)


def verify_uniform(forced, max_rank, bridge):
    """Theorem B (forced=False) or Theorem C (forced=True): finite loop r < max_rank and Newton bridge."""
    check_short_rank_bridge(bridge,forced)
    count=0
    for r in range(3,max_rank):
        for h,ds,m,d in laurent_prefix_certificates(r,forced):
            assert min(ds)>0 and (m<4*d if forced else m*(r+3)*(r+4)<4*r*(r+1)*d),(r,h)
            count+=1
    label="C (consecutive)" if forced else "B (single column)"
    print(f"Theorem {label}: {count} shorter prefixes through rank {max_rank-1} passed.",flush=True)
    return count


def verify_endpoint_pair(max_rank, dp_rank):
    """Theorem E: closed formula mod G_r, exact residues, Taylor coefficients and the cubic bound."""
    q=fmpq
    for r in range(3,max_rank+1):
        g=circuit_gamma(r)
        prev=circuit_gamma(r-1)
        H=(r-2)*(g-prev)-sum((circuit_gamma(k)-circuit_gamma(k-1))*circuit_gamma(r-k)
                              for k in range(2,r))
        assert not ((r+3)*(r+4)*X*(H+(r-1)*prev)+3*r*(1-4*X)*prev)%g
        if r<=dp_rank:
            assert H==column_monomial(r,(1,r-1))
        assert nonnegative_residues(H//X,g) and H.gcd(g).degree()==0
    z=fmpq_poly([0,1])
    for r in range(3,65):
        coeff=(2*fmpq_poly.legendre_p(r+1).derivative()/((r+1)*(r+2)))(1-2*z)
        for j in range(r):
            assert coeff[j+1]*(j+1)*(j+2)==-(r*(r+3)-j*(j+3))*coeff[j]
    # f(t) = 1 - t/2 + (99/1200) t^2 - t^3/144: f(3.1) > 0, f' has negative discriminant and leading coefficient
    f=fmpq_poly([1,q(-1,2),q(99,1200),q(-1,144)])
    df=f.derivative()
    assert f(q(31,10))>0 and df[1]**2-4*df[2]*df[0]<0 and df[2]<0
    assert q(12,19*20)<1-q(98,100)**2 and 6/(1+q(98,100))<q(31,10)
    print(f"Theorem E: (1, r-1) residues and identities passed for 3 <= r <= {max_rank}.",flush=True)


def verify_omissions(max_rank, dp_rank, ratio_rank):
    """Theorem D: J_k residues, the ratio identity, and the constants K."""
    q=fmpq
    I=lambda n: ONE if n==1 else X*circuit_gamma(n-2)
    z=fmpq_poly([0,1])
    cheb=[fmpq_poly([1]),2*z]
    for j in range(2,100):
        cheb.append(2*z*cheb[-1]-cheb[-2])
    for i in range(20):
        for j in range(20):
            assert cheb[i]*cheb[j]==sum(cheb[i+j-2*d] for d in range(min(i,j)+1))
    for n in range(2,60):
        for d in range(1,n//2+1):
            assert sum((n-j+1)*comb(j-2,2*d-2) for j in range(2*d,n+1))==comb(n,2*d)
    for L,K in ((q(65,128),q(9,2)),(q(18,128),q(27,20))):
        ratio=L/(1-L)
        assert (1/(1-L-q(1,128)))**3*(1+3*ratio**2/(8*(1-ratio**2/8)))**2<K*K
    assert 3*q(9,2)**2<64
    for j in range(16):
        v=q(comb(2*(j//2),j//2),4**(j//2)*(1+j//2))
        N=j+q(3,2)
        A=v if j%2==0 else v*j/N
        F=(j+4)*A*(1+q(106,100)/N) if j%2==0 else A*(N+2/N)
        bound=q(27,20)*q(21,20)/q(9,10)*F if j else q(27,20)*q(21,20)*4
        assert bound<8
    assert q(9,2)*q(21,20)/q(9,10)*q(5,3)*q(5,4)*q(107,100)/4<8
    p=[2*fmpq_poly.legendre_p(j+1).derivative()/((j+1)*(j+2)) for j in range(ratio_rank+1)]
    for r in range(4,ratio_rank+1):
        previous,back=fmpq_poly(),fmpq_poly([1])
        for l in range(1,r//2+2):
            m=r-l
            previous,back=back,((2*m+3)*z*back-(m+3)*previous)/m
            if l>=3:
                k=l-1
                left=(2*r+1)*z*p[k-2]*p[r-k-2]
                right=(r-1)*p[k-2]*back*p[r-2]
                assert not (left-right)%p[r]
    n=0
    for r in range(3,max_rank+1):
        g=circuit_gamma(r)
        if r>=4:
            assert not ((r-2)*(2*r+1)*(1-4*X)*I(r-1)-
                        ((2*r-1)*(2*r+1)-(r*r-1)*(1-4*X))*I(r))%g
        suffix_sum=fmpz_poly()
        for k in range(r-1,0,-1):
            fixed=I(r)+I(k)*I(r-k)
            if k<=r//2:
                assert nonnegative_residues(fixed//X,g) and fixed.gcd(g).degree()==0
                n+=1
            suffix_sum+=fixed
            if r<=dp_rank:
                cuts=tuple(i for i in range(1,r) if i!=k)
                assert suffix_sum==column_monomial(r,cuts)
    print(f"Theorem D: {n} distinct fixed-omission cases (3 <= r <= {max_rank}) and identities passed.",flush=True)
    return n


def verify_reconstruction(max_n):
    """Motzkin DP (proofs/02) vs the flat-type recursion, and the weighted gamma as a sum of column monomials.

    Also checks condition (1) on every distinct column monomial that occurs (exact Cauchy index)."""
    shapes = [((r, n-r),) for n in range(2, max_n+1) for r in range(1, n)] + list(exhaustive_shapes(max_n))
    checked = monomials = 0
    seen = set()
    for shape in shapes:
        r = rank(shape)
        g = gamma(shape)
        assert to_z(g, r) == flat_polynomials(shape)[1], shape
        ref = circuit_gamma(r)
        reconstructed = ref
        for raw, weight in board_cutoff_types(board(shape)):
            normalized = normalized_cutoffs(raw)
            coefficient = column_monomial(r, normalized) if normalized else fmpz_poly()
            assert coefficient == column_monomial(r, raw), (shape, raw)
            if normalized and (r, normalized) not in seen:
                seen.add((r, normalized))
                assert nonnegative_residues(coefficient // X, ref), (r, normalized)
                monomials += 1
            reconstructed += weight * coefficient
        assert reconstructed == g, shape
        assert negative_real_rooted(g), shape
        checked += 1
    print(f"Motzkin DP == flat recursion and column-monomial reconstruction on {checked} shapes (n <= {max_n}); "
          f"(1) holds for all {monomials} distinct column monomials met.", flush=True)


def wronskian_nonnegative(f, g):
    """True iff W(f,g) = f'g - fg' >= 0 on all of R (exact, via squarefree factors)."""
    w = f.derivative()*g - f*g.derivative()
    if not w:
        return True
    if w.leading_coefficient() < 0 or w.degree() % 2:
        return False
    return all(multiplicity % 2 == 0 or root_count(factor) == 0
               for factor, multiplicity in w.factor_squarefree()[1])


def check_obstructions():
    """Exact re-checks of a selection of the witnesses listed in OBSTRUCTIONS.md."""
    q = fmpq
    G = circuit_gamma
    # fixed covered cut: (G_4 - G_2^2)/x = x+4 vs G_4, Wronskian -2x^2-16x-23 < 0 on R
    covered = (G(4) - G(2)*G(2)) // X
    assert covered == X + 4 and covered.derivative()*G(4) - covered*G(4).derivative() == -2*X**2 - 16*X - 23
    # a single first-return length: contribution x at rank 4 has a negative residue (1/G_4' changes sign)
    assert not nonnegative_residues(ONE, G(4))
    # raising (1,4) or (2,3) to (2,4) at rank 6 lowers the residue at the root in (-11/2, -27/5)
    g = G(6); h = column_monomial(6, (2, 4))
    lo, hi = q(-11, 2), q(-27, 5)
    assert g(lo) < 0 < g(hi) and g.derivative()(hi) > 0 and g.derivative().derivative()(hi) < 0
    for parent in ((1, 4), (2, 3)):
        diff = (h - column_monomial(6, parent)) // X
        assert diff(lo) < 0 and diff(hi) < 0 and diff[2] > 0 and not nonnegative_residues(diff, g)
    assert nonnegative_residues(h // X, g)          # the vector (2,4) itself satisfies (1)
    # the functional 12[x] - 10[x^2] + 33[x^3]: >= 0 on the three proved families at rank 6, = -4 on H_{6,(2,4)}
    I = lambda n: ONE if n == 1 else X*G(n-2)
    functional = lambda f: 12*f[1] - 10*f[2] + 33*f[3]
    assert [int(c) for c in h.coeffs()] == [0, 19, 76, 16] and functional(h) == -4
    for k in range(1, 6):
        for poly in (column_monomial(6, (k,)), column_monomial(6, tuple(range(1, k+1))), I(6) + I(k)*I(6-k)):
            assert functional(poly) >= 0
    # two fixed marks 1 and 6 at rank 7: 25x^3+20x^2+x has a negative residue against G_7
    fixed = G(7) - G(6) - (G(6) - G(5))*G(1)
    assert [int(c) for c in fixed.coeffs()] == [0, 1, 20, 25] and not nonnegative_residues(fixed // X, G(7))
    # U1r: W(gamma((c)^m), q(0^(m+1))) >= 0 fails at (m, c) = (6, 29) and (9, 8), and holds at (6, 28)
    def u1r(m, c):
        return wronskian_nonnegative(motzkin_rows((c,)*m), (G(m+2) - G(m+1)) // X)
    assert not u1r(6, 29) and not u1r(9, 8) and u1r(6, 28)
    # joint real stability: 1 + x(1+y) vanishes at y = i, x = (-1+i)/2 (both in the upper half-plane)
    y = complex(0, 1); x = complex(-1, 1)/2
    assert 1 + x*(1 + y) == 0
    print("Selected OBSTRUCTIONS.md witnesses re-checked exactly (7 items).", flush=True)


DEFAULT = dict(cert=10, recon=9, uni_rank=201, bridge_b=40, bridge_c=60, omit_rank=60, omit_dp=20, ratio_rank=60,
               end_rank=60, end_dp=30)
FULL = dict(cert=14, recon=11, uni_rank=800, bridge_b=100, bridge_c=201, omit_rank=130, omit_dp=30, ratio_rank=120,
            end_rank=120, end_dp=50)


def main():
    parser = argparse.ArgumentParser(description="Machine checks for the residue-family theorems A-E.")
    parser.add_argument("--full", action="store_true",
                        help="exhaustive certificates: Theorem A height <= 14; Theorems B, C through rank 799")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Verification requires Python assertions. Run without -O.")
    P = FULL if args.full else DEFAULT
    start = time.time()
    for r in range(2, 40):
        verify_circuit_identities(r, min(r - 1, 14))
        verify_one_column_identities(r)
    print("Circuit identities (2), the three-term recurrence and the full-column formula passed for r < 40.", flush=True)
    verify_reconstruction(P["recon"])
    h = P["cert"]
    verify_cutoff_certificate(h, set(range(2, 2*h + 4)))
    print(f"Theorem A certificate: all {2**h - 1} effective cutoff vectors with max height <= {h} passed.", flush=True)
    check_uniform_estimates()
    verify_uniform(False, P["uni_rank"], P["bridge_b"])
    check_shifted_estimates()
    verify_uniform(True, P["uni_rank"], P["bridge_c"])
    verify_omissions(P["omit_rank"], P["omit_dp"], P["ratio_rank"])
    verify_endpoint_pair(P["end_rank"], P["end_dp"])
    check_obstructions()
    mode = "full" if args.full else "default"
    print(f"ALL CHECKS PASSED ({mode} mode)  [{time.time() - start:.0f}s total]", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
