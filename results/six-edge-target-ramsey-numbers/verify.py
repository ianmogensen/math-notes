"""Verifier for "Six-edge graphs on more than five vertices have no target Ramsey gap".

For each of the 62 isolate-free graphs with six edges and at least six vertices it computes a
lower bound n for the Ramsey number and checks that every colouring of K_n with a monochromatic
copy of the graph contains a Ramsey chain with that target: exhaustively for n <= 8, and through
the edge bounds and the local unavoidability check of the note for n >= 9. Standard library only.
"""
import json
import random
import time
from itertools import permutations, product
from collections import Counter
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def pairs(n):
    return tuple((a, b) for b in range(1, n) for a in range(b))


def edge(a, b):
    if a > b:
        a, b = b, a
    return 1 << (b * (b - 1) // 2 + a)


def mask(graph):
    return sum(edge(a, b) for a, b in graph)


def bits(value):
    while value:
        bit = value & -value
        yield bit.bit_length() - 1
        value ^= bit


def adjacency(n, code):
    adj = [0] * n
    for i in bits(code):
        a, b = pairs(n)[i]
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def canonical(n, code):
    adj = adjacency(n, code)
    groups = [[] for _ in range(n)]
    for v, neighbours in enumerate(adj):
        groups[neighbours.bit_count()].append(v)
    slots = [group for group in groups for _ in group]
    image = [0] * n
    best = 1 << len(pairs(n))

    def visit(k, used, value):
        nonlocal best
        if value >= best:
            return
        if k == n:
            best = value
            return
        tried = []
        for v in slots[k]:
            if used >> v & 1:
                continue
            if any(not ((adj[v] ^ adj[w]) & ~((1 << v) | (1 << w)))
                   for w in tried):
                continue
            tried.append(v)
            image[k] = v
            added = sum(edge(i, k) for i in range(k) if adj[v] >> image[i] & 1)
            visit(k + 1, used | (1 << v), value | added)

    visit(0, 0, 0)
    return best


def key(graph):
    vertices = sorted({v for e in graph for v in e})
    relabel = {v: i for i, v in enumerate(vertices)}
    n = len(vertices)
    return n, canonical(n, mask((relabel[a], relabel[b]) for a, b in graph))


def targets():
    level = [(2, ((0, 1),))]
    parts = []
    for size, count in enumerate((1, 1, 3, 5, 12, 30), 1):
        assert len(level) == count
        parts.extend((size, n, graph) for n, graph in level)
        if size == 6:
            break
        following = {}
        for n, graph in level:
            old = set(graph)
            for e in pairs(n + 1):
                if e not in old:
                    new = graph + (e,)
                    order = max(n, e[1] + 1)
                    following.setdefault((order, canonical(order, mask(new))), (order, new))
        level = list(following.values())

    def combine(left, start, n, graph):
        if left == 0:
            if n >= 6:
                yield n, graph
            return
        for i in range(start, len(parts)):
            size, order, component = parts[i]
            if size > left:
                break
            yield from combine(left - size, i, n + order,
                               graph + tuple((a + n, b + n) for a, b in component))

    return list(combine(6, 0, 0, ()))


def lower_bound(v, graph):
    sizes = {rule: set() for rule in (0, 1, 4, 5)}
    for subset in range(1 << v):
        types = 0
        for a, b in graph:
            types |= 1 << (2 - ((subset >> a) & 1) - ((subset >> b) & 1))
        for rule, counts in sizes.items():
            if (types & rule) in (0, types):
                counts.add(subset.bit_count())
    for host in range(16, 4, -1):
        for first in range(1, host):
            if any(not any(a <= first and v-a <= host-first for a in counts)
                   for counts in sizes.values()):
                return host + 1
    raise AssertionError('missing lower bound')


def signature(graph):
    adj = {}
    for a, b in graph:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    unused = set(adj)
    components = []
    while unused:
        stack = [unused.pop()]
        degrees = []
        while stack:
            v = stack.pop()
            degrees.append(len(adj[v]))
            new = adj[v] & unused
            unused.difference_update(new)
            stack.extend(new)
        components.append(''.join(map(str, sorted(degrees))))
    return '+'.join(sorted(components))


def matching_bound(n, k):
    return max((2*k - 1)*(k - 1), (k - 1)*n - k*(k - 1)//2)


def qualifying(n, graph):
    total = len(pairs(n))
    b5, b4, b3 = (total-5)//2, (total-10)//2, (total-14)//2
    assert b3 > n and (total-17)//2 > n-1
    r = n % 4
    path = 6*(n//4) + r*(r-1)//2
    four = {'11222': path, '11123': path, '11114': 3*n//2,
            '11+1113': max(n, 10),
            '112+112': max(path, 10+(n-5)//2, n-1+(n-1)//2),
            '11+11+112': max(15, 2*n-3),
            '11+11+11+11': matching_bound(n, 4)}
    five = {'11+11114': max(n-1, 16, 3*n//2),
            '11+11+11+112': max(28, matching_bound(n, 4)),
            '11+11+11+11+11': matching_bound(n, 5)}
    family = {}
    for f in combinations(graph, 5):
        if not any(four.get(s, total) < b4 and
                   (s != '11+11+11+11' or b3 > matching_bound(n, 3))
                   for s in map(signature, combinations(f, 4))):
            continue
        s = signature(f)
        bound = 2*n if '+' not in s and len(s) == 6 else five.get(s, total)
        if bound < b5:
            return True, ()
        family.setdefault(key(f), f)
    return False, tuple(family.values())


def placements(n, graph, allowed):
    adj = adjacency(n, allowed)
    neighbours = {}
    for a, b in graph:
        neighbours.setdefault(a, set()).add(b)
        neighbours.setdefault(b, set()).add(a)
    order = []
    unused = set(neighbours)
    while unused:
        v = max(unused, key=lambda u: (len(neighbours[u].intersection(order)),
                                       len(neighbours[u]), -u))
        unused.remove(v)
        order.append(v)
    earlier = [[i for i, u in enumerate(order[:k]) if u in neighbours[v]]
               for k, v in enumerate(order)]
    image = [0] * len(order)
    result = set()

    def visit(k, used, value):
        if k == len(order):
            result.add(value)
            return
        choices = ((1 << n)-1) ^ used
        for i in earlier[k]:
            choices &= adj[image[i]]
        for v in bits(choices):
            image[k] = v
            added = sum(edge(image[i], v) for i in earlier[k])
            visit(k+1, used | (1 << v), value | added)

    visit(0, 0, 0)
    return result


def avoidance_possible(n, allowed, copies):
    size = len(pairs(n))
    clauses = []
    watch = [[] for _ in range(2*size)]
    for copy in sorted(copies):
        for colour in (0, 1):
            clause = [2*i+colour for i in bits(copy)]
            watch[clause[0]].append(clause)
            watch[clause[1]].append(clause)
            clauses.append(clause)
    free = sorted(bits(allowed), key=lambda i: -(len(watch[2*i])+len(watch[2*i+1])))
    value = [-1]*size
    trail = []

    def put(literal):
        variable, colour = divmod(literal, 2)
        if value[variable] >= 0:
            return value[variable] == colour
        value[variable] = colour
        trail.append(literal)
        return True

    def visit(head):
        # Each clause watches its first two literals. When a watched literal
        # becomes false, move its watch or enforce the other watched literal.
        while head < len(trail):
            false = trail[head] ^ 1
            head += 1
            row = watch[false]
            i = 0
            while i < len(row):
                clause = row[i]
                if clause[0] == false:
                    clause[0], clause[1] = clause[1], clause[0]
                other = clause[0]
                if value[other//2] != (other & 1):
                    for k in range(2, len(clause)):
                        lit = clause[k]
                        if value[lit//2] != ((lit & 1) ^ 1):
                            clause[1], clause[k] = lit, false
                            row[i] = row[-1]
                            row.pop()
                            watch[lit].append(clause)
                            break
                    else:
                        if not put(other):
                            return False
                        i += 1
                    continue
                i += 1
        variable = next((i for i in free if value[i] < 0), None)
        if variable is None:
            return True
        start = len(trail)
        for colour in (0, 1):
            put(2*variable+colour)
            if visit(start):
                return True
            while len(trail) > start:
                value[trail.pop()//2] = -1
        return False

    put(2*next(bits(allowed)))
    return visit(0)


def small_catalogues():
    catalogues = {1: {0}}
    for n in range(2, 9):
        offset = len(pairs(n-1))
        catalogues[n] = {canonical(n, old | (neighbours << offset))
                         for old in catalogues[n-1] for neighbours in range(1 << (n-1))}
    assert [len(catalogues[n]) for n in range(1, 9)] == [1, 2, 4, 11, 34, 156, 1044, 12346]
    return catalogues


def full(n):
    return (1 << len(pairs(n))) - 1


def all_profiles(n, graph):
    seen = {}
    profiles = {}
    for subset in range(1, 64):
        shape = tuple(graph[j] for j in bits(subset))
        shape_key = key(shape)
        if shape_key not in seen:
            seen[shape_key] = placements(n, shape, full(n))
        profiles[subset] = seen[shape_key]
    return profiles


def mono(copy, red):
    return (copy & red) in (0, copy)


def pack(profiles, red, fixed=None):
    @lru_cache(None)
    def copies(subset):
        return tuple(m for m in profiles[subset] if mono(m, red))

    @lru_cache(None)
    def visit(subset, used):
        if not subset:
            return True
        for m in copies(subset):
            if not m & used and any(visit(subset ^ (1 << i), used | m)
                                    for i in bits(subset)):
                return True
        return False

    if fixed is None:
        answer = visit(63, 0)
    else:
        assert fixed in copies(63)
        answer = any(visit(63 ^ (1 << i), fixed) for i in range(6))
    visit.cache_clear()
    copies.cache_clear()
    return answer


opposite = ((0,1), (0,2), (0,3), (1,4), (2,4), (4,5))



def is_subgraph(small, big):
    """Brute-force test that the edge list `small` is isomorphic to a subgraph of `big`."""
    sv = sorted({v for e in small for v in e})
    bv = sorted({v for e in big for v in e})
    bs = {frozenset(e) for e in big}
    for img in permutations(bv, len(sv)):
        f = dict(zip(sv, img))
        if all(frozenset((f[a], f[b])) in bs for a, b in small):
            return True
    return False


def edges_of(m, n):
    return [pairs(n)[i] for i in bits(m)]


def find_chain(profiles, red, subset, used):
    """Monochromatic, pairwise disjoint copies of nested edge subgraphs of the target, largest first."""
    if not subset:
        return []
    for m in profiles[subset]:
        if mono(m, red) and not m & used:
            for i in bits(subset):
                rest = find_chain(profiles, red, subset ^ (1 << i), used | m)
                if rest is not None:
                    return [m] + rest
    return None


def check_chain(n, graph, red, chain):
    """Check the definition of a Ramsey chain directly on the links G_1, ..., G_6."""
    assert len(chain) == 6
    used = 0
    for k, m in enumerate(chain, 1):
        assert m.bit_count() == k and not m & used and mono(m, red)
        used |= m
    last = edges_of(chain[5], n)
    assert is_subgraph(graph, last) and is_subgraph(last, graph)
    for k in range(5):
        assert is_subgraph(edges_of(chain[k], n), edges_of(chain[k + 1], n))


def unavoidable(allowed, copies):
    """Second, independent search: no colouring of `allowed` avoids every monochromatic copy."""
    edges = list(bits(allowed))
    copies = [list(bits(m)) for m in copies]
    occ = {e: [] for e in edges}
    for k, cp in enumerate(copies):
        for e in cp:
            occ[e].append(k)
    size = [len(cp) for cp in copies]
    count = [[0, 0] for _ in copies]
    colour = {}
    order = sorted(edges, key=lambda e: -len(occ[e]))

    def assign(e, c, trail):
        colour[e] = c
        trail.append(e)
        for k in occ[e]:
            count[k][c] += 1
        return all(count[k][c] < size[k] for k in occ[e])

    def undo(trail, start):
        while len(trail) > start:
            e = trail.pop()
            c = colour.pop(e)
            for k in occ[e]:
                count[k][c] -= 1

    def propagate(trail, start):
        i = start
        while i < len(trail):
            e = trail[i]
            i += 1
            c = colour[e]
            for k in occ[e]:
                if count[k][c] == size[k] - 1 and count[k][1 - c] == 0:
                    free = [f for f in copies[k] if f not in colour]
                    if free and not assign(free[0], 1 - c, trail):
                        return False
        return True

    def search(trail):
        e = next((x for x in order if x not in colour), None)
        if e is None:
            return True
        for c in (0, 1):
            start = len(trail)
            if assign(e, c, trail) and propagate(trail, start) and search(trail):
                return True
            undo(trail, start)
        return False

    trail = []
    ok = assign(order[0], 0, trail) and propagate(trail, 0)
    return not (ok and search(trail))


def tool_checks():
    rng = random.Random(1)
    shapes = (((0, 1), (1, 2)), ((0, 1), (1, 2), (2, 0)), ((0, 1), (1, 2), (2, 3)), ((0, 1), (0, 2), (0, 3)))
    solver = 0
    for trial in range(400):
        n = rng.choice((5, 6))
        allowed = sum(1 << i for i in range(len(pairs(n))) if rng.random() < 0.75)
        if not 3 <= allowed.bit_count() <= 13:
            continue
        copies = {m for m in placements(n, rng.choice(shapes), allowed) if m.bit_count() >= 2}
        if not copies:
            continue
        idx = list(bits(allowed))
        brute = any(all(not mono(m, sum(1 << i for i, c in zip(idx, cs) if c)) for m in copies)
                    for cs in product((0, 1), repeat=len(idx)))
        assert avoidance_possible(n, allowed, copies) == brute
        assert unavoidable(allowed, copies) == (not brute)
        solver += 1
    shapes = [g for _, g in targets()]
    placed = 0
    for trial in range(120):
        n = rng.choice((7, 8))
        allowed = sum(1 << i for i in range(len(pairs(n))) if rng.random() < 0.8)
        f = tuple(rng.sample(rng.choice(shapes), 5))
        vs = sorted({v for e in f for v in e})
        if len(vs) > n:
            continue
        brute = set()
        for img in permutations(range(n), len(vs)):
            g = dict(zip(vs, img))
            m = mask((g[a], g[b]) for a, b in f)
            if m & allowed == m:
                brute.add(m)
        assert placements(n, f, allowed) == brute
        placed += 1
    return solver, placed


def controls():
    # The two-block colouring of K_9 with blocks of sizes 5 and 4 contains a monochromatic
    # bowtie but no chain with the bowtie as target (Yoshida).
    bowtie = ((0,1), (0,2), (1,2), (0,3), (0,4), (3,4))
    red = mask((a,b) for a,b in pairs(9) if a < 5 <= b)
    profiles = all_profiles(9, bowtie)
    assert any(mono(m, red) for m in profiles[63])
    assert not pack(profiles, red)
    # The two special lower-bound colourings.
    twotriangles = ((0,1), (0,2), (1,2), (3,4), (3,5), (4,5))
    red = mask((a,b) for a,b in pairs(9) if 1 <= a < b <= 3 or a <= 3 < b)
    assert not any(placements(9, twotriangles, c) for c in (red, full(9) ^ red))
    red = mask((a,b) for a,b in pairs(7) if 1 <= a <= 3 < b)
    assert not any(placements(7, opposite, c) for c in (red, full(7) ^ red))


def verify():
    start = time.time()
    controls()
    solver_instances, placement_instances = tool_checks()
    catalogue = targets()
    assert Counter(v for v, _ in catalogue) == {6:15, 7:20, 8:15, 9:7, 10:3, 11:1, 12:1}
    small = small_catalogues()
    totals = Counter()
    chains = 0
    copies_11 = 0
    for v, graph in catalogue:
        n = lower_bound(v, graph)
        if v == 6 and key(graph) == key(opposite):
            n = max(n, 8)
        if signature(graph) == '222+222':
            n = max(n, 10)
        assert n >= v
        if n <= 8:
            profiles = all_profiles(n, graph)
            for red in small[n]:
                if any(mono(m, red) for m in profiles[63]):
                    chain = find_chain(profiles, red, 63, 0)
                    assert chain is not None, (n, graph, red)
                    check_chain(n, graph, red, chain[::-1])
                    chains += 1
            totals['small', n] += 1
            continue
        density, family = qualifying(n, graph)
        if density:
            totals['density', 0] += 1
            continue
        assert family
        fixed = mask(graph)
        for k in range(9, n+1):
            vertices = set(range(n))
            while len(vertices) > k:
                drop = max(vertices, key=lambda u: (sum(u in e and set(e) <= vertices
                                                       for e in graph), -u))
                vertices.remove(drop)
            available = mask(combinations(sorted(vertices), 2)) & ~fixed
            copies = set().union(*(placements(n, f, available) for f in family))
            if not avoidance_possible(n, available, copies):
                assert unavoidable(available, copies), (n, graph, k)
                totals['local', k] += 1
                if k == 11:
                    assert signature(graph) == '11+11+2222' and len(copies) == 229056
                    copies_11 = len(copies)
                break
        else:
            raise AssertionError(('unproved local assertion', n, graph))
    assert totals == {('small', 7):1, ('small', 8):5, ('density', 0):20,
                      ('local', 9):34, ('local', 10):1, ('local', 11):1}
    print(json.dumps({
        "confirmed": True,
        "targets": len(catalogue),
        "targets_by_order": {str(k): c for k, c in sorted(Counter(v for v, _ in catalogue).items())},
        "small_hosts": {"n=7": totals['small', 7], "n=8": totals['small', 8],
                        "colourings_with_chain_checked": chains},
        "five_link_by_edge_bound": totals['density', 0],
        "five_link_by_local_check": {"k=9": totals['local', 9], "k=10": totals['local', 10],
                                     "k=11": totals['local', 11],
                                     "placements_for_k=11": copies_11},
        "solver_vs_brute_force_instances": solver_instances,
        "placements_vs_brute_force_instances": placement_instances,
        "seconds": round(time.time() - start, 1),
    }))


if __name__ == '__main__':
    verify()
