import json
from itertools import combinations
from math import isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'Duplicate JSON key {key!r}')
        result[key] = value
    return result


def verify(data):
    require(type(data) is dict, 'The counterexample must be a JSON object')
    weights = data['vertex_weights']
    require(type(weights) is list and len(weights) > 0, 'Expected a nonempty weight list')
    require(all(type(w) is int and w > 0 for w in weights), 'Delays must be positive integers')
    n = len(weights)
    require(type(data['vertex_count']) is int and data['vertex_count'] == n,
            'Vertex count disagrees with the weight list')
    weight = max(weights)
    require(type(data['max_weight']) is int and data['max_weight'] == weight,
            'Maximum delay disagrees with the weight list')
    require(all(w == weight for w in weights) and 1 <= weight < n,
            'Expected a uniform delay in the range 1 to n-1')

    adjacency = [set() for _ in range(n)]
    edges = data['edges']
    require(type(edges) is list, 'Expected a list of edges')
    for edge in edges:
        require(type(edge) is list and len(edge) == 2 and
                all(type(v) is int and 0 <= v < n for v in edge), 'Invalid edge')
        u, v = edge
        require(u != v and v not in adjacency[u], 'Loop or repeated undirected edge')
        adjacency[u].add(v)
        adjacency[v].add(u)
    seen = {0}
    pending = [0]
    while pending:
        for v in adjacency[pending.pop()]:
            if v not in seen:
                seen.add(v)
                pending.append(v)
    require(len(seen) == n, 'Graph is disconnected')
    require(len(edges) == n - 1, 'Connected graph is not a tree')

    bound = isqrt(n * weight - 1) + 1
    claimed_bound = data['conjectured_bound_ceil_sqrt_n_wmax']
    require(type(claimed_bound) is int and claimed_bound == bound, 'Incorrect conjectured bound')
    radii = [(bound - t) // weight for t in range(1, bound + 1)]
    require(all(r in (0, 1) for r in radii), 'Expected only radius-zero and radius-one slots')
    early = radii.count(1)
    late = radii.count(0)
    closed = [neighbors | {v} for v, neighbors in enumerate(adjacency)]
    # Fewer or repeated early centers can be extended to an early-sized set.
    max_covered = 0
    tested = 0
    for centers in combinations(range(n), early):
        covered = set()
        for v in centers:
            covered.update(closed[v])
        max_covered = max(max_covered, len(covered))
        tested += 1
    require(n - max_covered > late, f'A cover exists by round {bound}')

    horizon = bound + 1
    raw_schedule = data['optimal_schedule_round_to_source_vertex']
    require(type(raw_schedule) is dict, 'Expected a round-to-source object')
    schedule = {}
    for key, vertex in raw_schedule.items():
        t = int(key)
        require(key == str(t) and 1 <= t <= horizon, 'Invalid source round')
        require(type(vertex) is int and 0 <= vertex < n, 'Invalid source vertex')
        schedule[t] = vertex

    activation = [0] * n
    for t in range(1, horizon + 1):
        newly_active = set()
        if t in schedule:
            source = schedule[t]
            require(activation[source] == 0, f'Source already active at start of round {t}')
            newly_active.add(source)
        for v, first_round in enumerate(activation):
            if first_round > 0 and first_round + weights[v] == t:
                newly_active.update(adjacency[v])
        for v in newly_active:
            if activation[v] == 0:
                activation[v] = t
    require(all(activation), f'Schedule does not complete by round {horizon}')
    completion = max(activation)
    require(completion == horizon, 'Schedule conflicts with the lower bound')
    reported = data['activation_round_per_vertex']
    require(type(reported) is list and all(type(t) is int for t in reported) and
            reported == activation, 'First activation rounds disagree with the simulation')
    claimed_number = data['weighted_burning_number']
    require(type(claimed_number) is int and claimed_number == completion,
            'Claimed burning number disagrees with the exact result')
    return (f'n={n}, w_max={weight}, conjectured bound={bound}. '
            f'Checked {tested} early center sets. Their maximum coverage is {max_covered}, '
            f'leaving at least {n - max_covered} vertices for {late} singleton slots. '
            f'The legal schedule completes in round {completion}, so b_w={completion}.')


if __name__ == '__main__':
    try:
        with open('counterexample.json', encoding='utf-8-sig') as data_file:
            counterexample = json.load(data_file, object_pairs_hook=unique_object)
        result = {'confirmed': True, 'details': verify(counterexample)}
    except (OSError, ValueError, TypeError, KeyError) as exc:
        result = {'confirmed': False, 'details': str(exc)}
    print(json.dumps(result))
