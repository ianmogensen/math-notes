# The Ramsey number R(8,10) is at least 346

The Ramsey number R(8,10) is the least n such that every graph on n vertices has a clique of order 8 or an independent set of order 10. Radziszowski's survey (DS1, revision 18, 2026) lists 343 ≤ R(8,10) ≤ 6090, from Kuznetsov's circulant graph on 342 vertices. Cremer extended that graph to 344 vertices and proved R(8,10) ≥ 345 (arXiv:2610.12122, Theorem 1). This note gives a graph on 345 vertices with no clique of order 8 and no independent set of order 10, so R(8,10) ≥ 346. The graph was found by computer search, and its two properties were checked by exhaustive search.

Read the [note](paper.pdf). Source: [Cremer, Lower bounds for Ramsey numbers: R(6,8) ≥ 135 and R(8,10) ≥ 345, arXiv:2610.12122](https://arxiv.org/abs/2610.12122), Theorem 1 and Section 4.1.

## Construction

G is a graph on the vertices 0, 1, …, 344 with 26,040 edges and degrees between 145 and 160. On the vertices 0, …, 341 it agrees with Kuznetsov's circulant graph on Z_342 (u ~ v when the circular distance of u and v lies in a set D of 76 distances; arXiv:1505.07186, Table 2) except for 1,821 of the 58,311 pairs. The vertices 342, 343 and 344 have degrees 158, 159 and 160. G has no symmetry: its automorphism group is trivial, because colour refinement (repeatedly splitting the vertices by how many neighbours they have in each class) separates all 345 vertices. The note explains how G was found.

The graph is in [data.json](data.json):

- `n`: 345, the number of vertices.
- `forbidden_clique`, `forbidden_independent_set`: 8 and 10, the orders that G avoids.
- `edges`: 26,040.
- `adjacency`: 345 strings of 345 characters. Character v of string u is `1` when uv is an edge of G and `0` otherwise, with `0` on the diagonal.
- `graph6`: the same graph in [graph6 format](https://users.cecs.anu.edu.au/~bdm/data/formats.txt), for use with nauty, SageMath or networkx.
- `reference_circulant`: Kuznetsov's graph, as `modulus` 342 and the 76 `distances` in D.

A two-colouring of the edges of K_345 with no red K_8 and no blue K_10 is obtained by colouring the edges of G red and the other pairs blue.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier needs only the Python standard library and runs in about a minute. It checks, in order:

- `adjacency` is a symmetric 345 × 345 matrix of zeros and ones with a zero diagonal, with 26,040 edges, and `graph6` decodes to the same graph.
- G differs from the circulant given by `reference_circulant` in exactly 1,821 pairs on the vertices 0, …, 341. This checks the description above; the bound does not depend on it.
- Colour refinement separates all 345 vertices, so the automorphism group of G is trivial. This also checks the description above; the bound does not depend on it.
- G has no clique of order 8, and its complement has none of order 10, so G has no independent set of order 10. This is the exhaustive search described in the note's proof: greedy colouring by independent sets, branching from the last colour class down, and stopping once the remaining vertices use fewer colours than the order sought.
- As controls, the same search does find a clique of order 7 in G and an independent set of order 9. It also agrees with plain enumeration of cliques of orders 3 to 6 on 48 pseudo-random graphs with up to 22 vertices.

`python verify.py --full` also counts every clique of order 7 in G and every independent set of order 9. It checks the totals 2,389,000 and 3,913,384, which two separate exhaustive programs found when the graph was first checked. This takes several more minutes.

The output of `python verify.py`:

~~~
{"confirmed": true, "symmetric_0_1_matrix_zero_diagonal": true, "vertices": 345, "edges": 26040, "graph6_matches_adjacency": true, "degree_range": [145, 160], "pairs_differing_from_reference_circulant": 1821, "automorphism_group_trivial": true, "colour_refinement_rounds": 2, "has_clique_of_order_8": false, "seconds_clique_search": 3.2, "has_independent_set_of_order_10": false, "seconds_independent_set_search": 67.4, "has_clique_of_order_7": true, "has_independent_set_of_order_9": true, "counter_vs_plain_enumeration": "48 random graphs, all agree", "seconds": 70.7}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
