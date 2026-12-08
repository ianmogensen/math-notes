# The Ramsey number R(8,10) is at least 347

The Ramsey number R(8,10) is the least n such that every graph on n vertices has a clique of order 8 or an independent set of order 10. Radziszowski's survey (DS1, revision 18, 2026) lists 343 ≤ R(8,10) ≤ 6090, from Kuznetsov's circulant graph on 342 vertices. Cremer extended that graph to 344 vertices and proved R(8,10) ≥ 345 (arXiv:2610.12122, Theorem 1). Lai added one more vertex and proved R(8,10) ≥ 346 ([jiji7879/r8-10-346](https://github.com/jiji7879/r8-10-346), November 2026). This note gives a graph on 346 vertices with no clique of order 8 and no independent set of order 10, so R(8,10) ≥ 347. The graph was found by computer search, by adding one vertex to the first of Lai's graphs, and its two properties were checked by exhaustive search.

Read the [note](paper.pdf). Source: [Cremer, Lower bounds for Ramsey numbers: R(6,8) ≥ 135 and R(8,10) ≥ 345, arXiv:2610.12122](https://arxiv.org/abs/2610.12122), Theorem 1 and Section 4.1.

## Construction

G is a graph on the vertices 0, 1, …, 345 with 26,218 edges and degrees between 146 and 160. On the vertices 0, …, 341 it agrees with Kuznetsov's circulant graph on Z_342 (u ~ v when the circular distance of u and v lies in a set D of 76 distances; arXiv:1505.07186, Table 2) except for 2,059 of the 58,311 pairs. On the vertices 0, …, 344 it agrees with the first of Lai's two graphs on 345 vertices (graph A in Lai's repository, red edges as edges) except for 2,247 of the 59,340 pairs. The new vertex 345 has degree 160. G has no symmetry: its automorphism group is trivial, because colour refinement (repeatedly splitting the vertices by how many neighbours they have in each class) separates all 346 vertices. The note explains how G was found.

The graph is in [data.json](data.json):

- `n`: 346, the number of vertices.
- `forbidden_clique`, `forbidden_independent_set`: 8 and 10, the orders that G avoids.
- `edges`: 26,218.
- `adjacency`: 346 strings of 346 characters. Character v of string u is `1` when uv is an edge of G and `0` otherwise, with `0` on the diagonal.
- `graph6`: the same graph in [graph6 format](https://users.cecs.anu.edu.au/~bdm/data/formats.txt), for use with nauty, SageMath or networkx.
- `reference_circulant`: Kuznetsov's graph, as `modulus` 342 and the 76 `distances` in D.

A two-colouring of the edges of K_346 with no red K_8 and no blue K_10 is obtained by colouring the edges of G red and the other pairs blue.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier needs only the Python standard library and runs in about a minute and a half. It checks, in order:

- `adjacency` is a symmetric 346 × 346 matrix of zeros and ones with a zero diagonal, with 26,218 edges, and `graph6` decodes to the same graph.
- G differs from the circulant given by `reference_circulant` in exactly 2,059 pairs on the vertices 0, …, 341. This checks the description above; the bound does not depend on it.
- Colour refinement separates all 346 vertices, so the automorphism group of G is trivial. This also checks the description above; the bound does not depend on it.
- G has no clique of order 8, and its complement has none of order 10, so G has no independent set of order 10. This is the exhaustive search described in the note's proof: greedy colouring by independent sets, branching from the last colour class down, and stopping once the remaining vertices use fewer colours than the order sought.
- As controls, the same search does find a clique of order 7 in G and an independent set of order 9. It also agrees with plain enumeration of cliques of orders 3 to 6 on 48 pseudo-random graphs with up to 22 vertices.

It does not check the comparison with Lai's graph, which is not included here; the bound does not depend on it.

`python verify.py --full` also counts every clique of order 7 in G and every independent set of order 9. It checks the totals 2,433,233 and 6,384,899, which two separate exhaustive programs found when the graph was first checked. This takes several more minutes.

The output of `python verify.py`:

~~~
{"confirmed": true, "symmetric_0_1_matrix_zero_diagonal": true, "vertices": 346, "edges": 26218, "graph6_matches_adjacency": true, "degree_range": [146, 160], "pairs_differing_from_reference_circulant": 2059, "automorphism_group_trivial": true, "colour_refinement_rounds": 2, "has_clique_of_order_8": false, "seconds_clique_search": 3.3, "has_independent_set_of_order_10": false, "seconds_independent_set_search": 81.7, "has_clique_of_order_7": true, "has_independent_set_of_order_9": true, "counter_vs_plain_enumeration": "48 random graphs, all agree", "seconds": 85.1}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
