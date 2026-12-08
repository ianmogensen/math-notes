# Regular k-median graphs are hypercubes

We prove that every finite connected r-regular graph with a medico vertex is isomorphic to the hypercube Q_r. A vertex o is medico if, for all vertices u and v, exactly one vertex lies on shortest paths between each pair of o, u, v; a k-median graph has at least k medico vertices. So every finite r-regular k-median graph is a hypercube, which answers Problem 5.1 of Yan, Xie, Huang, and Xu (arXiv:2612.06800) affirmatively. They proved it under the extra hypothesis that the graph has no induced K_{2,3} (their Theorem 1.3).

Read the [note](paper.pdf). Source: [Modularity and hypercube characterizations for k-median graphs](https://arxiv.org/abs/2612.06800), Problem 5.1.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier uses only the Python standard library. It checks, in order:

- every vertex of the hypercube Q_r is a medico vertex, for 1 ≤ r ≤ 5;
- the source's examples K_{2,3} and Q_3 minus a vertex have 2 and 4 medico vertices (they are not regular);
- every connected labelled r-regular graph with r ≥ 2 and at most 8 vertices (45,798 graphs): those with a medico vertex (843, the labelled copies of the 4-cycle and of Q_3) are all hypercubes;
- every connected r-regular bipartite graph with r ≥ 2 and two sides of size at most 7 (up to 14 vertices; 6,917 biadjacency matrices with sorted rows, covering every isomorphism class): the only ones with a medico vertex are Q_2 and Q_3.

These are finite cross-checks; the written proof covers all graphs. The verifier does not check novelty. It runs in about 15 seconds.

Output:

~~~
{"confirmed": true, "hypercubes_all_vertices_medico_r": [1, 2, 3, 4, 5], "medico_vertices_in_source_examples": {"K_{2,3}": 2, "Q_3 minus a vertex": 4}, "connected_regular_graphs_n_le_8": {"checked": 45798, "with_a_medico_vertex": 843}, "connected_bipartite_regular_graphs_n_le_14": {"checked": 6917, "with_a_medico_vertex": 2}}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
