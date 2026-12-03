# Six-edge graphs on more than five vertices have no target Ramsey gap

A Ramsey chain with target G is a sequence of pairwise edge-disjoint monochromatic subgraphs G_1, …, G_m of a two-coloured complete graph, with i edges in G_i, each G_i a subgraph of G_{i+1}, and G_m ≅ G. The target Ramsey number TR(G) is the least n such that every red–blue colouring of K_n contains one. Yoshida proved that among graphs with five vertices and six edges, the bowtie is the only one with TR(G) > R(G). He left open whether six-edge graphs on more than five vertices can have a gap (arXiv:2612.02508, after Theorem 1.2). This note proves that every isolate-free graph with six edges and at least six vertices has TR(G) = R(G). So the bowtie is the only isolate-free six-edge graph with a gap. The proof is computer-assisted.

Read the [note](paper.pdf). Source: [Yoshida, Smallest Counterexamples for Target Ramsey Numbers, arXiv:2612.02508](https://arxiv.org/abs/2612.02508v1), Theorem 1.2 and the remark after it.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier needs only the Python standard library and runs in about six minutes. It carries out the finite part of the proof:

- It generates the 62 isolate-free graphs with six edges and at least six vertices (15, 20, 15, 7, 3, 1 and 1 on 6, …, 12 vertices).
- For each, it finds a lower bound n ≤ R(G) from two-block colourings, and checks the two special colourings of the note (K_7 for the four-cycle with leaves at opposite vertices, K_9 for two disjoint triangles).
- For the 6 graphs with n ≤ 8, it lists all colourings of K_n up to isomorphism (12,346 for n = 8). For each colouring that contains a monochromatic copy of G, it finds a chain and checks the definition link by link: sizes, edge-disjointness, one colour per link, each link a subgraph of the next, and the last link isomorphic to G. That is 62,773 colourings.
- For the 20 graphs where Lemma 2 of the note alone forces the five-edge link, it checks the edge counts.
- For the other 36 graphs, it lists every placement of every qualifying five-edge subgraph into the edges outside a fixed copy of G on 9, 10 or 11 vertices. It then shows that no red–blue colouring of those edges avoids all of them. Two independent searches do this and must agree. The largest case has 229,056 placements.
- It tests both searches and the placement routine against brute-force enumeration on random small instances.
- As a control, it confirms that Yoshida's two-block colouring of K_9 has no chain with the bowtie as target. This shows the chain search detects colourings with no chain.

The edge-count bounds of Lemma 2 and the reduction in Lemmas 1 and 3 are proved in the note and were checked by hand; the verifier uses them but does not prove them.

Its output:

~~~
{"confirmed": true, "targets": 62, "targets_by_order": {"6": 15, "7": 20, "8": 15, "9": 7, "10": 3, "11": 1, "12": 1}, "small_hosts": {"n=7": 1, "n=8": 5, "colourings_with_chain_checked": 62773}, "five_link_by_edge_bound": 20, "five_link_by_local_check": {"k=9": 34, "k=10": 1, "k=11": 1, "placements_for_k=11": 229056}, "solver_vs_brute_force_instances": 382, "placements_vs_brute_force_instances": 101, "seconds": 362.9}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
