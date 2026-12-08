# No well-ve-covered graph of minimum degree at least two has girth eight

We prove that no connected well-ve-covered graph with minimum degree at least two has girth eight, which is Conjecture 5.5 of Büyükçolak and Kuenzel (arXiv:2612.08962). A graph is well-ve-covered if all its minimal independent vertex-edge dominating sets have the same size. They proved that such graphs have girth at most nine, with C_9 the only one of girth nine, so C_9 is the only connected well-ve-covered graph with minimum degree at least two and girth greater than seven.

Read the [note](paper.pdf). Source: [Girth bounds for well-ve-covered graphs](https://arxiv.org/abs/2612.08962), Conjecture 5.5.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier uses only the Python standard library. It checks, in order:

- C_9 is well-ve-covered (all its minimal independent vertex-edge dominating sets have size 3) and C_8 is not (sizes 2 and 3), as sanity checks of the definitions;
- it generates every connected graph with minimum degree at least two, girth exactly 8 and at most 18 vertices, up to isomorphism (624 graphs). Each is built from an 8-cycle by adding a path between two vertices, a cycle through one vertex, or a path ending in a new cycle; the order of the blocks of the graph shows that every such graph arises. Isomorphic copies are removed by colour refinement and a backtracking isomorphism test. The counts by order are 1, 1, 2, 3, 8, 19, 53, 130, 407 for 8 and 11 to 18 vertices (there are none with 9 or 10);
- for each of these graphs, all minimal independent vertex-edge dominating sets are listed: none of the 624 graphs is well-ve-covered.

These are finite cross-checks; the written proof covers all graphs. The verifier does not check novelty. It runs in about 30 seconds.

Output:

~~~
{"confirmed": true, "C9_minimal_independent_ve_dominating_sizes": [3], "C8_minimal_independent_ve_dominating_sizes": [2, 3], "girth_8_min_degree_2_graphs_checked": 624, "by_order": {"8": 1, "11": 1, "12": 2, "13": 3, "14": 8, "15": 19, "16": 53, "17": 130, "18": 407}, "well_ve_covered_among_them": 0}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
