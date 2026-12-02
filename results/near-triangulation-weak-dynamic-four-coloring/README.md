# Four-colorings of near-triangulations in which every vertex sees min{deg v, 3} colors

Every near-triangulation (a plane graph whose bounded faces are triangles) has a map to four colors, not necessarily proper, under which each vertex v sees at least min{deg v, 3} colors on its neighbours. This proves Conjecture 1 of Francis, Illickan, Jose and Rajendraprasad (arXiv:2205.06464). Kwon, Park and Sano proved it for triangulations (arXiv:2611.00572, Theorem 1.5). The proof extends their method of replacing chosen edges by diagonals and applying the Four Color Theorem. It first reduces to near-triangulations whose boundary alternates between vertices of degree at least four and vertices of degree two or three.

Read the [note](paper.pdf). Source: [Francis, Illickan, Jose and Rajendraprasad, arXiv:2205.06464](https://arxiv.org/abs/2205.06464), Section 3, Conjecture 1 (restated as Conjecture 1.4 of [arXiv:2611.00572](https://arxiv.org/abs/2611.00572)).

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier needs only the Python standard library and runs in about a minute. It carries out the construction from the proof step by step and checks each claim the proof makes along the way. In order:

- It tests the maximum-matching routine used for Lemma 1 against brute force on 300 random small graphs.
- It generates every triangulation of the sphere with 4 to 11 vertices up to isomorphism by vertex splitting. The counts are 1, 1, 2, 5, 14, 50, 233 and 1249, which match OEIS A000109.
- It runs the proof on three exhaustive families: each of these 1555 triangulations; each triangulation with one vertex deleted (16687 near-triangulations); and, for up to 10 vertices, each of those with one further boundary vertex or boundary edge deleted (28032 more). The last family includes graphs that are disconnected, have bridges or have cut vertices.
- It runs the proof on 1000 random near-triangulations, from 7 to 59 vertices after the deletions (seed 20261202).
- At each step it checks what the proof claims there:
  - each reduction (disconnected graph, bridge, cut vertex, deleting an edge between two high boundary vertices, contracting a low–low boundary edge of type (3,3) or (2,3)) gives a smaller near-triangulation, and the good coloring of the smaller graph lifts to a good coloring of the larger one;
  - in the alternating case, the core and its pairs are as described, exceptional vertices occur only as Lemma 3 says, and the protected edges are never chosen;
  - Lemma 1's hypotheses hold where it is applied; each exchange step lowers the stated quantity and each extension step enlarges the matching;
  - the selected edges are distinct, at most one lies on each bounded face of the core, each has an end in R₀, and no replacement diagonal is a loop;
  - the 4-coloring of the auxiliary graph satisfies claims (C1), (C2) and (C3); claim (C4) is checked only through its use in the Claim below;
  - the low-vertex rule never needs more than three forbidden colors (the Claim |X ∪ Y| ≤ 3), so a fourth color is always free;
  - the final map is a good coloring: every vertex sees at least min{deg v, 3} colors.
- Where the proof applies the Four Color Theorem to an auxiliary planar graph, the verifier finds a proper 4-coloring by exhaustive search instead.
- The output counts how often each step of the proof was used, so every branch is shown to run.

These finite checks only cross-check the argument. The written proof, which was checked by hand, covers the general case. The verifier does not check the Four Color Theorem or the planarity of the auxiliary graph, and on graphs this small one condition of the low-vertex rule (A ∉ Θ in the definition of Y_ℓ) is never needed: removing it does not make any check fail.

Its output:

~~~
{"confirmed": true, "matching_self_tests": 300, "triangulations_by_order": {"4": 1, "5": 1, "6": 2, "7": 5, "8": 14, "9": 50, "10": 233, "11": 1249}, "exhaustive": {"triangulations_up_to_order": 11, "triangulations_checked": 1555, "vertex_deleted_triangulations_checked": 16687, "one_further_boundary_deletion_checked": 28032}, "random": {"instances": 1000, "orders": [7, 59]}, "steps_exercised": {"alternating": 28491, "base_case": 10071, "bridge": 10022, "contract_2_3": 31600, "contract_3_2": 14605, "contract_3_3": 46660, "cut_vertex": 14557, "delete_high_high_edge": 72716, "disconnected": 260, "exceptional_vertex": 247, "lemma_exchange_inside": 760, "lemma_exchange_outside": 188, "lemma_extension_steps": 4037, "low_with_two_duties": 18377, "pair_edge_replaced": 247, "triangle": 15041, "triangulation": 18620}, "seconds": 62.2}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
