# A 20-vertex tree counterexample to Conjecture 3.3 of arXiv:2612.02839 on vertex-weighted burning

Conjecture 3.3 of Abdoli Masinan, Ataiy, Mehrabiun and Rahmani (arXiv:2612.02839) states that every connected vertex-weighted graph satisfies b_w(G) ≤ ⌈√(n·w_max)⌉. We give a counterexample: a 20-vertex tree in which every vertex has delay 5. Its vertex-weighted burning number is 11, while the conjectured bound is ⌈√100⌉ = 10. The tree is a path of four hubs, with two pendant paths of length two attached to each hub. A short counting argument proves the lower bound, and an explicit schedule proves the upper bound.

Read the [note](paper.pdf). Source: [Abdoli Masinan, Ataiy, Mehrabiun and Rahmani, Vertex-Weighted Graph Burning: Bounds and Algorithms, arXiv:2612.02839](https://arxiv.org/abs/2612.02839v1), Conjecture 3.3.

## Counterexample

The counterexample is a tree on 20 vertices in which every vertex has delay 5. Start with a path of four hubs h0 - h1 - h2 - h3. Attach two pendant paths of length two to each hub, h_i - a_ij - t_ij for j = 0, 1. This gives 4 hubs, 8 middle vertices and 8 tips. The conjectured bound is ⌈√(20·5)⌉ = 10, but the vertex-weighted burning number is 11.

The file `counterexample.json` encodes it as follows:

- `vertex_count`: 20.
- `vertex_weights`: a list of 20 delays, all equal to 5.
- `max_weight`: 5.
- `edges`: the 19 edges of the tree as pairs of vertex ids. The hubs h0..h3 are ids 0..3. The middle vertex a_ij has id 4 + 4i + 2j, and the tip t_ij has id a_ij + 1. For example, a_00 = 4, t_00 = 5, a_31 = 18 and t_31 = 19.
- `description`: a prose description of the tree and of this numbering.
- `conjectured_bound_ceil_sqrt_n_wmax`: 10, the value of ⌈√(n·w_max)⌉.
- `weighted_burning_number`: 11.
- `optimal_schedule_round_to_source_vertex`: a schedule that completes in round 11. It maps each round to the vertex id selected as a source in that round: round 1 → 1 (h1), 2 → 16 (a30), 3 → 18 (a31), 4 → 4 (a00), 5 → 6 (a01), 6 → 12 (a20), 7 → 15 (t21). No sources are selected in rounds 8–11.
- `activation_round_per_vertex`: the first activation round of each vertex id 0..19 under that schedule. The largest entry is 11.
- `infeasibility_reason_at_10_rounds`: a brief prose summary of why no schedule finishes by round 10. The note gives the complete argument, which counts the 8 tips and the 8 middle vertices.

The counterexample is in [counterexample.json](counterexample.json).

## Verification

From this directory:

~~~sh
python verify.py
~~~

`verify.py` reads `counterexample.json` and runs these checks in order:

- **Parsing.** It loads the file and rejects any duplicate JSON keys.
- **Delays.** It checks that `vertex_weights` is a nonempty list of positive integers, that `vertex_count` equals its length (20) and that `max_weight` equals its maximum (5). It also checks that all delays are equal and lie in the range 1 ≤ W < n.
- **Tree.** It checks that every edge is a valid pair of distinct vertex ids with no repeated edges. A search from vertex 0 confirms the graph is connected, and there are exactly n − 1 = 19 edges, so the graph is a tree.
- **Bound.** It computes ⌈√(n·W)⌉ = 10 with exact integer arithmetic and checks that it equals `conjectured_bound_ceil_sqrt_n_wmax`.
- **Lower bound (no cover by round 10).** For the 10 source rounds it computes the radii ⌊(10 − i)/5⌋ and confirms they are 1 for i = 1..5 and 0 for i = 6..10.
  - It then tries all 15,504 five-element vertex sets as the centres of the five radius-1 closed neighbourhoods. The largest union is 14 vertices.
  - That leaves at least 6 vertices for only 5 singleton slots, so no cover exists by round 10. Repeated or fewer centres are covered by this search, because they are contained in some five-element set.
- **Upper bound (schedule).** It checks that every source round lies in 1..11 and every source is a valid vertex id.
  - It simulates the round-by-round process from the source's definition, with delay 5. Each selected source must be inactive at the start of its round, and a vertex activated in round t activates its neighbours in round t + 5.
  - It checks that every vertex is active by round 11, that the completion round is exactly 11, and that the simulated first activation rounds match `activation_round_per_vertex` entry by entry.
- **Burning number.** It checks that `weighted_burning_number` equals 11.
- **Output.** The latest run printed: n = 20, w_max = 5, bound 10; 15,504 center sets checked; maximum coverage 14, leaving at least 6 vertices for 5 singleton slots; the schedule completes in round 11, so b_w = 11.

What it does not check:

- **Covering lemma.** The lower bound depends on the source's covering characterization (Section 2 of arXiv:2612.02839v1). In the uniform-delay case, it says a schedule finishing by round B gives a cover by balls of radius ⌊(B − i)/W⌋. The script uses this lemma but does not prove it; the note proves the case it needs in a few lines.
- **Text fields.** It does not read the prose fields `description` and `infeasibility_reason_at_10_rounds`.
- **Other inputs.** It does not consider other weightings of the tree or any other graphs.
- **Literature.** It does not check whether the result has appeared before.

The verifier needs only the Python standard library. Its output:

~~~
{"confirmed": true, "details": "n=20, w_max=5, conjectured bound=10. Checked 15504 early center sets. Their maximum coverage is 14, leaving at least 6 vertices for 5 singleton slots. The legal schedule completes in round 11, so b_w=11."}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
