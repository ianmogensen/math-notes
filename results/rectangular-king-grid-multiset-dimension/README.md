# Three landmarks never resolve a rectangular king grid

For all m, n ≥ 5 the king grid P_m ⊠ P_n has multiset dimension at least four: for every set of three vertices, two distinct vertices have the same multiset of distances to it. Allikvere proved this for squares, giving mdim(P_n ⊠ P_n) = 4 for n ≥ 5, and noted that the lower bound plausibly extends to all rectangles with both sides at least five (arXiv:2607.28813, §12). This note proves it for non-square rectangles and recalls Allikvere's argument for squares.

Read the [note](paper.pdf). Source: [Allikvere, The Multiset Dimension of Graphs: Extremal Values and King Grids, arXiv:2607.28813](https://arxiv.org/abs/2607.28813), §12 (Beyond squares: rectangular king grids).

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier needs only the Python standard library and runs in about 20 seconds. In order:

- For each of 40 king grids P_m ⊠ P_n with 5 ≤ n ≤ m, from 5×5 up to 120 vertices, including m up to 2n+1 for n ≤ 7 (so both the cases m < 2n − 1 and m ≥ 2n − 1 of the proof occur), it checks every set of three landmarks and confirms that two distinct vertices have the same multiset of distances. That is 3,738,535 sets in all.
- As a control it searches the 5×5 king grid for a set of four landmarks that does resolve every pair of vertices, and prints the one it finds. This shows that the search detects resolving sets when they exist.

These finite checks are cross-checks only. The written proof covers all m, n ≥ 5 and was checked by hand. The verifier does not run the individual constructions of the proof.

Its output:

~~~
{"confirmed": true, "king_grids_checked": ["5x5", "6x5", "7x5", "8x5", "9x5", "10x5", "11x5", "6x6", "7x6", "8x6", "9x6", "10x6", "11x6", "12x6", "13x6", "7x7", "8x7", "9x7", "10x7", "11x7", "12x7", "13x7", "14x7", "15x7", "8x8", "9x8", "10x8", "11x8", "12x8", "13x8", "14x8", "15x8", "9x9", "10x9", "11x9", "12x9", "13x9", "10x10", "11x10", "12x10"], "three_landmark_sets_checked": 3738535, "control_resolving_set_5x5": [[0, 0], [0, 1], [0, 4], [4, 0]], "seconds": 20.3}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
