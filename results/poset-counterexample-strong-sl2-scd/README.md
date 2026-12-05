# Strong sl₂-actions on posets do not imply symmetric chain decompositions

We give an explicit 18-element connected ranked poset with rank vector [1, 3, 5, 5, 3, 1] and 36 cover relations that admits a rational strong sl_2-action, yet admits neither a symmetric chain decomposition (SCD) nor a fractional SCD. This disproves Conjecture 1.2 of Harman, Rosas, Troutman, and Wu (arXiv:2610.24148) and shows that their rank-4 fractional-SCD theorem (Theorem 4.13) does not extend to rank 6.

Read the [note](paper.pdf). Source: [Strong sl2 Actions and Symmetric Chain Decompositions](https://arxiv.org/abs/2610.24148), Conjecture 1.2.

## Counterexample

The poset P = {0, 1, ..., 17} is graded with renormalized rank function omega taking values -5, -3, -1, +1, +3, +5 on:

- P_{-5} = {0}
- P_{-3} = {1, 2, 3}
- P_{-1} = {4, 5, 6, 7, 8}
- P_{+1} = {9, 10, 11, 12, 13}
- P_{+3} = {14, 15, 16}
- P_{+5} = {17}

Its 36 cover relations u < v and exact rational coefficients e_{u,v} (for E) and f_{u,v} (for F) are built directly inside [verify.py](verify.py) and listed in Table 1 of [paper.pdf](paper.pdf):

| Cover (u, v) | e_{u,v} | f_{u,v} | Cover (u, v) | e_{u,v} | f_{u,v} |
| --- | --- | --- | --- | --- | --- |
| (0, 1) | 1 | 8 | (7, 10) | 1 | 9/11 |
| (0, 2) | 1 | -3 | (7, 11) | -63/11 | 175/36 |
| (1, 4) | 1 | 55/9 | (7, 12) | -2/11 | 5/4 |
| (1, 5) | 1 | 8/9 | (7, 13) | 1 | -27/4 |
| (1, 6) | 1 | -3/2 | (8, 9) | 12 | -64/27 |
| (1, 7) | 1 | -8 | (8, 11) | 81/10 | 110/27 |
| (1, 8) | 1 | 27/2 | (8, 13) | -3/2 | -6 |
| (2, 6) | -1 | -4 | (9, 15) | -4/9 | 45/4 |
| (2, 8) | -1/3 | 12 | (10, 14) | -81/55 | -11/3 |
| (3, 4) | 1 | 3 | (10, 15) | -36/55 | 27/4 |
| (3, 6) | -55/27 | 3/2 | (10, 16) | -36/55 | 16/9 |
| (3, 8) | -55/81 | -9/2 | (11, 14) | 1 | -12/5 |
| (4, 11) | 1 | 10/9 | (11, 15) | 1 | 2187/220 |
| (4, 12) | 1 | 9 | (11, 16) | 1 | 144/55 |
| (5, 9) | 1 | -3 | (12, 15) | -1 | -27/22 |
| (5, 11) | 4/5 | 55/9 | (12, 16) | 9/2 | 16/11 |
| (6, 9) | 1/2 | 8/9 | (13, 15) | -1 | -5/4 |
| (7, 9) | -9 | -3 | (16, 17) | 1 | 5 |

The bipartition A = {0, 2, 3, 5, 6, 10, 12, 13, 14, 17} (size 10) and B = {1, 4, 7, 8, 9, 11, 15, 16} (size 8) satisfies |c cap A| <= |c cap B| for all 63 saturated symmetric chains c of P, ruling out any fractional SCD (and hence any SCD).

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier uses only the Python standard library and checks, in order:

- every listed edge increases the rank index by 1 (so the 36 edges are the exact cover relations of P with omega stepping by 2), has nonzero rational E and F entries, and the Hasse diagram is connected;
- the matrices E and F are supported strictly on upward and downward cover relations, respectively, and satisfy EF - FE = H, HE - EH = 2E, and HF - FH = -2F in exact rational arithmetic;
- all 63 saturated symmetric chains of P satisfy |c cap A| <= |c cap B| for the partition P = A union B with |A| = 10 > 8 = |B|, certifying that no fractional SCD exists;
- exhaustive backtracking over all partitions of P into saturated symmetric chains independently confirms there are 0 SCDs.

It does not check literature novelty or whether smaller counterexamples exist on 14 to 17 elements.

Output:

~~~
{"confirmed": true, "details": "Connected 18-element poset with rank vector [1, 3, 5, 5, 3, 1] and 36 cover relations (all E, F nonzero): exact rational [E,F]=H, [H,E]=2E, [H,F]=-2F verified; all 63 saturated symmetric chains satisfy |c cap A| <= |c cap B| with |A|=10 > |B|=8 (no fractional SCD); exhaustive backtracking found 0 SCDs."}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
