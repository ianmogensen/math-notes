# Connected graphs with equal zero forcing and fractional zero forcing numbers and unbounded fort-number gap

For every k ≥ 1 we construct a connected graph H_k on 11k+3 vertices with Z*(H_k) = Z(H_k) = 2k+1 and ft(H_k) = k+1, where Z is the zero forcing number, Z* the fractional zero forcing number and ft the fort number. So Z − ft is unbounded on connected graphs with Z* = Z, which answers Question 6.2 of Mojallal (arXiv:2612.08785) affirmatively; Mojallal's Theorem 5.2 obtained the unbounded gap with disjoint unions.

Read the [note](paper.pdf). Source: [On two open problems concerning fractional zero forcing](https://arxiv.org/abs/2612.08785), Question 6.2.

## Construction

The gadget E is Mojallal's 11-vertex graph G_{2,2}: a triangle a, b, c; the paths a, x1, x2, x3, c and b, y1, y2, y3, c; and leaves alpha on a and beta on b. The graph H_k consists of k disjoint copies of E, a hub h adjacent to alpha and beta in every copy, and two leaves u, v adjacent only to h.

- Zero forcing set of size 2k+1: u together with alpha and x1 in every copy. The forces are u → h; in each copy alpha → a, x1 → x2 → x3 → c, a → b, c → y3 → y2 → y1, b → beta; then h → v.
- Fractional fort packing of weight 2k+1: weight 1/2 on each of the forts {a, alpha, beta, x2, x3}, {b, alpha, beta, y2, y3}, {c, x1, y1, x2, y2}, {c, x1, y1, x3, y3} in every copy, and weight 1 on {u, v}.
- k+1 disjoint forts: {a, alpha, beta, x2, x3} in every copy and {u, v}. The note proves that no k+2 disjoint forts exist.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier uses only the Python standard library. It checks, in order:

- the gadget E: both forcing sequences of the note are legal, the four listed sets are forts and cover each vertex at most twice, E has exactly 164 forts and no two of them are disjoint, and Z(E) = 2 by trying all smaller sets;
- for 1 ≤ k ≤ 6: H_k has 11k+3 vertices, the zero forcing sequence of size 2k+1 above is legal, the 4k+1 sets of the packing are forts with every vertex load at most 1 and total weight 2k+1, and the k+1 listed forts are forts and pairwise disjoint;
- H_1 exhaustively: it has 824 forts (31 of them minimal), the largest family of pairwise disjoint forts has 2 members, and Z(H_1) = 3 by trying all sets of size at most 2.

These are finite cross-checks; the written proof covers every k. The verifier does not check novelty. It runs in about 2 seconds.

Output:

~~~
{"confirmed": true, "gadget": {"vertices": 11, "forts": 164, "max_disjoint_forts": 1, "zero_forcing_number": 2}, "H_k_certificates_k": [1, 2, 3, 4, 5, 6], "H_1": {"vertices": 14, "forts": 824, "minimal_forts": 31, "max_disjoint_forts": 2, "zero_forcing_number": 3}}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
