# Higher degree does not imply larger squared effective resistance in resistance-regular graphs

We construct an explicit connected simple resistance-regular graph on 851,848,401,911,808 vertices with two vertex-transitive layers of degrees 38,262,468,416,234 and 38,262,468,416,233 in which the higher-degree vertices have a strictly smaller sum of squared effective resistances. This disproves Conjecture 7.6 of Khan and Haidar (arXiv:2611.21670).

Read the [note](paper.pdf). Source: [Resistance-regular graphs need not be regular](https://arxiv.org/abs/2611.21670), Conjecture 7.6.

## Counterexample

Let m = 6,655,065,639,936 and take vertex set V = {0, 1} x Z_2^6 x Z_m (n = 128m = 851,848,401,911,808), writing XOR offsets as integers delta in {0, ..., 63}. For 0 < p < m, the cyclic fiber rule joins fiber coordinates z, z' in Z_m when z - z' lies in {+/-1, ..., +/-(p/2)} mod m (for even p) or {0, +/-1, ..., +/-((p-1)/2)} mod m (for odd p). Edges are defined by four disjoint undirected rules:

- Within each fiber (same layer, delta = 0): independent set in layer 0, clique K_m in layer 1.
- Full joins within a layer (same layer, odd delta): complete bipartite joins K_{m,m} at delta in {1, 3, 5, 7, 9} (layer 0) and delta in {1, 3, 17, 33} (layer 1).
- Cyclic joins within a layer (same layer, nonzero even delta): cyclic count 4,159,013,398 if the 8-bit of delta is 0 and 15,647,729,578 if the 8-bit of delta is 1, plus 237,680,915,712 at delta in {16, 32, 48} and plus 3,327,532,819,968 at delta = 4.
- Cyclic joins between layers (opposite layers, all delta in 0..63): cyclic count 12,775,550,533 if the 8-bit of delta is 0 and 7,031,192,443 if the 8-bit of delta is 1.

Because layer 0 has 5 full joins and independent fibers while layer 1 has 4 full joins and clique fibers K_m, the vertex degrees satisfy d_0 = d_1 + 1, while the restriction of the Laplacian L to fiber-zero-sum vectors commutes identically with layer exchange. Hence resistance-regularity and the sign of S_2(u_0) - S_2(u_1) reduce exactly to the 128-vertex quotient weighted Laplacian B.

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier uses only the Python standard library and checks, in order:

- all adjacency parameters satisfy the parity, disjointness, and 0 < p < m bounds guaranteeing a connected simple undirected graph;
- exact vertex degrees d_0 = 38,262,468,416,234 and d_1 = 38,262,468,416,233 = d_0 - 1;
- exact rational Walsh-Hadamard 2x2 blocks of the 128-vertex quotient weighted Laplacian B across all 64 characters (confirming positive definiteness for j != 0 and c_0 = 2/21 at j = 0);
- direct matrix-vector verification that the Fourier-constructed B^+ satisfies B * B^+ = I - J/128 and B^+ * 1 = 0 on the explicit 128-vertex quotient, and that the column squared norms match the Fourier ((B^+)^2) diagonals;
- exact equality of the B^+ diagonals in both layers (proving resistance-regularity) and strict negativity of S_2(u_0) - S_2(u_1) = (4/m^3) * (((B^+)^2)_00 - ((B^+)^2)_11);
- a brute-force 48-vertex toy-graph cross-check (exact rational inversion of L + J/48 on the same layer/fiber template) confirming the 1/m^2 and 1/m^3 quotient transfer formulas.

It does not check literature novelty or construct the 851-trillion-vertex adjacency matrix explicitly; the subspace reduction from the full graph to the 128-vertex quotient is proved in the note.

Output:

~~~
{"confirmed": true, "details": "Connected simple graph on n=851848401911808 vertices with d0=38262468416234 > d1=38262468416233: exact quotient B^+ diagonal equals 26735057412312659331902757/70726623381236337359257600 in both layers (confirmed against explicit 128x128 B*B^+=I-J/128), exact S_2(u_0)-S_2(u_1)=-79330710641954551033/498372979860304079688067754595711369100345394006505553920000 < 0, and 48-vertex brute-force transfer cross-check passed."}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
