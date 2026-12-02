# Minimum abelian Cayley hosts of square grids

The least order of a finite abelian group with a Cayley graph containing the r×r grid P_r □ P_r as an induced subgraph is η(P_r □ P_r) = r(r+2), for every r ≥ 3. This answers Problem 6 of Fokam Souop and Bitjoka (arXiv:2611.38607v1, §9), which was open for every r ≥ 5. The note gives a written proof for all r ≥ 3. The key step is that, for r ≥ 4, every induced embedding of the grid into a 4-regular abelian Cayley graph is affine.

Read the [note](paper.pdf). Source: [Minimum abelian Cayley hosts: complete multipartite graphs, double stars, and a lower bound for the tree problem of Babai and Sós (Fokam Souop–Bitjoka, 2026)](https://arxiv.org/abs/2611.38607v1), §9, Problem 6, with Proposition 4.4 for the bounds.

## Witness

The optimal host is the source's construction: Z/r(r+2)Z with connection set S = {±1, ±(r+1)} and labelling (i, j) ↦ i + (r+1)j. The lower bound is a proof. Its one finite case analysis, r = 3, uses two tables, which are stored in the witness file so they can be recomputed.

[WITNESS.json](WITNESS.json) contains:

- `host`: the optimal host and labelling.
- `host_r_range`: the range of r for which the verifier checks the host directly (3..25).
- `exhaustive_r`: the values of r for which the verifier searches every smaller host (3, 4, 5, 6).
- `r3_orbit_table`: for each group (`group` gives its cyclic factors; `[2, 6]` is Z/3 × (Z/2)², encoded as in `encoding_K`) and each degree, `R` lists the inverse-class representatives of one connection set per automorphism class. `maxima` gives the largest number of distinct two-bit corner masks, or `null` where there is no independent set of four arms. This is the first table of the note's r = 3 section.
- `r3_mask_rows`: for the four classes that reach four masks, the labels y with their two-bit masks m(y), and the two forced corners that are adjacent. This is the second table.
- `encoding_K`: the integer encoding of Z/3 × (Z/2)².

## Verification

From this directory:

~~~sh
python verify.py
~~~

`verify.py` needs only the Python standard library. It checks, in order:

- **The host:** for r = 3..25 it confirms that the labelling is an induced embedding of P_r □ P_r into Cay(Z/r(r+2)Z, {±1, ±(r+1)}), testing all pairs of grid vertices.
- **The edge count:** for r = 3..200 and every order N with r² ≤ N < r(r+2), it computes the degrees d ≥ 5 allowed by the bound d·r² − 4r(r−1) ≤ d(N − r²) and the parity of N·d. The only survivors are (N, d) = (14, 5) and (14, 6) at r = 3, and (34, 5) at r = 5. It also confirms that d = 4 forces N ≥ r² + r.
- **Exhaustive search, r = 3, 4, 5, 6:** for every abelian group of every order N with r² + r ≤ N < r(r+2), every degree the edge count allows, and every connection set S = −S of that size, it runs a backtracking search for an induced embedding (with f(0,0) = 0 by vertex-transitivity) and confirms that none exists. That covers 93, 233, 35,331 and 1,806 connection sets. As a control, the same search does find the host of order r(r+2).
- **The r = 3 tables:** it recomputes the automorphism classes of connection sets, the maxima and the label-mask pairs by the rules stated in the note. It confirms they match `r3_orbit_table` and `r3_mask_rows`, and that in each of the four rows the forced corners include an adjacent pair.

The proof in the note covers every r ≥ 3. The exhaustive searches for r = 4, 5, 6 independently confirm Lemma 1 (degree four) and Lemma 2 (order 34) in those cases; they are not used by the proof, which does not depend on computation for any r ≥ 4.

Its output:

~~~
{"confirmed": true, "host_checked_r": [3, 25], "counting_exceptions_r_le_200": {"3": [[14, 5], [14, 6]], "5": [[34, 5]]}, "exhaustive": {"3": {"orders": [12, 14], "group_degree_cases": 6, "connection_sets": 93}, "4": {"orders": [20, 23], "group_degree_cases": 5, "connection_sets": 233}, "5": {"orders": [30, 34], "group_degree_cases": 12, "connection_sets": 35331}, "6": {"orders": [42, 47], "group_degree_cases": 8, "connection_sets": 1806}}, "r3_tables": true}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
