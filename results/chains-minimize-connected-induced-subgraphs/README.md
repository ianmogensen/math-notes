# Chains minimise the number of connected induced subgraphs among graphs with a given number of cut vertices

We prove Conjecture 1 of Alghafri and Dossou-Olory (arXiv:2612.00029). Let N(G) be the number of nonempty vertex sets of G that induce a connected subgraph. For n ≥ 3 and 1 ≤ c ≤ n − 2, among the connected graphs of order n with exactly c cut vertices, the least value of N is M(n, c), the least value over chains, and the minimisers are exactly the chains attaining it. A chain is a path whose two ends carry a pendant edge, a fork or a cycle. The source proved the cases c ≤ 4 and c ≥ n − 4 and checked all orders n ≤ 12 by computer.

Read the [note](paper.pdf). Source: [Graphs with a given number of cut vertices and the fewest connected induced subgraphs](https://arxiv.org/abs/2612.00029), Conjecture 1 (§1.2).

## Verification

From this directory:

~~~sh
python verify.py
~~~

The verifier uses only the Python standard library and exact integer counts. It checks, in order:

- the chain formula for N(Ch(a, c, b)) (equation (1.1) of the source, recovered from Lemma 1 of the note), against direct enumeration of connected sets, for 1 ≤ c ≤ 6 and 2 ≤ a ≤ b ≤ 8, together with the order and the number of cut vertices of each chain; and the source's reference values 148, 141, 141 at (n, c) = (12, 6) and 171, 161, 160 at (13, 7) for a = 2, 3, 4;
- the arm counts h(k, p) and s(k, p) of Lemma 1 for 0 ≤ k ≤ 6 and 1 ≤ p ≤ 7;
- the three bounds of Lemma 2 (pairs, single vertices, total; Lemmas 2.6, 2.8 and Corollary 2.9 of the source) on every 2-connected graph with 3 to 6 vertices (70 graphs up to isomorphism), at every vertex and every pair;
- Lemma 4 on every 2-connected block with 3 to 5 vertices, every set of child attachment vertices, a range of child arms (shafts up to length 2, gadgets up to a 4-cycle) and outside arms satisfying condition (2): the replacement keeps the order and the number of cut vertices and strictly lowers N (14331 cases);
- Lemma 5 for 0 ≤ k, l ≤ 3 and 1 ≤ p, q ≤ 4 with several outside arms satisfying its hypothesis: N never increases, and ties occur only in the equality cases named in the proof (800 cases, 12 ties);
- exhaustively over all labelled connected graphs with n ≤ 6 vertices and each 1 ≤ c ≤ n − 2: the minimum of N is M(n, c), and the minimisers up to isomorphism are exactly the chains attaining it.

These finite checks are cross-checks of the lemmas; the written proof covers all n and c. The verifier does not check novelty. It runs in about a minute.

Output:

~~~
{"confirmed": true, "chain_formula_cases": 168, "chain_counts": {"n=12,c=6 (a=2,3,4)": [148, 141, 141], "n=13,c=7 (a=2,3,4)": [171, 161, 160]}, "arm_count_cases": 49, "two_connected_blocks_checked": 70, "block_compressions_checked": 14331, "cut_merges_checked": 800, "cut_merge_ties": 12, "exhaustive_minimum_by_n_c": {"3,1": 6, "4,1": 11, "4,2": 10, "5,1": 20, "5,2": 17, "5,3": 15, "6,1": 33, "6,2": 28, "6,3": 24, "6,4": 21}}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
