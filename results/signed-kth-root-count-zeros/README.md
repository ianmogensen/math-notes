# Zeros of the signed count of k-th roots of permutations

Let T_k(c) be the signed count of permutations π of c points with π^k = 1. If c ≥ 2 and T_k(c) = 0, then c(c−1) divides k. This proves Rivera's Conjecture 1.4 (arXiv:2611.38356v1), which the source states for even k and proves for c ≤ 40. The proof covers every k ≥ 1. It follows from an exact formula: for a prime p with q = p^(v_p(k)+1), c ≥ q and c ≡ 0 or 1 (mod q), we have v_p(T_k(c)) = v_p(c!) − (v_p(k)+1)·N − v_p(N!), where N = ⌊c/q⌋.

Read the [note](paper.pdf). Source: [On the parity of kth roots of permutations (Rivera, 2026)](https://arxiv.org/abs/2611.38356v1), Conjecture 1.4.

## Witness

This result is a proof, so there is no extremal object. [WITNESS.json](WITNESS.json) records the reference data the verifier cross-checks against:

- `definition`: the definition of T_k(c).
- `source_values`: values of T_k(c) stated in the source (T_2(9) = 28, T_4(9) = 6832, T_6(9) = −1764, T_72(9) = 0, T_12(4) = 0, T_56(8) = 2688).
- `known_zero_rules`: the source's facts that T_k(2) = 0 for even k and that T_k(3) = 0 exactly when 6 | k.
- `exhaustive_c_max`: the largest c in the exhaustive check (30).
- `series_checks`: the values of k, the primes and the truncation degree used to check the generating-function factorization in the proof.

## Verification

From this directory:

~~~sh
python verify.py
~~~

`verify.py` uses exact integer and rational arithmetic and needs only the Python standard library. It checks, in order:

- **The recurrence:** it computes T_k(c) from c·a_c = Σ_{g|k, g≤c} (−1)^(g+1) a_(c−g), where a_c = T_k(c)/c!. It compares this with brute-force enumeration of S_c for k = 1..12 and c = 0..7 (96 pairs).
- **The source's values:** the six listed values, and the two zero rules for every even k < 400.
- **Exhaustive check for c ≤ 30:** T_k(c) for c ≤ 30 depends only on gcd(k, lcm(1..30)), and c(c−1) divides lcm(1..30). So running over all 7,680 divisors k of lcm(1..30) covers every k. For each such k and each 2 ≤ c ≤ 30 it confirms that T_k(c) = 0 implies c(c−1) | k (40,563 zeros found, all consistent). For every prime p ≤ c meeting the Theorem's hypotheses it confirms T_k(c) ≠ 0 and that the valuation formula holds exactly (255,616 cases).
- **The factorization in the proof:** for k in {1, 2, 4, 6, 12, 24, 36, 45, 72, 360} and p in {2, 3, 5}, it builds W(t) and C(u) exactly as in the note, truncated at degree 60. It confirms exp(A_k(t)) = W(t)·C(t^q), that W is p-integral with W = 1 + t + O(t²), that X is p-integral with [u]X = 1, and that v_p([u^n]C) = −((f+1)n + v_p(n!)) for every n in range.

The proof in the note covers all k and c; the finite checks are independent cross-checks. The automated referee stage of the search pipeline did not complete for this result (rate limit). The proof was audited by hand, step by step, instead.

Its output:

~~~
{"confirmed": true, "brute_force_pairs": 96, "source_values": 6, "exhaustive": {"c_range": [2, 30], "k_divisors_of_lcm": 7680, "zeros_found": 40563, "c_values_with_zeros": [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], "valuation_identities_checked": 255616}, "factorization_checks": 30}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
