# Signed 5-by-5 unimodular matrices with large inverses: a proof of Finch's conjecture

For every integer k ≥ 2, the largest possible entry of the inverse of a 5×5 unimodular integer matrix M with ‖M‖ = k (largest absolute entry) is γ₅⁻(k) = k(4k−1)(4k²−2k+1) = 16k⁴ − 12k³ + 6k² − k. This proves the conjecture for γ₅⁻ stated by Finch in Addendum I of arXiv:2607.07688v4. The note gives a complete written proof of the upper bound, for all k ≥ 2 at once, and an explicit family attaining it.

Read the [note](paper.pdf). Source: [Small Matrices with Large Inverses: Unimodular 4×4 Cases (Finch, 2026)](https://arxiv.org/abs/2607.07688v4), Addendum I, Conjecture on γ₅⁻(k).

## Witness

The witness is the extremal family M_k (k ≥ 2):

```
M_k = [ k    k-1   k     k    -1 ]
      [ k-1  -k    k    -k    -1 ]
      [ k    k   -(k-1) -k    -1 ]
      [ k   -k    -k     k    -1 ]
      [ 0    0     1     1     0 ]
```

Its determinant is −1 for every k. Its leading 4×4 block A_k has determinant F(k) = k(4k−1)(4k²−2k+1), so (M_k⁻¹)₅₅ = −F(k).

[WITNESS.json](WITNESS.json) contains:

- `F_coefficients`: the coefficients of F(k), constant term first: `[0, -1, 6, -12, 16]`.
- `entry_encoding` and `M_k`: each entry of M_k as `[c0, c1]`, meaning the integer c0 + c1·k.
- `det_M_k`: −1.
- `A_k_rows`, `A_k_cols`: the rows and columns of the 4×4 block A_k (the first four).
- `inverse_entry`, `inverse_entry_value`: the inverse entry (5,5), equal to −F(k).
- `k_min`: 2.

## Verification

From this directory:

~~~sh
python verify.py
~~~

`verify.py` uses exact integer and rational arithmetic and needs only the Python standard library. It checks, in order:

- **The witness, symbolically:** it computes det M_k and det A_k as polynomials in k (Leibniz expansion over polynomial entries) and confirms det M_k = −1 and det A_k = 16k⁴ − 12k³ + 6k² − k. It confirms every entry satisfies |entry| ≤ k for all k ≥ 2 and that some entry equals ±k.
- **The witness, numerically:** for k = 2..300 it confirms ‖M_k‖ = k and det M_k = −1. It computes all 25 cofactors and confirms that the largest absolute entry of M_k⁻¹ is exactly F(k).
- **The inequalities of the proof as polynomial identities:** F = k(4k−1)N₁ = k((2k−1)³ + (2k)³). It checks F² − N₀N₂N₁² = k²(8k−15)N₁² and k(4k−1) − N₁ = k − 1 (deficit at least four). It checks N₀N₁ − c² = 12k⁴ and k²(4k−1)² − 12k⁴ = k²(4k²−8k+1) (Fischer case). It checks F minus each Hadamard-case value from the table. Each claimed positive polynomial p is confirmed positive for k ≥ 2 by checking that p(j+2) has nonnegative coefficients and a positive constant term.
- **Cross-check of the deficit-four lemma:** for k = 2..15 it enumerates every 4×4 deficit matrix with total 4 that touches at least three rows. It confirms the largest product of squared row lengths equals N₀N₂N₁² and is below F².
- **Cross-check of the deficit-three case:** it takes every sign matrix S ∈ {±1}^{4×4} normalized to a positive first row and column (512 matrices; negating a row or column of A preserves |det A| and the structure) and all 96 placements of three unit deficits in distinct rows and columns. That is 49,152 configurations. For each it computes det(kS − E) as a polynomial in k. For the 576 Hadamard configurations it confirms the closed form 16k⁴ − 12k³ + 2mk² − (det T′/4)k and the identity det T′ = 2m − 2 + P(1 + (−1)^m). For k = 2..400 it confirms |det| ≤ F(k), with equality only in Hadamard configurations with m = 3.

The proof in the note covers every k ≥ 2; the finite enumerations are independent cross-checks, not part of the argument. The verifier does not check Lemmas 1–2 (gcd of minors, rank of E) beyond these finite cases.

Its output:

~~~
{"confirmed": true, "witness_k_checked": [2, 300], "polynomial_identities": true, "section1_exhaustive_k_max": 15, "section2_exhaustive": {"configurations": 49152, "hadamard_configurations": 576, "extremal_configurations": 192, "distinct_det_polynomials": 64, "k_range": [2, 400]}, "details": "det M_k = -1 and det A_k = 16k^4-12k^3+6k^2-k as polynomials; ||M_k|| = k and ||M_k^-1|| = F(k) for k = 2..300; all inequalities of the proof hold as polynomial identities with nonnegative shifted coefficients; exhaustive finite cross-checks passed"}
~~~

This note is unrefereed. AI tools assisted discovery, drafting, and code.
