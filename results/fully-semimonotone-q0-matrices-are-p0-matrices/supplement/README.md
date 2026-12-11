# Supplementary material: computational checks

This folder accompanies the paper *Fully semimonotone Q0-matrices are P0-matrices* (Ian Mogensen, 2026;
[doi:10.5281/zenodo.25083711](https://doi.org/10.5281/zenodo.25083711)).
The proof in the paper does not depend on any computation. The checks here test the statements of the
paper independently, in exact rational arithmetic, on concrete matrices.

Requirements: Python 3.8 or later, standard library only. No floating point is used anywhere.

## Quick start

```
python run_all.py            # full run: 253 members x 2 parameter pairs, 24 controls, examples (minutes)
python run_all.py --quick    # 42 matrices x 1 parameter pair
```

The script prints a summary and ends with `ALL CHECKS PASSED` (exit code 0) when every check succeeds.

## Files

| File | Purpose |
|---|---|
| `stone_kit.py` | Exact LCP toolkit: solvability and feasibility of `q(t) = a + t b` for all large `t`, exact phase-1 simplex, semimonotonicity and full semimonotonicity tests, principal pivot transforms. `python stone_kit.py selftest` runs its self-test. |
| `parity.py` | `python parity.py M.json [eta rho]`: prints `N`, `H`, `V`, the verdict (S = solvable, W = feasible and unsolvable, I = infeasible) of each test vector `q_J(t)`, and the alternating sum. |
| `audit.py` | `python audit.py M.json [eta rho]`: checks every internal claim of Section 4 on one matrix (see below) and prints one JSON line. Written by an independent reviewer during the audit, then adapted to this folder. |
| `examples.py` | Recomputes every example of Section 5, listing for each `J` the complementary cones that contain `q_J(t)`. |
| `run_all.py` | Runs all of the above. |
| `data/members/` | 40 members of the classes `C(m,p)` (m in {4,5,6}, p in {1,...,4}), all exactly verified to be fully semimonotone. |
| `data/random/` | 210 further fully semimonotone members with m = 2..5 and p = 1..3, generated at random by the second reviewer. 26 of them have `H` nonempty. |
| `data/controls/` | 24 matrices of the same block shape (signed cycle, even number of positive signs) that are **not** fully semimonotone, also from the second reviewer. They are not covered by the theorem. `run_all.py` confirms each fails E0^f and reports its alternating sum, which is 0 or 1 for most of them. |
| `data/examples/` | `x8.json` (Example 5.4); `genericity.json` (Example 5.3); `caseA_H.json`, a member with `m = 5`, `p = 4` and `H = {2}` in which Case (a) of Lemma 4.4 occurs with cancelling index `i = 2 ∈ H`, constructed by the first reviewer. |

Matrix files contain either `{"s": [...], "C": [[...]], "R": [[...]], "D": [[...]]}` (block form, with the core
block the signed cycle with entries `s`) or `{"m": m, "matrix": [[...]]}` with entries given as rationals.

## What `audit.py` checks (per matrix, per parameter pair)

1. **Genericity.** Every vector of the family `L` (all rows of `G_S^{-1}` for nonsingular `S`, and one
   left null vector for each singular `S`) is nonzero on every `q_J(t)` for large `t`. If this fails, it reports
   `eta nongeneric` or `rho nongeneric`. The paper chooses parameters so that it cannot fail.
2. **Lemma 4.2.** Every `q_J(t)`, for `J ⊆ V`, is feasible.
3. **Lemma 4.3.** Each `q_J(t)` lies in at most one nonsingular cone and in no singular cone.
4. **Lemma 4.4, Case (a).** For each nonsingular `S` whose leading vector `λ` is nonnegative and has a positive core
   coordinate, it checks the following. The rows `k ∈ Z` have `(G^{-1})_{kE} = 0` and `(G^{-1})_{ki} = 0`. The
   cancelling index `i` lies in `V`. The map `J ↦ J △ {i}` preserves coverage.
5. **Lemma 4.4, Case (b).** Only `S = ∅` and `S = α` occur, and they cover exactly `J = ∅` and `J = P`.
6. **Equation (6).** The cone count agrees with the toolkit's independent solvability decision for every `J`.
7. **Theorem 4.1.** The alternating sum `Σ_J (-1)^{|J|} σ(J)` equals 2.

A line passes when `n_problems = 0` and `alt_sum = 2`.

## Results obtained

`run_all.py` was run from a clean copy of this folder before release; the output is in `run_all.expected.txt`.
In addition, during the audits:

* The first reviewer checked all 40 members, and 48 further random members at `(eta, rho) = (17/13, 23/19)`.
  The alternating sum was 2 every time, and no vertex was covered twice.
* The first reviewer also searched directly, without the parity construction, over:
  * all 3×3 matrices with entries in {−1,0,1};
  * all 4×4 matrices with entries in {0,1};
  * 21,000 random sparse matrices of orders 4 and 5.

  Every one of the 6,734 matrices found to be fully semimonotone with a negative principal minor has an
  explicit feasible `q` with `LCP(q,M)` unsolvable.
* The second reviewer applied a random valid pivot transform, a permutation and a positive row scaling to members
  (432 matrices). The reduction of Theorem 3.2 recovered a signed-cycle core every time.
* **Non-generic parameters.** At `eta = 1`, `genericity.json` is flagged as non-generic: some vertices lie in
  two nonsingular cones and one singular cone. This is Example 5.3, and `examples.py` shows it. The alternating
  sum still happens to be 2.
* **Matrices outside the class.** For matrices that are not fully semimonotone, the alternating sum can be 0 or 1 (on the 24 controls: 0 three times, 1 eighteen times, 2 three times):
  see `data/controls/` and the 3×3 matrix of Example 5.2, which gives 1. On those controls, interior uniqueness
  (Lemma 2.5) fails, and `audit.py` reports it as "two interior cones".
* **Further independent reviews.** Two further reviews, by Gemini models, also found no error.
  * The third review checked the 40 members and 91 further random members with m = 2, 3. It also verified
    the pivot identities on 5,064 triples. A direct search found 1,074 fully semimonotone non-P0 matrices of order
    at most 5, and every one has an explicit witness.
  * The fourth review re-implemented the toolkit independently in Node.js, with exact BigInt rationals. It checked the
    40 members and 898 further random members, 203 of which violate a technical condition (used in an earlier approach) that the theorem does not need.
    On 380 random fully semimonotone non-P0 matrices of order at most 5, it ran the full reduction of Theorem 3.2,
    then the parity witness, then pulled the witness back to the original matrix. There were no failures.

The scripts for the reviewers' direct searches are not included; they are not needed to reproduce the
statements above.
