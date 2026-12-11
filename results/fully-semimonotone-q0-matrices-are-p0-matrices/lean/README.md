# Lean 4 formalization

This folder is a complete Lean 4 + Mathlib proof of the main theorem. It contains no `sorry`.

```lean
theorem Stone.stone_conjecture {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    IsE0f M → IsQ0 M → IsP0 M
```

`#print axioms Stone.stone_conjecture` reports only Lean's standard axioms:
`propext`, `Classical.choice`, `Quot.sound`.

## Definitions

All definitions are in `Stone/Basic.lean` (about 50 lines). They are the only part that must be checked by hand.

- `principalMinor M S` is `det M_SS`, with the empty minor equal to 1.
- `IsP0`: every principal minor is ≥ 0.
- `IsE0` (semimonotone): every nonzero `z ≥ 0` has some `k` with `z_k > 0` and `(Mz)_k ≥ 0`.
- `IsPPTOf M P α`: `P` is the principal pivot transform of `M` at `α`. It is defined by the exchange identity `P (w_α, z_ᾱ) = (z_α, w_ᾱ)` for `w = Mz`.
- `IsE0f` (fully semimonotone): every PPT at a nonsingular pivot set is `E0`. This includes the empty pivot set, so `M` itself must be `E0`.
- `Feasible`, `Solvable`, `IsQ0`: the usual LCP notions. `IsQ0` means every feasible `q` is solvable.

## Files

| File | Contents (paper reference) |
|---|---|
| `Stone/Basic.lean` | Definitions |
| `Stone/Exchange.lean` | Pivots: existence, composition, the determinant identity, invariance of `E0^f` and `Q0` (Lemmas 2.2–2.3) |
| `Stone/Cones.lean` | Complementary cones, the support lemma, uniqueness of interior representations (Lemmas 2.1, 2.4, 2.5) |
| `Stone/Parity.lean` | Theorem 4.1: the parity count over the test vectors `q_J(t)` |
| `Stone/Reduction.lean` | Theorem 3.2: reduction by pivot-minimality to a signed cycle block with an even number of positive entries |
| `Stone/Main.lean` | Theorem 1.1 |

## Differences from the paper

- The PPT is characterized by its exchange identity, so there are no block formulas. Lemma 2.2(a) follows by taking determinants of the matrix identity `E_d(M^b) E_b(M) = E_{b△d}(M)`.
- The parity theorem is proved for a weighted cycle with arbitrary nonzero weights on an arbitrary index set. This skips the permutation and scaling normalization of Section 3.
- The constants `ρ, η, t` are chosen by finite root avoidance (nonzero polynomials have finitely many roots) and by eventual-sign arguments as `t → ∞`.

## Building

You need [elan](https://github.com/leanprover/elan). Then run:

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

The toolchain is Lean `v4.30.0` and Mathlib `v4.30.0`; the exact Mathlib commit is pinned in `lake-manifest.json`. With the Mathlib cache in place, building the `Stone` files takes about a minute.
