/-
  Definitions for Stone's conjecture: E0^f ∩ Q0 ⊆ P0.

  The principal pivot transform is characterised by its defining exchange property instead of
  block formulas: `P` is a PPT of `M` at `α` iff for every `z`, writing `w = M z`,
      P (exch α w z) = exch α z w,
  where `exch α a b` takes `a` on `α` and `b` off `α`.
-/
import Mathlib

open Matrix

namespace Stone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Principal minor `det M_SS` (equal to 1 for `S = ∅`). -/
noncomputable def principalMinor (M : Matrix n n ℝ) (S : Finset n) : ℝ :=
  (M.submatrix ((↑) : S → n) ((↑) : S → n)).det

/-- All principal minors are nonnegative. -/
def IsP0 (M : Matrix n n ℝ) : Prop :=
  ∀ S : Finset n, 0 ≤ principalMinor M S

/-- Semimonotone: every nonzero `z ≥ 0` has an index `k` with `z k > 0` and `(M z) k ≥ 0`. -/
def IsE0 (M : Matrix n n ℝ) : Prop :=
  ∀ z : n → ℝ, (∀ i, 0 ≤ z i) → z ≠ 0 → ∃ k, 0 < z k ∧ 0 ≤ (M *ᵥ z) k

/-- Take `a` on `α` and `b` off `α`. -/
def exch (α : Finset n) (a b : n → ℝ) : n → ℝ :=
  fun i => if i ∈ α then a i else b i

/-- `P` is a principal pivot transform of `M` at `α`. -/
def IsPPTOf (M P : Matrix n n ℝ) (α : Finset n) : Prop :=
  ∀ z : n → ℝ, P *ᵥ exch α (M *ᵥ z) z = exch α z (M *ᵥ z)

/-- Fully semimonotone: every principal pivot transform at a valid pivot set (∅ included) is E0. -/
def IsE0f (M : Matrix n n ℝ) : Prop :=
  ∀ α : Finset n, principalMinor M α ≠ 0 → ∀ P : Matrix n n ℝ, IsPPTOf M P α → IsE0 P

/-- `q` is feasible for LCP(q, M). -/
def Feasible (M : Matrix n n ℝ) (q : n → ℝ) : Prop :=
  ∃ z : n → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (M *ᵥ z + q) i

/-- LCP(q, M) has a solution. -/
def Solvable (M : Matrix n n ℝ) (q : n → ℝ) : Prop :=
  ∃ z : n → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧ z ⬝ᵥ (M *ᵥ z + q) = 0

/-- Feasible implies solvable. -/
def IsQ0 (M : Matrix n n ℝ) : Prop :=
  ∀ q : n → ℝ, Feasible M q → Solvable M q

end Stone
