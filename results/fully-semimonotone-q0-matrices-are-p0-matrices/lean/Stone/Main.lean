/-
  Stone's conjecture: every fully semimonotone Q0-matrix is a P0-matrix.
-/
import Stone.Reduction

namespace Stone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Stone's conjecture** (paper, Theorem 1.1). -/
theorem stone_conjecture (M : Matrix n n ℝ) (hE : IsE0f M) (hQ : IsQ0 M) : IsP0 M := by
  by_contra hP
  obtain ⟨X, hXE, hXQ, D, hev⟩ := exists_cycle_counterexample hE hQ hP
  exact D.not_isQ0 hXE hev hXQ

end Stone
