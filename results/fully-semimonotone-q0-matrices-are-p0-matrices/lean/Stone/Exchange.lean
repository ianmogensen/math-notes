/-
  Principal pivot transforms through the exchange identity (paper, Section 2.2).
-/
import Stone.Basic

open Matrix

namespace Stone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The exchange operation -/

lemma exch_apply (α : Finset n) (a b : n → ℝ) (i : n) :
    exch α a b i = if i ∈ α then a i else b i := rfl

lemma exch_of_mem {α : Finset n} {a b : n → ℝ} {i : n} (h : i ∈ α) : exch α a b i = a i := if_pos h

lemma exch_of_not_mem {α : Finset n} {a b : n → ℝ} {i : n} (h : i ∉ α) : exch α a b i = b i :=
  if_neg h

lemma exch_add (α : Finset n) (a b c d : n → ℝ) :
    exch α (a + c) (b + d) = exch α a b + exch α c d := by
  ext i; by_cases h : i ∈ α <;> simp [exch_apply, h]

lemma exch_smul (α : Finset n) (r : ℝ) (a b : n → ℝ) :
    exch α (r • a) (r • b) = r • exch α a b := by
  ext i; by_cases h : i ∈ α <;> simp [exch_apply, h]

lemma exch_sub (α : Finset n) (a b c d : n → ℝ) :
    exch α (a - c) (b - d) = exch α a b - exch α c d := by
  ext i; by_cases h : i ∈ α <;> simp [exch_apply, h]

@[simp] lemma exch_empty (a b : n → ℝ) : exch ∅ a b = b := by
  ext i; simp [exch_apply]

@[simp] lemma exch_self (α : Finset n) (a : n → ℝ) : exch α a a = a := by
  ext i; by_cases h : i ∈ α <;> simp [exch_apply, h]

@[simp] lemma exch_zero_zero (α : Finset n) : exch α (0 : n → ℝ) 0 = 0 := exch_self α 0

lemma exch_exch_swap (α : Finset n) (a b : n → ℝ) : exch α (exch α a b) (exch α b a) = a := by
  ext i; by_cases h : i ∈ α <;> simp [exch_apply, h]

lemma exch_symmDiff (b d : Finset n) (z w : n → ℝ) :
    exch d (exch b z w) (exch b w z) = exch (symmDiff b d) w z := by
  ext i
  by_cases hb : i ∈ b <;> by_cases hd : i ∈ d <;> simp [exch_apply, Finset.mem_symmDiff, hb, hd]

lemma dotProduct_exch_swap (α : Finset n) (z w : n → ℝ) :
    exch α w z ⬝ᵥ exch α z w = z ⬝ᵥ w := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ α <;> simp [exch_apply, h, mul_comm]

/-! ### Matrices of the two exchange maps -/

/-- Matrix of `z ↦ exch α (M z) z`. -/
def inMat (M : Matrix n n ℝ) (α : Finset n) : Matrix n n ℝ :=
  Matrix.of fun i j => if i ∈ α then M i j else if i = j then 1 else 0

/-- Matrix of `z ↦ exch α z (M z)`. -/
def outMat (M : Matrix n n ℝ) (α : Finset n) : Matrix n n ℝ :=
  Matrix.of fun i j => if i ∈ α then (if i = j then 1 else 0) else M i j

lemma inMat_mulVec (M : Matrix n n ℝ) (α : Finset n) (z : n → ℝ) :
    inMat M α *ᵥ z = exch α (M *ᵥ z) z := by
  ext i
  by_cases h : i ∈ α
  · simp [inMat, exch_apply, h, mulVec, dotProduct]
  · simp [inMat, exch_apply, h, mulVec, dotProduct, ite_mul]

lemma outMat_mulVec (M : Matrix n n ℝ) (α : Finset n) (z : n → ℝ) :
    outMat M α *ᵥ z = exch α z (M *ᵥ z) := by
  ext i
  by_cases h : i ∈ α
  · simp [outMat, exch_apply, h, mulVec, dotProduct, ite_mul]
  · simp [outMat, exch_apply, h, mulVec, dotProduct]

lemma matrix_ext_mulVec {A B : Matrix n n ℝ} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

/-- `det (inMat M α) = det M_αα`. -/
theorem det_inMat (M : Matrix n n ℝ) (α : Finset n) : (inMat M α).det = principalMinor M α := by
  let e := Equiv.sumCompl (fun i : n => i ∈ α)
  rw [← Matrix.det_reindex_self e.symm]
  have h : reindex e.symm e.symm (inMat M α) =
      fromBlocks (M.submatrix ((↑) : α → n) ((↑) : α → n))
        (M.submatrix ((↑) : α → n) (fun j : {j // j ∉ α} => (j : n))) 0 1 := by
    ext (i | i) (j | j)
    · simp [inMat, e]
    · simp [inMat, e]
    · have hj := j.2
      have hi := i.2
      have hij : (i : n) ≠ j := fun h => hi (h ▸ hj)
      simp [inMat, e, hi, hij]
    · have hi := i.2
      simp [inMat, e, hi, Matrix.one_apply, Subtype.ext_iff]
  rw [h, det_fromBlocks_zero₂₁, det_one, mul_one]
  rfl

@[simp] lemma principalMinor_empty (M : Matrix n n ℝ) : principalMinor M ∅ = 1 := by
  haveI : IsEmpty (∅ : Finset n) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  simp [principalMinor, Matrix.det_isEmpty]

/-! ### Pivot transforms -/

lemma isPPTOf_iff (M P : Matrix n n ℝ) (α : Finset n) :
    IsPPTOf M P α ↔ P * inMat M α = outMat M α := by
  constructor
  · intro h
    apply matrix_ext_mulVec
    intro z
    rw [← mulVec_mulVec, inMat_mulVec, outMat_mulVec, h z]
  · intro h z
    rw [← inMat_mulVec, mulVec_mulVec, h, outMat_mulVec]

lemma isPPTOf_empty (M : Matrix n n ℝ) : IsPPTOf M M ∅ := by
  intro z; simp

/-- Composition: a pivot of a pivot is a pivot (paper, Lemma 2.2(b)). -/
lemma IsPPTOf.trans {M P Q : Matrix n n ℝ} {b d : Finset n} (hP : IsPPTOf M P b)
    (hQ : IsPPTOf P Q d) : IsPPTOf M Q (symmDiff b d) := by
  intro z
  have h2 := hQ (exch b (M *ᵥ z) z)
  rw [hP z, exch_symmDiff, exch_symmDiff] at h2
  exact h2

/-- The matrix identity behind Lemma 2.2(a): `E_d(M^b) E_b(M) = E_{b △ d}(M)`. -/
lemma inMat_mul_inMat {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b) (d : Finset n) :
    inMat P d * inMat M b = inMat M (symmDiff b d) := by
  apply matrix_ext_mulVec
  intro z
  rw [← mulVec_mulVec, inMat_mulVec, inMat_mulVec, inMat_mulVec, hP z, exch_symmDiff]

/-- Lemma 2.2(a): `det (M^b)_dd · Δ(b) = Δ(b △ d)`. -/
theorem principalMinor_ppt {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b)
    (d : Finset n) : principalMinor P d * principalMinor M b = principalMinor M (symmDiff b d) := by
  rw [← det_inMat, ← det_inMat, ← det_inMat, ← det_mul, inMat_mul_inMat hP]

lemma IsPPTOf.minor_ne_zero {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b) :
    principalMinor M b ≠ 0 := by
  intro h0
  have := principalMinor_ppt hP b
  rw [h0, mul_zero, symmDiff_self, Finset.bot_eq_empty, principalMinor_empty] at this
  exact zero_ne_one this

lemma inMat_det_ne_zero {M : Matrix n n ℝ} {b : Finset n} (h : principalMinor M b ≠ 0) :
    IsUnit (inMat M b).det := by
  rw [det_inMat]; exact isUnit_iff_ne_zero.mpr h

/-- A pivot exists at every valid pivot set. -/
theorem exists_ppt {M : Matrix n n ℝ} {b : Finset n} (h : principalMinor M b ≠ 0) :
    ∃ P, IsPPTOf M P b := by
  refine ⟨outMat M b * (inMat M b)⁻¹, ?_⟩
  rw [isPPTOf_iff, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (inMat_det_ne_zero h), Matrix.mul_one]

/-- Pivoting back: `M` is a pivot of `M^b` at `b`. -/
lemma IsPPTOf.symm {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b) : IsPPTOf P M b := by
  intro u
  have hu := inMat_det_ne_zero hP.minor_ne_zero
  set z := (inMat M b)⁻¹ *ᵥ u with hz
  have hu' : u = exch b (M *ᵥ z) z := by
    rw [← inMat_mulVec, hz, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  rw [hu', hP z, exch_exch_swap, exch_exch_swap]

/-- Affine form of the exchange (paper, equation (3)). -/
lemma IsPPTOf.affine {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b) (q z : n → ℝ) :
    exch b z (M *ᵥ z + q) =
      P *ᵥ exch b (M *ᵥ z + q) z + (exch b 0 q - P *ᵥ exch b q 0) := by
  have h1 : exch b (M *ᵥ z + q) z = exch b (M *ᵥ z) z + exch b q 0 := by
    rw [← exch_add, add_zero]
  have h2 : exch b z (M *ᵥ z + q) = exch b z (M *ᵥ z) + exch b 0 q := by
    rw [← exch_add, add_zero]
  rw [h1, h2, mulVec_add, hP z]
  abel

/-- The transformed right-hand side. -/
noncomputable def pivotRhs (P : Matrix n n ℝ) (b : Finset n) (q : n → ℝ) : n → ℝ :=
  exch b 0 q - P *ᵥ exch b q 0

lemma IsPPTOf.affine_iff {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b) (q z w : n → ℝ) :
    w = M *ᵥ z + q ↔ exch b z w = P *ᵥ exch b w z + pivotRhs P b q := by
  constructor
  · rintro rfl; exact hP.affine q z
  · intro h
    -- pivot back with `M` as a pivot of `P`
    have back : ∀ z w : n → ℝ, exch b z w = P *ᵥ exch b w z + pivotRhs P b q →
        w = M *ᵥ z + pivotRhs M b (pivotRhs P b q) := by
      intro z w h
      have hback := hP.symm.affine (pivotRhs P b q) (exch b w z)
      rw [← h, exch_exch_swap, exch_exch_swap] at hback
      exact hback
    have hq : pivotRhs M b (pivotRhs P b q) = q := by
      have := back 0 q (by unfold pivotRhs; abel)
      simpa using this.symm
    have := back z w h
    rwa [hq] at this

lemma exch_nonneg {α : Finset n} {a b : n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i : n) :
    0 ≤ exch α a b i := by
  by_cases hi : i ∈ α
  · rw [exch_of_mem hi]; exact ha i
  · rw [exch_of_not_mem hi]; exact hb i

/-- Feasibility and solvability move across a pivot (paper, Lemma 2.3(a)). -/
lemma IsPPTOf.feasible_iff {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b) (q : n → ℝ) :
    Feasible M q ↔ Feasible P (pivotRhs P b q) := by
  constructor
  · rintro ⟨z, hz, hw⟩
    have h := (hP.affine_iff q z (M *ᵥ z + q)).mp rfl
    refine ⟨exch b (M *ᵥ z + q) z, exch_nonneg hw hz, ?_⟩
    rw [← h]; exact exch_nonneg hz hw
  · rintro ⟨z', hz, hw⟩
    set w' := P *ᵥ z' + pivotRhs P b q with hw'
    have h := (hP.affine_iff q (exch b w' z') (exch b z' w')).mpr (by
      rw [exch_exch_swap, exch_exch_swap])
    refine ⟨exch b w' z', exch_nonneg hw hz, ?_⟩
    rw [← h]; exact exch_nonneg hz hw

lemma IsPPTOf.solvable_iff {M P : Matrix n n ℝ} {b : Finset n} (hP : IsPPTOf M P b) (q : n → ℝ) :
    Solvable M q ↔ Solvable P (pivotRhs P b q) := by
  constructor
  · rintro ⟨z, hz, hw, hc⟩
    have h := (hP.affine_iff q z (M *ᵥ z + q)).mp rfl
    refine ⟨exch b (M *ᵥ z + q) z, exch_nonneg hw hz, ?_, ?_⟩
    · rw [← h]; exact exch_nonneg hz hw
    · rw [← h, dotProduct_exch_swap]; exact hc
  · rintro ⟨z', hz, hw, hc⟩
    set w' := P *ᵥ z' + pivotRhs P b q with hw'
    have h := (hP.affine_iff q (exch b w' z') (exch b z' w')).mpr (by
      rw [exch_exch_swap, exch_exch_swap])
    refine ⟨exch b w' z', exch_nonneg hw hz, ?_, ?_⟩
    · rw [← h]; exact exch_nonneg hz hw
    · rw [← h, dotProduct_exch_swap]; exact hc

/-! ### Invariance of the classes (paper, Lemma 2.3) -/

lemma IsE0f.isE0 {M : Matrix n n ℝ} (h : IsE0f M) : IsE0 M :=
  h ∅ (by simp) M (isPPTOf_empty M)

lemma IsE0f.ppt {M P : Matrix n n ℝ} {b : Finset n} (h : IsE0f M) (hP : IsPPTOf M P b) : IsE0f P :=
  fun _ _ Q hQ => h _ (hP.trans hQ).minor_ne_zero Q (hP.trans hQ)

lemma IsQ0.ppt {M P : Matrix n n ℝ} {b : Finset n} (h : IsQ0 M) (hP : IsPPTOf M P b) : IsQ0 P := by
  intro q hq
  have hb := hP.symm
  rw [hb.feasible_iff] at hq
  rw [hb.solvable_iff]
  exact h _ hq

end Stone
