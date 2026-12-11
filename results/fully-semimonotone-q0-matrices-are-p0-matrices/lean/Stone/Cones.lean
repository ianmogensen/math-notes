/-
  Complementary cones (paper, Sections 2.1 and 2.3).
-/
import Stone.Exchange

open Matrix

namespace Stone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `q` lies in the complementary cone `C_S`: some `z ≥ 0` supported in `S` has `w = M z + q ≥ 0`
vanishing on `S`. -/
def InCone (M : Matrix n n ℝ) (S : Finset n) (q : n → ℝ) : Prop :=
  ∃ z : n → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, i ∉ S → z i = 0) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧
    (∀ i, i ∈ S → (M *ᵥ z + q) i = 0)

/-- Lemma 2.1(b): LCP(q, M) is solvable iff `q` lies in some complementary cone. -/
theorem solvable_iff_exists_inCone (M : Matrix n n ℝ) (q : n → ℝ) :
    Solvable M q ↔ ∃ S, InCone M S q := by
  constructor
  · rintro ⟨z, hz, hw, hc⟩
    unfold dotProduct at hc
    have hprod : ∀ i, z i * (M *ᵥ z + q) i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hz i) (hw i))).mp hc
      exact fun i => this i (Finset.mem_univ i)
    refine ⟨Finset.univ.filter (fun i => z i ≠ 0), z, hz, fun i hi => ?_, hw, fun i hi => ?_⟩
    · simpa using hi
    · have : z i ≠ 0 := by simpa using hi
      exact (mul_eq_zero.mp (hprod i)).resolve_left this
  · rintro ⟨S, z, hz, hzS, hw, hwS⟩
    refine ⟨z, hz, hw, Finset.sum_eq_zero fun i _ => ?_⟩
    by_cases hi : i ∈ S
    · rw [hwS i hi, mul_zero]
    · rw [hzS i hi, zero_mul]

/-- The matrix `G_S`: column `j` is `-M_{·j}` for `j ∈ S` and `e_j` otherwise. -/
def G (M : Matrix n n ℝ) (S : Finset n) : Matrix n n ℝ :=
  Matrix.of fun i j => if j ∈ S then -M i j else if i = j then 1 else 0

lemma G_mulVec (M : Matrix n n ℝ) (S : Finset n) (x : n → ℝ) :
    G M S *ᵥ x = exch S 0 x - M *ᵥ exch S x 0 := by
  ext i
  simp only [G, mulVec, dotProduct, of_apply, Pi.sub_apply, exch_apply, Pi.zero_apply]
  have key : ∀ j, (if j ∈ S then -M i j else if i = j then 1 else 0) * x j =
      -(M i j * (if j ∈ S then x j else 0)) + (if i = j then (if j ∈ S then 0 else x j) else 0) := by
    intro j
    by_cases hj : j ∈ S <;> by_cases hij : i = j <;> simp [hj, hij]
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq]
  by_cases hi : i ∈ S <;> simp [hi] <;> ring

/-- Lemma 2.1(a): `det G_S = (-1)^|S| Δ(S)`. -/
theorem det_G (M : Matrix n n ℝ) (S : Finset n) :
    (G M S).det = (-1) ^ S.card * principalMinor M S := by
  let e := Equiv.sumCompl (fun i : n => i ∈ S)
  rw [← Matrix.det_reindex_self e.symm]
  have h : reindex e.symm e.symm (G M S) =
      fromBlocks (-(M.submatrix ((↑) : S → n) ((↑) : S → n))) 0
        (-(M.submatrix (fun i : {i // i ∉ S} => (i : n)) ((↑) : S → n))) 1 := by
    ext (i | i) (j | j)
    · simp [G, e]
    · have hi := i.2
      have hj := j.2
      have hij : (i : n) ≠ j := fun h => hj (h ▸ hi)
      simp [G, e, hj, hij]
    · simp [G, e]
    · have hj := j.2
      simp [G, e, hj, Matrix.one_apply, Subtype.ext_iff]
  rw [h, det_fromBlocks_zero₁₂, det_one, mul_one, det_neg]
  simp [principalMinor]

lemma det_G_ne_zero_iff (M : Matrix n n ℝ) (S : Finset n) :
    (G M S).det ≠ 0 ↔ principalMinor M S ≠ 0 := by
  rw [det_G]
  constructor
  · intro h h0; exact h (by rw [h0, mul_zero])
  · intro h; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h

/-- Cone membership through `G_S`. -/
theorem inCone_iff (M : Matrix n n ℝ) (S : Finset n) (q : n → ℝ) :
    InCone M S q ↔ ∃ x : n → ℝ, (∀ i, 0 ≤ x i) ∧ G M S *ᵥ x = q := by
  constructor
  · rintro ⟨z, hz, hzS, hw, hwS⟩
    refine ⟨exch S z (M *ᵥ z + q), exch_nonneg hz hw, ?_⟩
    have h1 : exch S 0 (exch S z (M *ᵥ z + q)) = M *ᵥ z + q := by
      ext i; by_cases hi : i ∈ S <;> simp [exch_apply, hi, hwS i]
    have h2 : exch S (exch S z (M *ᵥ z + q)) 0 = z := by
      ext i; by_cases hi : i ∈ S <;> simp [exch_apply, hi, hzS i]
    rw [G_mulVec, h1, h2]; abel
  · rintro ⟨x, hx, rfl⟩
    have hsum : M *ᵥ exch S x 0 + G M S *ᵥ x = exch S 0 x := by rw [G_mulVec]; abel
    refine ⟨exch S x 0, exch_nonneg hx (fun _ => le_rfl), fun i hi => ?_, ?_, fun i hi => ?_⟩
    · simp [exch_apply, hi]
    · rw [hsum]; exact exch_nonneg (fun _ => le_rfl) hx
    · rw [hsum]; simp [exch_apply, hi]

/-- Lemma 2.4 (support). -/
lemma IsE0.exists_pos_rhs_nonpos {A : Matrix n n ℝ} (hE : IsE0 A) {z q : n → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hz0 : z ≠ 0) (hc : ∀ i, 0 < z i → (A *ᵥ z + q) i = 0) :
    ∃ i, 0 < z i ∧ q i ≤ 0 := by
  obtain ⟨k, hk, hAk⟩ := hE z hz hz0
  refine ⟨k, hk, ?_⟩
  have := hc k hk
  simp only [Pi.add_apply] at this
  linarith

/-- Lemma 2.5 (interior uniqueness): a point interior to a nonsingular cone lies in no other cone. -/
theorem inCone_unique {M : Matrix n n ℝ} (hE : IsE0f M) {S : Finset n} (hS : principalMinor M S ≠ 0)
    {x : n → ℝ} (hx : ∀ i, 0 < x i) {S' : Finset n} (h' : InCone M S' (G M S *ᵥ x)) : S' = S := by
  obtain ⟨P, hP⟩ := exists_ppt hS
  have hPE : IsE0 P := hE S hS P hP
  set q := G M S *ᵥ x with hqdef
  have hq' : pivotRhs P S q = x := by
    have hrel : exch S 0 x = M *ᵥ exch S x 0 + q := by rw [hqdef, G_mulVec]; abel
    have h := (hP.affine_iff q (exch S x 0) (exch S 0 x)).mp hrel
    rw [exch_exch_swap, exch_exch_swap, mulVec_zero, zero_add] at h
    exact h.symm
  obtain ⟨z, hz, hzS, hw, hwS⟩ := h'
  have h := (hP.affine_iff q z (M *ᵥ z + q)).mp rfl
  rw [hq'] at h
  set w := M *ᵥ z + q with hwdef
  set z' := exch S w z with hz'def
  have hz' : ∀ i, 0 ≤ z' i := exch_nonneg hw hz
  have hc : ∀ i, 0 < z' i → (P *ᵥ z' + x) i = 0 := by
    intro i hi
    rw [← h]
    by_cases hiS : i ∈ S
    · rw [hz'def, exch_of_mem hiS] at hi
      have hiS' : i ∉ S' := fun hm => by rw [hwS i hm] at hi; exact lt_irrefl 0 hi
      rw [exch_of_mem hiS, hzS i hiS']
    · rw [hz'def, exch_of_not_mem hiS] at hi
      have hiS' : i ∈ S' := by
        by_contra hm; rw [hzS i hm] at hi; exact lt_irrefl 0 hi
      rw [exch_of_not_mem hiS, hwS i hiS']
  have hz'0 : z' = 0 := by
    by_contra hne
    obtain ⟨i, _, hxi⟩ := hPE.exists_pos_rhs_nonpos hz' hne hc
    linarith [hx i]
  rw [hz'0, mulVec_zero, zero_add] at h
  ext i
  constructor
  · intro hi'
    by_contra hi
    have := congrFun h i
    rw [exch_of_not_mem hi, hwS i hi'] at this
    linarith [hx i]
  · intro hi
    by_contra hi'
    have := congrFun h i
    rw [exch_of_mem hi, hzS i hi'] at this
    linarith [hx i]

end Stone
