/-
  The parity theorem (paper, Section 4), for a weighted signed cycle on an arbitrary index set.
-/
import Stone.Cones

open Matrix Finset

namespace Stone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The leading block of `M` on `α` is a weighted Hamiltonian cycle `i ↦ succ i`. -/
structure CycleBlock (M : Matrix n n ℝ) where
  α : Finset n
  succ : n → n
  nonempty : α.Nonempty
  succ_mem : ∀ i ∈ α, succ i ∈ α
  succ_inj : ∀ i ∈ α, ∀ j ∈ α, succ i = succ j → i = j
  single : ∀ T ⊆ α, T.Nonempty → (∀ i ∈ T, succ i ∈ T) → T = α
  zero : ∀ i ∈ α, ∀ j ∈ α, j ≠ succ i → M i j = 0
  ne_zero : ∀ i ∈ α, M i (succ i) ≠ 0

namespace CycleBlock

variable {M : Matrix n n ℝ} (D : CycleBlock M)

/-- Cycle rows with a positive entry. -/
noncomputable def P : Finset n := D.α.filter (fun i => 0 < M i (D.succ i))

/-- Cycle rows with a negative entry. -/
noncomputable def N : Finset n := D.α.filter (fun i => M i (D.succ i) < 0)

open Classical in
/-- Negative rows that some exterior `y ≥ 0` can lift without hurting the other negative rows. -/
noncomputable def H : Finset n :=
  D.N.filter (fun i => ∃ y : n → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j ∈ D.α, y j = 0) ∧
    (∀ r ∈ D.N, 0 ≤ (M *ᵥ y) r) ∧ 0 < (M *ᵥ y) i)

noncomputable def V : Finset n := D.P ∪ D.H

lemma mem_P {i : n} : i ∈ D.P ↔ i ∈ D.α ∧ 0 < M i (D.succ i) := mem_filter
lemma mem_N {i : n} : i ∈ D.N ↔ i ∈ D.α ∧ M i (D.succ i) < 0 := mem_filter

lemma mem_H {i : n} : i ∈ D.H ↔ i ∈ D.N ∧ ∃ y : n → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j ∈ D.α, y j = 0) ∧
    (∀ r ∈ D.N, 0 ≤ (M *ᵥ y) r) ∧ 0 < (M *ᵥ y) i := by
  classical
  unfold H; rw [mem_filter]

lemma P_subset : D.P ⊆ D.α := filter_subset _ _
lemma N_subset : D.N ⊆ D.α := filter_subset _ _
lemma H_subset_N : D.H ⊆ D.N := by classical unfold H; exact filter_subset _ _
lemma V_subset : D.V ⊆ D.α := union_subset D.P_subset (D.H_subset_N.trans D.N_subset)
lemma P_subset_V : D.P ⊆ D.V := subset_union_left

lemma P_or_N {i : n} (hi : i ∈ D.α) : i ∈ D.P ∨ i ∈ D.N := by
  rcases lt_or_gt_of_ne (D.ne_zero i hi) with h | h
  · exact Or.inr (D.mem_N.mpr ⟨hi, h⟩)
  · exact Or.inl (D.mem_P.mpr ⟨hi, h⟩)

lemma not_P_of_N {i : n} (hi : i ∈ D.N) : i ∉ D.P := by
  intro hp; have := (D.mem_N.mp hi).2; have := (D.mem_P.mp hp).2; linarith

lemma surj {j : n} (hj : j ∈ D.α) : ∃ i ∈ D.α, D.succ i = j := by
  obtain ⟨i, hi, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := D.α) (t := D.α)
    (fun i _ => D.succ i) (fun i hi => D.succ_mem i hi)
    (fun a b ha hb h => D.succ_inj a ha b hb h) le_rfl j hj
  exact ⟨i, hi, h.symm⟩

/-- A cycle row of `M v`. -/
lemma row {i : n} (hi : i ∈ D.α) (v : n → ℝ) :
    (M *ᵥ v) i = M i (D.succ i) * v (D.succ i) + ∑ j ∈ D.αᶜ, M i j * v j := by
  simp only [mulVec, dotProduct]
  rw [← Finset.sum_add_sum_compl D.α]
  congr 1
  rw [Finset.sum_eq_single_of_mem (D.succ i) (D.succ_mem i hi)]
  intro j hj hne
  rw [D.zero i hi j hj hne, zero_mul]

lemma row_of_supp {i : n} (hi : i ∈ D.α) {v : n → ℝ} (hv : ∀ j, j ∉ D.α → v j = 0) :
    (M *ᵥ v) i = M i (D.succ i) * v (D.succ i) := by
  rw [D.row hi, Finset.sum_eq_zero, add_zero]
  intro j hj; rw [hv j (by simpa using hj), mul_zero]

lemma row_of_supp_compl {i : n} (hi : i ∈ D.α) {v : n → ℝ} (hv : ∀ j ∈ D.α, v j = 0) :
    (M *ᵥ v) i = ∑ j ∈ D.αᶜ, M i j * v j := by
  rw [D.row hi, hv _ (D.succ_mem i hi), mul_zero, zero_add]

/-! ### Nonsingular sets inside the cycle -/

lemma G_empty : G M ∅ = 1 := by
  ext i j; simp [G, Matrix.one_apply]

lemma minor_α_ne_zero : principalMinor M D.α ≠ 0 := by
  rw [← det_G_ne_zero_iff]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv0
  rw [G_mulVec] at hv
  have hα : ∀ i ∈ D.α, v (D.succ i) = 0 := by
    intro i hi
    have := congrFun hv i
    simp only [Pi.sub_apply, Pi.zero_apply, exch_of_mem hi] at this
    rw [D.row_of_supp hi (fun j hj => by rw [exch_of_not_mem hj]; rfl), exch_of_mem (D.succ_mem i hi)] at this
    have hne := D.ne_zero i hi
    have : M i (D.succ i) * v (D.succ i) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  have hα' : ∀ j ∈ D.α, v j = 0 := by
    intro j hj; obtain ⟨i, hi, rfl⟩ := D.surj hj; exact hα i hi
  have hz : exch D.α v 0 = 0 := by
    ext j; by_cases hj : j ∈ D.α <;> simp [exch_apply, hj, hα' j]
  ext j
  by_cases hj : j ∈ D.α
  · exact hα' j hj
  · have := congrFun hv j
    rw [hz, mulVec_zero, sub_zero] at this
    simpa [exch_apply, hj] using this

lemma minor_eq_zero {S : Finset n} (hS : S ⊆ D.α) (hne : S.Nonempty) (hSα : S ≠ D.α) :
    principalMinor M S = 0 := by
  by_contra h
  apply (det_G_ne_zero_iff M S).mpr h
  obtain ⟨i, hiS, hout⟩ : ∃ i ∈ S, D.succ i ∉ S := by
    by_contra hall
    push_neg at hall
    exact hSα (D.single S hS hne hall)
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨Pi.single i 1, by simp, ?_⟩
  ext j
  rw [single_one_vecMul]
  simp only [row_apply, G, of_apply, Pi.zero_apply]
  by_cases hj : j ∈ S
  · rw [if_pos hj, D.zero i (hS hiS) j (hS hj) (fun h : j = D.succ i => hout (h ▸ hj)), neg_zero]
  · rw [if_neg hj, if_neg (fun h : i = j => hj (h ▸ hiS))]

lemma nonsingular_subset {S : Finset n} (hS : S ⊆ D.α) (h : principalMinor M S ≠ 0) :
    S = ∅ ∨ S = D.α := by
  by_contra hc
  push_neg at hc
  exact h (D.minor_eq_zero hS hc.1 hc.2)

/-- `V` is nonempty: some cycle entry is positive (semimonotonicity on `α`). -/
lemma P_nonempty (hE : IsE0 M) : D.P.Nonempty := by
  classical
  let z : n → ℝ := fun j => if j ∈ D.α then 1 else 0
  obtain ⟨i₀, hi₀⟩ := D.nonempty
  obtain ⟨k, hk, hMk⟩ := hE z (fun j => by by_cases hj : j ∈ D.α <;> simp [z, hj])
    (fun h => by have := congrFun h i₀; simp [z, hi₀] at this)
  have hkα : k ∈ D.α := by by_contra hk'; simp [z, hk'] at hk
  rw [D.row_of_supp hkα (fun j hj => by simp [z, hj])] at hMk
  simp only [z, if_pos (D.succ_mem k hkα), mul_one] at hMk
  exact ⟨k, D.mem_P.mpr ⟨hkα, lt_of_le_of_ne hMk (fun h => D.ne_zero k hkα h.symm)⟩⟩

lemma V_nonempty (hE : IsE0 M) : D.V.Nonempty := (D.P_nonempty hE).mono D.P_subset_V

/-! ### Feasibility (Lemma 4.2) -/

lemma eventually_feasible (a d : n → ℝ) (ha : ∀ i ∈ D.N, i ∉ D.H → 0 < a i)
    (hd : ∀ i, i ∉ D.α → 0 < d i) (hd0 : ∀ i ∈ D.α, d i = 0) :
    ∀ᶠ t : ℝ in Filter.atTop, Feasible M (a + t • d) := by
  classical
  -- the lifting vectors for the rows of `H`
  have hy : ∀ i ∈ D.H, ∃ y : n → ℝ, (∀ j, 0 ≤ y j) ∧ (∀ j ∈ D.α, y j = 0) ∧
      (∀ r ∈ D.N, 0 ≤ (M *ᵥ y) r) ∧ 0 < (M *ᵥ y) i := fun i hi => (D.mem_H.mp hi).2
  choose! y hy0 hyα hyN hyi using hy
  let y0 : n → ℝ := ∑ i ∈ D.H, y i
  have hy0_nonneg : ∀ j, 0 ≤ y0 j := fun j => by
    simp only [y0, Finset.sum_apply]; exact Finset.sum_nonneg fun i hi => hy0 i hi j
  have hy0_α : ∀ j ∈ D.α, y0 j = 0 := fun j hj => by
    simp only [y0, Finset.sum_apply]; exact Finset.sum_eq_zero fun i hi => hyα i hi j hj
  have hMy0 : ∀ r, (M *ᵥ y0) r = ∑ i ∈ D.H, (M *ᵥ y i) r := fun r => by
    simp only [y0, Matrix.mulVec_sum, Finset.sum_apply]
  have hy0_N : ∀ r ∈ D.N, 0 ≤ (M *ᵥ y0) r := fun r hr => by
    rw [hMy0]; exact Finset.sum_nonneg fun i hi => hyN i hi r hr
  have hy0_H : ∀ i ∈ D.H, 0 < (M *ᵥ y0) i := fun i hi => by
    rw [hMy0]
    exact Finset.sum_pos' (fun j hj => hyN j hj i (D.H_subset_N hi)) ⟨i, hi, hyi i hi⟩
  -- scale it to fix the rows of `H`
  let L : ℝ := ∑ i ∈ D.H, |a i| / (M *ᵥ y0) i
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i hi => div_nonneg (abs_nonneg _) (hy0_H i hi).le
  let zE : n → ℝ := L • y0
  have hzE_nonneg : ∀ j, 0 ≤ zE j := fun j => mul_nonneg hL0 (hy0_nonneg j)
  have hzE_α : ∀ j ∈ D.α, zE j = 0 := fun j hj => by simp [zE, hy0_α j hj]
  have hMzE : ∀ r, (M *ᵥ zE) r = L * (M *ᵥ y0) r := fun r => by
    simp [zE, Matrix.mulVec_smul]
  have hH_row : ∀ i ∈ D.H, 0 ≤ a i + (M *ᵥ zE) i := by
    intro i hi
    rw [hMzE]
    have hpos := hy0_H i hi
    have h1 : |a i| / (M *ᵥ y0) i ≤ L :=
      Finset.single_le_sum (f := fun i => |a i| / (M *ᵥ y0) i)
        (fun j hj => div_nonneg (abs_nonneg _) (hy0_H j hj).le) hi
    have h2 : |a i| ≤ L * (M *ᵥ y0) i := (div_le_iff₀ hpos).mp h1
    linarith [neg_abs_le (a i)]
  -- a large value on the successors of `P`
  let K : ℝ := ∑ i ∈ D.P, (|a i| + |(M *ᵥ zE) i|) / M i (D.succ i)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i hi =>
    div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (D.mem_P.mp hi).2.le
  let z : n → ℝ := fun j => if j ∈ D.α then (if ∃ i ∈ D.P, D.succ i = j then K else 0) else zE j
  have hz_nonneg : ∀ j, 0 ≤ z j := fun j => by
    simp only [z]; split_ifs <;> first | exact hK0 | exact le_rfl | exact hzE_nonneg j
  have hz_E : ∀ j ∉ D.α, z j = zE j := fun j hj => by simp [z, hj]
  have hrow : ∀ i ∈ D.α, (M *ᵥ z) i = M i (D.succ i) * z (D.succ i) + (M *ᵥ zE) i := by
    intro i hi
    rw [D.row hi, D.row_of_supp_compl hi hzE_α]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hz_E j (by simpa using hj)]
  have hα_rows : ∀ i ∈ D.α, 0 ≤ (M *ᵥ z) i + a i := by
    intro i hi
    rw [hrow i hi]
    rcases D.P_or_N hi with hP | hN
    · have hsucc : z (D.succ i) = K := by
        simp only [z, if_pos (D.succ_mem i hi)]; rw [if_pos ⟨i, hP, rfl⟩]
      rw [hsucc]
      have hc := (D.mem_P.mp hP).2
      have h1 : (|a i| + |(M *ᵥ zE) i|) / M i (D.succ i) ≤ K :=
        Finset.single_le_sum (f := fun i => (|a i| + |(M *ᵥ zE) i|) / M i (D.succ i))
          (fun j hj => div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (D.mem_P.mp hj).2.le) hP
      have h2 : |a i| + |(M *ᵥ zE) i| ≤ K * M i (D.succ i) := (div_le_iff₀ hc).mp h1
      nlinarith [neg_abs_le (a i), neg_abs_le ((M *ᵥ zE) i)]
    · have hsucc : z (D.succ i) = 0 := by
        simp only [z, if_pos (D.succ_mem i hi)]
        rw [if_neg]
        rintro ⟨i', hi', he⟩
        have := D.succ_inj i' (D.P_subset hi') i hi he
        exact D.not_P_of_N hN (this ▸ hi')
      rw [hsucc, mul_zero, zero_add]
      by_cases hH : i ∈ D.H
      · linarith [hH_row i hH]
      · have := ha i hN hH
        have := hy0_N i hN
        rw [hMzE]; nlinarith
  -- exterior rows for large `t`
  have hext : ∀ i, ∀ᶠ t : ℝ in Filter.atTop, i ∉ D.α → 0 ≤ (M *ᵥ z) i + (a i + t * d i) := by
    intro i
    by_cases hi : i ∈ D.α
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · filter_upwards [Filter.eventually_ge_atTop ((|(M *ᵥ z) i| + |a i|) / d i)] with t ht _
      have hdi := hd i hi
      have := (div_le_iff₀ hdi).mp ht
      linarith [neg_abs_le ((M *ᵥ z) i), neg_abs_le (a i)]
  filter_upwards [Filter.eventually_all.mpr hext] with t ht
  refine ⟨z, hz_nonneg, fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i ∈ D.α
  · rw [hd0 i hi, mul_zero, add_zero]; exact hα_rows i hi
  · exact ht i hi

/-! ### Generic parameters -/

/-- Distinct exponents for the coordinates. -/
noncomputable def idx (i : n) : ℕ := (Fintype.equivFin n i : ℕ)

lemma idx_injective : Function.Injective (idx (n := n)) :=
  fun a b h => (Fintype.equivFin n).injective (Fin.ext h)

lemma exists_pos_not_root (F : Finset (n → ℝ)) (hF : ∀ c ∈ F, c ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ ∀ c ∈ F, ∑ i, c i * x ^ idx i ≠ 0 := by
  classical
  let p : (n → ℝ) → Polynomial ℝ := fun c => ∑ i, Polynomial.C (c i) * Polynomial.X ^ idx i
  have hp : ∀ c ∈ F, p c ≠ 0 := by
    intro c hc h0
    apply hF c hc
    funext i
    have := congrArg (fun f => Polynomial.coeff f (idx i)) h0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i] at this
    · simpa using this
    · intro j _ hj; rw [if_neg]; exact fun h => hj (idx_injective h).symm
    · simp
  have hfin : (⋃ c ∈ F, {x : ℝ | (p c).IsRoot x}).Finite :=
    Set.Finite.biUnion F.finite_toSet fun c hc => Polynomial.finite_setOf_isRoot (hp c hc)
  obtain ⟨x, hx, hxn⟩ := ((Set.Ioi_infinite (0 : ℝ)).diff hfin).nonempty
  refine ⟨x, hx, fun c hc h0 => hxn ?_⟩
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  refine ⟨c, hc, ?_⟩
  simp [p, Polynomial.IsRoot, Polynomial.eval_finsetSum, h0]

lemma eventually_sign (c s : ℝ) :
    ∀ᶠ t : ℝ in Filter.atTop, (0 < s → 0 < c + t * s) ∧ (s < 0 → c + t * s < 0) := by
  filter_upwards [Filter.eventually_ge_atTop ((|c| + 1) / |s|)] with t ht
  constructor
  · intro hs
    rw [abs_of_pos hs] at ht
    have := (div_le_iff₀ hs).mp ht
    linarith [neg_abs_le c]
  · intro hs
    rw [abs_of_neg hs] at ht
    have := (div_le_iff₀ (neg_pos.mpr hs)).mp ht
    linarith [le_abs_self c]

/-- The core part of the test vectors: `∓ρ^i` on the cycle, `-` on `J`. -/
noncomputable def a (ρ : ℝ) (J : Finset n) : n → ℝ :=
  fun i => if i ∈ D.α then (if i ∈ J then -(ρ ^ idx i) else ρ ^ idx i) else 0

/-- The exterior direction `d = (η^k)`. -/
noncomputable def d (η : ℝ) : n → ℝ := fun i => if i ∈ D.α then 0 else η ^ idx i

open Classical in
/-- A left null vector of each singular `G_S`. -/
noncomputable def nullVec (M : Matrix n n ℝ) (S : Finset n) : n → ℝ :=
  if h : (G M S).det = 0 then Classical.choose (Matrix.exists_vecMul_eq_zero_iff.mpr h) else 0

lemma nullVec_spec {S : Finset n} (h : principalMinor M S = 0) :
    nullVec M S ≠ 0 ∧ nullVec M S ᵥ* G M S = 0 := by
  classical
  have hG : (G M S).det = 0 := by rw [det_G, h, mul_zero]
  unfold nullVec
  rw [dif_pos hG]
  exact Classical.choose_spec (Matrix.exists_vecMul_eq_zero_iff.mpr hG)

open Classical in
/-- The finite family `L`: rows of `G_S⁻¹` for nonsingular `S`, null vectors for singular `S`. -/
noncomputable def Lfam (M : Matrix n n ℝ) : Finset (n → ℝ) :=
  (univ : Finset (Finset n)).biUnion fun S =>
    if principalMinor M S ≠ 0 then univ.image (fun k => (G M S)⁻¹ k) else {nullVec M S}

lemma row_mem_Lfam {S : Finset n} (hS : principalMinor M S ≠ 0) (k : n) :
    (G M S)⁻¹ k ∈ Lfam M := by
  classical
  unfold Lfam
  rw [mem_biUnion]
  exact ⟨S, mem_univ _, by rw [if_pos hS]; exact mem_image_of_mem _ (mem_univ k)⟩

lemma nullVec_mem_Lfam {S : Finset n} (hS : principalMinor M S = 0) : nullVec M S ∈ Lfam M := by
  classical
  unfold Lfam
  rw [mem_biUnion]
  exact ⟨S, mem_univ _, by rw [if_neg (not_not.mpr hS)]; exact mem_singleton_self _⟩

lemma Lfam_ne_zero {ℓ : n → ℝ} (hℓ : ℓ ∈ Lfam M) : ℓ ≠ 0 := by
  classical
  unfold Lfam at hℓ
  rw [mem_biUnion] at hℓ
  obtain ⟨S, -, hS⟩ := hℓ
  by_cases h : principalMinor M S ≠ 0
  · rw [if_pos h, mem_image] at hS
    obtain ⟨k, -, rfl⟩ := hS
    intro h0
    have hu : IsUnit (G M S).det := isUnit_iff_ne_zero.mpr ((det_G_ne_zero_iff M S).mpr h)
    have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) k) k
    rw [Matrix.mul_apply] at this
    simp [h0] at this
  · rw [if_neg h, mem_singleton] at hS
    rw [hS]; exact (nullVec_spec (not_not.mp h)).1

/-- Parameters satisfying the genericity conditions (4), (5), feasibility and the sign
conditions at one large `t`. -/
structure Params where
  ρ : ℝ
  η : ℝ
  t : ℝ
  hη : 0 < η
  gen_d : ∀ ℓ ∈ Lfam M, (∃ j, j ∉ D.α ∧ ℓ j ≠ 0) → ℓ ⬝ᵥ D.d η ≠ 0
  gen_a : ∀ ℓ ∈ Lfam M, (∀ j, j ∉ D.α → ℓ j = 0) → ∀ J ⊆ D.α, ℓ ⬝ᵥ D.a ρ J ≠ 0
  hρ : 0 < ρ
  feas : ∀ J ⊆ D.V, Feasible M (D.a ρ J + t • D.d η)
  sign : ∀ ℓ ∈ Lfam M, ∀ J ⊆ D.V,
    (0 < ℓ ⬝ᵥ D.d η → 0 < ℓ ⬝ᵥ (D.a ρ J + t • D.d η)) ∧
    (ℓ ⬝ᵥ D.d η < 0 → ℓ ⬝ᵥ (D.a ρ J + t • D.d η) < 0)

lemma d_dot (η : ℝ) (ℓ : n → ℝ) :
    ℓ ⬝ᵥ D.d η = ∑ j, (if j ∈ D.α then 0 else ℓ j) * η ^ idx j := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ D.α <;> simp [d, hj]

lemma a_dot (ρ : ℝ) (J : Finset n) (ℓ : n → ℝ) :
    ℓ ⬝ᵥ D.a ρ J = ∑ j, (if j ∈ D.α then (if j ∈ J then -ℓ j else ℓ j) else 0) * ρ ^ idx j := by
  unfold dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ D.α <;> by_cases hJ : j ∈ J <;> simp [a, hj, hJ]

lemma exists_params : Nonempty D.Params := by
  classical
  -- choose η
  let Fη : Finset (n → ℝ) := ((Lfam M).filter (fun ℓ => ∃ j, j ∉ D.α ∧ ℓ j ≠ 0)).image
    (fun ℓ => fun j => if j ∈ D.α then 0 else ℓ j)
  obtain ⟨η, hη, hηF⟩ := exists_pos_not_root Fη (by
    intro c hc
    simp only [Fη, mem_image, mem_filter] at hc
    obtain ⟨ℓ, ⟨-, j, hj, hℓj⟩, rfl⟩ := hc
    intro h0; have := congrFun h0 j; simp [hj] at this; exact hℓj this)
  -- choose ρ
  let Fρ : Finset (n → ℝ) := (((Lfam M).filter (fun ℓ => ∀ j, j ∉ D.α → ℓ j = 0)) ×ˢ D.α.powerset).image
    (fun p => fun j => if j ∈ D.α then (if j ∈ p.2 then -p.1 j else p.1 j) else 0)
  obtain ⟨ρ, hρ, hρF⟩ := exists_pos_not_root Fρ (by
    intro c hc
    simp only [Fρ, mem_image, mem_product, mem_filter] at hc
    obtain ⟨⟨ℓ, J⟩, ⟨⟨hℓ, hE⟩, -⟩, rfl⟩ := hc
    have hne := Lfam_ne_zero hℓ
    obtain ⟨j, hj⟩ : ∃ j, ℓ j ≠ 0 := by
      by_contra h; push_neg at h; exact hne (funext h)
    have hjα : j ∈ D.α := by by_contra h'; exact hj (hE j h')
    intro h0; have := congrFun h0 j
    by_cases hJ : j ∈ J <;> simp [hjα, hJ] at this <;> exact hj this)
  -- choose t
  have hfeas : ∀ J ∈ D.V.powerset, ∀ᶠ t : ℝ in Filter.atTop, Feasible M (D.a ρ J + t • D.d η) := by
    intro J hJ
    rw [mem_powerset] at hJ
    refine D.eventually_feasible _ _ (fun i hiN hiH => ?_) (fun i hi => ?_) (fun i hi => ?_)
    · have hiα := D.N_subset hiN
      have hiJ : i ∉ J := fun h => by
        rcases mem_union.mp (hJ h) with hP | hH
        · exact D.not_P_of_N hiN hP
        · exact hiH hH
      simp [a, hiα, hiJ, pow_pos hρ]
    · simp [d, hi, pow_pos hη]
    · simp [d, hi]
  have hsign : ∀ ℓ ∈ Lfam M, ∀ J ∈ D.V.powerset, ∀ᶠ t : ℝ in Filter.atTop,
      (0 < ℓ ⬝ᵥ D.d η → 0 < ℓ ⬝ᵥ (D.a ρ J + t • D.d η)) ∧
      (ℓ ⬝ᵥ D.d η < 0 → ℓ ⬝ᵥ (D.a ρ J + t • D.d η) < 0) := by
    intro ℓ _ J _
    filter_upwards [eventually_sign (ℓ ⬝ᵥ D.a ρ J) (ℓ ⬝ᵥ D.d η)] with t ht
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using ht
  obtain ⟨t, htf, hts⟩ := ((Filter.eventually_all_finset _).mpr hfeas).and
    ((Filter.eventually_all_finset _).mpr fun ℓ hℓ =>
      (Filter.eventually_all_finset _).mpr (hsign ℓ hℓ)) |>.exists
  refine ⟨⟨ρ, η, t, hη, ?_, ?_, hρ, fun J hJ => htf J (mem_powerset.mpr hJ),
    fun ℓ hℓ J hJ => hts ℓ hℓ J (mem_powerset.mpr hJ)⟩⟩
  · intro ℓ hℓ hE
    rw [D.d_dot]
    exact hηF _ (mem_image.mpr ⟨ℓ, mem_filter.mpr ⟨hℓ, hE⟩, rfl⟩)
  · intro ℓ hℓ hE J hJ
    rw [D.a_dot]
    exact hρF _ (mem_image.mpr ⟨(ℓ, J), mem_product.mpr ⟨mem_filter.mpr ⟨hℓ, hE⟩, mem_powerset.mpr hJ⟩, rfl⟩)

/-! ### Counting cones (Lemmas 4.3 and 4.4) -/

section Count

variable {D} (pr : D.Params)

/-- The test vector `q_J(t)`. -/
noncomputable def q (J : Finset n) : n → ℝ := D.a pr.ρ J + pr.t • D.d pr.η

lemma d_nonneg (i : n) : 0 ≤ D.d pr.η i := by
  unfold d; split_ifs
  · exact le_rfl
  · exact (pow_pos pr.hη _).le

lemma d_pos {i : n} (hi : i ∉ D.α) : 0 < D.d pr.η i := by
  unfold d; rw [if_neg hi]; exact pow_pos pr.hη _

lemma d_α {i : n} (hi : i ∈ D.α) : D.d pr.η i = 0 := by unfold d; rw [if_pos hi]

lemma gen_ne {ℓ : n → ℝ} (hℓ : ℓ ∈ Lfam M) {J : Finset n} (hJ : J ⊆ D.V) : ℓ ⬝ᵥ q pr J ≠ 0 := by
  obtain ⟨hp, hn⟩ := pr.sign ℓ hℓ J hJ
  rcases lt_trichotomy (ℓ ⬝ᵥ D.d pr.η) 0 with h | h | h
  · exact (hn h).ne
  · have hE : ∀ j, j ∉ D.α → ℓ j = 0 := by
      by_contra hc; push_neg at hc
      obtain ⟨j, hj, hℓj⟩ := hc
      exact pr.gen_d ℓ hℓ ⟨j, hj, hℓj⟩ h
    unfold q
    rw [dotProduct_add, dotProduct_smul, h, smul_zero, add_zero]
    exact pr.gen_a ℓ hℓ hE J (hJ.trans D.V_subset)
  · exact (hp h).ne'

lemma not_inCone_singular {S : Finset n} (hS : principalMinor M S = 0) {J : Finset n}
    (hJ : J ⊆ D.V) : ¬ InCone M S (q pr J) := by
  rw [inCone_iff]
  rintro ⟨x, -, hx⟩
  apply gen_ne pr (nullVec_mem_Lfam hS) hJ
  rw [← hx, Matrix.dotProduct_mulVec, (nullVec_spec hS).2, zero_dotProduct]

lemma isUnit_G {S : Finset n} (hS : principalMinor M S ≠ 0) : IsUnit (G M S).det :=
  isUnit_iff_ne_zero.mpr ((det_G_ne_zero_iff M S).mpr hS)

/-- The coordinates `G_S⁻¹ q_J`. -/
noncomputable def coord (S J : Finset n) (k : n) : ℝ := ((G M S)⁻¹ *ᵥ q pr J) k

lemma coord_eq (S J : Finset n) (k : n) : coord pr S J k = (G M S)⁻¹ k ⬝ᵥ q pr J := rfl

lemma inCone_iff_coord {S : Finset n} (hS : principalMinor M S ≠ 0) {J : Finset n} (hJ : J ⊆ D.V) :
    InCone M S (q pr J) ↔ ∀ k, 0 < coord pr S J k := by
  have hu := isUnit_G hS
  rw [inCone_iff]
  constructor
  · rintro ⟨x, hx, hxq⟩
    intro k
    have hxk : coord pr S J k = x k := by
      unfold coord; rw [← hxq, mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
    have hne : coord pr S J k ≠ 0 := by
      rw [coord_eq]; exact gen_ne pr (row_mem_Lfam hS k) hJ
    exact lt_of_le_of_ne (hxk ▸ hx k) hne.symm
  · intro h
    refine ⟨(G M S)⁻¹ *ᵥ q pr J, fun k => (h k).le, ?_⟩
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]

open Classical in
/-- Lemma 4.3 / equation (6): the solvability indicator is the number of nonsingular cones. -/
lemma solvable_count (hE : IsE0f M) {J : Finset n} (hJ : J ⊆ D.V) :
    (if Solvable M (q pr J) then (1 : ℤ) else 0) =
      ∑ S ∈ (univ : Finset (Finset n)).filter (fun S => principalMinor M S ≠ 0),
        if InCone M S (q pr J) then 1 else 0 := by
  classical
  by_cases hs : Solvable M (q pr J)
  · rw [if_pos hs]
    obtain ⟨S, hS⟩ := (solvable_iff_exists_inCone M _).mp hs
    have hSns : principalMinor M S ≠ 0 := fun h0 => not_inCone_singular pr h0 hJ hS
    rw [Finset.sum_eq_single_of_mem S (mem_filter.mpr ⟨mem_univ _, hSns⟩), if_pos hS]
    intro S' hS' hne
    rw [if_neg]
    intro hS'c
    apply hne
    have hpos := (inCone_iff_coord pr hSns hJ).mp hS
    have hq : q pr J = G M S *ᵥ ((G M S)⁻¹ *ᵥ q pr J) := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_G hSns), one_mulVec]
    rw [hq] at hS'c
    exact inCone_unique hE hSns hpos hS'c
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [if_neg]
    intro hc
    exact hs ((solvable_iff_exists_inCone M _).mpr ⟨S, hc⟩)

/-- Alternating sums vanish under a sign-reversing involution `J ↦ J ∪ {i}`. -/
lemma alt_sum_eq_zero {W : Finset n} {i : n} (hi : i ∈ W) (c : Finset n → ℤ)
    (hc : ∀ J ⊆ W.erase i, c (insert i J) = c J) :
    ∑ J ∈ W.powerset, (-1 : ℤ) ^ J.card * c J = 0 := by
  rw [← Finset.insert_erase hi, Finset.sum_powerset_insert (Finset.notMem_erase i W)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun J hJ => ?_
  rw [mem_powerset] at hJ
  have hiJ : i ∉ J := fun h => Finset.notMem_erase i W (hJ h)
  rw [Finset.card_insert_of_notMem hiJ, hc J hJ, pow_succ]
  ring

lemma G_α_mulVec_d : G M D.α *ᵥ D.d pr.η = D.d pr.η := by
  rw [G_mulVec]
  have h1 : exch D.α 0 (D.d pr.η) = D.d pr.η := by
    ext i; by_cases hi : i ∈ D.α <;> simp [exch_apply, hi, d]
  have h2 : exch D.α (D.d pr.η) 0 = 0 := by
    ext i; by_cases hi : i ∈ D.α <;> simp [exch_apply, hi, d]
  rw [h1, h2, mulVec_zero, sub_zero]

/-- `λ = G_S⁻¹ d`. -/
noncomputable def lam (S : Finset n) : n → ℝ := (G M S)⁻¹ *ᵥ D.d pr.η

lemma lam_empty : lam pr ∅ = D.d pr.η := by
  unfold lam; rw [G_empty, inv_one, one_mulVec]

lemma lam_α : lam pr D.α = D.d pr.η := by
  unfold lam
  have hu := isUnit_G (D.minor_α_ne_zero)
  conv_lhs => rw [← G_α_mulVec_d pr]
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]

lemma coord_split (S J : Finset n) (k : n) :
    coord pr S J k = (G M S)⁻¹ k ⬝ᵥ D.a pr.ρ J + pr.t * lam pr S k := by
  rw [coord_eq]; unfold q lam
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; rfl

lemma coord_pos_of_lam_pos {S : Finset n} (hS : principalMinor M S ≠ 0) {J : Finset n}
    (hJ : J ⊆ D.V) {k : n} (hk : 0 < lam pr S k) : 0 < coord pr S J k :=
  (pr.sign _ (row_mem_Lfam hS k) J hJ).1 hk

lemma coord_neg_of_lam_neg {S : Finset n} (hS : principalMinor M S ≠ 0) {J : Finset n}
    (hJ : J ⊆ D.V) {k : n} (hk : lam pr S k < 0) : coord pr S J k < 0 :=
  (pr.sign _ (row_mem_Lfam hS k) J hJ).2 hk

lemma row_ext_zero {S : Finset n} (hS : principalMinor M S ≠ 0) {k : n} (hk : lam pr S k = 0) :
    ∀ j, j ∉ D.α → (G M S)⁻¹ k j = 0 := by
  by_contra hc; push_neg at hc
  obtain ⟨j, hj, hne⟩ := hc
  exact pr.gen_d _ (row_mem_Lfam hS k) ⟨j, hj, hne⟩ hk

lemma coord_of_lam_zero {S : Finset n} {J : Finset n} {k : n} (hk : lam pr S k = 0) :
    coord pr S J k = (G M S)⁻¹ k ⬝ᵥ D.a pr.ρ J := by
  rw [coord_split, hk, mul_zero, add_zero]

open Classical in
/-- Lemma 4.4. -/
lemma alt_sum_cone (hE : IsE0f M) (hPev : Even D.P.card) {S : Finset n}
    (hS : principalMinor M S ≠ 0) :
    ∑ J ∈ D.V.powerset, (-1 : ℤ) ^ J.card * (if InCone M S (q pr J) then 1 else 0) =
      if S = ∅ ∨ S = D.α then 1 else 0 := by
  classical
  have hu := isUnit_G hS
  set lam' := lam pr S with hlam'
  -- `G λ = d`, read as a solution of LCP(d, M)
  have hGl : G M S *ᵥ lam' = D.d pr.η := by
    rw [hlam', lam, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  set zb := exch S lam' 0 with hzb
  set wb := exch S 0 lam' with hwb
  have hwz : wb = M *ᵥ zb + D.d pr.η := by rw [← hGl, G_mulVec]; abel
  -- Case (A): a negative coordinate of `λ`
  by_cases hneg : ∃ k, lam' k < 0
  · obtain ⟨k, hk⟩ := hneg
    rw [if_neg]
    · refine Finset.sum_eq_zero fun J hJ => ?_
      rw [if_neg, mul_zero]
      rw [inCone_iff_coord pr hS (mem_powerset.mp hJ)]
      intro h
      exact lt_asymm (h k) (coord_neg_of_lam_neg pr hS (mem_powerset.mp hJ) hk)
    · rintro (rfl | rfl)
      · rw [hlam', lam_empty] at hk; exact absurd hk (not_lt.mpr (d_nonneg pr k))
      · rw [hlam', lam_α] at hk; exact absurd hk (not_lt.mpr (d_nonneg pr k))
  push_neg at hneg
  -- `c_S(J) = 1` iff the coordinates with `λ_k = 0` are positive
  have hcone : ∀ J ⊆ D.V, (InCone M S (q pr J) ↔
      ∀ k, lam' k = 0 → 0 < (G M S)⁻¹ k ⬝ᵥ D.a pr.ρ J) := by
    intro J hJ
    rw [inCone_iff_coord pr hS hJ]
    constructor
    · intro h k hk; rw [← coord_of_lam_zero pr hk]; exact h k
    · intro h k
      rcases (hneg k).lt_or_eq with hk | hk
      · exact coord_pos_of_lam_pos pr hS hJ hk
      · rw [coord_of_lam_zero pr hk.symm]; exact h k hk.symm
  by_cases hcase : ∃ j ∈ D.α, 0 < lam' j
  · -- Case (a)
    obtain ⟨j, hjα, hj⟩ := hcase
    rw [if_neg]
    swap
    · rintro (rfl | rfl)
      · rw [hlam', lam_empty, d_α pr hjα] at hj; exact lt_irrefl 0 hj
      · rw [hlam', lam_α, d_α pr hjα] at hj; exact lt_irrefl 0 hj
    obtain ⟨p, hpα, hpj⟩ := D.surj hjα
    let i : n := if j ∈ S then p else j
    have hiα : i ∈ D.α := by simp only [i]; split_ifs <;> assumption
    -- rows with `λ_k = 0` vanish at `i`
    have hrow_i : ∀ k, lam' k = 0 → (G M S)⁻¹ k i = 0 := by
      intro k hk
      have hkj : k ≠ j := fun h => by rw [h] at hk; rw [hk] at hj; exact lt_irrefl 0 hj
      have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) k) j
      rw [Matrix.one_apply_ne hkj, Matrix.mul_apply] at h1
      have hext := row_ext_zero pr hS hk
      rw [Finset.sum_eq_single i] at h1
      · by_cases hjS : j ∈ S
        · simp only [i, if_pos hjS] at h1 ⊢
          simp only [G, of_apply, if_pos hjS] at h1
          rw [← hpj] at h1
          have : (G M S)⁻¹ k p * M p (D.succ p) = 0 := by
            rw [mul_neg, neg_eq_zero] at h1; exact h1
          exact (mul_eq_zero.mp this).resolve_right (D.ne_zero p hpα)
        · simp only [i, if_neg hjS] at h1 ⊢
          simpa [G, hjS] using h1
      · intro r _ hri
        by_cases hr : r ∈ D.α
        · rw [mul_eq_zero]; right
          by_cases hjS : j ∈ S
          · simp only [G, of_apply, if_pos hjS, neg_eq_zero]
            refine D.zero r hr j hjα fun h => hri ?_
            simp only [i, if_pos hjS]
            exact D.succ_inj r hr p hpα (h.symm.trans hpj.symm)
          · simp only [G, of_apply, if_neg hjS]
            rw [if_neg]; intro h; apply hri; simp only [i, if_neg hjS]; exact h
        · rw [hext r hr, zero_mul]
      · intro h; exact absurd (mem_univ i) h
    -- `i ∈ V`
    have hiV : i ∈ D.V := by
      rcases D.P_or_N hiα with hP | hN
      · exact D.P_subset_V hP
      · refine mem_union_right _ (D.mem_H.mpr ⟨hN, ?_⟩)
        let y : n → ℝ := fun j' => if j' ∈ D.α then 0 else zb j'
        have hzb_nonneg : ∀ j', 0 ≤ zb j' := exch_nonneg hneg (fun _ => le_rfl)
        have hwb_nonneg : ∀ j', 0 ≤ wb j' := exch_nonneg (fun _ => le_rfl) hneg
        have hy_α : ∀ j' ∈ D.α, y j' = 0 := fun j' hj' => by simp [y, hj']
        have hMy : ∀ r ∈ D.α, (M *ᵥ y) r = wb r - M r (D.succ r) * zb (D.succ r) := by
          intro r hr
          rw [D.row_of_supp_compl hr hy_α, hwz, Pi.add_apply, d_α pr hr, add_zero, D.row hr]
          have : ∑ j' ∈ D.αᶜ, M r j' * y j' = ∑ j' ∈ D.αᶜ, M r j' * zb j' :=
            Finset.sum_congr rfl fun j' hj' => by simp [y, (mem_compl.mp hj')]
          rw [this]; ring
        refine ⟨y, fun j' => ?_, hy_α, fun r hr => ?_, ?_⟩
        · simp only [y]; split_ifs
          · exact le_rfl
          · exact hzb_nonneg j'
        · rw [hMy r (D.N_subset hr)]
          have hc := (D.mem_N.mp hr).2
          nlinarith [hwb_nonneg r, hzb_nonneg (D.succ r)]
        · rw [hMy i hiα]
          have hc := (D.mem_N.mp hN).2
          by_cases hjS : j ∈ S
          · have hi_eq : i = p := by simp only [i, if_pos hjS]
            have hz : zb (D.succ i) = lam' j := by
              rw [hi_eq, hpj, hzb, exch_of_mem hjS]
            rw [hz]
            have hc' : M i (D.succ i) < 0 := hc
            nlinarith [hwb_nonneg i]
          · have hi_eq : i = j := by simp only [i, if_neg hjS]
            have hw : wb i = lam' j := by rw [hi_eq, hwb, exch_of_not_mem hjS]
            rw [hw]
            nlinarith [hzb_nonneg (D.succ i)]
    -- the involution
    refine alt_sum_eq_zero hiV _ fun J hJ => ?_
    have hJV : J ⊆ D.V := hJ.trans (Finset.erase_subset _ _)
    have hiJV : insert i J ⊆ D.V := Finset.insert_subset hiV hJV
    have hiJ : i ∉ J := fun h => Finset.notMem_erase i D.V (hJ h)
    congr 1
    apply propext
    rw [hcone _ hiJV, hcone _ hJV]
    have hdot : ∀ k, lam' k = 0 →
        (G M S)⁻¹ k ⬝ᵥ D.a pr.ρ (insert i J) = (G M S)⁻¹ k ⬝ᵥ D.a pr.ρ J := by
      intro k hk
      unfold dotProduct
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hri : r = i
      · rw [hri, hrow_i k hk, zero_mul, zero_mul]
      · congr 1
        simp only [a, Finset.mem_insert, hri, false_or]
    exact forall_congr' fun k => imp_congr_right fun hk => by rw [hdot k hk]
  · -- Case (b): `λ` vanishes on the cycle, so `S = ∅` or `S = α`
    push_neg at hcase
    have hlα : ∀ j ∈ D.α, lam' j = 0 := fun j hj => le_antisymm (hcase j hj) (hneg j)
    have hSα : S ⊆ D.α := by
      intro k hkS
      by_contra hkα
      have hzb_nonneg : ∀ j', 0 ≤ zb j' := exch_nonneg hneg (fun _ => le_rfl)
      by_cases hz0 : zb = 0
      · have h1 : wb k = 0 := by rw [hwb, exch_of_mem hkS]; rfl
        rw [hwz, hz0, mulVec_zero, zero_add] at h1
        exact (d_pos pr hkα).ne' h1
      · obtain ⟨k', hk', hMk'⟩ := hE.isE0 zb hzb_nonneg hz0
        have hk'S : k' ∈ S := by
          by_contra h; rw [hzb, exch_of_not_mem h] at hk'; exact lt_irrefl 0 hk'
        have hk'α : k' ∉ D.α := by
          intro h; rw [hzb, exch_of_mem hk'S, hlα k' h] at hk'; exact lt_irrefl 0 hk'
        have h1 : wb k' = 0 := by rw [hwb, exch_of_mem hk'S]; rfl
        rw [hwz, Pi.add_apply] at h1
        linarith [d_pos pr hk'α]
    rcases D.nonsingular_subset hSα hS with rfl | rfl
    · -- `S = ∅`: only `J = ∅` contributes
      rw [if_pos (Or.inl rfl)]
      rw [Finset.sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
      · rw [if_pos]
        · simp
        · rw [hcone ∅ (empty_subset _)]
          intro k hk
          rw [G_empty, inv_one]
          have hkα : k ∈ D.α := by
            by_contra h; rw [hlam', lam_empty] at hk; exact (d_pos pr h).ne' hk
          change 0 < ∑ r, (1 : Matrix n n ℝ) k r * D.a pr.ρ ∅ r
          simp [Matrix.one_apply, a, hkα, pow_pos pr.hρ]
      · intro J hJ hJne
        rw [if_neg, mul_zero]
        rw [hcone J (mem_powerset.mp hJ)]
        intro h
        obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.mpr hJne
        have hkα : k ∈ D.α := D.V_subset (mem_powerset.mp hJ hk)
        have := h k (by rw [hlam', lam_empty, d_α pr hkα])
        rw [G_empty, inv_one] at this
        have h1 : 0 < D.a pr.ρ J k := by
          have h2 : 0 < ((1 : Matrix n n ℝ) *ᵥ D.a pr.ρ J) k := this
          rwa [one_mulVec] at h2
        simp only [a, if_pos hkα, if_pos hk] at h1
        linarith [pow_pos pr.hρ (idx k)]
    · -- `S = α`: only `J = P` contributes
      rw [if_pos (Or.inr rfl)]
      have huα := isUnit_G D.minor_α_ne_zero
      -- the coordinates on the cycle
      have hx : ∀ J : Finset n, ∀ i ∈ D.α,
          M i (D.succ i) * ((G M D.α)⁻¹ *ᵥ D.a pr.ρ J) (D.succ i) = -D.a pr.ρ J i := by
        intro J i hi
        set x := (G M D.α)⁻¹ *ᵥ D.a pr.ρ J
        have hGx : G M D.α *ᵥ x = D.a pr.ρ J := by
          rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ huα, one_mulVec]
        have := congrFun hGx i
        rw [G_mulVec, Pi.sub_apply, exch_of_mem hi, Pi.zero_apply,
          D.row_of_supp hi (fun j hj => by rw [exch_of_not_mem hj]; rfl), exch_of_mem (D.succ_mem i hi)] at this
        linarith
      have hc_iff : ∀ J ⊆ D.V, (InCone M D.α (q pr J) ↔ J = D.P) := by
        intro J hJ
        rw [hcone J hJ]
        have hzero : ∀ k, lam' k = 0 ↔ k ∈ D.α := by
          intro k
          rw [hlam', lam_α]
          constructor
          · intro h; by_contra hk; exact (d_pos pr hk).ne' h
          · intro hk; exact d_α pr hk
        have hcoordk : ∀ k, (G M D.α)⁻¹ k ⬝ᵥ D.a pr.ρ J = ((G M D.α)⁻¹ *ᵥ D.a pr.ρ J) k :=
          fun k => rfl
        constructor
        · intro h
          ext i
          constructor
          · intro hiJ
            have hiα := D.V_subset (hJ hiJ)
            have h1 := h (D.succ i) ((hzero _).mpr (D.succ_mem i hiα))
            rw [hcoordk] at h1
            have h2 := hx J i hiα
            have ha : D.a pr.ρ J i < 0 := by
              simp only [a, if_pos hiα, if_pos hiJ]; exact neg_neg_of_pos (pow_pos pr.hρ _)
            refine D.mem_P.mpr ⟨hiα, ?_⟩
            by_contra hc; push_neg at hc
            nlinarith
          · intro hiP
            have hiα := D.P_subset hiP
            by_contra hiJ
            have h1 := h (D.succ i) ((hzero _).mpr (D.succ_mem i hiα))
            rw [hcoordk] at h1
            have h2 := hx J i hiα
            have ha : 0 < D.a pr.ρ J i := by
              simp only [a, if_pos hiα, if_neg hiJ]; exact pow_pos pr.hρ _
            have hc := (D.mem_P.mp hiP).2
            nlinarith
        · rintro rfl k hk
          rw [hcoordk]
          have hkα := (hzero k).mp hk
          obtain ⟨i, hiα, rfl⟩ := D.surj hkα
          have h2 := hx D.P i hiα
          rcases D.P_or_N hiα with hP | hN
          · have ha : D.a pr.ρ D.P i < 0 := by
              simp only [a, if_pos hiα, if_pos hP]; exact neg_neg_of_pos (pow_pos pr.hρ _)
            have hc := (D.mem_P.mp hP).2
            by_contra hle; push_neg at hle
            nlinarith
          · have ha : 0 < D.a pr.ρ D.P i := by
              simp only [a, if_pos hiα, if_neg (D.not_P_of_N hN)]; exact pow_pos pr.hρ _
            have hc := (D.mem_N.mp hN).2
            by_contra hle; push_neg at hle
            nlinarith
      rw [Finset.sum_eq_single_of_mem D.P (mem_powerset.mpr D.P_subset_V)]
      · rw [if_pos ((hc_iff _ D.P_subset_V).mpr rfl), mul_one, hPev.neg_one_pow]
      · intro J hJ hne
        rw [if_neg (fun h => hne ((hc_iff J (mem_powerset.mp hJ)).mp h)), mul_zero]

end Count

/-- Theorem 4.1: no fully semimonotone matrix with a weighted cycle block having an even number of
positive entries is in `Q0`. -/
theorem not_isQ0 (hE : IsE0f M) (hPev : Even D.P.card) : ¬ IsQ0 M := by
  classical
  intro hQ
  obtain ⟨pr⟩ := D.exists_params
  have hV := D.V_nonempty hE.isE0
  -- all test vectors are feasible, so all are solvable
  have hsolv : ∀ J ∈ D.V.powerset, Solvable M (q pr J) :=
    fun J hJ => hQ _ (pr.feas J (mem_powerset.mp hJ))
  -- the alternating sum of solvability indicators
  have h0 : ∑ J ∈ D.V.powerset, (-1 : ℤ) ^ J.card * (if Solvable M (q pr J) then 1 else 0) = 0 := by
    rw [Finset.sum_congr rfl fun J hJ => by rw [if_pos (hsolv J hJ), mul_one]]
    rw [Finset.sum_powerset_neg_one_pow_card, if_neg (nonempty_iff_ne_empty.mp hV)]
  have h2 : ∑ J ∈ D.V.powerset, (-1 : ℤ) ^ J.card * (if Solvable M (q pr J) then 1 else 0) = 2 := by
    rw [Finset.sum_congr rfl fun J hJ => by rw [solvable_count pr hE (mem_powerset.mp hJ)]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun S hS => alt_sum_cone pr hE hPev (mem_filter.mp hS).2]
    have hαne : D.α ≠ ∅ := nonempty_iff_ne_empty.mp D.nonempty
    have hsplit : ∀ S : Finset n, (if S = ∅ ∨ S = D.α then (1 : ℤ) else 0) =
        (if S = ∅ then 1 else 0) + (if S = D.α then 1 else 0) := by
      intro S
      by_cases h1 : S = ∅
      · subst h1; simp [Ne.symm hαne]
      · by_cases h2 : S = D.α <;> simp [h1, h2, hαne]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [D.minor_α_ne_zero]
  rw [h0] at h2
  exact absurd h2 (by norm_num)

end CycleBlock

end Stone
