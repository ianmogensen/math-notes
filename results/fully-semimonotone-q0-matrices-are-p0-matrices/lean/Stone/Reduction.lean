/-
  Reduction to a signed cycle (paper, Section 3).
-/
import Stone.Parity

open Matrix Finset

namespace Stone

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma principalMinor_singleton (M : Matrix n n ℝ) (i : n) : principalMinor M {i} = M i i := by
  unfold principalMinor
  rw [Matrix.det_unique]
  simp only [submatrix_apply]
  have h : ((default : ({i} : Finset n)) : n) = i := mem_singleton.mp (default : ({i} : Finset n)).2
  rw [h]

lemma IsE0.diag_nonneg {M : Matrix n n ℝ} (h : IsE0 M) (i : n) : 0 ≤ M i i := by
  obtain ⟨k, hk, hMk⟩ := h (Pi.single i 1)
    (fun j => by by_cases hj : j = i <;> simp [Pi.single_apply, hj])
    (fun h0 => by have := congrFun h0 i; simp at this)
  have hki : k = i := by
    by_contra hne; simp [Pi.single_apply, hne] at hk
  subst hki
  simpa [mulVec_single] using hMk

lemma symmDiff_sdiff_of_subset {γ α : Finset n} (h : γ ⊆ α) : symmDiff γ (α \ γ) = α := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
  constructor
  · rintro (⟨hx, -⟩ | ⟨⟨hx, -⟩, -⟩)
    · exact h hx
    · exact hx
  · intro hx
    by_cases hg : x ∈ γ
    · exact Or.inl ⟨hg, fun h' => h'.2 hg⟩
    · exact Or.inr ⟨⟨hx, hg⟩, hg⟩

/-! ### Cycle covers -/

/-- `τ` permutes `W` along nonzero entries of `F`. -/
structure Cover (F : Matrix n n ℝ) (W : Finset n) (τ : n → n) : Prop where
  nonempty : W.Nonempty
  maps : ∀ u ∈ W, τ u ∈ W
  inj : ∀ u ∈ W, ∀ v ∈ W, τ u = τ v → u = v
  ne : ∀ u ∈ W, F u (τ u) ≠ 0

lemma exists_cover {F : Matrix n n ℝ} {α : Finset n} (hα : α.Nonempty)
    (h : principalMinor F α ≠ 0) : ∃ τ, Cover F α τ := by
  classical
  unfold principalMinor at h
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hprod : ∏ i, (F.submatrix ((↑) : α → n) ((↑) : α → n)) (σ i) i ≠ 0 := by
    intro h0; apply hσ; rw [h0, smul_zero]
  rw [Finset.prod_ne_zero_iff] at hprod
  let τ : n → n := fun u => if hu : u ∈ α then ((σ⁻¹ ⟨u, hu⟩ : α) : n) else u
  refine ⟨τ, hα, fun u hu => ?_, fun u hu v hv huv => ?_, fun u hu => ?_⟩
  · simp only [τ, dif_pos hu]; exact (σ⁻¹ ⟨u, hu⟩).2
  · simp only [τ, dif_pos hu, dif_pos hv] at huv
    have := σ⁻¹.injective (Subtype.ext huv)
    exact congrArg Subtype.val this
  · have := hprod (σ⁻¹ ⟨u, hu⟩) (mem_univ _)
    simp only [submatrix_apply] at this
    rw [show σ (σ⁻¹ ⟨u, hu⟩) = ⟨u, hu⟩ from σ.apply_symm_apply _] at this
    simpa [τ, dif_pos hu] using this

section Iterate

variable {W : Finset n} {τ : n → n}

lemma iter_mem (hmaps : ∀ u ∈ W, τ u ∈ W) {v : n} (hv : v ∈ W) (j : ℕ) : τ^[j] v ∈ W := by
  induction j with
  | zero => exact hv
  | succ j ih => rw [Function.iterate_succ_apply']; exact hmaps _ ih

lemma iter_cancel (hmaps : ∀ u ∈ W, τ u ∈ W) (hinj : ∀ u ∈ W, ∀ v ∈ W, τ u = τ v → u = v)
    (j : ℕ) : ∀ {u v : n}, u ∈ W → v ∈ W → τ^[j] u = τ^[j] v → u = v := by
  induction j with
  | zero => intro u v _ _ h; exact h
  | succ j ih =>
    intro u v hu hv h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact hinj u hu v hv (ih (hmaps u hu) (hmaps v hv) h)

end Iterate

/-- In a minimal cover every closed nonempty subset is everything. -/
lemma Cover.closed_eq {F : Matrix n n ℝ} {W T : Finset n} {τ : n → n} (hc : Cover F W τ)
    (hmin : ∀ W' ⊆ W, ∀ τ', Cover F W' τ' → W'.card < W.card → False)
    (hT : T ⊆ W) (hne : T.Nonempty) (hcl : ∀ u ∈ T, τ u ∈ T) : T = W := by
  by_contra hTW
  refine hmin T hT τ ⟨hne, hcl, fun u hu v hv h => hc.inj u (hT hu) v (hT hv) h,
    fun u hu => hc.ne u (hT hu)⟩ (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT, hTW⟩))

/-- A minimal cover has no chords. -/
lemma Cover.chordless {F : Matrix n n ℝ} {W : Finset n} {τ : n → n} (hc : Cover F W τ)
    (hmin : ∀ W' ⊆ W, ∀ τ', Cover F W' τ' → W'.card < W.card → False)
    (hdiag : ∀ u ∈ W, F u u = 0) :
    ∀ u ∈ W, ∀ v ∈ W, F u v ≠ 0 → v = τ u := by
  classical
  intro u hu v hv huv
  by_contra hvt
  have hvu : v ≠ u := fun h => huv (h ▸ hdiag u hu)
  -- `u` lies on the forward orbit of `v`
  have hreach : ∃ j, τ^[j] v = u := by
    let T := W.filter (fun x => ∃ j, τ^[j] v = x)
    have hT : T = W := hc.closed_eq hmin (filter_subset _ _) ⟨v, mem_filter.mpr ⟨hv, 0, rfl⟩⟩
      (fun x hx => by
        obtain ⟨hxW, j, hj⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hc.maps x hxW, j + 1, by rw [Function.iterate_succ_apply', hj]⟩)
    have : u ∈ T := hT ▸ hu
    exact (mem_filter.mp this).2
  let k := Nat.find hreach
  have hk : τ^[k] v = u := Nat.find_spec hreach
  have hkmin : ∀ j < k, τ^[j] v ≠ u := fun j hj => Nat.find_min hreach hj
  let s : ℕ → n := fun j => τ^[j] v
  have hsW : ∀ j, s j ∈ W := iter_mem hc.maps hv
  -- `s` is injective on `[0, k]`
  have hsinj : ∀ a b, a ≤ k → b ≤ k → s a = s b → a = b := by
    intro a b ha hb hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hper : τ^[b - a] v = v := by
      have h1 : τ^[a] v = τ^[a] (τ^[b - a] v) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact hab
      exact (iter_cancel hc.maps hc.inj a hv (iter_mem hc.maps hv _) h1).symm
    have hle : b - a ≤ k := by omega
    have : τ^[k - (b - a)] v = u := by
      rw [← hk, show k = (k - (b - a)) + (b - a) by omega, Function.iterate_add_apply, hper]
      congr 1; omega
    exact hkmin (k - (b - a)) (by omega) this
  -- the shortcut cycle
  let R : Finset n := (range (k + 1)).image s
  let τ' : n → n := Function.update τ u v
  have hR : ∀ x, x ∈ R ↔ ∃ j ≤ k, s j = x := by
    intro x; simp only [R, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
  have hτ's : ∀ j < k, τ' (s j) = s (j + 1) := by
    intro j hj
    have hsj : s j ≠ u := hkmin j hj
    simp only [τ', Function.update_apply, if_neg hsj]
    simp only [s]; rw [Function.iterate_succ_apply']
  have hτ'u : τ' u = v := by simp [τ']
  have hcov : Cover F R τ' := by
    refine ⟨⟨s 0, (hR _).mpr ⟨0, Nat.zero_le _, rfl⟩⟩, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := (hR x).mp hx
      rcases lt_or_eq_of_le hj with hj | rfl
      · rw [hτ's j hj]; exact (hR _).mpr ⟨j + 1, hj, rfl⟩
      · show τ' (s k) ∈ R
        rw [show s k = u from hk, hτ'u]; exact (hR _).mpr ⟨0, Nat.zero_le _, rfl⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := (hR x).mp hx
      obtain ⟨b, hb, rfl⟩ := (hR y).mp hy
      have hsk : s k = u := hk
      rcases lt_or_eq_of_le ha with ha' | rfl <;> rcases lt_or_eq_of_le hb with hb' | rfl
      · rw [hτ's a ha', hτ's b hb'] at hxy
        have := hsinj _ _ (by omega) (by omega) hxy
        rw [show a = b by omega]
      · rw [hτ's a ha', hsk, hτ'u] at hxy
        exact absurd (hsinj _ _ (by omega) (Nat.zero_le _) hxy) (by omega)
      · rw [hτ's b hb', hsk, hτ'u] at hxy
        exact absurd (hsinj _ _ (Nat.zero_le _) (by omega) hxy) (by omega)
      · rfl
    · intro x hx
      by_cases hxu : x = u
      · rw [hxu, hτ'u]; exact huv
      · simp only [τ', Function.update_apply, if_neg hxu]
        obtain ⟨j, -, rfl⟩ := (hR x).mp hx
        exact hc.ne _ (hsW j)
  have hRW : R ⊆ W := fun x hx => by obtain ⟨j, -, rfl⟩ := (hR x).mp hx; exact hsW j
  have hτu : τ u ∉ R := by
    intro h
    obtain ⟨j, hj, hsj⟩ := (hR _).mp h
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hvt hsj
    · have h1 : τ (s (j - 1)) = τ (s k) := by
        have : s j = τ (s (j - 1)) := by
          simp only [s]; rw [← Function.iterate_succ_apply' τ (j - 1) v]; congr 1; omega
        rw [← this, hsj, show s k = u from hk]
      have := hsinj _ _ (by omega) le_rfl (hc.inj _ (hsW _) _ (hsW _) h1)
      omega
  exact hmin R hRW τ' hcov (Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hRW, fun h => hτu (h ▸ hc.maps u hu)⟩))

/-- The determinant of a chordless single-cycle cover. -/
lemma Cover.minor_eq {F : Matrix n n ℝ} {W : Finset n} {τ : n → n} (hc : Cover F W τ)
    (hchord : ∀ u ∈ W, ∀ v ∈ W, F u v ≠ 0 → v = τ u)
    (hsingle : ∀ T ⊆ W, T.Nonempty → (∀ u ∈ T, τ u ∈ T) → T = W)
    (hfix : ∀ u ∈ W, τ u ≠ u) :
    principalMinor F W = -(-1) ^ W.card * ∏ u ∈ W, F u (τ u) := by
  classical
  -- `τ` as a permutation of `W`
  let f : W → W := fun x => ⟨τ x, hc.maps x x.2⟩
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (hc.inj x x.2 y y.2 (congrArg Subtype.val h))
  let τW : Equiv.Perm W := Equiv.ofBijective f hf.bijective_of_finite
  have hτW : ∀ x, (τW x : n) = τ x := fun x => rfl
  -- it is a single cycle moving every point
  have hsupp : τW.support = univ := by
    ext x; simp only [Equiv.Perm.mem_support, mem_univ, iff_true]
    intro h; exact hfix x x.2 (by rw [← hτW, h])
  have hcyc : τW.IsCycle := by
    obtain ⟨x₀, hx₀⟩ := hc.nonempty
    let x0 : W := ⟨x₀, hx₀⟩
    refine ⟨x0, fun h => hfix x₀ hx₀ ?_, fun y _ => ?_⟩
    · have := congrArg Subtype.val h
      rwa [hτW] at this
    · let T : Finset n := W.filter (fun u => ∀ hu : u ∈ W, τW.SameCycle x0 ⟨u, hu⟩)
      have hT : T = W := hsingle T (filter_subset _ _)
        ⟨x₀, mem_filter.mpr ⟨hx₀, fun _ => Equiv.Perm.SameCycle.refl _ _⟩⟩
        (fun u hu => by
          obtain ⟨huW, hsc⟩ := mem_filter.mp hu
          refine mem_filter.mpr ⟨hc.maps u huW, fun hu' => ?_⟩
          have h1 : τW ⟨u, huW⟩ = ⟨τ u, hu'⟩ := Subtype.ext (hτW _)
          rw [← h1]
          exact Equiv.Perm.sameCycle_apply_right.mpr (hsc huW))
      have hy : (y : n) ∈ T := by rw [hT]; exact y.2
      exact (mem_filter.mp hy).2 y.2
  -- only `τW⁻¹` contributes to the Leibniz expansion
  unfold principalMinor
  rw [Matrix.det_apply, Finset.sum_eq_single τW⁻¹]
  · rw [Equiv.Perm.sign_inv, hcyc.sign, hsupp, card_univ, Fintype.card_coe]
    have hprod : ∏ i, (F.submatrix ((↑) : W → n) ((↑) : W → n)) (τW⁻¹ i) i =
        ∏ u ∈ W, F u (τ u) := by
      rw [← Equiv.prod_comp τW]
      have hinv : ∀ x, τW⁻¹ (τW x) = x := fun x => τW.symm_apply_apply x
      simp only [submatrix_apply, hinv, hτW]
      exact Finset.prod_coe_sort W (fun u => F u (τ u))
    rw [hprod, Units.smul_def]
    push_cast
    ring
  · intro σ _ hσ
    obtain ⟨x, hx⟩ : ∃ x, σ x ≠ τW⁻¹ x := by
      by_contra h; push_neg at h; exact hσ (Equiv.ext h)
    rw [Finset.prod_eq_zero (mem_univ x), smul_zero]
    simp only [submatrix_apply]
    by_contra hne
    apply hx
    have := hchord (σ x) (σ x).2 x x.2 hne
    rw [eq_comm, Equiv.Perm.inv_eq_iff_eq]
    exact Subtype.ext (by rw [hτW]; exact this)
  · intro h; exact absurd (mem_univ _) h

/-! ### The reduction -/

/-- Theorem 3.2: a counterexample yields, after a principal pivot, a fully semimonotone `Q0`
matrix with a weighted cycle block having an even number of positive entries. -/
theorem exists_cycle_counterexample {A : Matrix n n ℝ} (hE : IsE0f A) (hQ : IsQ0 A)
    (hP : ¬ IsP0 A) :
    ∃ X : Matrix n n ℝ, IsE0f X ∧ IsQ0 X ∧ ∃ D : CycleBlock X, Even D.P.card := by
  classical
  unfold IsP0 at hP
  push_neg at hP
  obtain ⟨S₀, hS₀⟩ := hP
  have hex : ∃ k, ∃ b X α, IsPPTOf A X b ∧ principalMinor X α < 0 ∧ α.card = k :=
    ⟨S₀.card, ∅, A, S₀, isPPTOf_empty A, hS₀, rfl⟩
  obtain ⟨b, X, α, hX, hneg, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ {b' : Finset n} {Y : Matrix n n ℝ} {γ : Finset n}, IsPPTOf A Y b' →
      principalMinor Y γ < 0 → α.card ≤ γ.card := by
    intro b' Y γ hY hγ
    rw [hcard]; exact Nat.find_min' hex ⟨b', Y, γ, hY, hγ, rfl⟩
  have hXE := hE.ppt hX
  have hXQ := hQ.ppt hX
  -- every proper nonempty principal minor of `X_αα` vanishes
  have hproper : ∀ γ ⊆ α, γ.Nonempty → γ ≠ α → principalMinor X γ = 0 := by
    intro γ hγα hγne hγneq
    have hlt : γ.card < α.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hγα, hγneq⟩)
    rcases lt_trichotomy (principalMinor X γ) 0 with h | h | h
    · exact absurd (hmin hX h) (not_le.mpr hlt)
    · exact h
    · obtain ⟨Y, hY⟩ := exists_ppt h.ne'
      have hid := principalMinor_ppt hY (α \ γ)
      rw [symmDiff_sdiff_of_subset hγα] at hid
      have hY' : principalMinor Y (α \ γ) < 0 := by
        by_contra hc; push_neg at hc
        have := mul_nonneg hc h.le
        linarith
      have := hmin (hX.trans hY) hY'
      rw [Finset.card_sdiff_of_subset hγα] at this
      have := hγne.card_pos
      omega
  have hαne : α.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; rw [principalMinor_empty] at hneg; linarith
  have hdiag : ∀ i ∈ α, X i i = 0 := by
    intro i hi
    by_cases hαi : α = {i}
    · subst hαi
      rw [principalMinor_singleton] at hneg
      linarith [hXE.isE0.diag_nonneg i]
    · rw [← principalMinor_singleton X i]
      exact hproper {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i) (Ne.symm hαi)
  -- a minimal cycle cover inside `α`
  have hcovex : ∃ k, ∃ W τ, W ⊆ α ∧ Cover X W τ ∧ W.card = k := by
    obtain ⟨τ, hτ⟩ := exists_cover hαne hneg.ne
    exact ⟨α.card, α, τ, subset_rfl, hτ, rfl⟩
  obtain ⟨W, τ, hWα, hcov, hWcard⟩ := Nat.find_spec hcovex
  have hWmin : ∀ W' ⊆ W, ∀ τ', Cover X W' τ' → W'.card < W.card → False := by
    intro W' hW' τ' hc' hlt
    have := Nat.find_min' hcovex ⟨W', τ', hW'.trans hWα, hc', rfl⟩
    omega
  have hWdiag : ∀ u ∈ W, X u u = 0 := fun u hu => hdiag u (hWα hu)
  have hchord := hcov.chordless hWmin hWdiag
  have hsingle : ∀ T ⊆ W, T.Nonempty → (∀ u ∈ T, τ u ∈ T) → T = W :=
    fun T hT hne hcl => hcov.closed_eq hWmin hT hne hcl
  have hfix : ∀ u ∈ W, τ u ≠ u := fun u hu h => hcov.ne u hu (by rw [h]; exact hWdiag u hu)
  have hWdet := hcov.minor_eq hchord hsingle hfix
  have hWα' : W = α := by
    by_contra hne
    have h0 := hproper W hWα hcov.nonempty hne
    rw [hWdet] at h0
    have hp : ∏ u ∈ W, X u (τ u) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u hu => hcov.ne u hu
    have : -(-1 : ℝ) ^ W.card ≠ 0 := by simp
    exact mul_ne_zero this hp h0
  subst hWα'
  -- the cycle block
  let D : CycleBlock X :=
    { α := W, succ := τ, nonempty := hcov.nonempty, succ_mem := hcov.maps, succ_inj := hcov.inj,
      single := hsingle,
      zero := fun i hi j hj hji => by by_contra h; exact hji (hchord i hi j hj h),
      ne_zero := hcov.ne }
  refine ⟨X, hXE, hXQ, D, ?_⟩
  -- parity of the positive entries from the sign of `det X_αα`
  have hsplit : ∏ u ∈ W, X u (τ u) =
      (-1) ^ D.N.card * ∏ u ∈ W, |X u (τ u)| := by
    have h1 : ∀ u ∈ W, X u (τ u) = (if X u (τ u) < 0 then -1 else 1) * |X u (τ u)| := by
      intro u _
      split_ifs with h
      · rw [abs_of_neg h]; ring
      · rw [abs_of_nonneg (not_lt.mp h)]; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const]
    rfl
  have hpos : 0 < ∏ u ∈ W, |X u (τ u)| :=
    Finset.prod_pos fun u hu => abs_pos.mpr (hcov.ne u hu)
  have hcardPN : D.P.card + D.N.card = W.card := by
    have := Finset.card_filter_add_card_filter_not (s := W)
      (fun u => 0 < X u (τ u))
    rw [← this]
    congr 1
    show (W.filter fun u => X u (τ u) < 0).card = (W.filter fun u => ¬ 0 < X u (τ u)).card
    congr 1
    refine Finset.filter_congr fun u hu => ?_
    constructor
    · intro h; exact not_lt.mpr h.le
    · intro h; exact lt_of_le_of_ne (not_lt.mp h) (hcov.ne u hu)
  rw [hWdet, hsplit] at hneg
  have hsgn : (0 : ℝ) < (-1) ^ (W.card + D.N.card) := by
    rw [pow_add]
    by_contra hc
    push_neg at hc
    have : 0 ≤ -(-1 : ℝ) ^ W.card * ((-1) ^ D.N.card * ∏ u ∈ W, |X u (τ u)|) := by
      have : -(-1 : ℝ) ^ W.card * ((-1) ^ D.N.card * ∏ u ∈ W, |X u (τ u)|) =
          -((-1) ^ W.card * (-1) ^ D.N.card) * ∏ u ∈ W, |X u (τ u)| := by ring
      rw [this]
      exact mul_nonneg (by linarith) hpos.le
    linarith
  have hev : Even (W.card + D.N.card) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at hsgn
    linarith
  have : Even (D.P.card + 2 * D.N.card) := by
    have : D.P.card + 2 * D.N.card = W.card + D.N.card := by omega
    rw [this]; exact hev
  rw [Nat.even_add] at this
  exact this.mpr (even_two_mul _)

end Stone
