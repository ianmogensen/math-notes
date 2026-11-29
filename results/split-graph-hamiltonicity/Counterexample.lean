import Std

namespace TianDong

abbrev V := Fin 20

def inClique (v : V) : Bool := decide (v.val < 10)

def cross (u v : V) : Bool := decide ((v.val - 10 + 10 - u.val) % 10 < 6)

def edge (u v : V) : Bool :=
  if inClique u then
    if inClique v then u != v else cross u v
  else if inClique v then cross v u else false

abbrev Adj (u v : V) : Prop := edge u v = true

theorem symmetric : ∀ u v, Adj u v → Adj v u := by decide
theorem loopless : ∀ u, ¬ Adj u u := by decide
theorem clique : ∀ u v, inClique u = true → inClique v = true → u ≠ v → Adj u v :=
  by decide
theorem independent : ∀ u v, inClique u = false → inClique v = false → ¬ Adj u v :=
  by decide

def allVertices : List V := List.finRange 20

theorem distinctVertices : allVertices.Nodup := by decide

/-- Reachability by walks in the graph induced by surviving vertices. -/
inductive Reach (deleted : List V) : V → V → Prop where
  | refl {u} : u ∉ deleted → Reach deleted u u
  | step {u v w} : u ∉ deleted → Adj u v → Reach deleted v w → Reach deleted u w

def ConnectedAfterDeleting (r : Nat) : Prop :=
  ∀ (deleted : List V), deleted.length < r →
    ∀ u v, u ∉ deleted → v ∉ deleted → Reach deleted u v

private theorem length_le_of_subset {xs ys : List V} (hn : xs.Nodup)
    (hs : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    have hxy := hs x (by simp)
    have hsub : ∀ a, a ∈ xs → a ∈ ys.erase x := by
      intro a ha
      have hne : a ≠ x := fun eq => hx (eq ▸ ha)
      exact (List.mem_erase_of_ne hne).2 (hs a (by simp [ha]))
    have h := ih hn hsub
    rw [List.length_erase_of_mem hxy] at h
    have hpos : 0 < ys.length := List.length_pos_of_mem hxy
    simp only [List.length_cons]
    omega

def cliqueNeighbors (u : V) : List V :=
  allVertices.filter (fun v => inClique v && edge u v)

theorem enoughCliqueNeighbors : ∀ u, inClique u = false →
    (cliqueNeighbors u).length = 6 := by decide

private theorem survivingClique (deleted : List V) (h : deleted.length < 6)
    (u : V) (hu : u ∉ deleted) :
    ∃ a, a ∉ deleted ∧ inClique a = true ∧ (u = a ∨ Adj u a) := by
  cases hc : inClique u with
  | true => exact ⟨u, hu, hc, Or.inl rfl⟩
  | false =>
    apply Classical.byContradiction
    intro no
    have hs : ∀ a, a ∈ cliqueNeighbors u → a ∈ deleted := by
      intro a ha
      obtain ⟨_, hboth⟩ := List.mem_filter.mp ha
      obtain ⟨hcl, he⟩ := Bool.and_eq_true_iff.mp hboth
      apply Classical.byContradiction
      intro hdel
      exact no ⟨a, hdel, hcl, Or.inr he⟩
    have hlen := length_le_of_subset (distinctVertices.sublist List.filter_sublist) hs
    change (cliqueNeighbors u).length ≤ deleted.length at hlen
    rw [enoughCliqueNeighbors u hc] at hlen
    omega

theorem connectedAfterDeletingFive : ConnectedAfterDeleting 6 := by
  intro deleted hd u v hu hv
  obtain ⟨a, ha, hca, hua⟩ := survivingClique deleted hd u hu
  obtain ⟨b, hb, hcb, hvb⟩ := survivingClique deleted hd v hv
  have hbv : Reach deleted b v := by
    rcases hvb with rfl | hvb
    · exact .refl hv
    · exact .step hb (symmetric _ _ hvb) (.refl hv)
  have hav : Reach deleted a v := by
    by_cases eq : a = b
    · simpa only [eq] using hbv
    · exact .step ha (clique _ _ hca hcb eq) hbv
  rcases hua with rfl | hua
  · exact hav
  · exact .step hu hua hav

def leafEdges : List V → Nat
  | [] => 0
  | x :: xs => leafEdges xs + xs.countP (edge x)

private theorem leafEdges_mono {xs ys : List V} (h : xs.Sublist ys) :
    leafEdges xs ≤ leafEdges ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih => simp only [leafEdges]; omega
  | cons_cons x h ih =>
    have hcount := h.countP_le (p := edge x)
    simp only [leafEdges]
    omega

/-- Branch on whether to take each neighbor. A partial selection with two
edges can be discarded because adding vertices cannot remove edges. -/
def sparseSelection (picked : List V) (k : Nat) : List V → Bool
  | [] => k == 0 && decide (leafEdges picked ≤ 1)
  | x :: xs =>
    if leafEdges picked > 1 then false
    else if k == 0 then true
    else if (x :: xs).length < k then false
    else sparseSelection (x :: picked) (k - 1) xs || sparseSelection picked k xs

private theorem sparseSelection_complete {chosen candidates : List V}
    (h : chosen.Sublist candidates) (picked : List V)
    (sparse : leafEdges (chosen.reverse ++ picked) ≤ 1) :
    sparseSelection picked chosen.length candidates = true := by
  induction h generalizing picked with
  | slnil => simpa [sparseSelection] using sparse
  | @cons chosen candidates x h ih =>
    have hsmall : leafEdges picked ≤ 1 :=
      Nat.le_trans (leafEdges_mono (List.sublist_append_right _ _)) sparse
    have hlen := h.length_le
    cases chosen with
    | nil => simp [sparseSelection, show ¬leafEdges picked > 1 by omega]
    | cons y ys =>
      simp only [sparseSelection, if_neg (show ¬leafEdges picked > 1 by omega),
        List.length_cons, Nat.succ_ne_zero, beq_iff_eq, if_false]
      have hn : ¬candidates.length + 1 < ys.length + 1 := by
        simp only [List.length_cons] at hlen
        omega
      rw [if_neg hn, Bool.or_eq_true]
      exact Or.inr (ih picked sparse)
  | @cons_cons chosen candidates x h ih =>
    have hsmall : leafEdges picked ≤ 1 :=
      Nat.le_trans (leafEdges_mono (List.sublist_append_right _ _)) sparse
    have hlen := h.length_le
    have hn : ¬candidates.length + 1 < chosen.length + 1 := by omega
    simp only [sparseSelection, if_neg (show ¬leafEdges picked > 1 by omega),
      List.length_cons, Nat.succ_ne_zero, beq_iff_eq, if_false, if_neg hn,
      Nat.add_sub_cancel, Bool.or_eq_true]
    exact Or.inl (ih (x :: picked) (by simpa using sparse))

def neighbors (c : V) : List V := allVertices.filter (edge c)

/-- Leaves are listed in vertex order as a sublist of the ordered neighbors.
Every seven such leaves span at least two edges. Their order does not affect
the induced edge count; reversing the list matches the search accumulator. -/
def FreeOfBothPatterns : Prop :=
  ∀ c (leaves : List V), leaves.Sublist (neighbors c) →
    leaves.length = 7 → 2 ≤ leafEdges leaves.reverse

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem noSparseSelection : ∀ c, sparseSelection [] 7 (neighbors c) = false := by
  decide +kernel

theorem freeOfBothPatterns : FreeOfBothPatterns := by
  intro c leaves hsub hlen
  apply Classical.byContradiction
  intro h
  have hh := sparseSelection_complete hsub [] (by simpa using (show leafEdges leaves.reverse ≤ 1 by omega))
  rw [hlen, noSparseSelection] at hh
  contradiction

/-- Every subset of a vertex neighborhood occurs as an ordered sublist. -/
theorem freeForAnySubset (c : V) (selected : V → Bool)
    (ha : ∀ v, selected v = true → Adj c v)
    (hl : (allVertices.filter selected).length = 7) :
    2 ≤ leafEdges (allVertices.filter selected).reverse := by
  have heq : (neighbors c).filter selected = allVertices.filter selected := by
    rw [neighbors, List.filter_filter]
    congr 1
    funext v
    cases hs : selected v <;> simp [hs, ha v]
  apply freeOfBothPatterns c (allVertices.filter selected) _ hl
  rw [← heq]
  exact List.filter_sublist

def wCount (p : List V) := p.countP inClique
def jCount (p : List V) := p.countP (fun v => !inClique v)

/-- Each consecutive pair of vertices in the list is joined by an edge. -/
def IsWalk : List V → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => Adj x y ∧ IsWalk (y :: xs)

/-- Equal sides preclude a spanning path whose first and last vertices
are both in the clique. This bound is proved by induction on the path. -/
private theorem separation (x z : V) (p : List V)
    (hz : inClique z = true) (hlast : (x :: p).getLast? = some z)
    (hc : IsWalk (x :: p)) :
    jCount (x :: p) + (if inClique x then 1 else 0) ≤ wCount (x :: p) := by
  induction p generalizing x with
  | nil =>
    have h : x = z := by simpa using hlast
    simp [h, hz, jCount, wCount]
  | cons y p ih =>
    obtain ⟨hxy, hchain⟩ := hc
    have htail : (y :: p).getLast? = some z := by simpa using hlast
    have h := ih y htail hchain
    cases hx : inClique x <;> cases hy : inClique y
    · exact False.elim (independent x y hx hy hxy)
    all_goals
      simp only [hy, Bool.false_eq_true, if_false, if_true] at h
      simp only [jCount, wCount, List.countP_cons, hx, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, if_false, if_true] at h ⊢
      omega

def HamiltonPath (u v : V) (p : List V) : Prop :=
  p.head? = some u ∧ p.getLast? = some v ∧ p.Perm allVertices ∧ IsWalk p

def HamiltonConnected : Prop :=
  ∀ u v : V, u ≠ v → ∃ p, HamiltonPath u v p

theorem notHamiltonConnected : ¬ HamiltonConnected := by
  intro h
  obtain ⟨p, hhead, hlast, hp, hchain⟩ := h 0 1 (by decide)
  cases p with
  | nil => cases hhead
  | cons x p =>
    have hx : x = 0 := by simpa using hhead
    subst x
    have hsep := separation 0 1 p (by decide) hlast hchain
    have hw : wCount (0 :: p) = 10 := by
      rw [wCount, List.countP_eq_length_filter, (hp.filter inClique).length_eq]
      decide
    have hj : jCount (0 :: p) = 10 := by
      rw [jCount, List.countP_eq_length_filter, (hp.filter (fun v => !inClique v)).length_eq]
      decide
    change jCount (0 :: p) + 1 ≤ wCount (0 :: p) at hsep
    omega

theorem counterexample_r6 :
    3 ≤ (6 : Nat) ∧ 2 * 6 + 7 ≤ allVertices.length ∧
    ConnectedAfterDeleting 6 ∧ FreeOfBothPatterns ∧ ¬ HamiltonConnected :=
  ⟨by decide, by decide, connectedAfterDeletingFive, freeOfBothPatterns,
   notHamiltonConnected⟩

#print axioms symmetric
#print axioms loopless
#print axioms clique
#print axioms independent
#print axioms freeForAnySubset
#print axioms counterexample_r6

end TianDong
