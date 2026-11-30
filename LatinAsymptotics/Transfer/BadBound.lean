import LatinAsymptotics.Transfer.Words

/-!
# The charge for the repeated columns of the exploration

For the guarded exploration of the tree of words, the right-hand side of `DTree.bad_le` is at most
twice the sum, over the pairs of distinct words at the same column, of `s` to the power of the
number of the words required by the pair, minus one (`badBound_run_le`).
-/

open Finset

namespace LatinAsymptotics

namespace DTree

variable {V α β : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem within_map {Q : Finset V} (F : α → β) : ∀ t : DTree V α, Within Q t → Within Q (map F t)
  | leaf _, _ => trivial
  | node _ t0 t1, h => ⟨h.1, within_map F t0 h.2.1, within_map F t1 h.2.2⟩

theorem reach_map (s : ℝ) (τ : V) (F : α → β) : ∀ t : DTree V α, reach s τ (map F t) = reach s τ t
  | leaf _ => rfl
  | node _ t0 t1 => by simp only [map, reach, reach_map s τ F t0, reach_map s τ F t1]

theorem reach1_map (s : ℝ) (τ : V) (F : α → β) :
    ∀ t : DTree V α, reach1 s τ (map F t) = reach1 s τ t
  | leaf _ => rfl
  | node _ t0 t1 => by simp only [map, reach1, reach1_map s τ F t0, reach1_map s τ F t1]

theorem hit_map (s : ℝ) (τ' τ : V) (F : α → β) :
    ∀ t : DTree V α, hit s τ' τ (map F t) = hit s τ' τ t
  | leaf _ => rfl
  | node _ t0 t1 => by
    simp only [map, hit, hit_map s τ' τ F t0, hit_map s τ' τ F t1, reach_map, reach1_map]

omit [DecidableEq V] in
theorem bad_map {C : Type*} [DecidableEq C] (s : ℝ) (φ : V → C) (F : α → β) :
    ∀ (t : DTree V α) (h : C → Option Bool), bad s φ h (map F t) = bad s φ h t
  | leaf _, _ => rfl
  | node _ t0 t1, h => by
    simp only [map, bad, bad_map s φ F t0, bad_map s φ F t1]

theorem badBound_map {C : Type*} [DecidableEq C] (s : ℝ) (φ : V → C) (Q : Finset V)
    (h : C → Option Bool) (F : α → β) (t : DTree V α) :
    badBound s φ Q h (map F t) = badBound s φ Q h t := by
  simp only [badBound, reach_map, reach1_map, hit_map]

variable {Req : V → Finset V}

theorem within_run {Q : Finset V} : ∀ (L : List V) (O : Finset V), (∀ τ ∈ L, τ ∈ Q) →
    Within Q (run Req L O)
  | [], _, _ => trivial
  | σ :: L, O, h => by
    have hL : ∀ τ ∈ L, τ ∈ Q := fun τ hτ ↦ h τ (List.mem_cons_of_mem _ hτ)
    simp only [run]
    split_ifs
    · exact ⟨h σ List.mem_cons_self, within_run L O hL, within_run L _ hL⟩
    · exact within_run L O hL

theorem hit_run_self (s : ℝ) (τ : V) : ∀ (L : List V) (O : Finset V), L.Nodup →
    hit s τ τ (run Req L O) = 0
  | [], _, _ => rfl
  | σ :: L, O, h => by
    obtain ⟨hσL, hnd⟩ := List.nodup_cons.1 h
    simp only [run]
    split_ifs
    · simp only [hit, hit_run_self s τ L _ hnd]
      by_cases e : σ = τ
      · subst e
        rw [reach1_run_eq_zero s L _ hσL, reach_run_eq_zero s L _ hσL]
        simp
      · simp [e]
    · exact hit_run_self s τ L O hnd

end DTree

variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C] (o : I)

theorem card_need_of_mem_Lset {N : ℕ} {τ : List I} (h : τ ∈ Lset N) :
    (need o τ).card = (Req o τ).card + 1 := by
  obtain ⟨-, i, -, hlen⟩ := mem_Lset.1 h
  rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
  · simp at hlen
  · simp only [List.length_cons, List.length_nil] at hlen; omega
  · rw [need_cons_cons, card_insert_of_notMem (not_mem_Req_self o _)]

/-- The weight of a pair of words. -/
noncomputable def collW (s : ℝ) (φ : List I → C) (x : List I × List I) : ℝ :=
  if x.1 ≠ x.2 ∧ φ x.1 = φ x.2 then s ^ ((need o x.1 ∪ need o x.2).card - 1) else 0

omit [Fintype I] in
theorem collW_nonneg {s : ℝ} (hs0 : 0 ≤ s) (φ : List I → C) (x : List I × List I) :
    0 ≤ collW o s φ x := by
  unfold collW; split_ifs
  · positivity
  · exact le_rfl

theorem badBound_run_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (φ : List I → C) (N : ℕ) :
    DTree.badBound s φ (Lset N) (fun c ↦ if c = φ [] then some true else none)
        (DTree.run (Req o) (Llist o N) ∅)
      ≤ 2 * ∑ x ∈ insert [] (Lset N) ×ˢ insert [] (Lset N), collW o s φ x := by
  have h0 : ([] : List I) ∉ Lset (I := I) N := fun h ↦ by
    obtain ⟨-, i, -, hlen⟩ := mem_Lset.1 h
    simp at hlen
  have hO : ∀ σ ∈ Llist o N, σ ∉ (∅ : Finset (List I)) := fun _ _ ↦ notMem_empty _
  have hnd := nodup_Llist (I := I) o N
  have hpow : ∀ {a b : ℕ}, a ≤ b → s ^ b ≤ s ^ a := fun h ↦ pow_le_pow_of_le_one hs0 hs1 h
  -- the first sum
  have hA : (∑ τ ∈ Lset N, if (fun c ↦ if c = φ [] then some true else none) (φ τ) = some true
      then DTree.reach s τ (DTree.run (Req o) (Llist o N) ∅) else 0)
      ≤ ∑ τ ∈ Lset N, collW o s φ (τ, []) := by
    refine sum_le_sum fun τ hτ ↦ ?_
    by_cases e : φ τ = φ []
    · have hne : τ ≠ [] := fun h ↦ h0 (h ▸ hτ)
      have h1 := (DTree.reach_run_le (Req := Req o) hs0 hs1 τ _ ∅ hnd hO).trans
        (DTree.pb_le_pow hs0 _ _ _)
      rw [sdiff_empty] at h1
      simp only [e, if_true, collW, hne, ne_eq, not_false_eq_true, and_self]
      have : (need o τ ∪ need o []).card - 1 = (Req o τ).card := by
        have : need o ([] : List I) = ∅ := rfl
        rw [this, union_empty, card_need_of_mem_Lset o hτ]; rfl
      rw [this]
      exact h1
    · simp only [e, if_false]
      exact collW_nonneg o hs0 φ _
  have hB : (∑ τ ∈ Lset N, if (fun c ↦ if c = φ [] then some true else none) (φ τ) = some false
      then DTree.reach1 s τ (DTree.run (Req o) (Llist o N) ∅) else 0) = 0 := by
    refine sum_eq_zero fun τ _ ↦ ?_
    rw [if_neg]
    simp only
    split_ifs <;> simp
  have hC : (∑ τ' ∈ Lset N, ∑ τ ∈ Lset N, if φ τ' = φ τ
      then DTree.hit s τ' τ (DTree.run (Req o) (Llist o N) ∅) else 0)
      ≤ ∑ x ∈ Lset N ×ˢ Lset N, 2 * collW o s φ x := by
    rw [sum_product]
    refine sum_le_sum fun τ' hτ' ↦ sum_le_sum fun τ hτ ↦ ?_
    have hn := collW_nonneg o hs0 φ (τ', τ)
    by_cases e : φ τ' = φ τ
    · rw [if_pos e]
      by_cases e2 : τ' = τ
      · rw [e2, DTree.hit_run_self s τ _ _ hnd]
        have := collW_nonneg o hs0 φ (τ, τ)
        linarith
      · have h1 := DTree.hit_run_le (Req := Req o) hs0 hs1 τ' τ _ ∅ hnd hO
        have h2 := DTree.pb_le_pow hs0 (Req o τ ∪ Req o τ' ∪ {τ'}) (Llist o N) ∅
        have h3 := DTree.pb_le_pow hs0 (Req o τ ∪ Req o τ' ∪ {τ}) (Llist o N) ∅
        rw [sdiff_empty] at h2 h3
        have hsub : ∀ x z : List I, (need o τ' ∪ need o τ).erase z ⊆ Req o τ ∪ Req o τ' ∪ {x} →
            s ^ (Req o τ ∪ Req o τ' ∪ {x}).card ≤ s ^ ((need o τ' ∪ need o τ).card - 1) :=
          fun x z h ↦ hpow (pred_card_le_card_erase.trans (card_le_card h))
        have hneed : ∀ {ρ : List I}, ρ ∈ Lset N → need o ρ = insert ρ (Req o ρ) := by
          intro ρ hρ
          obtain ⟨-, i, -, hlen⟩ := mem_Lset.1 hρ
          rcases ρ with _ | ⟨b, _ | ⟨a, p⟩⟩
          · simp at hlen
          · simp only [List.length_cons, List.length_nil] at hlen; omega
          · rfl
        have g1 := hsub τ τ' (by
          intro y hy
          rw [hneed hτ', hneed hτ] at hy
          simp only [mem_erase, mem_union, mem_insert, mem_singleton] at hy ⊢
          tauto)
        have g2 := hsub τ' τ (by
          intro y hy
          rw [hneed hτ', hneed hτ] at hy
          simp only [mem_erase, mem_union, mem_insert, mem_singleton] at hy ⊢
          tauto)
        simp only [collW, ne_eq, e2, not_false_eq_true, e, and_self, if_true]
        linarith
    · rw [if_neg e]; linarith
  unfold DTree.badBound
  rw [hB, add_zero]
  have hdisj : Disjoint (Lset (I := I) N ×ˢ Lset N) (Lset (I := I) N ×ˢ ({[]} : Finset (List I))) := by
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_product] at hx hx'
    exact h0 (mem_singleton.1 hx'.2 ▸ hx.2)
  have hsubset : Lset (I := I) N ×ˢ Lset N ∪ Lset (I := I) N ×ˢ ({[]} : Finset (List I))
      ⊆ insert [] (Lset N) ×ˢ insert [] (Lset N) := by
    intro x hx
    simp only [mem_union, mem_product, mem_singleton, mem_insert] at hx ⊢
    tauto
  have h4 := sum_le_sum_of_subset_of_nonneg hsubset
    (fun x _ _ ↦ collW_nonneg o hs0 φ x)
  rw [sum_union hdisj] at h4
  have h5 : ∑ x ∈ Lset (I := I) N ×ˢ ({[]} : Finset (List I)), collW o s φ x
      = ∑ τ ∈ Lset N, collW o s φ (τ, []) := by
    rw [sum_product]; simp
  rw [h5] at h4
  rw [← mul_sum] at hC
  have h6 : 0 ≤ ∑ τ ∈ Lset N, collW o s φ (τ, ([] : List I)) :=
    sum_nonneg fun τ _ ↦ collW_nonneg o hs0 φ _
  linarith

end LatinAsymptotics
