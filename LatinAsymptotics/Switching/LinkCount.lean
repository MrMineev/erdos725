import LatinAsymptotics.Switching.Occupation

/-!
# Counting links

The number of rectangles with a given link does not depend on the choice of the free columns
and free symbols, and the links of a symbol sum to the event that the symbol is in one column
only.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- A permutation fixing the first `J` indices that moves two free indices to two others. -/
theorem exists_perm_two {J : ℕ} {a a' b b' : Fin n} (ha : J ≤ a.val) (ha' : J ≤ a'.val)
    (hb : J ≤ b.val) (hb' : J ≤ b'.val) (hab : a ≠ a') (hbb : b ≠ b') :
    ∃ π : Equiv.Perm (Fin n), (∀ x : Fin n, x.val < J → π x = x) ∧ π a = b ∧ π a' = b' := by
  obtain ⟨π, h1, h2⟩ := exists_perm_fix J (fun i ↦ if i = 0 then a else a')
    (fun i ↦ if i = 0 then b else b') 2
    (fun i _ ↦ by split_ifs <;> assumption)
    (fun i _ ↦ by split_ifs <;> assumption)
    (fun i hi j hj h ↦ by
      split_ifs at h with h3 h4 h4
      · omega
      · exact absurd h hab
      · exact absurd h.symm hab
      · omega)
    (fun i hi j hj h ↦ by
      split_ifs at h with h3 h4 h4
      · omega
      · exact absurd h hbb
      · exact absurd h.symm hbb
      · omega)
  exact ⟨π, h1, by simpa using h2 0 (by omega), by simpa using h2 1 (by omega)⟩

/-- The link count is the same for all free columns and free symbols. -/
theorem cnt_link_free {J : ℕ} {c c' s g c₁ c₁' s₁ g₁ : Fin n}
    (hc : J ≤ c.val) (hc' : J ≤ c'.val) (hs : J ≤ s.val) (hg : J ≤ g.val)
    (hc₁ : J ≤ c₁.val) (hc₁' : J ≤ c₁'.val) (hs₁ : J ≤ s₁.val) (hg₁ : J ≤ g₁.val)
    (hcc : c ≠ c') (hsg : s ≠ g) (hcc₁ : c₁ ≠ c₁') (hsg₁ : s₁ ≠ g₁) :
    cnt (m := m) J (fun R ↦ Link R c c' s g) = cnt (m := m) J (fun R ↦ Link R c₁ c₁' s₁ g₁) := by
  obtain ⟨π, h1, rfl, rfl⟩ := exists_perm_two hc₁ hc₁' hc hc' hcc₁ hcc
  obtain ⟨π', h1', rfl, rfl⟩ := exists_perm_two hs₁ hg₁ hs hg hsg₁ hsg
  rw [← cnt_act (compat_of_fix h1 h1') (fun R ↦ Link R (π c₁) (π c₁') (π' s₁) (π' g₁))]
  exact cnt_congr fun R hR ↦ link_act (mem_Om.mp hR).1

open scoped Classical in
/-- A symbol in column `c` only is linked to exactly one symbol. -/
theorem card_filter_link {R : PRect m n} (hR : IsLatin R) (c c' s : Fin n) :
    (univ.filter fun g ↦ Link R c c' s g).card = if Occ c s R ∧ ¬ Occ c' s R then 1 else 0 := by
  split_ifs with h
  · obtain ⟨⟨r0, rfl⟩, h2⟩ := h
    rw [card_eq_one]
    refine ⟨R (endRow R c c' r0) c', ?_⟩
    ext g
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨r1, h3, -, h4⟩
      rw [← h4, hR c h3]
    · rintro rfl
      exact ⟨r0, rfl, isStart_of_not_occ h2, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro g _ hl
    exact h ⟨hl.occ_left, hl.not_occ⟩

/-- The links of a symbol sum to the event that it is in the first column only. -/
theorem sum_cnt_link (J : ℕ) (c c' s : Fin n) :
    ∑ g, cnt (m := m) J (fun R ↦ Link R c c' s g)
      = cnt (m := m) J (fun R ↦ Occ c s R ∧ ¬ Occ c' s R) := by
  classical
  simp_rw [cnt_eq, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_congr rfl fun R hR ↦ card_filter_link (mem_Om.mp hR).1 c c' s]
  simp

end LatinAsymptotics.Switching
