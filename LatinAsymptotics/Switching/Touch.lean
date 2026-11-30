import LatinAsymptotics.Switching.SymSwitch

/-!
# Chains that touch a column

For two symbols `h`, `h'` and a column `x`, at most one column `v ≠ x` has a chain that touches
`x`. Hence the number of rectangles with a given event and a touching chain, summed over `v`, is
at most the number of rectangles with the event.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

section chains

variable {R : PRect m n} {c c' : Fin n}

/-- The complement of a closed set is closed. -/
theorem closed_compl {T : Finset (Fin m)} (hT : Closed R c c' T) : Closed R c c' Tᶜ := by
  intro r hr r' hr'
  rw [mem_compl] at hr
  rw [mem_compl, not_not] at hr'
  have := hT r' hr' r hr
  exact ⟨fun e ↦ this.2 e.symm, fun e ↦ this.1 e.symm⟩

/-- The chains of two different starts are disjoint. -/
theorem eq_of_mem_chainRows (hR : IsLatin R) {r0 r1 r : Fin m} (h0 : IsStart R c c' r0)
    (h1 : IsStart R c c' r1) (hr0 : r ∈ chainRows R c c' r0) (hr1 : r ∈ chainRows R c c' r1) :
    r0 = r1 := by
  by_contra hne
  have hn : r0 ∉ chainRows R c c' r1 := fun hm ↦ by
    rcases eq_or_not_isStart_of_mem hm with e | e
    · exact hne e
    · exact e h0
  have hsub := chainRows_subset_of_closed (closed_compl (closed_chainRows hR h1))
    (mem_compl.mpr hn)
  exact mem_compl.mp (hsub hr0) hr1

/-- A row of a chain other than its first row has a predecessor in the chain. -/
theorem exists_pred_of_mem {r0 r : Fin m} (hr : r ∈ chainRows R c c' r0) (hne : r ≠ r0) :
    ∃ q ∈ chainRows R c c' r0, R r c = R q c' := by
  obtain ⟨k, rfl⟩ := mem_chainRows.mp hr
  induction k with
  | zero => exact absurd rfl hne
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hne ⊢
    by_cases he : IsEnd R c c' ((nxt R c c')^[k] r0)
    · rw [nxt_of_isEnd he] at hne ⊢
      exact ih (mem_chainRows.mpr ⟨k, rfl⟩) hne
    · exact ⟨_, mem_chainRows.mpr ⟨k, rfl⟩, nxt_spec he⟩

end chains

/-- A touching chain of a column `v ≠ x` contains the row with `h'` in column `x`. -/
theorem Touch.exists_row {R : PRect m n} {h h' v x : Fin n} (ht : Touch R h h' v x)
    (hv : v ≠ x) :
    ∃ r0, R r0 v = h ∧ IsStart (inv R) h h' r0 ∧ ∃ r ∈ chainRows (inv R) h h' r0, R r x = h' := by
  obtain ⟨r0, h0, hst, r, hr, e | e⟩ := ht
  · have hne : r ≠ r0 := by
      rintro rfl
      exact hv ((R r).injective (h0.trans e.symm))
    obtain ⟨q, hq, hq'⟩ := exists_pred_of_mem hr hne
    rw [inv_apply_eq.mpr e] at hq'
    exact ⟨r0, h0, hst, q, hq, inv_apply_eq.mp hq'.symm⟩
  · exact ⟨r0, h0, hst, r, hr, e⟩

open scoped Classical in
/-- At most one column `v ≠ x` has a chain that touches `x`. -/
theorem card_touch_le_one {R : PRect m n} (hR : IsLatin R) (h h' x : Fin n) :
    (univ.filter fun v ↦ v ≠ x ∧ Touch R h h' v x).card ≤ 1 := by
  rw [card_le_one]
  intro v hv w hw
  rw [mem_filter] at hv hw
  obtain ⟨r0, h0, hst0, r, hr, e⟩ := hv.2.2.exists_row hv.2.1
  obtain ⟨r1, h1, hst1, r', hr', e'⟩ := hw.2.2.exists_row hw.2.1
  obtain rfl : r = r' := hR x (e.trans e'.symm)
  obtain rfl := eq_of_mem_chainRows (isLatin_inv hR) hst0 hst1 hr hr'
  exact (R r0).injective (h0.trans h1.symm)

open scoped Classical in
/-- At most two columns outside `c`, `c'` have a chain that touches `c` or `c'`. -/
theorem card_touch_le_two {R : PRect m n} (hR : IsLatin R) (h h' c c' : Fin n) :
    (univ.filter fun v ↦ (v ≠ c ∧ v ≠ c') ∧
      (Touch R h h' v c ∨ Touch R h h' v c')).card ≤ 2 := by
  have hsub : (univ.filter fun v ↦ (v ≠ c ∧ v ≠ c') ∧ (Touch R h h' v c ∨ Touch R h h' v c'))
      ⊆ (univ.filter fun v ↦ v ≠ c ∧ Touch R h h' v c)
        ∪ (univ.filter fun v ↦ v ≠ c' ∧ Touch R h h' v c') := by
    intro v hv
    rw [mem_filter] at hv
    rw [mem_union, mem_filter, mem_filter]
    rcases hv.2.2 with e | e
    · exact Or.inl ⟨mem_univ _, hv.2.1.1, e⟩
    · exact Or.inr ⟨mem_univ _, hv.2.1.2, e⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  have h1 := card_touch_le_one hR h h' c
  have h2 := card_touch_le_one hR h h' c'
  omega

/-- If each rectangle has at most `k` indices `v` with property `P v`, the counts of
`Z ∧ P v` sum to at most `k` times the count of `Z`. -/
theorem sum_cnt_le {J : ℕ} (Z : PRect m n → Prop) (P : Fin n → PRect m n → Prop) (k : ℕ)
    [∀ R, DecidablePred fun v ↦ P v R]
    (hk : ∀ R ∈ Om m n J, (univ.filter fun v ↦ P v R).card ≤ k) :
    ∑ v, cnt J (fun R ↦ Z R ∧ P v R) ≤ k * cnt J Z := by
  classical
  simp_rw [cnt_eq, card_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun R hR ↦ ?_
  by_cases hZ : Z R
  · simp only [hZ, true_and, if_true, mul_one]
    rw [← card_filter]
    exact hk R hR
  · simp [hZ]

end LatinAsymptotics.Switching
