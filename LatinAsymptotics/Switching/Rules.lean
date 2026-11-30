import LatinAsymptotics.Switching.TouchLevel

/-!
# Exact sum rules and the two-sided matched/free comparison

The remaining exact identities used in the analysis: the sum rule for links, the invariance of
the overlap count under the choice of the matched column, and the two-sided comparison of the
link counts to a matched and to a free symbol.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- A symbol is not linked to itself. -/
theorem not_link_self (R : PRect m n) (c c' s : Fin n) : ¬ Link R c c' s s :=
  fun h ↦ h.not_occ h.occ_right

/-- **Sum rule for links.** At level `J + 1`, the links of a free symbol `s` to the `J + 1`
matched symbols and the `n - J - 2` other free symbols add up to the event that `s` is in the
first column only. -/
theorem cnt_link_sum_eq (J : ℕ) (hJ : J < n) {c c' s h : Fin n} (hc : J + 1 ≤ c.val)
    (hc' : J + 1 ≤ c'.val) (hs : J + 1 ≤ s.val) (hh : J + 1 ≤ h.val) (hcc : c ≠ c')
    (hsh : s ≠ h) :
    (J + 1) * cnt (m := m) (J + 1) (fun R ↦ Link R c c' s ⟨J, hJ⟩)
        + (n - J - 2) * cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h)
      = cnt (m := m) (J + 1) (fun R ↦ Occ c s R ∧ ¬ Occ c' s R) := by
  classical
  have hsum : ∀ g ∈ (univ : Finset (Fin n)),
      cnt (m := m) (J + 1) (fun R ↦ Link R c c' s g)
        + (if g = s then cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h) else 0)
      = if g.val < J + 1 then cnt (m := m) (J + 1) (fun R ↦ Link R c c' s ⟨J, hJ⟩)
        else cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h) := by
    intro g _
    split_ifs with h1 h2 h2
    · subst h1; omega
    · subst h1
      rw [Nat.add_eq_right]
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun R _ ↦ not_link_self R c c' g)
    · rw [add_zero]
      exact cnt_link_matched hc hc' hs h2 (Nat.lt_succ_self J)
    · rw [add_zero]
      exact cnt_link_free hc hc' hs (by omega) hc hc' hs hh hcc (fun e ↦ h1 e.symm) hcc hsh
  have h1 := sum_congr rfl hsum
  rw [sum_add_distrib, sum_ite_eq' univ s, if_pos (mem_univ _), sum_cnt_link, sum_ite,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  have hlt : (univ.filter fun g : Fin n ↦ g.val < J + 1).card = J + 1 := by
    rw [Fin.card_filter_val_lt]; omega
  have hge : (univ.filter fun g : Fin n ↦ ¬ g.val < J + 1).card = n - (J + 1) := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun g : Fin n ↦ g.val < J + 1)
    rw [hlt, card_univ, Fintype.card_fin] at this
    omega
  rw [hlt, hge] at h1
  have h2 : n - (J + 1) = (n - J - 2) + 1 := by
    have := h.isLt
    have := s.isLt
    have : s.val ≠ h.val := fun e ↦ hsh (Fin.ext e)
    omega
  rw [h2, add_mul, one_mul] at h1
  linarith

/-- **Two-sided comparison** of the link counts to the last matched symbol and to a free
symbol. -/
theorem cnt_link_matched_free (J : ℕ) (hJ : J < n) {c c' s h : Fin n} (hs : J + 1 ≤ s.val)
    (hh : J + 1 ≤ h.val) (hsh : s ≠ h) :
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h)
        ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s ⟨J, hJ⟩)
          + cnt (m := m) J
              (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ TouchPair ⟨J, hJ⟩ h c c' ⟨J, hJ⟩ R) ∧
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s ⟨J, hJ⟩)
        ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h)
          + cnt (m := m) J
              (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ TouchPair h ⟨J, hJ⟩ c c' ⟨J, hJ⟩ R) := by
  have h1 := cnt_link_matched_eq (m := m) J hJ (c := c) (c' := c') hs hh hsh
  have h2 : cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      ≤ cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ Occ ⟨J, hJ⟩ h R)
        + cnt (m := m) J
            (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ TouchPair ⟨J, hJ⟩ h c c' ⟨J, hJ⟩ R) :=
    cnt_link_occ_le (Nat.le_refl J) (by omega) ⟨J, hJ⟩ c c' s ⟨J, hJ⟩
  have h3 : cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ Occ ⟨J, hJ⟩ h R)
      ≤ cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
        + cnt (m := m) J
            (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ TouchPair h ⟨J, hJ⟩ c c' ⟨J, hJ⟩ R) :=
    cnt_link_occ_le (by omega) (Nat.le_refl J) ⟨J, hJ⟩ c c' s ⟨J, hJ⟩
  constructor <;> omega

/-- The overlap count with a matched column is the same for all matched columns. -/
theorem cnt_overlap_matched {J : ℕ} {c s v v₁ : Fin n} (hc : J ≤ c.val) (hs : J ≤ s.val)
    (hv : v.val < J) (hv₁ : v₁.val < J) :
    cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ v s R)
      = cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ v₁ s R) := by
  have hcomp : Compat J (Equiv.swap v v₁) (Equiv.swap v v₁) := by
    intro i hi
    refine ⟨?_, rfl⟩
    by_cases h1 : i = v
    · rw [h1, Equiv.swap_apply_left]; exact hv₁
    by_cases h2 : i = v₁
    · rw [h2, Equiv.swap_apply_right]; exact hv
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have fix : ∀ a : Fin n, J ≤ a.val → Equiv.swap v v₁ a = a := fun a ha ↦
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)
  rw [← cnt_act hcomp (fun R ↦ Occ c s R ∧ Occ v₁ s R)]
  refine cnt_congr fun R _ ↦ ?_
  rw [occ_act, occ_act, Equiv.swap_inv, fix c hc, fix s hs, Equiv.swap_apply_right]

/-- **Sum rule for overlaps** at level `J + 1`. -/
theorem cnt_overlap_sum_eq (J : ℕ) (hJ : J < n) {c c' s : Fin n} (hc : J + 1 ≤ c.val)
    (hc' : J + 1 ≤ c'.val) (hs : J + 1 ≤ s.val) (hcc : c ≠ c') :
    (J + 1) * cnt (m := m) (J + 1) (fun R ↦ Occ c s R ∧ Occ ⟨J, hJ⟩ s R)
        + (n - (J + 1)) * cnt (m := m) (J + 1) (fun R ↦ Occ c s R ∧ Occ c' s R)
        + cnt (m := m) (J + 1) (Occ c s)
      = m * cnt (m := m) (J + 1) (Occ c s)
        + cnt (m := m) (J + 1) (fun R ↦ Occ c s R ∧ Occ c' s R) :=
  sum_cnt_overlap (J + 1) hc hc' hcc _ fun _ hv ↦
    cnt_overlap_matched hc hs hv (Nat.lt_succ_self J)

end LatinAsymptotics.Switching
