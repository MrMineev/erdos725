import LatinAsymptotics.Switching.LinkOcc
import LatinAsymptotics.Switching.SymLevel2

/-!
# A link together with an arbitrary symbol in a third column

A sum rule over the third column `v` for the counts of `Link R c c' s h ∧ Occ v g R`. For
`g = h` and a further symbol `h''` its difference is the sum rule for the differences
`cnt (E ∧ Occ v h'') - cnt (E ∧ Occ v h)`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- The count is the same for all free third columns. -/
theorem cnt_link_col_free {J : ℕ} {c c' v w s h g : Fin n} (hv : J ≤ v.val) (hw : J ≤ w.val)
    (hvc : v ≠ c) (hvc' : v ≠ c') (hwc : w ≠ c) (hwc' : w ≠ c') :
    cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v g R)
      = cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ w g R) := by
  rw [← cnt_act (compat_of_fix (swap_fix hv hw) fun _ _ ↦ rfl) (π' := 1)
    (fun R ↦ Link R c c' s h ∧ Occ w g R)]
  refine cnt_congr fun R hR ↦ ?_
  have hL := (mem_Om.mp hR).1
  have l := link_act (π := Equiv.swap v w) (π' := 1) hL (c := c) (c' := c') (s := s) (g := h)
  rw [Equiv.swap_apply_of_ne_of_ne hvc.symm hwc.symm,
    Equiv.swap_apply_of_ne_of_ne hvc'.symm hwc'.symm] at l
  simp only [Equiv.Perm.coe_one, id_eq] at l
  rw [l, occ_act, Equiv.swap_inv, Equiv.swap_apply_right]
  simp

/-- The sum rule for a symbol `g` in a third column. Here `PM` is the common count for a
matched third column. -/
theorem sum_cnt_link_col (J : ℕ) {c c' v s h g : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (hv : J ≤ v.val) (hcc : c ≠ c') (hvc : v ≠ c) (hvc' : v ≠ c') (PM : ℕ)
    (hPM : ∀ x : Fin n, x.val < J →
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x g R) = PM) :
    J * PM + (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v g R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c g R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c' g R)
      = m * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  classical
  have hsum : ∑ x, cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x g R)
      = m * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
    simp_rw [cnt_eq, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun R hR ↦ ?_
    by_cases hl : Link R c c' s h
    · simp only [hl, true_and, if_true, mul_one]
      rw [← card_filter]
      exact card_filter_occ (mem_Om.mp hR).1 g
    · simp [hl]
  set U := cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v g R) with hU
  set V := cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c g R) with hV
  set V' := cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c' g R) with hV'
  have hterm : ∀ x ∈ (univ : Finset (Fin n)),
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x g R)
        + ((if x = c then U else 0) + (if x = c' then U else 0))
      = (if x.val < J then PM else U) + ((if x = c then V else 0) + (if x = c' then V' else 0)) := by
    intro x _
    by_cases h1 : x = c
    · subst h1
      rw [if_pos rfl, if_neg hcc, if_neg (by omega), if_pos rfl, if_neg hcc]; omega
    · by_cases h2 : x = c'
      · subst h2
        rw [if_neg h1, if_pos rfl, if_neg (by omega), if_neg h1, if_pos rfl]; omega
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        by_cases h3 : x.val < J
        · rw [if_pos h3, hPM x h3]
        · rw [if_neg h3, cnt_link_col_free (by omega) hv h1 h2 hvc hvc']
  have h1 := sum_congr rfl hterm
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at h1
  rw [hsum, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  have hlt : (univ.filter fun g : Fin n ↦ g.val < J).card = J := by
    rw [Fin.card_filter_val_lt]
    have := c.isLt
    omega
  have hge : (univ.filter fun g : Fin n ↦ ¬ g.val < J).card = n - J := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun g : Fin n ↦ g.val < J)
    rw [hlt, card_univ, Fintype.card_fin] at this
    omega
  rw [hlt, hge] at h1
  have hn : J + 2 ≤ n := by
    have h1 := c.isLt
    have h2 := c'.isLt
    have : c.val ≠ c'.val := fun e ↦ hcc (Fin.ext e)
    omega
  have e : (n - J) * U = (n - J - 2) * U + 2 * U := by
    rw [← add_mul]; congr 1; omega
  rw [e] at h1
  omega

/-- **The sum rule for the differences** (Lemma 9(i)). With `P = cnt (E ∧ Occ v h'')` and
`Q = cnt (E ∧ Occ v h)` for a free column `v`, and `PM`, `QM` for a matched column. -/
theorem sum_cnt_link_diff (J : ℕ) {c c' v s h h'' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (hv : J ≤ v.val) (hcc : c ≠ c') (hvc : v ≠ c) (hvc' : v ≠ c') (PM QM : ℕ)
    (hPM : ∀ x : Fin n, x.val < J →
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x h'' R) = PM)
    (hQM : ∀ x : Fin n, x.val < J →
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x h R) = QM) :
    J * PM + (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v h'' R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c h'' R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c' h'' R)
      = J * QM + (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v h R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  classical
  have e1 := sum_cnt_link_col (m := m) J hc hc' hv hcc hvc hvc' PM hPM (s := s) (h := h)
  have e2 := sum_cnt_link_col (m := m) J hc hc' hv hcc hvc hvc' QM hQM (s := s) (h := h)
  have z : cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c h R) = 0 := by
    rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
    exact fun R hR a ↦ a.1.not_occ_right (mem_Om.mp hR).1 a.2
  have t : cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c' h R)
      = cnt (m := m) J (fun R ↦ Link R c c' s h) :=
    cnt_congr fun R _ ↦ ⟨fun a ↦ a.1, fun a ↦ ⟨a, a.occ_right⟩⟩
  omega

end LatinAsymptotics.Switching
