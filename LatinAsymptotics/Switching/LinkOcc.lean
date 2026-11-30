import LatinAsymptotics.Switching.Overlap

/-!
# A link together with the linked symbol in a third column

On the event `Link R c c' s h` the symbol `s` is in column `c`, not in column `c'`, and in
`m - 1` other columns. This gives a sum rule for the counts of
`Link R c c' s h ∧ Occ v s R` over the third column `v`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- The count is the same for all free third columns. -/
theorem cnt_link_occ_free {J : ℕ} {c c' v w s h : Fin n} (hv : J ≤ v.val) (hw : J ≤ w.val)
    (hvc : v ≠ c) (hvc' : v ≠ c') (hwc : w ≠ c) (hwc' : w ≠ c') :
    cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v s R)
      = cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ w s R) := by
  rw [← cnt_act (compat_of_fix (swap_fix hv hw) fun _ _ ↦ rfl) (π' := 1)
    (fun R ↦ Link R c c' s h ∧ Occ w s R)]
  refine cnt_congr fun R hR ↦ ?_
  have hL := (mem_Om.mp hR).1
  have l := link_act (π := Equiv.swap v w) (π' := 1) hL (c := c) (c' := c') (s := s) (g := h)
  rw [Equiv.swap_apply_of_ne_of_ne hvc.symm hwc.symm,
    Equiv.swap_apply_of_ne_of_ne hvc'.symm hwc'.symm] at l
  simp only [Equiv.Perm.coe_one, id_eq] at l
  rw [l, occ_act, Equiv.swap_inv, Equiv.swap_apply_right]
  simp

/-- The sum rule. Here `UM` is the common count for a matched third column. -/
theorem sum_cnt_link_occ (J : ℕ) {c c' v s h : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (hv : J ≤ v.val) (hcc : c ≠ c') (hvc : v ≠ c) (hvc' : v ≠ c') (UM : ℕ)
    (hUM : ∀ x : Fin n, x.val < J →
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x s R) = UM) :
    J * UM + (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v s R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h)
      = m * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  classical
  have hsum : ∑ x, cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x s R)
      = m * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
    simp_rw [cnt_eq, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun R hR ↦ ?_
    by_cases hl : Link R c c' s h
    · simp only [hl, true_and, if_true, mul_one]
      rw [← card_filter]
      exact card_filter_occ (mem_Om.mp hR).1 s
    · simp [hl]
  set T := cnt (m := m) J (fun R ↦ Link R c c' s h) with hT
  set U := cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v s R) with hU
  have hterm : ∀ x ∈ (univ : Finset (Fin n)),
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ x s R)
        + ((if x = c then U else 0) + (if x = c' then U else 0))
      = (if x.val < J then UM else U) + (if x = c then T else 0) := by
    intro x _
    by_cases h1 : x = c
    · subst h1
      have e : cnt (m := m) J (fun R ↦ Link R x c' s h ∧ Occ x s R) = T :=
        cnt_congr fun R _ ↦ ⟨fun a ↦ a.1, fun a ↦ ⟨a, a.occ_left⟩⟩
      rw [e, if_pos rfl, if_neg hcc, if_neg (by omega), if_pos rfl]; omega
    · by_cases h2 : x = c'
      · subst h2
        have e : cnt (m := m) J (fun R ↦ Link R c x s h ∧ Occ x s R) = 0 := by
          rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
          exact fun R _ a ↦ a.1.not_occ a.2
        rw [e, if_neg h1, if_pos rfl, if_neg (by omega), if_neg h1]; omega
      · rw [if_neg h1, if_neg h2, if_neg h1]
        by_cases h3 : x.val < J
        · rw [if_pos h3, hUM x h3]
        · rw [if_neg h3, cnt_link_occ_free (by omega) hv h1 h2 hvc hvc']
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

end LatinAsymptotics.Switching
