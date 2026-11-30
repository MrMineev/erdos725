import LatinAsymptotics.Switching.LinkBound

/-!
# Overlap counts

Comparison of a matched and a free column for an event that is invariant under switches of the
two columns, and the sum rule for the number of rectangles with a symbol in two columns.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- Comparison of the matched column `J` with a free column `f` at level `J + 1`, for an event
`Z` that does not depend on these two columns. -/
theorem cnt_matched_eq_of_inv (J : ℕ) (hJ : J < n) {f s : Fin n} (hf : J + 1 ≤ f.val)
    (hs : J + 1 ≤ s.val) (Z : PRect m n → Prop)
    (hZ : ∀ T R, Z (swapOn T ⟨J, hJ⟩ f R) ↔ Z R)
    (hZ' : ∀ R, Z (act (Equiv.swap ⟨J, hJ⟩ f) 1 R) ↔ Z R) :
    cnt (J + 1) (fun R ↦ Z R ∧ Occ ⟨J, hJ⟩ s R)
      = cnt (J + 1) (fun R ↦ Z R ∧ Occ f s R)
        + cnt J (fun R ↦ Z R ∧ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ s) := by
  have hcomp : Compat J (Equiv.swap (⟨J, hJ⟩ : Fin n) f) (1 : Equiv.Perm (Fin n)) :=
    compat_of_fix (swap_fix (a := ⟨J, hJ⟩) (b := f) le_rfl (by omega)) fun _ _ ↦ rfl
  have h1 := cnt_succ (m := m) J hJ (fun R ↦ Z R ∧ Occ ⟨J, hJ⟩ s R)
  have h2 := cnt_succ (m := m) J hJ (fun R ↦ Z R ∧ Occ f s R)
  have h3 : cnt J (fun R ↦ Z R ∧ Occ ⟨J, hJ⟩ s R) = cnt J (fun R ↦ Z R ∧ Occ f s R) := by
    rw [← cnt_act hcomp (fun R ↦ Z R ∧ Occ f s R)]
    refine cnt_congr fun R _ ↦ ?_
    rw [hZ', occ_act]
    simp
  have h4 : cnt J (fun R ↦ (Z R ∧ Occ f s R) ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      = cnt J (fun R ↦ Z R ∧ Occ f ⟨J, hJ⟩ R ∧ Occ ⟨J, hJ⟩ s R) := by
    rw [← cnt_act hcomp (fun R ↦ (Z R ∧ Occ f s R) ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)]
    refine cnt_congr fun R _ ↦ ?_
    rw [hZ', occ_act, occ_act]
    simp only [Equiv.swap_inv, Equiv.swap_apply_right, Equiv.swap_apply_left, inv_one,
      Equiv.Perm.one_apply]
    tauto
  have h5 := cnt_orbit (m := m) (J := J) (c := ⟨J, hJ⟩) (c' := f) le_rfl (by omega)
    (g := ⟨J, hJ⟩) (y := s) (by rintro rfl; simp at hs) Z hZ
  have h6 : cnt J (fun R ↦ (Z R ∧ Occ ⟨J, hJ⟩ s R) ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      = cnt J (fun R ↦ Z R ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R ∧ Occ ⟨J, hJ⟩ s R) :=
    cnt_congr fun R _ ↦ by tauto
  omega

/-- The matched column `J` holds a symbol together with a free column `c` more often than a
free column `f` does; the difference is a count of links at level `J`. -/
theorem cnt_overlap_matched_eq (J : ℕ) (hJ : J < n) {c f s : Fin n} (hc : J + 1 ≤ c.val)
    (hf : J + 1 ≤ f.val) (hs : J + 1 ≤ s.val) (hcf : c ≠ f) :
    cnt (m := m) (J + 1) (fun R ↦ Occ c s R ∧ Occ ⟨J, hJ⟩ s R)
      = cnt (m := m) (J + 1) (fun R ↦ Occ c s R ∧ Occ f s R)
        + cnt (m := m) J (fun R ↦ Occ c s R ∧ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ s) := by
  have hcx : c ≠ ⟨J, hJ⟩ := by rintro rfl; simp at hc
  refine cnt_matched_eq_of_inv J hJ hf hs (Occ c s) (fun T R ↦ occ_swapOn_of_ne hcx hcf)
    (fun R ↦ ?_)
  rw [occ_act, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hcx hcf]
  simp

/-- The overlap count is the same for all free second columns. -/
theorem cnt_overlap_free {J : ℕ} {c v w s : Fin n} (hv : J ≤ v.val) (hw : J ≤ w.val)
    (hvc : v ≠ c) (hwc : w ≠ c) :
    cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ v s R)
      = cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ w s R) := by
  rw [← cnt_act (compat_of_fix (swap_fix hv hw) fun _ _ ↦ rfl) (π' := 1)
    (fun R ↦ Occ c s R ∧ Occ w s R)]
  refine cnt_congr fun R _ ↦ ?_
  rw [occ_act, occ_act, Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hvc.symm hwc.symm]
  simp

/-- The sum rule for overlaps: on the event that `s` is in column `c`, it is in `m - 1` other
columns. Here `PM` is the common overlap count with a matched column. -/
theorem sum_cnt_overlap (J : ℕ) {c c' s : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (hcc : c ≠ c') (PM : ℕ)
    (hPM : ∀ v : Fin n, v.val < J → cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ v s R) = PM) :
    J * PM + (n - J) * cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ c' s R)
        + cnt (m := m) J (Occ c s)
      = m * cnt (m := m) J (Occ c s) + cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ c' s R) := by
  classical
  have hsum : ∑ v, cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ v s R)
      = m * cnt (m := m) J (Occ c s) := by
    simp_rw [cnt_eq, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun R hR ↦ ?_
    by_cases h : Occ c s R
    · simp only [h, true_and, if_true, mul_one]
      rw [← card_filter]
      exact card_filter_occ (mem_Om.mp hR).1 s
    · simp [h]
  have hterm : ∀ v ∈ (univ : Finset (Fin n)),
      cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ v s R)
        + (if v = c then cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ c' s R) else 0)
      = (if v.val < J then PM else cnt (m := m) J (fun R ↦ Occ c s R ∧ Occ c' s R))
        + (if v = c then cnt (m := m) J (Occ c s) else 0) := by
    intro v _
    split_ifs with h1 h2 h2
    · subst h1; omega
    · subst h1
      rw [add_comm]
      congr 1
      exact cnt_congr fun R _ ↦ by simp
    · rw [hPM v h2]
    · rw [cnt_overlap_free (by omega) hc' h1 hcc.symm]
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
  omega

end LatinAsymptotics.Switching
