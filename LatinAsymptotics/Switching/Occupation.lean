import LatinAsymptotics.Switching.Count

/-!
# The occupation count

The number of rectangles of `Om m n (J + 1)` in which a free symbol occurs in a free column
satisfies an exact identity (`cnt_occ_recursion`) involving the number of links at level `J`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

theorem swap_fix {J : ℕ} {a b : Fin n} (ha : J ≤ a.val) (hb : J ≤ b.val) (i : Fin n)
    (hi : i.val < J) : Equiv.swap a b i = i :=
  Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)

/-- The occupation count is the same for all free columns and free symbols. -/
theorem cnt_occ_free {J : ℕ} {c c₁ s s₁ : Fin n} (hc : J ≤ c.val) (hc₁ : J ≤ c₁.val)
    (hs : J ≤ s.val) (hs₁ : J ≤ s₁.val) :
    cnt (m := m) J (Occ c s) = cnt (m := m) J (Occ c₁ s₁) := by
  rw [← cnt_act (compat_of_fix (swap_fix hc hc₁) (swap_fix hs hs₁)) (Occ c s)]
  refine cnt_congr fun R _ ↦ ?_
  rw [occ_act]
  simp

/-- The occupation count is the same for all matched columns. -/
theorem cnt_occ_matched {J : ℕ} {x x₁ s : Fin n} (hx : x.val < J) (hx₁ : x₁.val < J)
    (hs : J ≤ s.val) : cnt (m := m) J (Occ x s) = cnt (m := m) J (Occ x₁ s) := by
  have hc : Compat J (Equiv.swap x x₁) (Equiv.swap x x₁) := by
    intro i hi
    refine ⟨?_, rfl⟩
    by_cases h1 : i = x
    · rw [h1, Equiv.swap_apply_left]; exact hx₁
    by_cases h2 : i = x₁
    · rw [h2, Equiv.swap_apply_right]; exact hx
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  rw [← cnt_act hc (Occ x s)]
  refine cnt_congr fun R _ ↦ ?_
  rw [occ_act]
  have : (Equiv.swap x x₁)⁻¹ s = s := by
    rw [Equiv.swap_inv]
    exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)
  rw [this]
  simp

open scoped Classical in
/-- A symbol occurs in exactly `m` columns of a Latin rectangle. -/
theorem card_filter_occ {R : PRect m n} (hR : IsLatin R) (s : Fin n) :
    (univ.filter fun c ↦ Occ c s R).card = m := by
  have : (univ.filter fun c ↦ Occ c s R) = univ.image fun r ↦ (R r)⁻¹ s := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, by rw [← hr]; simp⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r, by simp⟩
  rw [this, card_image_of_injective, card_univ, Fintype.card_fin]
  intro a b hab
  have h : (R a)⁻¹ s = (R b)⁻¹ s := hab
  apply hR ((R a)⁻¹ s)
  change R a ((R a)⁻¹ s) = R b ((R a)⁻¹ s)
  conv_rhs => rw [h]
  simp

theorem sum_cnt_occ (J : ℕ) (s : Fin n) :
    ∑ c, cnt (m := m) J (Occ c s) = m * (Om m n J).card := by
  classical
  simp_rw [cnt_eq, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter]
  rw [sum_congr rfl fun R hR ↦ card_filter_occ (mem_Om.mp hR).1 s]
  simp [mul_comm]

/-- The matched column `J` holds the free symbol `s` more often than a free column `f` does,
by the number of links at the previous level. -/
theorem cnt_occ_matched_eq (J : ℕ) (hJ : J < n) {f s : Fin n} (hf : J + 1 ≤ f.val)
    (hs : J + 1 ≤ s.val) :
    cnt (m := m) (J + 1) (Occ ⟨J, hJ⟩ s)
      = cnt (m := m) (J + 1) (Occ f s) + cnt (m := m) J (fun R ↦ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ s) := by
  have hv : (⟨J, hJ⟩ : Fin n).val = J := rfl
  have h1 := cnt_succ (m := m) J hJ (Occ ⟨J, hJ⟩ s)
  have h2 := cnt_succ (m := m) J hJ (Occ f s)
  have h3 : cnt (m := m) J (Occ ⟨J, hJ⟩ s) = cnt (m := m) J (Occ f s) :=
    cnt_occ_free (Nat.le_refl J) (by omega) (by omega) (by omega)
  have h4 : cnt (m := m) J (fun R ↦ Occ f s R ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      = cnt (m := m) J (fun R ↦ True ∧ Occ f ⟨J, hJ⟩ R ∧ Occ ⟨J, hJ⟩ s R) := by
    rw [← cnt_act (compat_of_fix (swap_fix (a := ⟨J, hJ⟩) (b := f) le_rfl (by omega))
      fun _ _ ↦ rfl) (π' := 1) (fun R ↦ Occ f s R ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)]
    refine cnt_congr fun R _ ↦ ?_
    rw [occ_act, occ_act]
    simp [and_comm]
  have h5 := cnt_orbit (m := m) (J := J) (c := ⟨J, hJ⟩) (c' := f) le_rfl (by omega)
    (g := ⟨J, hJ⟩) (y := s) (by rintro rfl; simp at hs) (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have h6 : cnt (m := m) J (fun R ↦ Occ ⟨J, hJ⟩ s R ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      = cnt (m := m) J (fun R ↦ True ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R ∧ Occ ⟨J, hJ⟩ s R) :=
    cnt_congr fun R _ ↦ by simp [and_comm]
  have h7 : cnt (m := m) J (fun R ↦ True ∧ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ s)
      = cnt (m := m) J (fun R ↦ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ s) :=
    cnt_congr fun R _ ↦ by simp
  omega

/-- **The exact recursion**, in integers. With `a = cnt (J + 1) (Occ f s) / |Om (J + 1)|` and
`τ' = cnt J Link / |Om J|` this is `a = m / n - (J + 1) / n * τ' * |Om J| / |Om (J + 1)|`. -/
theorem cnt_occ_recursion (J : ℕ) (hJ : J + 1 < n) {f s : Fin n} (hf : J + 1 ≤ f.val)
    (hs : J + 1 ≤ s.val) :
    n * cnt (m := m) (J + 1) (Occ f s)
        + (J + 1) * cnt (m := m) J (fun R ↦ Link R f ⟨J, by omega⟩ ⟨J, by omega⟩ s)
      = m * (Om m n (J + 1)).card := by
  classical
  have hJ' : J < n := by omega
  rw [← sum_cnt_occ (J + 1) s]
  have hsum : ∀ c : Fin n, cnt (m := m) (J + 1) (Occ c s)
      = if c.val < J + 1 then cnt (m := m) (J + 1) (Occ ⟨J, hJ'⟩ s) else cnt (m := m) (J + 1) (Occ f s) := by
    intro c
    split_ifs with h
    · exact cnt_occ_matched h (by simp) hs
    · exact cnt_occ_free (by omega) hf hs hs
  rw [sum_congr rfl fun c _ ↦ hsum c, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    cnt_occ_matched_eq J hJ' hf hs]
  have hlt : (univ.filter fun c : Fin n ↦ c.val < J + 1).card = J + 1 := by
    rw [Fin.card_filter_val_lt]; omega
  have hge : (univ.filter fun c : Fin n ↦ ¬ c.val < J + 1).card = n - (J + 1) := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun c : Fin n ↦ c.val < J + 1)
    rw [hlt, card_univ, Fintype.card_fin] at this
    omega
  rw [hlt, hge]
  obtain ⟨k, rfl⟩ : ∃ k, n = (J + 1) + k := ⟨n - (J + 1), by omega⟩
  rw [Nat.add_sub_cancel_left]
  ring

end LatinAsymptotics.Switching
