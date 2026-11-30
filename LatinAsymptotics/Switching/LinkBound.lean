import LatinAsymptotics.Switching.TouchCount

/-!
# The recursive bound on the link count

The link count at level `J + 1` is bounded by the number of rectangles and the link count at
level `J`. The number of rectangles decreases by a factor at least `(n - m) / n` per level.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- A free symbol is in a free column in at most `m / n` of the rectangles. -/
theorem mul_cnt_occ_le (J : ℕ) {f s : Fin n} (hf : J ≤ f.val) (hs : J ≤ s.val) :
    n * cnt (m := m) J (Occ f s) ≤ m * (Om m n J).card := by
  rcases J with _ | J
  · rw [← sum_cnt_occ 0 s]
    have : ∀ c ∈ (univ : Finset (Fin n)), cnt (m := m) 0 (Occ c s) = cnt (m := m) 0 (Occ f s) :=
      fun c _ ↦ cnt_occ_free (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · have := cnt_occ_recursion (m := m) J (lt_of_le_of_lt hf f.isLt) hf hs
    omega

/-- Forbidding one more cell keeps at least `(n - m) / n` of the rectangles. -/
theorem card_Om_succ_ge (J : ℕ) (hJ : J < n) :
    (n - m) * (Om m n J).card ≤ n * (Om m n (J + 1)).card := by
  have h1 := mul_cnt_occ_le (m := m) J (f := ⟨J, hJ⟩) (s := ⟨J, hJ⟩) le_rfl le_rfl
  have h2 := cnt_succ (m := m) J hJ (fun _ ↦ True)
  rw [cnt_true, cnt_true] at h2
  have h3 : cnt (m := m) J (fun R ↦ True ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      = cnt (m := m) J (Occ ⟨J, hJ⟩ ⟨J, hJ⟩) := cnt_congr fun R _ ↦ by simp
  rw [h3] at h2
  rcases Nat.lt_or_ge n m with hnm | hnm
  · have : n - m = 0 := by omega
    simp [this]
  · have h4 : (n - m) * (Om m n J).card + m * (Om m n J).card = n * (Om m n J).card := by
      rw [← add_mul, Nat.sub_add_cancel hnm]
    have h5 := congrArg (n * ·) h2
    simp only [mul_add] at h5
    omega

/-- The link count to a matched symbol is the same for all matched symbols. -/
theorem cnt_link_matched {J : ℕ} {c c' s y y₁ : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (hs : J ≤ s.val) (hy : y.val < J) (hy₁ : y₁.val < J) :
    cnt (m := m) J (fun R ↦ Link R c c' s y) = cnt (m := m) J (fun R ↦ Link R c c' s y₁) := by
  have hcomp : Compat J (Equiv.swap y y₁) (Equiv.swap y y₁) := by
    intro i hi
    refine ⟨?_, rfl⟩
    by_cases h1 : i = y
    · rw [h1, Equiv.swap_apply_left]; exact hy₁
    by_cases h2 : i = y₁
    · rw [h2, Equiv.swap_apply_right]; exact hy
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have fix : ∀ a : Fin n, J ≤ a.val → Equiv.swap y y₁ a = a := fun a ha ↦
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)
  rw [← cnt_act hcomp (fun R ↦ Link R c c' s y₁)]
  refine cnt_congr fun R hR ↦ ?_
  have := link_act (π := Equiv.swap y y₁) (π' := Equiv.swap y y₁) (mem_Om.mp hR).1
    (c := c) (c' := c') (s := s) (g := y)
  rw [fix c hc, fix c' hc', fix s hs, Equiv.swap_apply_left] at this
  exact this.symm

/-- **The recursive bound on the link count.** -/
theorem cnt_link_step (J : ℕ) (hJ : J < n) {c c' s h : Fin n} (hc : J + 1 ≤ c.val)
    (hc' : J + 1 ≤ c'.val) (hs : J + 1 ≤ s.val) (hh : J + 1 ≤ h.val) (hcc : c ≠ c')
    (hsh : s ≠ h) :
    (n - 1) * (n - J - 2) * cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h)
      ≤ (n - J - 2) * (Om m n (J + 1)).card
        + 2 * (J + 1) * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  classical
  set y : Fin n := ⟨J, hJ⟩ with hy
  have hyv : y.val = J := rfl
  have hsy : s ≠ y := by rintro rfl; omega
  have hyh : y ≠ h := by rintro rfl; omega
  have hyc : y ≠ c := by rintro rfl; omega
  have hyc' : y ≠ c' := by rintro rfl; omega
  set T' := cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h) with hT'
  set TM := cnt (m := m) (J + 1) (fun R ↦ Link R c c' s y) with hTM
  set T0 := cnt (m := m) J (fun R ↦ Link R c c' s h) with hT0
  set W := cnt (m := m) J (fun R ↦ Link R c c' s y ∧ TouchPair y h c c' y R) with hW
  -- the sum rule
  have hA : (J + 1) * TM + (n - (J + 1)) * T' ≤ (Om m n (J + 1)).card + T' := by
    have hsum : ∀ g ∈ (univ : Finset (Fin n)), (if g.val < J + 1 then TM else T')
        ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s g) + (if g = s then T' else 0) := by
      intro g _
      split_ifs with h1 h2 h2
      · omega
      · rw [add_zero, hTM]
        exact le_of_eq (cnt_link_matched hc hc' hs (by omega) h1)
      · exact Nat.le_add_left _ _
      · rw [add_zero, hT']
        exact le_of_eq (cnt_link_free hc hc' hs hh hc hc' hs (by omega) hcc hsh hcc
          (fun e ↦ h2 e.symm))
    have h1 := sum_le_sum hsum
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, sum_add_distrib,
      sum_ite_eq' univ s, if_pos (mem_univ _), sum_cnt_link] at h1
    have hlt : (univ.filter fun g : Fin n ↦ g.val < J + 1).card = J + 1 := by
      rw [Fin.card_filter_val_lt]; omega
    have hge : (univ.filter fun g : Fin n ↦ ¬ g.val < J + 1).card = n - (J + 1) := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun g : Fin n ↦ g.val < J + 1)
      rw [hlt, card_univ, Fintype.card_fin] at this
      omega
    rw [hlt, hge] at h1
    have h2 : cnt (m := m) (J + 1) (fun R ↦ Occ c s R ∧ ¬ Occ c' s R) ≤ (Om m n (J + 1)).card := by
      rw [← cnt_true]
      exact cnt_le fun _ _ _ ↦ trivial
    omega
  -- matched versus free
  have hB : T' ≤ TM + W := by
    have h1 : TM + cnt (m := m) J (fun R ↦ Link R c c' s y ∧ Occ y y R)
        = T' + cnt (m := m) J (fun R ↦ Link R c c' s y ∧ Occ y h R) :=
      cnt_link_matched_eq (m := m) J hJ (c := c) (c' := c') hs hh hsh
    have h2 : cnt (m := m) J (fun R ↦ Link R c c' s y ∧ Occ y y R)
        ≤ cnt (m := m) J (fun R ↦ Link R c c' s y ∧ Occ y h R) + W :=
      cnt_link_occ_le (Nat.le_refl J) (by omega) y c c' s y
    omega
  have hC : (n - J - 2) * W ≤ 2 * T0 := by
    have h1 := cnt_link_touch_le (m := m) (J := J) (c := c) (c' := c') (v := y) (Nat.le_refl J)
      hyc hyc' s y y h
    have h2 : cnt (m := m) J (fun R ↦ Link R c c' s y) = T0 :=
      cnt_link_free (by omega) (by omega) (by omega) (Nat.le_refl J) (by omega) (by omega)
        (by omega) (by omega) hcc hsy hcc hsh
    rw [h2] at h1
    exact h1
  rcases Nat.lt_or_ge n (J + 2) with hn | hn
  · have : n - J - 2 = 0 := by omega
    simp [this]
  obtain ⟨k, rfl⟩ : ∃ k, n = J + 2 + k := ⟨n - (J + 2), by omega⟩
  have e1 : J + 2 + k - J - 2 = k := by omega
  have e2 : J + 2 + k - 1 = J + 1 + k := by omega
  have e3 : J + 2 + k - (J + 1) = k + 1 := by omega
  rw [e1] at hC ⊢
  rw [e2]
  rw [e3] at hA
  have h1 : (J + 1) * T' ≤ (J + 1) * TM + (J + 1) * W := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ hB
  have h2 : (J + 1 + k) * T' ≤ (Om m (J + 2 + k) (J + 1)).card + (J + 1) * W := by
    nlinarith
  have h3 := Nat.mul_le_mul_left k h2
  have h4 := Nat.mul_le_mul_left (J + 1) hC
  nlinarith

end LatinAsymptotics.Switching
