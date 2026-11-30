import LatinAsymptotics.Switching.Ratio

/-!
# The probability of a touching chain

With `λ = n / (n - m)`, the probability of a link together with a touching chain of a free
column is at most `2 exp (4 λ) / ((n - 1) (n - 2))` at every level.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

theorem two_le (hn : 3 ≤ n) : 2 ≤ n := by omega

/-- The third index from the end. -/
def top'' (hn : 3 ≤ n) : Fin n := ⟨n - 3, by omega⟩

@[simp] theorem top''_val (hn : 3 ≤ n) : (top'' hn).val = n - 3 := rfl

theorem top''_ne_top (hn : 3 ≤ n) : top'' hn ≠ top (two_le hn) := by
  intro e
  have := congrArg Fin.val e
  simp only [top_val, top''_val] at this
  omega

theorem top''_ne_top' (hn : 3 ≤ n) : top'' hn ≠ top' (two_le hn) := by
  intro e
  have := congrArg Fin.val e
  simp only [top'_val, top''_val] at this
  omega

/-- The touching event for the last three columns and symbols. -/
def TouchEv (hn : 3 ≤ n) (h h' v : Fin n) (R : PRect m n) : Prop :=
  Link R (top (two_le hn)) (top' (two_le hn)) (top (two_le hn)) (top' (two_le hn)) ∧
    TouchPair h h' (top (two_le hn)) (top' (two_le hn)) v R

theorem card_four_le (hn : 3 ≤ n) {h h' : Fin n} (hh : h = top' (two_le hn) ∨ h = top'' hn)
    (hh' : h' = top' (two_le hn) ∨ h' = top'' hn) :
    ({top (two_le hn), top' (two_le hn), h, h'} : Finset (Fin n)).card ≤ 3 := by
  refine (card_le_card (t := {top (two_le hn), top' (two_le hn), top'' hn}) ?_).trans
    card_le_three
  intro x
  simp only [mem_insert, mem_singleton]
  rcases hh with rfl | rfl <;> rcases hh' with rfl | rfl <;> tauto

/-- The probability of a touching chain of a free column. -/
noncomputable def omg (m n : ℕ) (hn : 3 ≤ n) (h h' : Fin n) (J : ℕ) : ℝ :=
  (cnt (m := m) J (TouchEv hn h h' (top'' hn)) : ℝ) / (Om m n J).card

theorem omg_nonneg (hn : 3 ≤ n) (h h' : Fin n) (J : ℕ) : 0 ≤ omg m n hn h h' J := by
  unfold omg; positivity

/-- Pure inequality behind the recursion for touching chains. -/
theorem touch_step_real {nn K D A Wf Wx WK T : ℝ} (hD : 0 < D) (hDA : D ≤ A)
    (hDn : D + (K + 1) = nn - 2) (hK : 0 ≤ K) (hWK : 0 ≤ WK)
    (e1 : A * Wf ≤ A * Wx + 2 * WK) (e2 : D * Wf + (K + 1) * Wx ≤ 2 * T) :
    Wf ≤ 2 * T / (nn - 2) + 2 * WK / D := by
  have hA : 0 < A := lt_of_lt_of_le hD hDA
  set q := 2 * WK / D with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hDq : D * q = 2 * WK := by rw [hq]; field_simp
  have h1 : A * Wf ≤ A * (Wx + q) := by
    have : D * q ≤ A * q := mul_le_mul_of_nonneg_right hDA hq0
    rw [mul_add]; linarith
  have h2 : Wf ≤ Wx + q := le_of_mul_le_mul_left h1 hA
  have hn2 : 0 < nn - 2 := by linarith
  have h3 : (nn - 2) * Wf ≤ 2 * T + (nn - 2) * q := by
    have : (K + 1) * Wf ≤ (K + 1) * (Wx + q) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have hq' : (K + 1) * q ≤ (nn - 2) * q := mul_le_mul_of_nonneg_right (by linarith) hq0
    rw [← hDn] at hq' ⊢
    nlinarith
  have h4 : Wf ≤ (2 * T + (nn - 2) * q) / (nn - 2) := by
    rw [le_div_iff₀ hn2]; linarith
  have h5 : (2 * T + (nn - 2) * q) / (nn - 2) = 2 * T / (nn - 2) + q := by
    field_simp
  linarith

/-- **Step 2.** The probability of a touching chain is at most
`2 exp (4 λ) / ((n - 1) (n - 2))`. -/
theorem omg_le (hm : m < n) (hn : 3 ≤ n) {h h' : Fin n}
    (hh : h = top' (two_le hn) ∨ h = top'' hn) (hh' : h' = top' (two_le hn) ∨ h' = top'' hn)
    (J : ℕ) (hJ : J ≤ n - 3) :
    omg m n hn h h' J ≤ 2 * Real.exp (2 * ((n : ℝ) / ((n : ℝ) - m))) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
      * Real.exp (2 * ((n : ℝ) / ((n : ℝ) - m))) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hhv : n - 3 ≤ h.val := by rcases hh with rfl | rfl <;> (simp; try omega)
  have hhv' : n - 3 ≤ h'.val := by rcases hh' with rfl | rfl <;> (simp; try omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  set lam : ℝ := (n : ℝ) / ((n : ℝ) - m) with hlam
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hc : top'' hn ≠ top (two_le hn) := top''_ne_top hn
  have hc' : top'' hn ≠ top' (two_le hn) := top''_ne_top' hn
  refine unroll (a := 2 * lam)
    (b := 2 * Real.exp (2 * lam) / (((n : ℝ) - 1) * ((n : ℝ) - 2)))
    (by positivity) (by positivity) (n - 3) (omg m n hn h h') ?_ ?_ J hJ
  · -- level zero
    have hN := card_Om_pos hm 0 (Nat.zero_le n)
    have hNr : (0 : ℝ) < (Om m n 0).card := by exact_mod_cast hN
    have h1 := cnt_link_touch_le (m := m) (J := 0) (c := top (two_le hn)) (c' := top' (two_le hn))
      (v := top'' hn) (Nat.zero_le _) hc hc' (top (two_le hn)) (top' (two_le hn))
      h h'
    have h2 : (((n - 0 - 2 : ℕ)) : ℝ) = (n : ℝ) - 2 := by
      rw [Nat.sub_zero, Nat.cast_sub (by omega)]; simp
    have h3 : ((n : ℝ) - 2) * (cnt (m := m) 0 (TouchEv hn h h' (top'' hn)) : ℝ)
        ≤ 2 * (cnt (m := m) 0 (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn))
          (top (two_le hn)) (top' (two_le hn))) : ℝ) := by
      rw [← h2]; exact_mod_cast h1
    have h4 := tau_le hm (two_le hn) 0 (Nat.zero_le _)
    rw [← hlam] at h4
    unfold tau at h4
    rw [div_le_iff₀ hNr] at h4
    unfold omg
    rw [div_le_iff₀ hNr, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h5 : (cnt (m := m) 0 (TouchEv hn h h' (top'' hn)) : ℝ) * (((n : ℝ) - 1) * ((n : ℝ) - 2))
        ≤ 2 * (((n : ℝ) - 1) * (1 / ((n : ℝ) - 1) * Real.exp (2 * lam) * (Om m n 0).card)) := by
      have h7 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 zero_le_two))
        hn1.le
      linarith
    have h6 : ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1) * Real.exp (2 * lam) * (Om m n 0).card)
        = Real.exp (2 * lam) * (Om m n 0).card := by field_simp
    rw [h6] at h5
    linarith
  · intro K hK
    have hKn : K < n := by omega
    have hN := card_Om_pos hm K (by omega)
    have hN' := card_Om_pos hm (K + 1) (by omega)
    have hle := card_Om_le_mul hm K (by omega)
    rw [← hlam] at hle
    have hx1 : (⟨K, hKn⟩ : Fin n) ≠ top (two_le hn) := by
      intro e; have := congrArg Fin.val e; simp only [top_val] at this; omega
    have hx2 : (⟨K, hKn⟩ : Fin n) ≠ top' (two_le hn) := by
      intro e; have := congrArg Fin.val e; simp only [top'_val] at this; omega
    have hlev := (cnt_link_touch_level (m := m) K hKn (c := top (two_le hn))
      (c' := top' (two_le hn)) (f := top'' hn) (s := top (two_le hn)) (g := top' (two_le hn))
      (h := h) (h' := h') (by simp; omega) (by simp; omega)
      (by simp; omega) hc hc' (by simp; omega) (by simp; omega) (by omega)
      (by omega)).2
    have hsum := cnt_link_touch_sum (m := m) (J := K + 1) (c := top (two_le hn))
      (c' := top' (two_le hn)) (f := top'' hn) (x := ⟨K, hKn⟩) (s := top (two_le hn))
      (g := top' (two_le hn)) (h := h) (h' := h') (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp; omega) (by omega) (by omega)
      (by simp; omega) hc hc' (by simp)
    have hfree := cnt_link_touch_free (m := m) (J := K) (c := top (two_le hn))
      (c' := top' (two_le hn)) (v := ⟨K, hKn⟩) (w := top'' hn) le_rfl (by simp; omega) hx1 hx2
      hc hc' (top (two_le hn)) (top' (two_le hn)) h h'
    rw [hfree] at hlev
    have hcard := card_four_le hn hh hh'
    obtain ⟨A, hA, hlev⟩ : ∃ A : ℕ, n - K - 3 ≤ A ∧
        A * cnt (m := m) (K + 1) (TouchEv hn h h' (top'' hn))
          ≤ A * cnt (m := m) (K + 1) (TouchEv hn h h' ⟨K, hKn⟩)
            + 2 * cnt (m := m) K (TouchEv hn h h' (top'' hn)) :=
      ⟨_, by omega, hlev⟩
    have tl := tau_le hm (two_le hn) (K + 1) (by omega)
    rw [← hlam] at tl
    unfold tau at tl
    set Wf : ℝ := (cnt (m := m) (K + 1) (TouchEv hn h h' (top'' hn)) : ℝ) with hWf
    set Wx : ℝ := (cnt (m := m) (K + 1) (TouchEv hn h h' ⟨K, hKn⟩) : ℝ) with hWx
    set WK : ℝ := (cnt (m := m) K (TouchEv hn h h' (top'' hn)) : ℝ) with hWK
    set T : ℝ := (cnt (m := m) (K + 1) (fun R ↦ Link R (top (two_le hn)) (top' (two_le hn))
      (top (two_le hn)) (top' (two_le hn))) : ℝ) with hT
    set N' : ℝ := ((Om m n (K + 1)).card : ℝ) with hN'r
    set N : ℝ := ((Om m n K).card : ℝ) with hNr
    have hNpos : 0 < N := by rw [hNr]; exact_mod_cast hN
    have hN'pos : 0 < N' := by rw [hN'r]; exact_mod_cast hN'
    have hWK0 : 0 ≤ WK := by rw [hWK]; positivity
    have e1 : (A : ℝ) * Wf ≤ A * Wx + 2 * WK := by
      rw [hWf, hWx, hWK]; exact_mod_cast hlev
    have cD : ((n - (K + 1) - 2 : ℕ) : ℝ) = (n : ℝ) - K - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ((n : ℝ) - K - 3) * Wf + ((K : ℝ) + 1) * Wx ≤ 2 * T := by
      rw [← cD, hWf, hWx, hT]; exact_mod_cast hsum
    have cA : (n : ℝ) - K - 3 ≤ A := by
      have : ((n - K - 3 : ℕ) : ℝ) ≤ A := by exact_mod_cast hA
      rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    have hD : (1 : ℝ) ≤ (n : ℝ) - K - 3 := by
      have : ((K + 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : K + 4 ≤ n)
      push_cast at this; linarith
    have key := touch_step_real (nn := n) (K := K) (D := (n : ℝ) - K - 3) (A := A) (Wf := Wf)
      (Wx := Wx) (WK := WK) (T := T) (by linarith) cA (by ring) (Nat.cast_nonneg K) hWK0 e1 e2
    have c3 : (((n - 3 : ℕ) : ℝ)) - K = (n : ℝ) - K - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    show Wf / N' ≤ 2 * Real.exp (2 * lam) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
      + 2 * lam / (((n - 3 : ℕ) : ℝ) - K) * (WK / N)
    rw [c3]
    have hT1 : 2 * T / ((n : ℝ) - 2) / N'
        ≤ 2 * Real.exp (2 * lam) / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      have : 2 * T / ((n : ℝ) - 2) / N' = 2 * (T / N') / ((n : ℝ) - 2) := by field_simp
      rw [this]
      have : 2 * Real.exp (2 * lam) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
          = 2 * (1 / ((n : ℝ) - 1) * Real.exp (2 * lam)) / ((n : ℝ) - 2) := by field_simp
      rw [this]
      exact div_le_div_of_nonneg_right (by linarith) hn2.le
    have hW1 : 2 * WK / ((n : ℝ) - K - 3) / N'
        ≤ 2 * lam / ((n : ℝ) - K - 3) * (WK / N) := by
      have h7 : WK / N' ≤ lam * (WK / N) := by
        rw [div_le_iff₀ hN'pos]
        have : WK = N * (WK / N) := by field_simp
        calc WK = N * (WK / N) := this
          _ ≤ lam * N' * (WK / N) :=
            mul_le_mul_of_nonneg_right hle (div_nonneg hWK0 hNpos.le)
          _ = lam * (WK / N) * N' := by ring
      have : 2 * WK / ((n : ℝ) - K - 3) / N' = 2 / ((n : ℝ) - K - 3) * (WK / N') := by
        field_simp
      rw [this]
      have : 2 * lam / ((n : ℝ) - K - 3) * (WK / N)
          = 2 / ((n : ℝ) - K - 3) * (lam * (WK / N)) := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h7 (by positivity)
    calc Wf / N' ≤ (2 * T / ((n : ℝ) - 2) + 2 * WK / ((n : ℝ) - K - 3)) / N' :=
          div_le_div_of_nonneg_right key hN'pos.le
      _ = 2 * T / ((n : ℝ) - 2) / N' + 2 * WK / ((n : ℝ) - K - 3) / N' := add_div _ _ _
      _ ≤ _ := add_le_add hT1 hW1

end LatinAsymptotics.Switching
