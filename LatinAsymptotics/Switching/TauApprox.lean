import LatinAsymptotics.Switching.Canon

/-!
# The link probability to second order

For `1 ≤ K ≤ n - 2` the link probability at level `K` is `m (n - m) / (n (n - 1)²)` up to an
error of order `1 / n²`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- Pure algebra: the exact identities and the two comparison inequalities determine the link
count up to the error terms. -/
theorem tau_real {n m J N A PF PM TM T U TJ Wa Wb b1 b2 : ℝ}
    (h1 : n * A + (J + 1) * TJ = m * N)
    (h2 : (J + 1) * TM + (n - J - 2) * T = A - PF)
    (h3 : (J + 1) * PM + (n - J - 1) * PF + A = m * A + PF)
    (h4 : PM = PF + U) (hU0 : 0 ≤ U) (hU : U ≤ TJ)
    (h5 : T ≤ TM + Wa) (h6 : TM ≤ T + Wb)
    (hJ0 : 0 ≤ J) (hJ : J + 1 ≤ n - 2) (hm0 : 0 ≤ m) (hmn : m ≤ n) (hTJ : TJ ≤ b1 * N)
    (hWa : Wa ≤ b2 * N) (hWb : Wb ≤ b2 * N) :
    |n * (n - 1) ^ 2 * T - m * (n - m) * N| ≤ n * (n - 1) * (b1 + (n - 2) * b2) * N := by
  have E : n * (n - 1) ^ 2 * T - m * (n - m) * N
      = -((n - m) * ((J + 1) * TJ)) + n * ((J + 1) * U)
        - n * (n - 1) * ((J + 1) * (TM - T)) := by
    rw [h4] at h3
    linear_combination (n * (n - 1)) * h2 - n * h3 + (n - m) * h1
  have hJ1 : 0 ≤ J + 1 := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hn1 : 0 ≤ n - 1 := by linarith
  have hnn : 0 ≤ n * (n - 1) := mul_nonneg hn0 hn1
  have hTJ0 : 0 ≤ TJ := hU0.trans hU
  have hbN : 0 ≤ b1 * N := hTJ0.trans hTJ
  have p1 : (J + 1) * TJ ≤ (n - 1) * (b1 * N) :=
    mul_le_mul (by linarith) hTJ hTJ0 hn1
  have p0 : 0 ≤ (J + 1) * TJ := mul_nonneg hJ1 hTJ0
  have pU : (J + 1) * U ≤ (J + 1) * TJ := mul_le_mul_of_nonneg_left hU hJ1
  have pU0 : 0 ≤ (J + 1) * U := mul_nonneg hJ1 hU0
  have q1 : n * ((J + 1) * U) ≤ n * ((n - 1) * (b1 * N)) :=
    mul_le_mul_of_nonneg_left (pU.trans p1) hn0
  have q6 : 0 ≤ n * ((J + 1) * U) := mul_nonneg hn0 pU0
  have key : ∀ D : ℝ, D ≤ b2 * N → -(b2 * N) ≤ D →
      n * (n - 1) * ((J + 1) * D) ≤ n * (n - 1) * ((n - 2) * (b2 * N)) := by
    intro D hD hD'
    have hb : 0 ≤ b2 * N := by linarith
    refine mul_le_mul_of_nonneg_left ?_ hnn
    by_cases hD0 : 0 ≤ D
    · exact mul_le_mul hJ hD hD0 (by linarith)
    · have : (J + 1) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hJ1 (by linarith)
      have : 0 ≤ (n - 2) * (b2 * N) := mul_nonneg (by linarith) hb
      linarith
  have q2 := key (T - TM) (by linarith) (by linarith)
  have q4 := key (TM - T) (by linarith) (by linarith)
  rw [E, abs_le]
  constructor
  · -- lower bound
    have q3 : (n - m) * ((J + 1) * TJ) ≤ n * ((n - 1) * (b1 * N)) :=
      (mul_le_mul_of_nonneg_right (by linarith : n - m ≤ n) p0).trans
        (mul_le_mul_of_nonneg_left p1 hn0)
    nlinarith
  · -- upper bound
    have q5 : 0 ≤ (n - m) * ((J + 1) * TJ) := mul_nonneg (by linarith) p0
    nlinarith

/-- **Step 3.** For `J ≤ n - 3` the link probability at level `J + 1` is
`m (n - m) / (n (n - 1)²)` up to an explicit error of order `1 / n²`. -/
theorem tau_approx (hm : m < n) (hn : 3 ≤ n) (J : ℕ) (hJ : J ≤ n - 3) :
    |(n : ℝ) * ((n : ℝ) - 1) ^ 2 * tau m n (two_le hn) (J + 1) - (m : ℝ) * ((n : ℝ) - m)|
      ≤ (n : ℝ) * ((n : ℝ) - 1) *
        ((n : ℝ) / ((n : ℝ) - m) *
            (1 / ((n : ℝ) - 1) * Real.exp (2 * ((n : ℝ) / ((n : ℝ) - m))))
          + ((n : ℝ) - 2) * ((n : ℝ) / ((n : ℝ) - m) *
            (2 * Real.exp (2 * ((n : ℝ) / ((n : ℝ) - m))) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
              * Real.exp (2 * ((n : ℝ) / ((n : ℝ) - m)))))) := by
  have hJn : J < n := by omega
  have h2n : 2 ≤ n := two_le hn
  set lam : ℝ := (n : ℝ) / ((n : ℝ) - m) with hlam
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have t1 : top h2n ≠ top' h2n := top_ne_top' _
  have hc : J + 1 ≤ (top h2n).val := by simp; omega
  have hc' : J + 1 ≤ (top' h2n).val := by simp; omega
  have hy1 : (⟨J, hJn⟩ : Fin n) ≠ top h2n := by
    intro e; have := congrArg Fin.val e; simp only [top_val] at this; omega
  have hy2 : (⟨J, hJn⟩ : Fin n) ≠ top' h2n := by
    intro e; have := congrArg Fin.val e; simp only [top'_val] at this; omega
  have hN := card_Om_pos hm J (by omega)
  have hN' := card_Om_pos hm (J + 1) (by omega)
  have hle := card_Om_le_mul hm J (by omega)
  rw [← hlam] at hle
  -- the integer facts
  have f1 := cnt_occ_recursion (m := m) J (by omega) (f := top h2n) (s := top h2n) hc hc
  have e1 : cnt (m := m) J (fun R ↦ Link R (top h2n) ⟨J, by omega⟩ ⟨J, by omega⟩ (top h2n))
      = cnt (m := m) J (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) :=
    cnt_link_free (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) hy1.symm hy1 t1 t1
  rw [e1] at f1
  have f2 := cnt_link_sum_eq (m := m) J hJn hc hc' hc hc' t1 t1
  have f2' := cnt_split (m := m) (J + 1) (Occ (top h2n) (top h2n)) (Occ (top' h2n) (top h2n))
  have f3 := cnt_overlap_sum_eq (m := m) J hJn hc hc' hc t1
  have f4 := cnt_overlap_matched_eq (m := m) J hJn hc hc' hc t1
  have e4 : cnt (m := m) J
      (fun R ↦ Occ (top h2n) (top h2n) R ∧ Link R (top' h2n) ⟨J, hJn⟩ ⟨J, hJn⟩ (top h2n))
      ≤ cnt (m := m) J (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) := by
    refine (cnt_le fun R _ h ↦ h.2).trans (le_of_eq ?_)
    exact cnt_link_free (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) hy2.symm hy1 t1 t1
  have f5 := cnt_link_matched_free (m := m) J hJn (c := top h2n) (c' := top' h2n) hc hc' t1
  have cn := cnt_touch_canon (m := m) hn hJ (c := top h2n) (c' := top' h2n) (v := ⟨J, hJn⟩)
    (s := top h2n) (g := ⟨J, hJn⟩) (k := top' h2n) (by omega) (by omega) le_rfl (by omega)
    le_rfl (by omega) t1 hy1.symm hy2.symm hy1.symm t1 hy2
  rw [cn.1, cn.2] at f5
  -- bounds on the error terms
  have tl := tau_le hm h2n J (by omega)
  have o1 := omg_le hm hn (Or.inl rfl) (Or.inr rfl) J hJ
  have o2 := omg_le hm hn (Or.inr rfl) (Or.inl rfl) J hJ
  rw [← hlam] at tl o1 o2
  unfold tau at tl
  unfold omg at o1 o2
  unfold tau
  set N : ℝ := ((Om m n J).card : ℝ) with hNr
  set N' : ℝ := ((Om m n (J + 1)).card : ℝ) with hN'r
  have hNpos : 0 < N := by rw [hNr]; exact_mod_cast hN
  have hN'pos : 0 < N' := by rw [hN'r]; exact_mod_cast hN'
  rw [div_le_iff₀ hNpos] at tl o1 o2
  set TJ : ℝ := (cnt (m := m) J
    (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) : ℝ) with hTJ
  set T : ℝ := (cnt (m := m) (J + 1)
    (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) : ℝ) with hT
  set b1 : ℝ := lam * (1 / ((n : ℝ) - 1) * Real.exp (2 * lam)) with hb1
  set b2 : ℝ := lam * (2 * Real.exp (2 * lam) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
    * Real.exp (2 * lam)) with hb2
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have bnd : ∀ X c : ℝ, 0 ≤ c → X ≤ c * N → X ≤ lam * c * N' := by
    intro X c hc0 hX
    calc X ≤ c * N := hX
      _ ≤ c * (lam * N') := mul_le_mul_of_nonneg_left hle hc0
      _ = lam * c * N' := by ring
  have hp1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hE : 0 < Real.exp (2 * lam) := Real.exp_pos _
  have hc1 : 0 ≤ 1 / ((n : ℝ) - 1) * Real.exp (2 * lam) :=
    mul_nonneg (div_nonneg zero_le_one hp1.le) hE.le
  have hc2 : 0 ≤ 2 * Real.exp (2 * lam) / (((n : ℝ) - 1) * ((n : ℝ) - 2))
      * Real.exp (2 * lam) :=
    mul_nonneg (div_nonneg (by linarith) (mul_pos hp1 hp2).le) hE.le
  have hTJb : TJ ≤ b1 * N' := bnd _ _ hc1 tl
  have hWa := bnd _ _ hc2 o1
  have hWb := bnd _ _ hc2 o2
  have cJ : ((J : ℝ) + 1) ≤ (n : ℝ) - 2 := by
    have : ((J + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 3 ≤ n)
    push_cast at this; linarith
  have c2 : ((n - J - 2 : ℕ) : ℝ) = (n : ℝ) - J - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have c3 : ((n - (J + 1) : ℕ) : ℝ) = (n : ℝ) - J - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have g1 : (n : ℝ) * (cnt (m := m) (J + 1) (Occ (top h2n) (top h2n)) : ℝ)
      + ((J : ℝ) + 1) * TJ = (m : ℝ) * N' := by
    rw [hTJ, hN'r]; exact_mod_cast f1
  have g2 : ((J : ℝ) + 1) * (cnt (m := m) (J + 1)
        (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) ⟨J, hJn⟩) : ℝ)
      + ((n : ℝ) - J - 2) * T
      = (cnt (m := m) (J + 1) (Occ (top h2n) (top h2n)) : ℝ)
        - (cnt (m := m) (J + 1)
          (fun R ↦ Occ (top h2n) (top h2n) R ∧ Occ (top' h2n) (top h2n) R) : ℝ) := by
    rw [eq_sub_iff_add_eq, ← c2, hT]
    have h : (J + 1) * cnt (m := m) (J + 1)
          (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) ⟨J, hJn⟩)
        + (n - J - 2) * cnt (m := m) (J + 1)
          (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n))
        + cnt (m := m) (J + 1)
          (fun R ↦ Occ (top h2n) (top h2n) R ∧ Occ (top' h2n) (top h2n) R)
        = cnt (m := m) (J + 1) (Occ (top h2n) (top h2n)) := by
      rw [f2', ← f2]; ring
    exact_mod_cast h
  have g3 : ((J : ℝ) + 1) * (cnt (m := m) (J + 1)
        (fun R ↦ Occ (top h2n) (top h2n) R ∧ Occ ⟨J, hJn⟩ (top h2n) R) : ℝ)
      + ((n : ℝ) - J - 1) * (cnt (m := m) (J + 1)
          (fun R ↦ Occ (top h2n) (top h2n) R ∧ Occ (top' h2n) (top h2n) R) : ℝ)
      + (cnt (m := m) (J + 1) (Occ (top h2n) (top h2n)) : ℝ)
      = (m : ℝ) * (cnt (m := m) (J + 1) (Occ (top h2n) (top h2n)) : ℝ)
        + (cnt (m := m) (J + 1)
          (fun R ↦ Occ (top h2n) (top h2n) R ∧ Occ (top' h2n) (top h2n) R) : ℝ) := by
    rw [← c3]; exact_mod_cast f3
  have g4 : (cnt (m := m) (J + 1)
        (fun R ↦ Occ (top h2n) (top h2n) R ∧ Occ ⟨J, hJn⟩ (top h2n) R) : ℝ)
      = (cnt (m := m) (J + 1)
          (fun R ↦ Occ (top h2n) (top h2n) R ∧ Occ (top' h2n) (top h2n) R) : ℝ)
        + (cnt (m := m) J (fun R ↦ Occ (top h2n) (top h2n) R ∧
            Link R (top' h2n) ⟨J, hJn⟩ ⟨J, hJn⟩ (top h2n)) : ℝ) := by
    exact_mod_cast f4
  have g5a : T ≤ (cnt (m := m) (J + 1)
        (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) ⟨J, hJn⟩) : ℝ)
      + (cnt (m := m) J (TouchEv hn (top' h2n) (top'' hn) (top'' hn)) : ℝ) := by
    rw [hT]; exact_mod_cast f5.1
  have g5b : (cnt (m := m) (J + 1)
        (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) ⟨J, hJn⟩) : ℝ)
      ≤ T + (cnt (m := m) J (TouchEv hn (top'' hn) (top' h2n) (top'' hn)) : ℝ) := by
    rw [hT]; exact_mod_cast f5.2
  have gU : (cnt (m := m) J (fun R ↦ Occ (top h2n) (top h2n) R ∧
      Link R (top' h2n) ⟨J, hJn⟩ ⟨J, hJn⟩ (top h2n)) : ℝ) ≤ TJ := by
    rw [hTJ]; exact_mod_cast e4
  have key := tau_real g1 g2 g3 g4 (Nat.cast_nonneg _) gU g5a g5b (Nat.cast_nonneg J) cJ
    (Nat.cast_nonneg m) (by exact_mod_cast hm.le) hTJb hWa hWb
  have e : (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (T / N') - (m : ℝ) * ((n : ℝ) - m)
      = ((n : ℝ) * ((n : ℝ) - 1) ^ 2 * T - (m : ℝ) * ((n : ℝ) - m) * N') / N' := by
    field_simp
  rw [e, abs_div, abs_of_pos hN'pos, div_le_iff₀ hN'pos]
  exact key

end LatinAsymptotics.Switching
