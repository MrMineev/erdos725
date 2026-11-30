import LatinAsymptotics.Upper.DenseF

/-!
# Dense row bound, Step G: `∫₀¹ ln Ψ ≤ ln(n/d) - (1/d - 1/n) ln d + 135/d`
-/

open Finset intervalIntegral

namespace LatinAsymptotics

open RowConst

theorem RowConst.PsiD_continuous (d n : ℕ) : Continuous fun s : ℝ ↦ PsiD s d n := by
  have h1 : Continuous fun s : ℝ ↦ e1 s d := binE_continuous _ _
  have h2 : Continuous fun s : ℝ ↦ e2 s d := binE_continuous _ _
  have h3 : Continuous fun s : ℝ ↦ e3 s d := binE_continuous _ _
  have hk0 : Continuous fun s : ℝ ↦ kappa0 s d := binE_continuous _ _
  have hk : Continuous fun s : ℝ ↦ kappa s d := binE_continuous _ _
  unfold PsiD PhiD a0D aD
  fun_prop

theorem RowConst.log_PsiD_continuousOn {d n : ℕ} (hd : 3 ≤ d) (hdn : d ≤ n) :
    ContinuousOn (fun s : ℝ ↦ Real.log (PsiD s d n)) (Set.Icc 0 1) :=
  (PsiD_continuous d n).continuousOn.log fun _ hs ↦ (PsiD_pos hs.1 hs.2 hd hdn).ne'

/-- **Step G of Proposition "dense".** -/
theorem RowConst.integral_log_PsiD_le {d n : ℕ} (hd : 4 ≤ d) (hdn : d ≤ n) :
    ∫ s in (0 : ℝ)..1, Real.log (PsiD s d n)
      ≤ Real.log ((n : ℝ) / d) - (1 / (d : ℝ) - 1 / n) * Real.log d + 135 / d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hD0 : (0 : ℝ) < d := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  set ρ : ℝ := (n : ℝ) / d with hρd
  have hρ : 1 ≤ ρ := by rw [hρd, le_div_iff₀ hD0]; linarith
  have hρ0 : 0 < ρ := by linarith
  set L : ℝ := Real.log ρ with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hρ
  set c : ℝ := 4 / d with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hD0]; exact hd'
  have hdc : (d : ℝ) * c = 4 := by rw [hc]; field_simp
  have hcont := log_PsiD_continuousOn (show 3 ≤ d by omega) hdn
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun s : ℝ ↦ Real.log (PsiD s d n)) MeasureTheory.volume a b := by
    intro a b ha hab hb
    refine ContinuousOn.intervalIntegrable (hcont.mono ?_)
    rw [Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc ha hb
  rw [← integral_add_adjacent_intervals (hint 0 c le_rfl hc0.le hc1) (hint c 1 hc0.le hc1 le_rfl)]
  -- small `s`
  have hI1 : ∫ s in (0 : ℝ)..c, Real.log (PsiD s d n) ≤ c * (L + 29) := by
    have h := integral_mono_on hc0.le (hint 0 c le_rfl hc0.le hc1)
      (intervalIntegrable_const (c := L + 29) (μ := MeasureTheory.volume)) (fun s hs ↦ ?_)
    · rw [integral_const, smul_eq_mul, sub_zero] at h
      exact h
    · have hs1 : s ≤ 1 := hs.2.trans hc1
      have hpos := PsiD_pos hs.1 hs1 (show 3 ≤ d by omega) hdn
      have hle := PsiD_le_small hs.1 hs1 hd hdn (by
        have := mul_le_mul_of_nonneg_left hs.2 hD0.le
        linarith)
      have h1 := Real.log_le_log hpos hle
      rw [Real.log_mul (by norm_num) hρ0.ne'] at h1
      have h2 : Real.log 30 ≤ 29 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 30 by norm_num)
        linarith
      linarith
  -- large `s`
  set A : ℝ := 1 / (d : ℝ) - 1 / n with hA
  have hA0 : 0 ≤ A := by
    rw [hA, sub_nonneg]; exact one_div_le_one_div_of_le hD0 hN
  have hA1 : A ≤ 1 / d := by
    rw [hA]; have : (0 : ℝ) < 1 / n := by positivity
    linarith
  set g : ℝ → ℝ := fun s ↦ L - A * s⁻¹ - 13 / (d : ℝ) ^ 2 * (-(s ^ 2)⁻¹) + 12 / d with hg
  set G : ℝ → ℝ := fun s ↦ s * L - A * Real.log s - 13 / (d : ℝ) ^ 2 * s⁻¹ + s * (12 / d) with hG
  have hderiv : ∀ x ∈ Set.uIcc c 1, HasDerivAt G (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le hc1] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
    have h1 : HasDerivAt (fun s : ℝ ↦ s * L) L x := by
      simpa using (hasDerivAt_id x).mul_const L
    have h2 : HasDerivAt (fun s : ℝ ↦ A * Real.log s) (A * x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').const_mul A
    have h3 : HasDerivAt (fun s : ℝ ↦ 13 / (d : ℝ) ^ 2 * s⁻¹) (13 / (d : ℝ) ^ 2 * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx0.ne').const_mul _
    have h4 : HasDerivAt (fun s : ℝ ↦ s * (12 / (d : ℝ))) (12 / d) x := by
      simpa using (hasDerivAt_id x).mul_const (12 / (d : ℝ))
    exact ((h1.sub h2).sub h3).add h4
  have hgcont : ContinuousOn g (Set.Icc c 1) := by
    have hne : ∀ x ∈ Set.Icc c 1, x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hc0 hx.1).ne'
    have hinv : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.Icc c 1) := continuousOn_inv₀.mono
      fun x hx ↦ hne x hx
    have hinv2 : ContinuousOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (Set.Icc c 1) :=
      (continuousOn_id.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (hne x hx)
    exact (((continuousOn_const.sub (continuousOn_const.mul hinv)).sub
      (continuousOn_const.mul hinv2.neg)).add continuousOn_const)
  have hgint : IntervalIntegrable g MeasureTheory.volume c 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hc1]
  have hI2 : ∫ s in c..1, Real.log (PsiD s d n) ≤ G 1 - G c := by
    rw [← integral_eq_sub_of_hasDerivAt hderiv hgint]
    refine integral_mono_on hc1 (hint c 1 hc0.le hc1 le_rfl) hgint fun s hs ↦ ?_
    have hs0 : 0 < s := lt_of_lt_of_le hc0 hs.1
    have hm : 4 ≤ (d : ℝ) * s := by
      have := mul_le_mul_of_nonneg_left hs.1 hD0.le
      linarith
    have hpos := PsiD_pos hs0.le hs.2 (show 3 ≤ d by omega) hdn
    have hle := PsiD_le hs0 hs.2 hd hdn hm
    set B : ℝ := 1 - (1 - (d : ℝ) / n) / ((d : ℝ) * s) + 13 / ((d : ℝ) * s) ^ 2 + 12 / d with hB
    have hB0 : 0 < B := by
      by_contra hneg
      have : ρ * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0.le (not_lt.1 hneg)
      linarith
    have h1 := Real.log_le_log hpos hle
    rw [Real.log_mul hρ0.ne' hB0.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos hB0
    have h3 : g s = L + (B - 1) := by
      simp only [hg, hB, hA]
      field_simp
      ring
    linarith
  -- evaluate
  have hlogc : Real.log c = Real.log 4 - Real.log d := by
    rw [hc, Real.log_div (by norm_num) hD0.ne']
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hG1 : G 1 - G c = (1 - c) * L - A * Real.log d + A * Real.log 4
      + 13 / (d : ℝ) ^ 2 * (c⁻¹ - 1) + (1 - c) * (12 / d) := by
    simp only [hG, Real.log_one, hlogc]
    ring
  have hcinv : c⁻¹ = (d : ℝ) / 4 := by rw [hc, inv_div]
  have h5 : 13 / (d : ℝ) ^ 2 * (c⁻¹ - 1) ≤ 13 / 4 / d := by
    rw [hcinv]
    have : 13 / (d : ℝ) ^ 2 * ((d : ℝ) / 4 - 1) = 13 / 4 / d - 13 / (d : ℝ) ^ 2 := by
      field_simp
    rw [this]
    have : (0 : ℝ) ≤ 13 / (d : ℝ) ^ 2 := by positivity
    linarith
  have h6 : A * Real.log 4 ≤ 1 / d * 3 := mul_le_mul hA1 hlog4 hlog40 (by positivity)
  have h7 : (1 - c) * (12 / (d : ℝ)) ≤ 12 / d := by
    have : (0 : ℝ) ≤ 12 / d := by positivity
    nlinarith
  have h8 : c * (L + 29) = c * L + 116 / d := by rw [hc]; ring
  have h9 : (135 : ℝ) / d = 116 / d + 1 / d * 3 + 13 / 4 / d + 12 / d + (3 / 4) / d := by ring
  have h10 : (0 : ℝ) ≤ 3 / 4 / d := by positivity
  rw [h9]
  linarith

end LatinAsymptotics
