import LatinAsymptotics.Upper.FrameDense
import LatinAsymptotics.Upper.PhiBound
import LatinAsymptotics.Upper.ErrBound

/-!
# The row rule on `s ≥ Λ/d`, integrated

`∫_{Λ/d}^1 (N Φ_d + errT) ≤ N (ln d - 1 - (Λ ln Λ - Λ)/d + 16/(dΛ)) + (9 + 3C) ln(d/Λ)`.
-/

open Finset intervalIntegral

namespace LatinAsymptotics

open RowConst

theorem RowConst.integral_rowBound_le {N C Λ : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) {d : ℕ} (hd : 4 ≤ d)
    (hΛ : 4 ≤ Λ) (hΛd : Λ ≤ d) :
    ∫ s in (Λ / d)..1, (N * Phi s d + errT C s d)
      ≤ N * (Real.log d - 1 - (Λ * Real.log Λ - Λ) / d + 16 / (d * Λ))
        + (9 + 3 * C) * Real.log (d / Λ) := by
  have hD0 : (0 : ℝ) < d := by positivity
  have hΛ0 : 0 < Λ := by linarith
  set c : ℝ := Λ / d with hc
  have hc0 : 0 < c := div_pos hΛ0 hD0
  have hc1 : c ≤ 1 := (div_le_one hD0).2 hΛd
  have hdc : (d : ℝ) * c = Λ := by rw [hc]; field_simp
  set K : ℝ := 9 + 3 * C with hK
  set g : ℝ → ℝ := fun s ↦ N * (Real.log (d * s) + 16 / (d : ℝ) ^ 2 * (s ^ 2)⁻¹) + K * s⁻¹ with hg
  set G : ℝ → ℝ := fun s ↦ N * (s * Real.log (d * s) - s - 16 / (d : ℝ) ^ 2 * s⁻¹)
    + K * Real.log s with hG
  have hderiv : ∀ x ∈ Set.uIcc c 1, HasDerivAt G (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le hc1] at hx
    have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
    have h0 : HasDerivAt (fun s : ℝ ↦ Real.log (d * s)) x⁻¹ x := by
      have hm : HasDerivAt (fun s : ℝ ↦ (d : ℝ) * s) (d : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (d : ℝ)
      exact (hm.log (mul_pos hD0 hx0).ne').congr_deriv (by field_simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ s) 1 x := hasDerivAt_id x
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log (d * s)) (Real.log (d * x) + 1) x :=
      (h2.mul h0).congr_deriv (by field_simp)
    have h3 : HasDerivAt (fun s : ℝ ↦ 16 / (d : ℝ) ^ 2 * s⁻¹) (16 / (d : ℝ) ^ 2 * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx0.ne').const_mul _
    have h4 : HasDerivAt (fun s : ℝ ↦ K * Real.log s) (K * x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').const_mul K
    have h5 : HasDerivAt (fun s : ℝ ↦ N * (s * Real.log (d * s) - s - 16 / (d : ℝ) ^ 2 * s⁻¹))
        (N * (Real.log (d * x) + 1 - 1 - 16 / (d : ℝ) ^ 2 * (-(x ^ 2)⁻¹))) x :=
      ((h1.sub h2).sub h3).const_mul N
    exact (h5.add h4).congr_deriv (by simp only [hg]; ring)
  have hne : ∀ x ∈ Set.Icc c 1, x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le hc0 hx.1).ne'
  have hgcont : ContinuousOn g (Set.Icc c 1) := by
    have hinv : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Set.Icc c 1) := continuousOn_inv₀.mono
      fun x hx ↦ hne x hx
    have hinv2 : ContinuousOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (Set.Icc c 1) :=
      (continuousOn_id.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (hne x hx)
    have hlog : ContinuousOn (fun s : ℝ ↦ Real.log (d * s)) (Set.Icc c 1) :=
      (continuousOn_const.mul continuousOn_id).log fun x hx ↦
        (mul_pos hD0 (lt_of_lt_of_le hc0 hx.1)).ne'
    exact (continuousOn_const.mul (hlog.add (continuousOn_const.mul hinv2))).add
      (continuousOn_const.mul hinv)
  have hgint : IntervalIntegrable g MeasureTheory.volume c 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc1]
    exact hgcont.integrableOn_compact isCompact_Icc
  have hfint : IntervalIntegrable (fun s : ℝ ↦ N * Phi s d + errT C s d) MeasureTheory.volume c 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc1]
    exact ((rowBound_continuousOn N C (by omega : 1 ≤ d)).mono
      (Set.Icc_subset_Icc_left hc0.le)).integrableOn_compact isCompact_Icc
  have hI : ∫ s in c..1, (N * Phi s d + errT C s d) ≤ G 1 - G c := by
    rw [← integral_eq_sub_of_hasDerivAt hderiv hgint]
    refine integral_mono_on hc1 hfint hgint fun s hs ↦ ?_
    have hs0 : 0 < s := lt_of_lt_of_le hc0 hs.1
    have hm : 4 ≤ (d : ℝ) * s := by
      have := mul_le_mul_of_nonneg_left hs.1 hD0.le
      linarith
    have h1 := Phi_le hs0 hs.2 (show 2 ≤ d by omega) hm
    have h2 := errT_le hC hs0 hs.2 hd hm
    have e1 : 16 / ((d : ℝ) * s) ^ 2 = 16 / (d : ℝ) ^ 2 * (s ^ 2)⁻¹ := by
      field_simp
    have e2 : (9 + 3 * C) / s = K * s⁻¹ := by rw [hK]; ring
    rw [e1] at h1
    rw [e2] at h2
    simp only [hg]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hN) h2
  refine hI.trans ?_
  have hlogc : Real.log c = -Real.log (d / Λ) := by
    rw [hc, ← Real.log_inv, inv_div]
  simp only [hG]
  rw [hdc, hlogc, mul_one, Real.log_one, inv_one]
  have e3 : (16 : ℝ) / (d : ℝ) ^ 2 * c⁻¹ = 16 / (d * Λ) := by
    rw [hc]; field_simp
  have e4 : c * Real.log Λ - c = (Λ * Real.log Λ - Λ) / d := by
    rw [hc]; field_simp
  have h5 : 0 ≤ N * (16 / (d : ℝ) ^ 2) := by positivity
  rw [e3]
  have : N * (c * Real.log Λ - c - 16 / (d * Λ)) = N * ((Λ * Real.log Λ - Λ) / d) - N * (16 / (d * Λ)) := by
    rw [← e4]; ring
  nlinarith [this]

/-- The part of the error term that is controlled by the intercalates. -/
theorem RowConst.errT_sub (C s : ℝ) (d : ℕ) :
    errT C s d - errT 0 s d = C * (1 / cE s d * (1 - s) * (s * kappa0 s d * (4 * d))) := by
  unfold errT
  ring

theorem RowConst.errT_sub_le_small {C s : ℝ} (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ}
    (hd : 4 ≤ d) (hds : (d : ℝ) * s ≤ 4) : errT C s d - errT 0 s d ≤ 20 * C := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hcpos := cE_pos hs0 hs1 (d := d) (by omega)
  have hc : 1 / cE s d ≤ 5 := by
    have h := one_le_mul_cE hs0 (show 2 ≤ d by omega)
    rw [div_le_iff₀ hcpos]
    nlinarith
  have hk0 := kappa0_le hs0 hs1 d
  have hk0' : 0 ≤ kappa0 s d := kappa0_nonneg hs0 hs1 d
  rw [errT_sub]
  have h1 : 1 / cE s d * (1 - s) ≤ 5 := by
    have : 1 / cE s d * (1 - s) ≤ 1 / cE s d * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 hcpos).le
    linarith
  have h2 : s * kappa0 s d * (4 * d) ≤ 4 := by
    have : s * kappa0 s d * (4 * d) = (d * s) * (4 * kappa0 s d) := by ring
    rw [this]
    have h4 : 4 * kappa0 s d ≤ 1 := by linarith
    nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ d)]
  have h3 : 0 ≤ s * kappa0 s d * (4 * d) := by positivity
  have h4 : 0 ≤ 1 / cE s d * (1 - s) := mul_nonneg (one_div_pos.2 hcpos).le (by linarith)
  have : 1 / cE s d * (1 - s) * (s * kappa0 s d * (4 * d)) ≤ 5 * 4 :=
    mul_le_mul h1 h2 h3 (by norm_num)
  nlinarith

theorem RowConst.errT_sub_le {C s : ℝ} (hC : 0 ≤ C) (hs0 : 0 < s) (hs1 : s ≤ 1) {d : ℕ}
    (hd : 4 ≤ d) (hμ : 4 ≤ (d : ℝ) * s) :
    errT C s d - errT 0 s d ≤ 40 * C / (d : ℝ) ^ 2 * s ^ (-2 : ℤ) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hcpos := cE_pos hs0.le hs1 (d := d) (by omega)
  have hk0' : 0 ≤ kappa0 s d := kappa0_nonneg hs0.le hs1 d
  have h1 := one_le_mul_cE hs0.le (d := d) (by omega)
  have hK0 := kappa0_mul_le hs0.le hs1 (d := d) (by omega)
  have a1 : 1 / cE s d * (1 - s) ≤ 5 / 4 * (d * s) := by
    have : 1 / cE s d ≤ 5 / 4 * (d * s) := by
      rw [div_le_iff₀ hcpos]
      have : (1 + ((d : ℝ) - 1) * s) * cE s d ≤ 5 / 4 * (d * s) * cE s d :=
        mul_le_mul_of_nonneg_right (by nlinarith) hcpos.le
      linarith
    have h2 : 1 / cE s d * (1 - s) ≤ 1 / cE s d * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 hcpos).le
    linarith
  have a2 : (d : ℝ) ^ 4 * s ^ 4 * kappa0 s d ≤ 8 := by
    have e : (3 / 4 * (d : ℝ) ^ 4) ≤ ((d : ℝ) - 1) * d * ((d : ℝ) + 1) * ((d : ℝ) + 2) := by
      have : 3 / 4 * (d : ℝ) ≤ (d : ℝ) - 1 := by linarith
      have h3 : 0 ≤ (d : ℝ) ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h3, sq_nonneg (d : ℝ), mul_pos hD0 hD0]
    have h := mul_le_mul_of_nonneg_right e (mul_nonneg (by positivity : (0 : ℝ) ≤ s ^ 4) hk0')
    nlinarith
  have hz : s ^ (-2 : ℤ) = (s ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [errT_sub, hz, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  have h4 : 0 ≤ 1 / cE s d * (1 - s) := mul_nonneg (one_div_pos.2 hcpos).le (by linarith)
  have key : 1 / cE s d * (1 - s) * (s * kappa0 s d * (4 * d)) * (d : ℝ) ^ 2 * s ^ 2 ≤ 40 := by
    have hb : 0 ≤ s * kappa0 s d * (4 * d) * (d : ℝ) ^ 2 * s ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right a1 hb
    have e : 5 / 4 * (d * s) * (s * kappa0 s d * (4 * d) * (d : ℝ) ^ 2 * s ^ 2)
        = 5 * ((d : ℝ) ^ 4 * s ^ 4 * kappa0 s d) := by ring
    nlinarith
  have := mul_le_mul_of_nonneg_left key hC
  linarith

/-- The same with the intercalate constant kept outside: its contribution is `10 C / d`. -/
theorem RowConst.integral_rowBound_le' {N C Λ : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) {d : ℕ}
    (hd : 4 ≤ d) (hΛ : 4 ≤ Λ) (hΛd : Λ ≤ d) :
    ∫ s in (Λ / d)..1, (N * Phi s d + errT C s d)
      ≤ N * (Real.log d - 1 - (Λ * Real.log Λ - Λ) / d + 16 / (d * Λ))
        + 9 * Real.log (d / Λ) + 10 * C / d := by
  have hD0 : (0 : ℝ) < d := by positivity
  have hΛ0 : 0 < Λ := by linarith
  have hc0 : 0 < Λ / d := div_pos hΛ0 hD0
  have hc1 : Λ / d ≤ 1 := (div_le_one hD0).2 hΛd
  have h0 := integral_rowBound_le (N := N) (C := 0) hN le_rfl hd hΛ hΛd
  have hi : ∀ C' : ℝ, IntervalIntegrable (fun s : ℝ ↦ N * Phi s d + errT C' s d)
      MeasureTheory.volume (Λ / d) 1 := by
    intro C'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc1]
    exact ((rowBound_continuousOn N C' (by omega : 1 ≤ d)).mono
      (Set.Icc_subset_Icc_left hc0.le)).integrableOn_compact isCompact_Icc
  have hgi : IntervalIntegrable (fun s : ℝ ↦ errT C s d - errT 0 s d)
      MeasureTheory.volume (Λ / d) 1 :=
    ((hi C).sub (hi 0)).congr fun s _ ↦ by simp
  have e : (∫ s in (Λ / d)..1, (N * Phi s d + errT C s d))
      = (∫ s in (Λ / d)..1, (N * Phi s d + errT 0 s d))
        + ∫ s in (Λ / d)..1, (errT C s d - errT 0 s d) := by
    rw [← integral_add (hi 0) hgi]
    refine integral_congr fun s _ ↦ ?_
    ring
  have hnot : (0 : ℝ) ∉ Set.uIcc (Λ / (d : ℝ)) 1 := by
    rw [Set.uIcc_of_le hc1]
    exact fun h ↦ absurd h.1 (not_le.2 hc0)
  have hzi : IntervalIntegrable (fun s : ℝ ↦ 40 * C / (d : ℝ) ^ 2 * s ^ (-2 : ℤ))
      MeasureTheory.volume (Λ / (d : ℝ)) 1 :=
    (intervalIntegral.intervalIntegrable_zpow (Or.inr hnot)).const_mul _
  have h2 : ∫ s in (Λ / (d : ℝ))..1, (errT C s d - errT 0 s d) ≤ 10 * C / d := by
    have h := integral_mono_on hc1 hgi hzi (fun s hs ↦ ?_)
    · refine h.trans ?_
      rw [integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hnot⟩)]
      have e' : (Λ / (d : ℝ)) ^ ((-2 : ℤ) + 1) = (d : ℝ) / Λ := by
        norm_num [zpow_neg]
      rw [e']
      norm_num
      have e'' : 40 * C / (d : ℝ) ^ 2 * ((1 - (d : ℝ) / Λ) / -1)
          = 40 * C / (d * Λ) - 40 * C / (d : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e'']
      have h3 : 0 ≤ 40 * C / (d : ℝ) ^ 2 := by positivity
      have h4 : 40 * C / (d * Λ) ≤ 10 * C / d := by
        rw [div_le_div_iff₀ (by positivity) hD0]
        nlinarith [mul_nonneg hC hD0.le]
      linarith
    · have hs0 : 0 < s := hc0.trans_le hs.1
      have hμ : 4 ≤ (d : ℝ) * s := by
        have := mul_le_mul_of_nonneg_left hs.1 hD0.le
        rw [mul_div_cancel₀ _ hD0.ne'] at this
        linarith
      exact errT_sub_le hC hs0 hs.2 hd hμ
  rw [e]
  norm_num at h0
  linarith

end LatinAsymptotics
