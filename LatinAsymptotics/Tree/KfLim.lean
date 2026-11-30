import LatinAsymptotics.Tree.Remainder
import LatinAsymptotics.Tree.Weak
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Convergence of the logarithmic pairing along weakly convergent laws
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem ee_eq_exp {τ : ℝ} (hτ : 0 < τ) (y : ℝ≥0∞) :
    ee τ y = EReal.exp (-((ENNReal.ofReal τ * y : ℝ≥0∞) : EReal)) := by
  rcases eq_or_ne y ∞ with rfl | hy
  · rw [ENNReal.mul_top (by simpa using hτ)]; simp
  · rw [ee_of_ne_top τ hy]
    have : ENNReal.ofReal τ * y = ENNReal.ofReal (τ * y.toReal) := by
      rw [ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_toReal hy]
    rw [this, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), ← EReal.coe_neg,
      EReal.exp_coe, neg_mul]

theorem continuous_ee_toReal {τ : ℝ} (hτ : 0 < τ) : Continuous fun y ↦ (ee τ y).toReal := by
  have hc : Continuous (ee τ) := by
    have : ee τ = fun y ↦ EReal.exp (-((ENNReal.ofReal τ * y : ℝ≥0∞) : EReal)) :=
      funext (ee_eq_exp hτ)
    rw [this]
    exact ENNReal.continuous_exp.comp (continuous_neg.comp
      (continuous_coe_ennreal_ereal.comp (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top)))
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  exact (ENNReal.tendsto_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ee_le_one hτ.le y))).comp (hc.tendsto y)

theorem lap_eq_integral (κ : Measure ℝ≥0∞) {τ : ℝ} (hτ : 0 ≤ τ) :
    lap κ τ = ∫ y, (ee τ y).toReal ∂κ :=
  (integral_toReal (measurable_ee_right τ).aemeasurable (Eventually.of_forall fun y ↦
    (ee_le_one hτ y).trans_lt ENNReal.one_lt_top)).symm

theorem lap_tendsto {κ : ℕ → Measure ℝ≥0∞} {μ : Measure ℝ≥0∞} (h : WTendsto κ μ) {τ : ℝ}
    (hτ : 0 < τ) : Tendsto (fun j ↦ lap (κ j) τ) atTop (𝓝 (lap μ τ)) := by
  simp_rw [lap_eq_integral _ hτ.le]
  exact h _ (continuous_ee_toReal hτ)

theorem one_sub_lap_le (β : Measure ℝ≥0∞) [IsProbabilityMeasure β] {τ Mb : ℝ} (hτ : 0 < τ)
    (hMb : 0 ≤ Mb) (hb : ∫⁻ b, b ∂β ≤ ENNReal.ofReal Mb) : 1 - lap β τ ≤ τ * Mb := by
  have pt : ∀ b : ℝ≥0∞, 1 ≤ ee τ b + ENNReal.ofReal τ * b := fun b ↦ by
    rcases eq_or_ne b ∞ with rfl | hb
    · rw [ENNReal.mul_top (by simpa using hτ)]; simp
    · have e : ENNReal.ofReal τ * b = ENNReal.ofReal (τ * b.toReal) := by
        rw [ENNReal.ofReal_mul hτ.le, ENNReal.ofReal_toReal hb]
      rw [ee_of_ne_top τ hb, e, ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity),
        ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have := Real.add_one_le_exp (-τ * b.toReal)
      linarith
  have h1 : (1 : ℝ≥0∞) ≤ Lap β τ + ENNReal.ofReal τ * ∫⁻ b, b ∂β := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂β := by simp
      _ ≤ ∫⁻ b, (ee τ b + ENNReal.ofReal τ * b) ∂β := lintegral_mono pt
      _ = Lap β τ + ENNReal.ofReal τ * ∫⁻ b, b ∂β := by
          rw [lintegral_add_left (measurable_ee_right τ),
            lintegral_const_mul (ENNReal.ofReal τ) (f := fun b ↦ b) measurable_id]; rfl
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (lap β τ + τ * Mb) := by
    rw [ENNReal.ofReal_add (lap_nonneg _ _) (by positivity), ENNReal.ofReal_mul hτ.le,
      ← Lap_eq_lap β hτ.le]
    exact h1.trans (by gcongr)
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by
    have := lap_nonneg β τ; positivity)] at h2
  linarith

theorem lap_le_inv (α : Measure ℝ≥0∞) [IsProbabilityMeasure α] {τ Ma : ℝ} (hτ : 0 < τ)
    (hMa : 0 ≤ Ma) (ha : ∫⁻ x, x⁻¹ ∂α ≤ ENNReal.ofReal Ma) : lap α τ ≤ Ma / τ := by
  have pt : ∀ x : ℝ≥0∞, ee τ x ≤ x⁻¹ * (ENNReal.ofReal τ)⁻¹ := fun x ↦ by
    rcases eq_or_ne x ∞ with rfl | hx
    · simp
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [ENNReal.inv_zero, ENNReal.top_mul (by simp)]; exact le_top
    have hr : 0 < x.toReal := ENNReal.toReal_pos hx0 hx
    rw [ee_of_ne_top τ hx, ← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_inv_of_pos hr,
      ← ENNReal.ofReal_inv_of_pos hτ, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal hr.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [neg_mul, Real.exp_neg, ← mul_inv, mul_comm]
    have := Real.add_one_le_exp (x.toReal * τ)
    exact inv_anti₀ (by positivity) (by linarith)
  have h1 : Lap α τ ≤ ENNReal.ofReal (Ma / τ) := by
    calc Lap α τ ≤ ∫⁻ x, x⁻¹ * (ENNReal.ofReal τ)⁻¹ ∂α := lintegral_mono pt
      _ = (∫⁻ x, x⁻¹ ∂α) * (ENNReal.ofReal τ)⁻¹ := lintegral_mul_const _ measurable_inv
      _ ≤ ENNReal.ofReal Ma * (ENNReal.ofReal τ)⁻¹ := by gcongr
      _ = ENNReal.ofReal (Ma / τ) := by
          rw [← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hτ]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- Convergence of the Laplace form of the pairing. -/
theorem kf_tendsto {α β : ℕ → Measure ℝ≥0∞} {α' β' : Measure ℝ≥0∞}
    [∀ j, IsProbabilityMeasure (α j)] [∀ j, IsProbabilityMeasure (β j)]
    (hα : ∀ τ : ℝ, 0 < τ → Tendsto (fun j ↦ lap (α j) τ) atTop (𝓝 (lap α' τ)))
    (hβ : ∀ τ : ℝ, 0 < τ → Tendsto (fun j ↦ lap (β j) τ) atTop (𝓝 (lap β' τ)))
    {Ma Mb : ℝ} (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (ha : ∀ j, ∫⁻ x, x⁻¹ ∂α j ≤ ENNReal.ofReal Ma)
    (hb : ∀ j, ∫⁻ b, b ∂β j ≤ ENNReal.ofReal Mb) :
    Tendsto (fun j ↦ ∫ τ in Ioi (0 : ℝ), lap (α j) τ * (1 - lap (β j) τ) / τ) atTop
      (𝓝 (∫ τ in Ioi (0 : ℝ), lap α' τ * (1 - lap β' τ) / τ)) := by
  refine tendsto_integral_of_dominated_convergence (fun τ ↦ (Ma + Mb) * (1 + τ ^ 2)⁻¹)
    (fun j ↦ (((measurable_lap (α j)).mul (measurable_const.sub (measurable_lap (β j)))).div
      measurable_id).aestronglyMeasurable)
    (integrable_inv_one_add_sq.const_mul _).restrict (fun j ↦ ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ ↦ ?_)
    have hτ' : (0 : ℝ) < τ := hτ
    have a0 := lap_nonneg (α j) τ
    have a1 := lap_le_one (α j) hτ'.le
    have a2 := lap_le_inv (α j) hτ' hMa (ha j)
    have u0 : 0 ≤ 1 - lap (β j) τ := sub_nonneg.2 (lap_le_one (β j) hτ'.le)
    have u1 : 1 - lap (β j) τ ≤ 1 := by have := lap_nonneg (β j) τ; linarith
    have u2 := one_sub_lap_le (β j) hτ' hMb (hb j)
    set a := lap (α j) τ
    set u := 1 - lap (β j) τ
    have h1 : a * u / τ ≤ Mb := by
      rw [div_le_iff₀ hτ']
      calc a * u ≤ 1 * (τ * Mb) := mul_le_mul a1 u2 u0 zero_le_one
        _ = Mb * τ := by ring
    have h2 : a * u / τ * τ ^ 2 ≤ Ma := by
      have e : a * u / τ * τ ^ 2 = a * u * τ := by field_simp
      rw [e]
      calc a * u * τ ≤ Ma / τ * 1 * τ :=
            mul_le_mul_of_nonneg_right (mul_le_mul a2 u1 u0 (by positivity)) hτ'.le
        _ = Ma := by field_simp
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg a0 u0) hτ'.le), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    have : a * u / τ * (1 + τ ^ 2) = a * u / τ + a * u / τ * τ ^ 2 := by ring
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun τ hτ ↦ ?_)
    exact ((hα τ hτ).mul ((hβ τ hτ).const_sub 1)).div_const τ

end LatinAsymptotics
