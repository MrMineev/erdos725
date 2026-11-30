import LatinAsymptotics.Tree.Laplace

/-!
# The logarithmic pairing and its Laplace form

`Kf α β = E log (1 + b / x)` for independent `x ~ α`, `b ~ β` on `[0, ∞]`, and the formula
`Kf α β = ∫_0^∞ Lap α τ (1 - Lap β τ) dτ/τ`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

/-- `log (1 + t)` on `[0, ∞]`. -/
noncomputable def elog (t : ℝ≥0∞) : ℝ≥0∞ :=
  if t = ∞ then ∞ else ENNReal.ofReal (Real.log (1 + t.toReal))

@[simp] theorem elog_zero : elog 0 = 0 := by simp [elog]

@[simp] theorem elog_top : elog ∞ = ∞ := by simp [elog]

theorem measurable_elog : Measurable elog := by
  unfold elog
  refine Measurable.ite (measurableSet_singleton ∞) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
    (measurable_const.add ENNReal.measurable_toReal))

theorem elog_le (t : ℝ≥0∞) : elog t ≤ t := by
  unfold elog
  split_ifs with h
  · simp [h]
  · refine ENNReal.ofReal_le_of_le_toReal ?_
    have := Real.log_le_sub_one_of_pos (x := 1 + t.toReal) (by positivity)
    linarith

/-- The integrand of Frullani's formula. -/
noncomputable def fru (τ : ℝ) (x b : ℝ≥0∞) : ℝ≥0∞ := ee τ x * (1 - ee τ b) / ENNReal.ofReal τ

theorem measurable_fru : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ ↦ fru p.2.2 p.2.1 p.1 := by
  unfold fru
  have h1 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ ↦ ee p.2.2 p.2.1 :=
    measurable_ee.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ ↦ ee p.2.2 p.1 :=
    measurable_ee.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)
  exact (h1.mul (measurable_const.sub h2)).div
    (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))

theorem frullani_enn {x b : ℝ≥0∞} (hx : x ≠ 0) (hb : b ≠ ∞) :
    ∫⁻ τ in Ioi (0 : ℝ), fru τ x b = elog (b / x) := by
  rcases eq_or_ne x ∞ with rfl | hx'
  · simp [fru]
  have hxr : 0 < x.toReal := ENNReal.toReal_pos hx hx'
  have hne : b / x ≠ ∞ := ENNReal.div_ne_top hb hx
  rw [elog, if_neg hne, ENNReal.toReal_div, ← frullani hxr ENNReal.toReal_nonneg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  have hτ' : (0 : ℝ) < τ := hτ
  have h1 : Real.exp (-τ * b.toReal) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hτ'.le (ENNReal.toReal_nonneg (a := b)); linarith)
  simp only [fru]
  rw [ee_of_ne_top τ hx', ee_of_ne_top τ hb, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_div_of_pos hτ']

/-- `E log (1 + b / x)` for independent `x ~ α`, `b ~ β`. -/
noncomputable def Kf (α β : Measure ℝ≥0∞) : ℝ≥0∞ := ∫⁻ b, ∫⁻ x, elog (b / x) ∂α ∂β

/-- The Laplace form of the logarithmic pairing. -/
theorem Kf_laplace (α β : Measure ℝ≥0∞) [SFinite α] [IsProbabilityMeasure β]
    (hα : α {0} = 0) (hβ : β {∞} = 0) :
    Kf α β = ∫⁻ τ in Ioi (0 : ℝ), Lap α τ * (1 - Lap β τ) / ENNReal.ofReal τ := by
  have hα' : ∀ᵐ x ∂α, x ≠ 0 := by
    rw [ae_iff]; simpa using hα
  have hβ' : ∀ᵐ b ∂β, b ≠ ∞ := by
    rw [ae_iff]; simpa using hβ
  have m1 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ ↦ fru p.2.2 p.2.1 p.1 := measurable_fru
  have step1 : Kf α β = ∫⁻ b, ∫⁻ x, (∫⁻ τ in Ioi (0 : ℝ), fru τ x b) ∂α ∂β := by
    refine lintegral_congr_ae ?_
    filter_upwards [hβ'] with b hb
    refine lintegral_congr_ae ?_
    filter_upwards [hα'] with x hx
    exact (frullani_enn hx hb).symm
  have step2 : ∀ b, ∫⁻ x, (∫⁻ τ in Ioi (0 : ℝ), fru τ x b) ∂α
      = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ x, fru τ x b ∂α := fun b ↦ by
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    exact m1.comp (measurable_const.prodMk measurable_id)
  have m2 : Measurable fun p : ℝ≥0∞ × ℝ ↦ ∫⁻ x, fru p.2 x p.1 ∂α := by
    have : Measurable fun q : (ℝ≥0∞ × ℝ) × ℝ≥0∞ ↦ fru q.1.2 q.2 q.1.1 :=
      m1.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact this.lintegral_prod_right'
  have step3 : ∫⁻ b, (∫⁻ τ in Ioi (0 : ℝ), ∫⁻ x, fru τ x b ∂α) ∂β
      = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ b, ∫⁻ x, fru τ x b ∂α ∂β :=
    lintegral_lintegral_swap m2.aemeasurable
  rw [step1]
  simp_rw [step2]
  rw [step3]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  have hτ' : (0 : ℝ) ≤ τ := (show (0 : ℝ) < τ from hτ).le
  have e1 : ∀ b, ∫⁻ x, fru τ x b ∂α = Lap α τ * ((1 - ee τ b) / ENNReal.ofReal τ) := fun b ↦ by
    simp only [fru, mul_div_assoc]
    rw [lintegral_mul_const _ (measurable_ee_right τ), Lap]
  simp_rw [e1]
  have e2 : ∫⁻ b, Lap α τ * ((1 - ee τ b) / ENNReal.ofReal τ) ∂β
      = Lap α τ * ∫⁻ b, (1 - ee τ b) / ENNReal.ofReal τ ∂β :=
    lintegral_const_mul _ ((measurable_const.sub (measurable_ee_right τ)).div_const _)
  have e3 : ∫⁻ b, (1 - ee τ b) / ENNReal.ofReal τ ∂β
      = (∫⁻ b, (1 - ee τ b) ∂β) / ENNReal.ofReal τ := by
    simp_rw [div_eq_mul_inv]
    exact lintegral_mul_const _ (measurable_const.sub (measurable_ee_right τ))
  have e4 : ∫⁻ b, (1 - ee τ b) ∂β = 1 - Lap β τ := by
    rw [lintegral_sub (measurable_ee_right τ)
      (((Lap_le_one β hτ').trans_lt ENNReal.one_lt_top).ne)
      (Filter.Eventually.of_forall fun b ↦ ee_le_one hτ' b)]
    simp [Lap]
  rw [e2, e3, e4, mul_div_assoc]

/-- The pairing is at most the product of the mean of `b` and the mean of `1 / x`. -/
theorem Kf_le (α β : Measure ℝ≥0∞) :
    Kf α β ≤ (∫⁻ b, b ∂β) * ∫⁻ x, x⁻¹ ∂α := by
  calc Kf α β ≤ ∫⁻ b, ∫⁻ x, b * x⁻¹ ∂α ∂β :=
        lintegral_mono fun b ↦ lintegral_mono fun x ↦ (elog_le _).trans_eq (div_eq_mul_inv _ _)
    _ = (∫⁻ b, b ∂β) * ∫⁻ x, x⁻¹ ∂α := by
        have : ∀ b : ℝ≥0∞, ∫⁻ x, b * x⁻¹ ∂α = b * ∫⁻ x, x⁻¹ ∂α :=
          fun b ↦ lintegral_const_mul _ measurable_inv
        simp_rw [this]
        exact lintegral_mul_const _ measurable_id

end LatinAsymptotics
