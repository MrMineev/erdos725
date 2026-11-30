import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Frullani's integral

`∫_0^∞ e^{-τx} (1 - e^{-τb}) dτ/τ = log (1 + b/x)` for `x > 0`, `b ≥ 0`, as a lower integral.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

theorem lintegral_exp_Ioi {s : ℝ} (hs : 0 < s) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * τ)) = ENNReal.ofReal s⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_mul_Ioi (by linarith) 0]
  congr 1
  simp [neg_div_neg_eq]

theorem lintegral_exp_Ioc {τ : ℝ} (hτ : 0 < τ) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ s in Ioc x (x + b), ENNReal.ofReal (Real.exp (-s * τ))
      = ENNReal.ofReal (Real.exp (-τ * x) * (1 - Real.exp (-τ * b)) / τ) := by
  have hc : Continuous fun s : ℝ ↦ Real.exp (-s * τ) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  have hd : ∀ s ∈ uIcc x (x + b),
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-s * τ) / τ) (Real.exp (-s * τ)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s * τ) (-τ) s := by
      simpa using ((hasDerivAt_id s).neg).mul_const τ
    have := (h1.exp.neg).div_const τ
    have hτ' : τ ≠ 0 := hτ.ne'
    exact this.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have : Real.exp (-(x + b) * τ) = Real.exp (-τ * x) * Real.exp (-τ * b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this, show -x * τ = -τ * x by ring]
  field_simp
  ring

/-- Frullani's integral. -/
theorem frullani {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ * x) * (1 - Real.exp (-τ * b)) / τ)
      = ENNReal.ofReal (Real.log (1 + b / x)) := by
  have hm : Measurable (Function.uncurry fun (τ s : ℝ) ↦ ENNReal.ofReal (Real.exp (-s * τ))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ * x) * (1 - Real.exp (-τ * b)) / τ)
      = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ s in Ioc x (x + b), ENNReal.ofReal (Real.exp (-s * τ)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ (lintegral_exp_Ioc hτ x hb).symm
    _ = ∫⁻ s in Ioc x (x + b), ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-s * τ)) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ s in Ioc x (x + b), ENNReal.ofReal s⁻¹ :=
        setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ lintegral_exp_Ioi (hx.trans hs.1)
    _ = ENNReal.ofReal (Real.log (1 + b / x)) := by
        have hi : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume x (x + b) :=
          intervalIntegral.intervalIntegrable_inv
            (fun s hs ↦ by
              rw [uIcc_of_le (by linarith)] at hs
              exact (hx.trans_le hs.1).ne') continuousOn_id
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 hi)
          ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs ↦
            inv_nonneg.2 (hx.trans hs.1).le)),
          ← intervalIntegral.integral_of_le (by linarith),
          integral_inv_of_pos hx (by linarith)]
        congr 2
        field_simp

end LatinAsymptotics
