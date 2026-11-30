import LatinAsymptotics.Tree.Pair

/-!
# The posterior probability of being matched to the parent

For a consistent pair `(κU, κD)` with likelihood ratio `L`, the function `M = L / (1 + L)` is
the posterior probability of the type U under the mixture `κU + κD`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {E : Type*} [MeasurableSpace E]

/-- `x / (1 + x)`, with value `1` at `∞`. -/
noncomputable def Mfun (x : ℝ≥0∞) : ℝ≥0∞ := 1 - (1 + x)⁻¹

theorem measurable_Mfun : Measurable Mfun := by
  have h0 : Measurable fun x : ℝ≥0∞ ↦ 1 + x := measurable_id.const_add 1
  have h1 : Measurable fun x : ℝ≥0∞ ↦ (1 + x)⁻¹ := h0.inv
  exact Measurable.sub measurable_const h1

theorem Mfun_top : Mfun ∞ = 1 := by simp [Mfun]

theorem Mfun_le_one (x : ℝ≥0∞) : Mfun x ≤ 1 := tsub_le_self

theorem Mfun_mul {x : ℝ≥0∞} (hx : x ≠ ∞) : x * Mfun x + Mfun x = x := by
  have h1 : (1 + x) ≠ 0 := by simp
  have h2 : (1 + x) ≠ ∞ := by simp [hx]
  have : x * Mfun x + Mfun x = (1 + x) * Mfun x := by ring
  rw [this, Mfun, ENNReal.mul_sub (fun _ _ ↦ h2), mul_one, ENNReal.mul_inv_cancel h1 h2]
  exact ENNReal.add_sub_cancel_left ENNReal.one_ne_top

theorem Consistent.lintegral {κU κD : Measure E} {L : E → ℝ≥0∞} (h : Consistent κU κD L)
    (hL : Measurable L) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂κU = ∫⁻ x, L x * f x ∂κD + ∫⁻ x in {x | L x = ∞}, f x ∂κU := by
  have hs : MeasurableSet {x | L x = ∞} := hL (measurableSet_singleton ∞)
  have h1 := lintegral_withDensity_eq_lintegral_mul κD hL hf
  simp only [Pi.mul_apply] at h1
  rw [← h1, ← h.eq, add_comm]
  exact (lintegral_add_compl f hs).symm

/-- `M ∘ L` is the posterior probability of the type U. -/
theorem Consistent.bayes {κU κD : Measure E} {L : E → ℝ≥0∞} (h : Consistent κU κD L)
    (hL : Measurable L) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, Mfun (L x) * f x ∂κU + ∫⁻ x, Mfun (L x) * f x ∂κD = ∫⁻ x, f x ∂κU := by
  have hM : Measurable fun x ↦ Mfun (L x) * f x := (measurable_Mfun.comp hL).mul hf
  have hs : MeasurableSet {x | L x = ∞} := hL (measurableSet_singleton ∞)
  have hLM : Measurable fun x ↦ L x * (Mfun (L x) * f x) := hL.mul hM
  rw [h.lintegral hL hM, h.lintegral hL hf, add_right_comm, ← lintegral_add_left hLM]
  congr 1
  · refine lintegral_congr_ae ?_
    filter_upwards [h.fin] with x hx
    rw [← mul_assoc, ← add_mul, Mfun_mul hx]
  · refine setLIntegral_congr_fun hs fun x hx ↦ ?_
    have hx' : L x = ∞ := hx
    simp [hx', Mfun_top]

end LatinAsymptotics
