import LatinAsymptotics.Tree.DepthLim
import LatinAsymptotics.Tree.MeasLam

/-!
# The finite-depth pairing is measurable in the rate, and its integral converges
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

/-- The finite-depth pairing. -/
noncomputable def Pd (j : ℕ) (lam : ℝ) : ℝ := (Psi lam (nuD lam (j + 1)) (nuD lam j)).toReal

theorem measurable_Qd (j : ℕ) : Measurable fun a : ℝ ↦
    ∫⁻ u, ∫⁻ x, elog (iv |a| u / x) ∂nuU |a| (j + 1) ∂nuU |a| (j + 1 + 1) := by
  have : ∀ p : ℝ × ℝ≥0∞, IsProbabilityMeasure (nuU |p.1| (j + 1)) := fun p ↦
    (nu_prob (abs_nonneg p.1) (j + 1)).1
  have hG : Measurable fun q : (ℝ × ℝ≥0∞) × ℝ≥0∞ ↦ elog (iv |q.1.1| q.1.2 / q.2) := by
    unfold iv
    exact measurable_elog.comp (((ENNReal.measurable_ofReal.comp
      (measurable_fst.comp measurable_fst).abs).div (measurable_snd.comp measurable_fst)).div
      measurable_snd)
  have hF := measurable_lintegral_param (fun p : ℝ × ℝ≥0∞ ↦ nuU |p.1| (j + 1))
    ((measurable_nu (j + 1)).1.comp measurable_fst) hG
  exact measurable_lintegral_nuU (j + 1 + 1) hF

theorem measurableOn_Pd (j : ℕ) : Measurable ((Ioi (0 : ℝ)).indicator (Pd j)) := by
  have e : (Ioi (0 : ℝ)).indicator (Pd j) = (Ioi (0 : ℝ)).indicator fun a : ℝ ↦
      (∫⁻ u, ∫⁻ x, elog (iv |a| u / x) ∂nuU |a| (j + 1) ∂nuU |a| (j + 1 + 1)).toReal := by
    ext a
    by_cases ha : a ∈ Ioi (0 : ℝ)
    · have ha' : (0 : ℝ) < a := ha
      simp only [indicator_of_mem ha, Pd, abs_of_pos ha', Psi_depth ha']
    · simp [indicator_of_notMem ha]
  rw [e]
  exact (measurable_Qd j).ennreal_toReal.indicator measurableSet_Ioi

theorem Pd_nonneg (j : ℕ) (lam : ℝ) : 0 ≤ Pd j lam := ENNReal.toReal_nonneg

theorem Pd_le {lam : ℝ} (h : 0 < lam) (j : ℕ) : Pd j lam ≤ lam :=
  ENNReal.toReal_le_of_le_ofReal h.le (Psi_le h (nuD_good h (j + 1)) (nuD_good h j))

theorem Pd_tendsto {lam : ℝ} (h : 0 < lam) : Tendsto (fun j ↦ Pd j lam) atTop (𝓝 (cs lam)) :=
  psi_tendsto h

/-- The integrals of the finite-depth pairings converge. -/
theorem Pd_integral {θ Λ : ℝ} (hθ : 0 < θ) (hθΛ : θ ≤ Λ) :
    IntervalIntegrable cs volume θ Λ ∧ (∀ j, IntervalIntegrable (Pd j) volume θ Λ) ∧
    Tendsto (fun j ↦ ∫ lam in θ..Λ, Pd j lam) atTop (𝓝 (∫ lam in θ..Λ, cs lam)) := by
  have hsub : Ioc θ Λ ⊆ Ioi 0 := fun x hx ↦ lt_trans hθ hx.1
  have hmeas : ∀ j, AEStronglyMeasurable (Pd j) (volume.restrict (Ioc θ Λ)) := fun j ↦ by
    have h1 : AEStronglyMeasurable ((Ioi (0 : ℝ)).indicator (Pd j)) (volume.restrict (Ioc θ Λ)) :=
      (measurableOn_Pd j).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact indicator_of_mem (hsub hx) _
  have hbd : ∀ j, ∀ᵐ x ∂volume.restrict (Ioc θ Λ), ‖Pd j x‖ ≤ Λ := fun j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Pd_nonneg j x)]
    exact (Pd_le (hsub hx) j).trans hx.2
  have hlim : ∀ᵐ x ∂volume.restrict (Ioc θ Λ), Tendsto (fun j ↦ Pd j x) atTop (𝓝 (cs x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact Pd_tendsto (hsub hx)
  have hconst : Integrable (fun _ : ℝ ↦ Λ) (volume.restrict (Ioc θ Λ)) := integrable_const _
  have hPi : ∀ j, Integrable (Pd j) (volume.restrict (Ioc θ Λ)) := fun j ↦
    hconst.mono' (hmeas j) (hbd j)
  have hcm : AEStronglyMeasurable cs (volume.restrict (Ioc θ Λ)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  have hcb : ∀ᵐ x ∂volume.restrict (Ioc θ Λ), ‖cs x‖ ≤ Λ := by
    filter_upwards [hlim, eventually_countable_forall.2 hbd] with x hx hb
    exact le_of_tendsto' (hx.norm) hb
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hθΛ).2 (hconst.mono' hcm hcb),
    fun j ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hθΛ).2 (hPi j), ?_⟩
  simp_rw [intervalIntegral.integral_of_le hθΛ]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ Λ) hmeas hconst hbd hlim

end LatinAsymptotics
