import LatinAsymptotics.Tree.MonoFinD
import LatinAsymptotics.Tree.KfLim

/-!
# Monotonicity in the rate of the Bethe functional at the fixed point
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem nuD_good {lam : ℝ} (h : 0 < lam) (j : ℕ) : GoodLaw (nuD lam j) := by
  obtain ⟨hU, hD⟩ := nu_prob h.le j
  refine ⟨hD, ?_⟩
  have e := (nu_consistent h j).eq
  have : ∫⁻ y, y ∂nuD lam j = (nuD lam j).withDensity id Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ]; simp
  rw [this, ← e, Measure.restrict_apply MeasurableSet.univ]
  exact prob_le_one

theorem continuous_iv {lam : ℝ} : Continuous (iv lam) := by
  unfold iv
  simp_rw [div_eq_mul_inv]
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp continuous_inv

theorem psi_tendsto {lam : ℝ} (h : 0 < lam) :
    Tendsto (fun j ↦ (Psi lam (nuD lam (j + 1)) (nuD lam j)).toReal) atTop
      (𝓝 (Psi lam (nuDLim lam) (nuDLim lam)).toReal) := by
  have g := nuD_good h
  have gl := nuDLim_good h
  simp_rw [← fun j ↦ (Psi_real h (g (j + 1)) (g j)).2]
  rw [← (Psi_real h gl gl).2]
  have : ∀ j, IsProbabilityMeasure (nuD lam j) := fun j ↦ (g j).prob
  have : ∀ j, IsProbabilityMeasure (Ulaw lam (nuD lam j)) := fun j ↦ Ulaw_prob h.le _
  have : ∀ j, IsProbabilityMeasure (csum lam (nuD lam (j + 1))) := fun j ↦ csum_prob h.le _
  have := gl.prob
  have eU : ∀ j, Ulaw lam (nuD lam j) = nuU lam (j + 1) := fun j ↦ by rw [Ulaw_eq, nuU_succ]
  refine kf_tendsto (Ma := 1) (Mb := lam) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_) zero_le_one h.le
    (fun j ↦ ?_) (fun j ↦ ?_)
  · simp_rw [eU, ← nuULim_eq h]
    exact lap_tendsto (wTendsto_nuU h).succ hτ
  · simp_rw [lap_csum h.le _ hτ.le]
    exact (Real.continuous_exp.tendsto _).comp
      (((lap_tendsto (wTendsto_nuD h).succ hτ).const_sub 1).const_mul (-lam))
  · rw [Ulaw, lintegral_inv_map_iv h, lintegral_csum_id h.le, mul_comm,
      ENNReal.mul_div_cancel_right (by simpa using h) ENNReal.ofReal_ne_top, ENNReal.ofReal_one]
    exact (g j).mean
  · rw [lintegral_csum_id h.le]
    calc ENNReal.ofReal lam * ∫⁻ l, l ∂nuD lam (j + 1) ≤ ENNReal.ofReal lam * 1 := by
          gcongr; exact (g (j + 1)).mean
      _ = ENNReal.ofReal lam := mul_one _

theorem bf_tendsto {lam : ℝ} (h : 0 < lam) :
    Tendsto (fun j ↦ (Bf lam (nuD lam (j + 1)) (nuD lam (j + 2))).toReal) atTop
      (𝓝 (Bf lam (nuDLim lam) (nuDLim lam)).toReal) := by
  have g := nuD_good h
  have gl := nuDLim_good h
  simp_rw [← fun j ↦ (Bf_real h (g (j + 1)) (g (j + 2))).2]
  rw [← (Bf_real h gl gl).2]
  have : ∀ j, IsProbabilityMeasure (nuD lam j) := fun j ↦ (g j).prob
  have : ∀ j, IsProbabilityMeasure (Jlaw lam (nuD lam (j + 2))) := fun j ↦ Jlaw_prob lam _
  have := gl.prob
  refine kf_tendsto (Ma := lam⁻¹) (Mb := 1) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
    (inv_nonneg.2 h.le) zero_le_one (fun j ↦ ?_) (fun j ↦ ?_)
  · exact lap_tendsto (((wTendsto_nuD h).succ.succ).map continuous_iv) hτ
  · exact lap_tendsto (wTendsto_nuD h).succ hτ
  · rw [Jlaw, lintegral_inv_map_iv h, ENNReal.ofReal_inv_of_pos h, div_eq_mul_inv]
    calc (∫⁻ y, y ∂nuD lam (j + 2)) * (ENNReal.ofReal lam)⁻¹ ≤ 1 * (ENNReal.ofReal lam)⁻¹ := by
          gcongr; exact (g (j + 2)).mean
      _ = _ := one_mul _
  · rw [ENNReal.ofReal_one]; exact (g (j + 1)).mean

/-- **Monotonicity**: `c_*(lam) - lam A(lam)` is non-decreasing in `lam`. -/
theorem Fr_mono {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) :
    Fr lam (nuDLim lam) ≤ Fr (lam + mu) (nuDLim (lam + mu)) := by
  have h' : 0 < lam + mu := by linarith
  have g := nuD_good h
  have g' := nuD_good h'
  have fin : ∀ {L : ℝ} (hL : 0 < L) (j : ℕ),
      Psi L (nuD L (j + 1)) (nuD L j) ≠ ∞ ∧ Bf L (nuD L (j + 1)) (nuD L (j + 2)) ≠ ∞ :=
    fun hL j ↦ ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (Psi_le hL (nuD_good hL _) (nuD_good hL _)),
      ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (by simpa using hL))
        (Bf_le hL (nuD_good hL _) (nuD_good hL _))⟩
  have key : ∀ j, (Psi lam (nuD lam (j + 1)) (nuD lam j)).toReal
        + (lam + mu) * (Bf (lam + mu) (nuD (lam + mu) (j + 1)) (nuD (lam + mu) (j + 2))).toReal
      ≤ (Psi (lam + mu) (nuD (lam + mu) (j + 1)) (nuD (lam + mu) j)).toReal
        + lam * (Bf lam (nuD lam (j + 1)) (nuD lam (j + 2))).toReal := fun j ↦ by
    have H := score_nu h hm (j + 1)
    have e1 : ∀ L : ℝ, Kf (nuU L (j + 1)) (csum L (nuD L (j + 1)))
        = Psi L (nuD L (j + 1)) (nuD L j) := fun L ↦ by rw [Psi, Ulaw_eq, nuU_succ]
    have e2 : ∀ L : ℝ, Kf (Jlaw L (nuD L (j + 1 + 1))) (nuD L (j + 1))
        = Bf L (nuD L (j + 1)) (nuD L (j + 2)) := fun L ↦ rfl
    rw [e1, e1, e2, e2] at H
    obtain ⟨a1, b1⟩ := fin h j
    obtain ⟨a2, b2⟩ := fin h' j
    have H' := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨a2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top b1⟩) H
    rwa [ENNReal.toReal_add a1 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top b2),
      ENNReal.toReal_add a2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top b1),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h'.le,
      ENNReal.toReal_ofReal h.le] at H'
  have lim := le_of_tendsto_of_tendsto'
    ((psi_tendsto h).add ((bf_tendsto h').const_mul (lam + mu)))
    ((psi_tendsto h').add ((bf_tendsto h).const_mul lam)) key
  unfold Fr
  linarith

end LatinAsymptotics
