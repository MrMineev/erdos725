import LatinAsymptotics.Tree.LargeL
import LatinAsymptotics.Tree.Cost

/-!
# The truncated cost is at most the finite-depth logarithmic pairing
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem psi_le_elog (x t : ℝ≥0∞) : ENNReal.ofReal (psi x t) ≤ elog (t / x) := by
  unfold psi
  rw [div_eq_mul_inv]
  set q := t * x⁻¹
  rcases eq_or_ne q ∞ with hq | hq
  · simp [hq]
  · rw [elog, if_neg hq, ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hq,
      Real.log_inv, neg_neg, ENNReal.toReal_one]

/-- The finite-depth pairing as an integral over the two laws of the unmatched ratios. -/
theorem Psi_depth {lam : ℝ} (h : 0 < lam) (j : ℕ) :
    Psi lam (nuD lam (j + 1)) (nuD lam j)
      = ∫⁻ u, ∫⁻ x, elog (iv lam u / x) ∂nuU lam (j + 1) ∂nuU lam (j + 1 + 1) := by
  obtain ⟨pU, -⟩ := nu_prob h.le (j + 1)
  have eU : Ulaw lam (nuD lam j) = nuU lam (j + 1) := by rw [Ulaw_eq, nuU_succ]
  have hm : Measurable fun u ↦ ∫⁻ x, elog (iv lam u / x) ∂nuU lam (j + 1) :=
    Measurable.lintegral_prod_right'
      (f := fun p : ℝ≥0∞ × ℝ≥0∞ ↦ elog (iv lam p.1 / p.2))
      (measurable_elog.comp (((measurable_iv lam).comp measurable_fst).div measurable_snd))
  rw [lintegral_nuU_succ lam (j + 1) hm, Psi, Kf, eU]
  refine lintegral_congr fun s ↦ ?_
  have : iv lam (ENNReal.ofReal lam / s) = s := iv_iv h s
  rw [this]

theorem cB_le {lam : ℝ} (h : 0 < lam) (j : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    cB lam (j + 1) B ≤ (Psi lam (nuD lam (j + 1)) (nuD lam j)).toReal := by
  obtain ⟨pU, -⟩ := nu_prob h.le (j + 1)
  obtain ⟨pU', -⟩ := nu_prob h.le (j + 1 + 1)
  set m : ℝ≥0∞ × ℝ≥0∞ → ℝ := fun p ↦ min B (psi p.1 (ENNReal.ofReal lam / p.2)) with hm
  have hmin : Measurable m := Measurable.min measurable_const (measurable_psi_div _)
  have hm0 : ∀ p, 0 ≤ m p := fun p ↦ le_min hB (psi_nonneg _ _)
  have hmo : Measurable fun p ↦ ENNReal.ofReal (m p) := ENNReal.measurable_ofReal.comp hmin
  have e1 : ∀ x, ∫ u, m (x, u) ∂nuU lam (j + 1 + 1)
      = (∫⁻ u, ENNReal.ofReal (m (x, u)) ∂nuU lam (j + 1 + 1)).toReal := fun x ↦
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u ↦ hm0 _)
      (hmin.comp measurable_prodMk_left).aestronglyMeasurable
  have hfin : ∀ x, ∫⁻ u, ENNReal.ofReal (m (x, u)) ∂nuU lam (j + 1 + 1) < ∞ := fun x ↦ by
    calc ∫⁻ u, ENNReal.ofReal (m (x, u)) ∂nuU lam (j + 1 + 1)
        ≤ ∫⁻ _, ENNReal.ofReal B ∂nuU lam (j + 1 + 1) :=
          lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ < ∞ := by simp
  have e2 : cB lam (j + 1) B
      = (∫⁻ x, ∫⁻ u, ENNReal.ofReal (m (x, u)) ∂nuU lam (j + 1 + 1) ∂nuU lam (j + 1)).toReal := by
    unfold cB
    rw [← integral_toReal (Measurable.lintegral_prod_right' hmo).aemeasurable
      (Eventually.of_forall hfin)]
    exact integral_congr_ae (Eventually.of_forall e1)
  rw [e2]
  have hP : Psi lam (nuD lam (j + 1)) (nuD lam j) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Psi_le h (nuD_good h (j + 1)) (nuD_good h j))
  refine ENNReal.toReal_mono hP ?_
  rw [Psi_depth h, lintegral_lintegral_swap hmo.aemeasurable]
  refine lintegral_mono fun u ↦ lintegral_mono fun x ↦ ?_
  exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (psi_le_elog _ _)

end LatinAsymptotics
