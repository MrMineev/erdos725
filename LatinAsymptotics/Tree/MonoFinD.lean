import LatinAsymptotics.Tree.MonoFinC
import LatinAsymptotics.Tree.LamPair
import LatinAsymptotics.Tree.BetheF

/-!
# The finite-depth monotonicity inequality for the likelihood-ratio laws
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

section generic
variable {E : Type*} [MeasurableSpace E]

theorem pair_map1 (κU : Measure E) [SFinite κU] (β : Measure ℝ≥0∞) [SFinite β] {φ : E → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ z, ∫⁻ t, elog (t / φ z) ∂β ∂κU = Kf (κU.map φ) β := by
  have hg : Measurable fun a : ℝ≥0∞ ↦ ∫⁻ t, elog (t / a) ∂β :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ≥0∞ × ℝ≥0∞ ↦ elog (p.2 / p.1)) (by fun_prop)
  have : SFinite (κU.map φ) := inferInstance
  rw [Kf, ← lintegral_map hg hφ, lintegral_lintegral_swap]
  exact (by fun_prop : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ elog (p.2 / p.1)).aemeasurable

theorem pair_map2 (κU κD : Measure E) [SFinite κD] (β : Measure ℝ≥0∞) [SFinite β]
    {φ : E → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, ∫⁻ m, ∫⁻ t, elog (φ m / (φ z + t)) ∂β ∂κD ∂κU
      = ∫⁻ a, ∫⁻ l, ∫⁻ t, elog (l / (a + t)) ∂β ∂κD.map φ ∂κU.map φ := by
  have h3 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ elog (p.1.2 / (p.1.1 + p.2)) := by
    fun_prop
  have h2 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ ∫⁻ t, elog (p.2 / (p.1 + t)) ∂β :=
    h3.lintegral_prod_right'
  have : SFinite (κD.map φ) := inferInstance
  have h1 : Measurable fun a : ℝ≥0∞ ↦ ∫⁻ l, ∫⁻ t, elog (l / (a + t)) ∂β ∂κD.map φ :=
    h2.lintegral_prod_right'
  rw [lintegral_map h1 hφ]
  refine lintegral_congr fun z ↦ ?_
  exact (lintegral_map (f := fun l ↦ ∫⁻ t, elog (l / (φ z + t)) ∂β)
    (h2.comp measurable_prodMk_left) hφ).symm

end generic

/-- The `A`-term at finite depth as an integral over a parent and its family. -/
theorem Q_nu {lam : ℝ} (h : 0 < lam) (j : ℕ) :
    ∫⁻ a, ∫⁻ l, ∫⁻ t, elog (l / (a + t)) ∂csum lam (nuD lam j) ∂nuD lam j ∂nuU lam j
      = Kf (Jlaw lam (nuD lam (j + 1))) (nuD lam j) := by
  obtain ⟨h1, h2⟩ := nu_prob h.le j
  have := csum_prob h.le (nuD lam j)
  have h3 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ elog (p.1.2 / (p.1.1 + p.2)) := by
    fun_prop
  rw [Jlaw, Kf_map_iv h, lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun l ↦ ?_
  rw [lintegral_nuD_succ h.le j (f := fun x ↦ elog (l * x / ENNReal.ofReal lam)) (by fun_prop)]
  refine lintegral_congr fun a ↦ lintegral_congr fun t ↦ ?_
  have := div_iv h l (iv lam (a + t))
  rw [iv_iv h] at this
  rw [this]; rfl

/-- The finite-depth monotonicity inequality. -/
theorem score_nu {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) (j : ℕ) :
    Kf (nuU lam j) (csum lam (nuD lam j))
        + ENNReal.ofReal (lam + mu)
          * Kf (Jlaw (lam + mu) (nuD (lam + mu) (j + 1))) (nuD (lam + mu) j)
      ≤ Kf (nuU (lam + mu) j) (csum (lam + mu) (nuD (lam + mu) j))
        + ENNReal.ofReal lam * Kf (Jlaw lam (nuD lam (j + 1))) (nuD lam j) := by
  have h' : 0 < lam + mu := by linarith
  obtain ⟨p1, p2⟩ := q_prob h.le hm j
  obtain ⟨f1, f2⟩ := q_fst h.le hm j
  obtain ⟨s1, s2⟩ := q_snd h.le hm j
  obtain ⟨n1, n2⟩ := nu_prob h.le j
  obtain ⟨n1', n2'⟩ := nu_prob h'.le j
  have := csum_prob h.le (nuD lam j)
  have := csum_prob h'.le (nuD (lam + mu) j)
  have hU : ∀ᵐ z ∂qU lam mu j, z.2 ≠ 0 := by
    have h0 : ∀ᵐ x ∂nuU (lam + mu) j, x ≠ 0 := by
      rw [ae_iff]; simpa using (nu_consistent h' j).pos measurable_id
    rw [← s1] at h0
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_singleton (0 : ℝ≥0∞)).compl).1 h0
  have hD : ∀ᵐ x ∂qD lam mu j, x.2 ≠ ∞ := by
    have h0 : ∀ᵐ x ∂nuD (lam + mu) j, x ≠ ∞ := (nu_consistent h' j).fin
    rw [← s2] at h0
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_singleton (∞ : ℝ≥0∞)).compl).1 h0
  have H := score_marg (q_consistent h hm j) hU hD h.le hm
  rw [f2, s2] at H
  rw [pair_map1 _ _ measurable_fst, pair_map1 _ _ measurable_snd,
    pair_map2 _ _ _ measurable_fst, pair_map2 _ _ _ measurable_snd, f1, f2, s1, s2,
    Q_nu h j, Q_nu h' j] at H
  exact H

end LatinAsymptotics
