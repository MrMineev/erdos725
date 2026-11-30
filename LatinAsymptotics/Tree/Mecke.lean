import LatinAsymptotics.Tree.Compound

/-!
# The Mecke formula for compound Poisson sums

`E[σ f(σ)] = lam · E[ℓ f(σ + ℓ)]` for `σ ~ csum lam κ` and an independent `ℓ ~ κ`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

theorem sumI_mul_succ (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] (k : ℕ) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) :
    sumI κ (k + 1) (fun s ↦ s * f s)
      = ((k : ℝ≥0∞) + 1) * ∫⁻ l, sumI κ k (fun t ↦ l * f (t + l)) ∂κ := by
  have hF : Measurable fun y : Fin (k + 1) → ℝ≥0∞ ↦ f (∑ i, y i) :=
    hf.comp (measurable_finSum (k + 1))
  have h1 := lintegral_iid_sum κ (k := k) (L := id) measurable_id hF
    (fun σ y ↦ by simp only [Function.comp_apply]; rw [Equiv.sum_comp σ y])
  simp only [id] at h1
  unfold sumI
  rw [h1]
  have h2 := lintegral_iid_succ κ (k := k) (H := fun y ↦ y 0 * f (∑ i, y i))
    ((measurable_pi_apply 0).mul hF)
  rw [h2]
  congr 1
  refine lintegral_congr fun l ↦ lintegral_congr fun y ↦ ?_
  simp [Fin.sum_univ_succ, add_comm]

/-- The Mecke formula. -/
theorem mecke {lam : ℝ} (h : 0 ≤ lam) (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ]
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, s * f s ∂csum lam κ
      = ENNReal.ofReal lam * ∫⁻ l, ∫⁻ s, l * f (s + l) ∂csum lam κ ∂κ := by
  have hm : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1 * f (p.2 + p.1) :=
    measurable_fst.mul (hf.comp (measurable_snd.add measurable_fst))
  have hl : ∀ l : ℝ≥0∞, Measurable fun s ↦ l * f (s + l) := fun l ↦
    (hf.comp (measurable_id.add measurable_const)).const_mul l
  have e1 : ∀ l, ∫⁻ s, l * f (s + l) ∂csum lam κ
      = ∑' k, poWe lam k * sumI κ k fun t ↦ l * f (t + l) := fun l ↦ lintegral_csum lam κ (hl l)
  simp_rw [e1]
  have e2 : ∫⁻ l, ∑' k, poWe lam k * sumI κ k (fun t ↦ l * f (t + l)) ∂κ
      = ∑' k, ∫⁻ l, poWe lam k * sumI κ k (fun t ↦ l * f (t + l)) ∂κ :=
    lintegral_tsum fun k ↦ ((measurable_sumI κ k hm).const_mul _).aemeasurable
  have z : sumI κ 0 (fun s ↦ s * f s) = 0 := by simp [sumI_zero]
  have e3 : ∫⁻ s, s * f s ∂csum lam κ = ∑' k, poWe lam k * sumI κ k fun s ↦ s * f s :=
    lintegral_csum lam κ (f := fun s ↦ s * f s) (measurable_id.mul hf)
  rw [e2, e3, tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  rw [z, mul_zero, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [sumI_mul_succ κ k hf, ← poWe_succ h k, lintegral_const_mul _ (measurable_sumI κ k hm)]
  have hk : ((k : ℝ≥0∞) + 1)⁻¹ * ((k : ℝ≥0∞) + 1) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc poWe lam k * (ENNReal.ofReal lam * ((k : ℝ≥0∞) + 1)⁻¹)
        * (((k : ℝ≥0∞) + 1) * ∫⁻ l, sumI κ k (fun t ↦ l * f (t + l)) ∂κ)
      = ENNReal.ofReal lam * (poWe lam k * ∫⁻ l, sumI κ k (fun t ↦ l * f (t + l)) ∂κ)
        * (((k : ℝ≥0∞) + 1)⁻¹ * ((k : ℝ≥0∞) + 1)) := by ring
    _ = _ := by rw [hk, mul_one]

/-- The mean of a compound Poisson sum. -/
theorem lintegral_csum_id {lam : ℝ} (h : 0 ≤ lam) (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] :
    ∫⁻ s, s ∂csum lam κ = ENNReal.ofReal lam * ∫⁻ l, l ∂κ := by
  have := mecke h κ (f := fun _ ↦ 1) measurable_const
  have hp := csum_prob h κ
  simpa using this

end LatinAsymptotics
