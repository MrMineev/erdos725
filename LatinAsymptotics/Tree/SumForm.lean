import LatinAsymptotics.Tree.Compound
import LatinAsymptotics.Tree.ParentMap
import LatinAsymptotics.Tree.ParentZ

/-!
# Parents whose mark depends on the children through a sum

Integrals against the laws of such parents are integrals against compound Poisson sums.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

variable {E E' Z : Type*} [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace Z]

theorem measure_ext_lintegral {μ ν : Measure E}
    (h : ∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν) : μ = ν := by
  refine Measure.ext fun s hs ↦ ?_
  have := h (s.indicator 1) (measurable_one.indicator hs)
  rwa [lintegral_indicator_one hs, lintegral_indicator_one hs] at this

theorem sumI_map (κ : Measure E) [IsProbabilityMeasure κ] {ψ : E → ℝ≥0∞} (hψ : Measurable ψ)
    (k : ℕ) {F : ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    sumI (κ.map ψ) k F = ∫⁻ y, F (∑ i, ψ (y i)) ∂iid κ k := by
  have hpi : Measurable fun y : Fin k → E ↦ fun i ↦ ψ (y i) :=
    measurable_pi_lambda _ fun i ↦ hψ.comp (measurable_pi_apply i)
  have hH : Measurable fun y : Fin k → ℝ≥0∞ ↦ F (∑ i, y i) := hF.comp (measurable_finSum k)
  rw [sumI, iid_map κ hψ, lintegral_map hH hpi]

/-- U-parents with extra randomness, through the sum of `ψ` over the children. -/
theorem lintegral_parentUZ_sum (lam : ℝ) (κD : Measure E) [IsProbabilityMeasure κD]
    (ζ : Measure Z) [SFinite ζ] {g : ∀ k, (Fin k → E) → Z → E'} (hg : MeasZ g)
    {f : E' → ℝ≥0∞} (hf : Measurable f) {ψ : E → ℝ≥0∞} (hψ : Measurable ψ)
    {F : ℝ≥0∞ × Z → ℝ≥0∞} (hF : Measurable F)
    (hfg : ∀ k y z, f (g k y z) = F (∑ i, ψ (y i), z)) :
    ∫⁻ x, f x ∂parentUZ lam κD ζ g = ∫⁻ s, ∫⁻ z, F (s, z) ∂ζ ∂csum lam (κD.map ψ) := by
  have hF' : Measurable fun s ↦ ∫⁻ z, F (s, z) ∂ζ := hF.lintegral_prod_right'
  rw [lintegral_parentUZ lam κD ζ hg hf, lintegral_csum lam _ hF']
  refine tsum_congr fun k ↦ ?_
  rw [sumI_map κD hψ k hF']
  simp_rw [hfg]

/-- D-parents with extra randomness, through the sum of `ψ` over the D-children. -/
theorem lintegral_parentDZ_sum (lam : ℝ) (κU κD : Measure E) [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] (ζ : Measure Z) [SFinite ζ] {g : ∀ k, (Fin k → E) → Z → E'}
    (hg : MeasZ g) {f : E' → ℝ≥0∞} (hf : Measurable f) {ψ : E → ℝ≥0∞} (hψ : Measurable ψ)
    {H : E × ℝ≥0∞ × Z → ℝ≥0∞} (hH : Measurable H)
    (hfg : ∀ k x y z, f (g (k + 1) (Fin.cons x y) z) = H (x, ∑ i, ψ (y i), z)) :
    ∫⁻ x, f x ∂parentDZ lam κU κD ζ g
      = ∫⁻ x, ∫⁻ s, ∫⁻ z, H (x, s, z) ∂ζ ∂csum lam (κD.map ψ) ∂κU := by
  have hH2 : Measurable fun p : E × ℝ≥0∞ ↦ ∫⁻ z, H (p.1, p.2, z) ∂ζ := by
    have : Measurable fun q : (E × ℝ≥0∞) × Z ↦ H (q.1.1, q.1.2, q.2) :=
      hH.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact this.lintegral_prod_right'
  have hx : ∀ x, Measurable fun s ↦ ∫⁻ z, H (x, s, z) ∂ζ := fun x ↦
    hH2.comp measurable_prodMk_left
  have hk : ∀ k, Measurable fun x ↦
      poWe lam k * sumI (κD.map ψ) k fun s ↦ ∫⁻ z, H (x, s, z) ∂ζ := fun k ↦
    (measurable_sumI _ k (f := fun x s ↦ ∫⁻ z, H (x, s, z) ∂ζ) hH2).const_mul _
  rw [lintegral_parentDZ lam κU κD ζ hg hf]
  simp_rw [fun x ↦ lintegral_csum lam (κD.map ψ) (hx x)]
  rw [lintegral_tsum fun k ↦ (hk k).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_const_mul _ (measurable_sumI _ k (f := fun x s ↦ ∫⁻ z, H (x, s, z) ∂ζ) hH2)]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [sumI_map κD hψ k (hx x)]
  simp_rw [hfg]

theorem lintegral_nuU_succ (lam : ℝ) (j : ℕ) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂nuU lam (j + 1) = ∫⁻ s, f (ENNReal.ofReal lam / s) ∂csum lam (nuD lam j) := by
  have hF : Measurable fun s : ℝ≥0∞ ↦ f (ENNReal.ofReal lam / s) :=
    hf.comp (measurable_const.div measurable_id)
  rw [nuU_succ, lintegral_parentU lam _ (measurable_ellMap lam) hf, lintegral_csum lam _ hF]
  rfl

theorem lintegral_nuD_succ {lam : ℝ} (h : 0 ≤ lam) (j : ℕ) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂nuD lam (j + 1)
      = ∫⁻ x, ∫⁻ s, f (ENNReal.ofReal lam / (x + s)) ∂csum lam (nuD lam j) ∂nuU lam j := by
  obtain ⟨h1, h2⟩ := nu_prob h j
  have hF : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (ENNReal.ofReal lam / (p.1 + p.2)) :=
    hf.comp (measurable_const.div (measurable_fst.add measurable_snd))
  have hx : ∀ x : ℝ≥0∞, Measurable fun s : ℝ≥0∞ ↦ f (ENNReal.ofReal lam / (x + s)) := fun x ↦
    hF.comp measurable_prodMk_left
  have hk : ∀ k, Measurable fun x ↦
      poWe lam k * sumI (nuD lam j) k fun s ↦ f (ENNReal.ofReal lam / (x + s)) := fun k ↦
    (measurable_sumI _ k (f := fun x s ↦ f (ENNReal.ofReal lam / (x + s))) hF).const_mul _
  rw [nuD_succ, lintegral_parentD lam _ _ (measurable_ellMap lam) hf]
  simp_rw [fun x ↦ lintegral_csum lam (nuD lam j) (hx x)]
  rw [lintegral_tsum fun k ↦ (hk k).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_const_mul _
    (measurable_sumI _ k (f := fun x s ↦ f (ENNReal.ofReal lam / (x + s))) hF)]
  congr 1
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  simp [ellMap, Fin.sum_univ_succ]

end LatinAsymptotics
