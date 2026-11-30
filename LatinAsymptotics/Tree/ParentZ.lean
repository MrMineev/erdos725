import LatinAsymptotics.Tree.Laws

/-!
# Parents with additional independent randomness

`parentUZ`, `parentDZ` are the laws of the mark of a parent whose mark depends on its children
and on an independent variable `z` with law `ζ`. The consistency of the parents holds as soon
as the likelihood ratio of the parent does not depend on `z`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {E E' Z : Type*} [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace Z]

/-- The law of the mark of a U-parent with independent extra randomness. -/
noncomputable def parentUZ (lam : ℝ) (κD : Measure E) (ζ : Measure Z)
    (g : ∀ k, (Fin k → E) → Z → E') : Measure E' :=
  Measure.sum fun k ↦ poWe lam k • ((iid κD k).prod ζ).map fun p ↦ g k p.1 p.2

/-- The law of the mark of a D-parent with independent extra randomness. -/
noncomputable def parentDZ (lam : ℝ) (κU κD : Measure E) (ζ : Measure Z)
    (g : ∀ k, (Fin k → E) → Z → E') : Measure E' :=
  Measure.sum fun k ↦ poWe lam k •
    ((κU.prod (iid κD k)).prod ζ).map fun q ↦ g (k + 1) (Fin.cons q.1.1 q.1.2) q.2

/-- Joint measurability of the mark map. -/
def MeasZ (g : ∀ k, (Fin k → E) → Z → E') : Prop :=
  ∀ k, Measurable fun p : (Fin k → E) × Z ↦ g k p.1 p.2

theorem MeasZ.cons {g : ∀ k, (Fin k → E) → Z → E'} (hg : MeasZ g) (k : ℕ) :
    Measurable fun q : (E × (Fin k → E)) × Z ↦ g (k + 1) (Fin.cons q.1.1 q.1.2) q.2 :=
  (hg (k + 1)).comp (((measurable_finCons k).comp measurable_fst).prodMk measurable_snd)

theorem lintegral_parentUZ (lam : ℝ) (κD : Measure E) [SigmaFinite κD] (ζ : Measure Z)
    [SFinite ζ] {g : ∀ k, (Fin k → E) → Z → E'} (hg : MeasZ g) {f : E' → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂parentUZ lam κD ζ g
      = ∑' k, poWe lam k * ∫⁻ y, ∫⁻ z, f (g k y z) ∂ζ ∂iid κD k := by
  rw [parentUZ, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  have hm : Measurable fun p : (Fin k → E) × Z ↦ f (g k p.1 p.2) := hf.comp (hg k)
  rw [lintegral_smul_measure, lintegral_map hf (hg k), smul_eq_mul, lintegral_prod _ hm.aemeasurable]

theorem lintegral_parentDZ (lam : ℝ) (κU κD : Measure E) [SFinite κU] [SigmaFinite κD]
    (ζ : Measure Z) [SFinite ζ] {g : ∀ k, (Fin k → E) → Z → E'} (hg : MeasZ g) {f : E' → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂parentDZ lam κU κD ζ g
      = ∑' k, poWe lam k *
        ∫⁻ x, ∫⁻ y, ∫⁻ z, f (g (k + 1) (Fin.cons x y) z) ∂ζ ∂iid κD k ∂κU := by
  rw [parentDZ, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  have hm : Measurable fun q : (E × (Fin k → E)) × Z ↦
      f (g (k + 1) (Fin.cons q.1.1 q.1.2) q.2) := hf.comp (hg.cons k)
  have hm2 : Measurable fun p : E × (Fin k → E) ↦
      ∫⁻ z, f (g (k + 1) (Fin.cons p.1 p.2) z) ∂ζ := hm.lintegral_prod_right'
  rw [lintegral_smul_measure, lintegral_map hf (hg.cons k), smul_eq_mul,
    lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm2.aemeasurable]

theorem parentUZ_prob {lam : ℝ} (h : 0 ≤ lam) (κD : Measure E) [IsProbabilityMeasure κD]
    (ζ : Measure Z) [IsProbabilityMeasure ζ] {g : ∀ k, (Fin k → E) → Z → E'} (hg : MeasZ g) :
    IsProbabilityMeasure (parentUZ lam κD ζ g) := by
  refine ⟨?_⟩
  have := lintegral_parentUZ lam κD ζ hg (f := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at this
  rw [this, poWe_tsum h]

theorem parentDZ_prob {lam : ℝ} (h : 0 ≤ lam) (κU κD : Measure E) [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] (ζ : Measure Z) [IsProbabilityMeasure ζ]
    {g : ∀ k, (Fin k → E) → Z → E'} (hg : MeasZ g) :
    IsProbabilityMeasure (parentDZ lam κU κD ζ g) := by
  refine ⟨?_⟩
  have := lintegral_parentDZ lam κU κD ζ hg (f := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at this
  rw [this, poWe_tsum h]

/-- The laws of the marks of the parents are consistent, when the likelihood ratio of the parent
does not depend on the extra randomness. -/
theorem Consistent.parentZ {κU κD : Measure E} [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] {L : E → ℝ≥0∞} (h : Consistent κU κD L) (hL : Measurable L)
    {lam : ℝ} (hlam : 0 < lam) (ζ : Measure Z) [IsProbabilityMeasure ζ]
    {g : ∀ k, (Fin k → E) → Z → E'} (hg : MeasZ g)
    (hs : ∀ k (σ : Equiv.Perm (Fin k)) y z, g k (y ∘ σ) z = g k y z) {L' : E' → ℝ≥0∞}
    (hL' : Measurable L') (hgL : ∀ k y z, L' (g k y z) = ENNReal.ofReal lam / ∑ i, L (y i)) :
    Consistent (parentUZ lam κD ζ g) (parentDZ lam κU κD ζ g) L' := by
  have hl0 : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
  have htop : ∀ k (y : Fin k → E) z, L' (g k y z) = ∞ ↔ ∑ i, L (y i) = 0 := fun k y z ↦ by
    rw [hgL, ENNReal.div_eq_top]
    simp [hl0]
  have hset : MeasurableSet {x | L' x ≠ ∞} := (hL' (measurableSet_singleton ∞)).compl
  refine ⟨?_, ?_⟩
  · have hm : MeasurableSet {x | L' x = ∞} := hL' (measurableSet_singleton ∞)
    rw [ae_iff]
    simp only [not_not]
    rw [← lintegral_indicator_one hm,
      lintegral_parentDZ lam κU κD ζ hg (measurable_one.indicator hm)]
    refine ENNReal.tsum_eq_zero.2 fun k ↦ mul_eq_zero_of_right _ ?_
    have hmm : Measurable fun q : (E × (Fin k → E)) × Z ↦
        ({x | L' x = ∞} : Set E').indicator (1 : E' → ℝ≥0∞)
          (g (k + 1) (Fin.cons q.1.1 q.1.2) q.2) :=
      (measurable_one.indicator hm).comp (hg.cons k)
    refine (lintegral_eq_zero_iff' ?_).2 ?_
    · exact (Measurable.lintegral_prod_right' (f := fun p : E × (Fin k → E) ↦
        ∫⁻ z, ({x | L' x = ∞} : Set E').indicator (1 : E' → ℝ≥0∞)
          (g (k + 1) (Fin.cons p.1 p.2) z) ∂ζ) hmm.lintegral_prod_right').aemeasurable
    · have h0 : ∀ᵐ z ∂κU, L z ≠ 0 := by
        rw [ae_iff]
        simpa using h.pos hL
      filter_upwards [h0] with x hx
      have : ∀ (y : Fin k → E) z, L' (g (k + 1) (Fin.cons x y) z) ≠ ∞ := fun y z ↦ by
        rw [Ne, htop]
        simp [Fin.sum_univ_succ, hx]
      simp [Set.indicator, this]
  · refine Measure.ext fun s hs' ↦ ?_
    rw [Measure.restrict_apply hs', withDensity_apply _ hs',
      ← lintegral_indicator hs', ← lintegral_indicator_one (hs'.inter hset),
      lintegral_parentUZ lam κD ζ hg (measurable_one.indicator (hs'.inter hset)),
      lintegral_parentDZ lam κU κD ζ hg (hL'.indicator hs')]
    have hF : ∀ k, Measurable fun y : Fin k → E ↦
        ∫⁻ z, s.indicator (1 : E' → ℝ≥0∞) (g k y z) ∂ζ := fun k ↦
      Measurable.lintegral_prod_right' (f := fun p : (Fin k → E) × Z ↦
        s.indicator (1 : E' → ℝ≥0∞) (g k p.1 p.2)) ((measurable_one.indicator hs').comp (hg k))
    have key := nishimori_core κU κD hL h.fin h.eq hlam.le
      (fun k y ↦ ∫⁻ z, s.indicator 1 (g k y z) ∂ζ) hF (fun k σ y ↦ by simp only [hs])
    have e1 : ∀ k, ∫⁻ y, ∫⁻ z, (s ∩ {x | L' x ≠ ∞}).indicator 1 (g k y z) ∂ζ ∂iid κD k
        = ∫⁻ y, (∫⁻ z, s.indicator 1 (g k y z) ∂ζ) * (if ∑ i, L (y i) = 0 then 0 else 1)
          ∂iid κD k :=
      fun k ↦ lintegral_congr fun y ↦ by
        by_cases h0 : ∑ i, L (y i) = 0
        · simp [Set.indicator, h0, htop]
        · have : ∀ z, g k y z ∈ s ∩ {x | L' x ≠ ∞} ↔ g k y z ∈ s := fun z ↦ by
            simp [htop, h0]
          simp only [Set.indicator, h0, if_false, mul_one]
          refine lintegral_congr fun z ↦ ?_
          by_cases hz : g k y z ∈ s
          · rw [if_pos hz, if_pos ((this z).2 hz)]
          · rw [if_neg hz, if_neg fun hh ↦ hz ((this z).1 hh)]
    have e2 : ∀ k, ∫⁻ x, ∫⁻ y, ∫⁻ z, s.indicator L' (g (k + 1) (Fin.cons x y) z) ∂ζ
          ∂iid κD k ∂κU
        = ∫⁻ x, ∫⁻ y, (∫⁻ z, s.indicator 1 (g (k + 1) (Fin.cons x y) z) ∂ζ)
          * (ENNReal.ofReal lam / (L x + ∑ i, L (y i))) ∂iid κD k ∂κU :=
      fun k ↦ lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
        have hmz : Measurable fun z ↦ s.indicator (1 : E' → ℝ≥0∞) (g (k + 1) (Fin.cons x y) z) :=
          ((measurable_one.indicator hs').comp (hg (k + 1))).comp measurable_prodMk_left
        rw [← lintegral_mul_const _ hmz]
        refine lintegral_congr fun z ↦ ?_
        by_cases hy : g (k + 1) (Fin.cons x y) z ∈ s <;>
          simp [Set.indicator, hy, hgL, Fin.sum_univ_succ]
    simp_rw [e1, e2]
    exact key.symm

end LatinAsymptotics
