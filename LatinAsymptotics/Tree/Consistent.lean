import LatinAsymptotics.Tree.Nishimori

/-!
# Consistent pairs of laws

`Consistent κU κD L` says that `L` is the likelihood ratio of `κU` against `κD` (with the
singular part of `κU` on `L = ∞`). `Consistent.parent` shows that the laws of the marks of the
parents are consistent again, with likelihood ratio `λ / ∑ L`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']

/-- `L` is the likelihood ratio of `κU` against `κD`. -/
structure Consistent (κU κD : Measure E) (L : E → ℝ≥0∞) : Prop where
  fin : ∀ᵐ x ∂κD, L x ≠ ∞
  eq : κU.restrict {x | L x ≠ ∞} = κD.withDensity L

theorem Consistent.pos {κU κD : Measure E} {L : E → ℝ≥0∞} (h : Consistent κU κD L)
    (hL : Measurable L) : κU {x | L x = 0} = 0 := by
  have hs : MeasurableSet {x | L x = 0} := hL (measurableSet_singleton 0)
  have h1 : κU {x | L x = 0} = κU.restrict {x | L x ≠ ∞} {x | L x = 0} := by
    rw [Measure.restrict_apply hs]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, iff_self_and]
    intro hx
    simp [hx]
  rw [h1, h.eq, withDensity_apply _ hs]
  exact (setLIntegral_congr_fun hs fun x hx ↦ hx).trans (by simp)

/-- The law of the mark of a U-parent: a Poisson number of D-children. -/
noncomputable def parentU (lam : ℝ) (κD : Measure E) (g : ∀ k, (Fin k → E) → E') : Measure E' :=
  Measure.sum fun k ↦ poWe lam k • (iid κD k).map (g k)

/-- The law of the mark of a D-parent: one U-child and a Poisson number of D-children. -/
noncomputable def parentD (lam : ℝ) (κU κD : Measure E) (g : ∀ k, (Fin k → E) → E') :
    Measure E' :=
  Measure.sum fun k ↦ poWe lam k •
    (κU.prod (iid κD k)).map fun p ↦ g (k + 1) (Fin.cons p.1 p.2)

theorem measurable_finCons (k : ℕ) :
    Measurable fun p : E × (Fin k → E) ↦ (Fin.cons p.1 p.2 : Fin (k + 1) → E) :=
  measurable_pi_iff.2 (Fin.cases (by simpa using measurable_fst)
    fun i ↦ by simpa using measurable_snd.eval)

theorem lintegral_parentU (lam : ℝ) (κD : Measure E) {g : ∀ k, (Fin k → E) → E'}
    (hg : ∀ k, Measurable (g k)) {f : E' → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂parentU lam κD g = ∑' k, poWe lam k * ∫⁻ y, f (g k y) ∂iid κD k := by
  rw [parentU, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_smul_measure, lintegral_map hf (hg k), smul_eq_mul]

theorem lintegral_parentD (lam : ℝ) (κU κD : Measure E) [SFinite κU] [SigmaFinite κD]
    {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Measurable (g k)) {f : E' → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂parentD lam κU κD g
      = ∑' k, poWe lam k * ∫⁻ z, ∫⁻ y, f (g (k + 1) (Fin.cons z y)) ∂iid κD k ∂κU := by
  rw [parentD, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_
  have hm : Measurable fun p : E × (Fin k → E) ↦ g (k + 1) (Fin.cons p.1 p.2) :=
    (hg _).comp (measurable_finCons k)
  rw [lintegral_smul_measure, lintegral_map hf hm, smul_eq_mul,
    lintegral_prod (fun p : E × (Fin k → E) ↦ f (g (k + 1) (Fin.cons p.1 p.2)))
      (hf.comp hm).aemeasurable]

/-- The laws of the marks of the parents are consistent. -/
theorem Consistent.parent {κU κD : Measure E} [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] {L : E → ℝ≥0∞} (h : Consistent κU κD L) (hL : Measurable L)
    {lam : ℝ} (hlam : 0 < lam) {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Measurable (g k))
    (hs : ∀ k (σ : Equiv.Perm (Fin k)) y, g k (y ∘ σ) = g k y) {L' : E' → ℝ≥0∞}
    (hL' : Measurable L') (hgL : ∀ k y, L' (g k y) = ENNReal.ofReal lam / ∑ i, L (y i)) :
    Consistent (parentU lam κD g) (parentD lam κU κD g) L' := by
  have hl0 : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
  have htop : ∀ k (y : Fin k → E), L' (g k y) = ∞ ↔ ∑ i, L (y i) = 0 := fun k y ↦ by
    rw [hgL, ENNReal.div_eq_top]
    simp [hl0]
  have hset : MeasurableSet {x | L' x ≠ ∞} := (hL' (measurableSet_singleton ∞)).compl
  refine ⟨?_, ?_⟩
  · have hm : MeasurableSet {x | L' x = ∞} := hL' (measurableSet_singleton ∞)
    rw [ae_iff]
    simp only [not_not]
    rw [← lintegral_indicator_one hm,
      lintegral_parentD lam κU κD hg (measurable_one.indicator hm)]
    refine ENNReal.tsum_eq_zero.2 fun k ↦ mul_eq_zero_of_right _ ?_
    refine (lintegral_eq_zero_iff' ?_).2 ?_
    · exact (Measurable.lintegral_prod_right' ((measurable_one.indicator hm).comp
        ((hg _).comp (measurable_finCons k)))).aemeasurable
    · have h0 : ∀ᵐ z ∂κU, L z ≠ 0 := by
        rw [ae_iff]
        simpa using h.pos hL
      filter_upwards [h0] with z hz
      have : ∀ y : Fin k → E, L' (g (k + 1) (Fin.cons z y)) ≠ ∞ := fun y ↦ by
        rw [Ne, htop]
        simp [Fin.sum_univ_succ, hz]
      simp [Set.indicator, this]
  · refine Measure.ext fun s hs' ↦ ?_
    rw [Measure.restrict_apply hs', withDensity_apply _ hs',
      ← lintegral_indicator hs', ← lintegral_indicator_one (hs'.inter hset),
      lintegral_parentU lam κD hg (measurable_one.indicator (hs'.inter hset)),
      lintegral_parentD lam κU κD hg (hL'.indicator hs')]
    have key := nishimori_core κU κD hL h.fin h.eq hlam.le
      (fun k y ↦ s.indicator 1 (g k y)) (fun k ↦ (measurable_one.indicator hs').comp (hg k))
      (fun k σ y ↦ by simp only [hs])
    have e1 : ∀ k, ∫⁻ y, (s ∩ {x | L' x ≠ ∞}).indicator 1 (g k y) ∂iid κD k
        = ∫⁻ y, s.indicator 1 (g k y) * (if ∑ i, L (y i) = 0 then 0 else 1) ∂iid κD k :=
      fun k ↦ lintegral_congr fun y ↦ by
        by_cases hy : g k y ∈ s <;> by_cases h0 : ∑ i, L (y i) = 0 <;>
          simp [Set.indicator, hy, h0, htop]
    have e2 : ∀ k, ∫⁻ z, ∫⁻ y, s.indicator L' (g (k + 1) (Fin.cons z y)) ∂iid κD k ∂κU
        = ∫⁻ z, ∫⁻ y, s.indicator 1 (g (k + 1) (Fin.cons z y))
          * (ENNReal.ofReal lam / (L z + ∑ i, L (y i))) ∂iid κD k ∂κU :=
      fun k ↦ lintegral_congr fun z ↦ lintegral_congr fun y ↦ by
        by_cases hy : g (k + 1) (Fin.cons z y) ∈ s <;>
          simp [Set.indicator, hy, hgL, Fin.sum_univ_succ]
    simp_rw [e1, e2]
    exact key.symm

end LatinAsymptotics
