import LatinAsymptotics.Tree.Consistent

/-!
# The laws of the likelihood ratios on the Poisson tree

`nuU lam j` and `nuD lam j` are the laws of the likelihood ratio `ℓ = λ / ∑ ℓ(children)` of a
tree of height `j` below a vertex matched to its parent, respectively to one of its children.
They are probability measures on `ℝ≥0∞`, and `nuU = ℓ · nuD`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E']

theorem poWe_tsum {lam : ℝ} (h : 0 ≤ lam) : ∑' k, poWe lam k = 1 := by
  unfold poWe
  rw [← ENNReal.ofReal_tsum_of_nonneg (poW_nonneg h) (poW_summable lam), poW_tsum,
    ENNReal.ofReal_one]

instance parentU_prob {lam : ℝ} [Fact (0 ≤ lam)] (κD : Measure E) [IsProbabilityMeasure κD]
    (g : ∀ k, (Fin k → E) → E') [hg : Fact (∀ k, Measurable (g k))] :
    IsProbabilityMeasure (parentU lam κD g) := by
  refine ⟨?_⟩
  rw [parentU, Measure.sum_apply _ MeasurableSet.univ]
  have : ∀ k, (poWe lam k • (iid κD k).map (g k)) Set.univ = poWe lam k := fun k ↦ by
    rw [Measure.smul_apply, Measure.map_apply (hg.out k) MeasurableSet.univ]
    simp
  simp_rw [this]
  exact poWe_tsum Fact.out

instance parentD_prob {lam : ℝ} [Fact (0 ≤ lam)] (κU κD : Measure E) [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] (g : ∀ k, (Fin k → E) → E') [hg : Fact (∀ k, Measurable (g k))] :
    IsProbabilityMeasure (parentD lam κU κD g) := by
  refine ⟨?_⟩
  rw [parentD, Measure.sum_apply _ MeasurableSet.univ]
  have : ∀ k, (poWe lam k • (κU.prod (iid κD k)).map
      fun p ↦ g (k + 1) (Fin.cons p.1 p.2)) Set.univ = poWe lam k := fun k ↦ by
    have hm : Measurable fun p : E × (Fin k → E) ↦ g (k + 1) (Fin.cons p.1 p.2) :=
      (hg.out _).comp (measurable_finCons k)
    rw [Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ]
    simp
  simp_rw [this]
  exact poWe_tsum Fact.out

/-- The likelihood ratio of a parent in terms of those of its children. -/
noncomputable def ellMap (lam : ℝ) (k : ℕ) (y : Fin k → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal lam / ∑ i, y i

theorem measurable_ellMap (lam : ℝ) (k : ℕ) : Measurable (ellMap lam k) :=
  measurable_const.div (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)

instance (lam : ℝ) : Fact (∀ k, Measurable (ellMap lam k)) := ⟨measurable_ellMap lam⟩

theorem ellMap_perm (lam : ℝ) (k : ℕ) (σ : Equiv.Perm (Fin k)) (y : Fin k → ℝ≥0∞) :
    ellMap lam k (y ∘ σ) = ellMap lam k y := by
  simp only [ellMap, Function.comp_apply]
  rw [Equiv.sum_comp σ y]

/-- The pair of laws (U, D) of the likelihood ratio at height `j`. -/
noncomputable def nuPair (lam : ℝ) : ℕ → Measure ℝ≥0∞ × Measure ℝ≥0∞
  | 0 => (Measure.dirac 1, Measure.dirac 1)
  | j + 1 => (parentU lam (nuPair lam j).2 (ellMap lam),
      parentD lam (nuPair lam j).1 (nuPair lam j).2 (ellMap lam))

/-- The law of the likelihood ratio below a vertex matched to its parent. -/
noncomputable def nuU (lam : ℝ) (j : ℕ) : Measure ℝ≥0∞ := (nuPair lam j).1

/-- The law of the likelihood ratio below a vertex matched to a child. -/
noncomputable def nuD (lam : ℝ) (j : ℕ) : Measure ℝ≥0∞ := (nuPair lam j).2

theorem nuU_succ (lam : ℝ) (j : ℕ) :
    nuU lam (j + 1) = parentU lam (nuD lam j) (ellMap lam) := rfl

theorem nuD_succ (lam : ℝ) (j : ℕ) :
    nuD lam (j + 1) = parentD lam (nuU lam j) (nuD lam j) (ellMap lam) := rfl

theorem nu_prob {lam : ℝ} (h : 0 ≤ lam) :
    ∀ j, IsProbabilityMeasure (nuU lam j) ∧ IsProbabilityMeasure (nuD lam j)
  | 0 => ⟨by unfold nuU nuPair; infer_instance, by unfold nuD nuPair; infer_instance⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := nu_prob h j
    have : Fact (0 ≤ lam) := ⟨h⟩
    exact ⟨by rw [nuU_succ]; infer_instance, by rw [nuD_succ]; infer_instance⟩

/-- The law below a matched vertex is `ℓ` times the law below an unmatched one. -/
theorem nu_consistent {lam : ℝ} (h : 0 < lam) : ∀ j, Consistent (nuU lam j) (nuD lam j) id
  | 0 => by
    refine ⟨?_, ?_⟩
    · show ∀ᵐ x ∂Measure.dirac (1 : ℝ≥0∞), id x ≠ ∞
      rw [ae_dirac_eq]
      simp
    · show (Measure.dirac (1 : ℝ≥0∞)).restrict {x | id x ≠ ∞}
        = (Measure.dirac (1 : ℝ≥0∞)).withDensity id
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.restrict_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
        lintegral_dirac, Measure.dirac_apply' _ (hs.inter
          (show MeasurableSet {x : ℝ≥0∞ | id x ≠ ∞} from (measurableSet_singleton ∞).compl))]
      by_cases h1 : (1 : ℝ≥0∞) ∈ s <;> simp [Set.indicator, h1]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := nu_prob h.le j
    rw [nuU_succ, nuD_succ]
    exact (nu_consistent h j).parent measurable_id h (measurable_ellMap lam) (ellMap_perm lam)
      measurable_id fun k y ↦ rfl

end LatinAsymptotics
