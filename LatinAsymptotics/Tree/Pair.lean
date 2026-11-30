import LatinAsymptotics.Tree.ParentMap

/-!
# The joint law of the likelihood ratios of heights `j` and `j + 1`

`piU lam j` and `piD lam j` are the laws of the pair `(ℓ^{(j)}, ℓ^{(j+1)})` computed on the same
tree. Their marginals are `nuU`, `nuD`, and the second coordinate is the likelihood ratio of
`piU` against `piD`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

/-- The pair of a parent in terms of the pairs of its children. -/
noncomputable def pairMap (lam : ℝ) (k : ℕ) (y : Fin k → ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ × ℝ≥0∞ :=
  (ellMap lam k fun i ↦ (y i).1, ellMap lam k fun i ↦ (y i).2)

/-- The pair of a vertex whose children are leaves. -/
noncomputable def baseMap (lam : ℝ) (k : ℕ) (y : Fin k → ℝ≥0∞) : ℝ≥0∞ × ℝ≥0∞ :=
  (1, ellMap lam k y)

theorem measurable_pairMap (lam : ℝ) (k : ℕ) : Measurable (pairMap lam k) :=
  ((measurable_ellMap lam k).comp (measurable_pi_lambda _ fun i ↦
    measurable_fst.comp (measurable_pi_apply i))).prodMk
  ((measurable_ellMap lam k).comp (measurable_pi_lambda _ fun i ↦
    measurable_snd.comp (measurable_pi_apply i)))

theorem measurable_baseMap (lam : ℝ) (k : ℕ) : Measurable (baseMap lam k) :=
  measurable_const.prodMk (measurable_ellMap lam k)

instance (lam : ℝ) : Fact (∀ k, Measurable (pairMap lam k)) := ⟨measurable_pairMap lam⟩

instance (lam : ℝ) : Fact (∀ k, Measurable (baseMap lam k)) := ⟨measurable_baseMap lam⟩

/-- The laws (U, D) of the pair of likelihood ratios of heights `j` and `j + 1`. -/
noncomputable def piPair (lam : ℝ) : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞) × Measure (ℝ≥0∞ × ℝ≥0∞)
  | 0 => (parentU lam (Measure.dirac 1) (baseMap lam),
      parentD lam (Measure.dirac 1) (Measure.dirac 1) (baseMap lam))
  | j + 1 => (parentU lam (piPair lam j).2 (pairMap lam),
      parentD lam (piPair lam j).1 (piPair lam j).2 (pairMap lam))

/-- The law of `(ℓ^{(j)}, ℓ^{(j+1)})` below a vertex matched to its parent. -/
noncomputable def piU (lam : ℝ) (j : ℕ) : Measure (ℝ≥0∞ × ℝ≥0∞) := (piPair lam j).1

/-- The law of `(ℓ^{(j)}, ℓ^{(j+1)})` below a vertex matched to a child. -/
noncomputable def piD (lam : ℝ) (j : ℕ) : Measure (ℝ≥0∞ × ℝ≥0∞) := (piPair lam j).2

theorem pi_prob {lam : ℝ} (h : 0 ≤ lam) :
    ∀ j, IsProbabilityMeasure (piU lam j) ∧ IsProbabilityMeasure (piD lam j)
  | 0 => by
    have : Fact (0 ≤ lam) := ⟨h⟩
    exact ⟨by unfold piU piPair; infer_instance, by unfold piD piPair; infer_instance⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := pi_prob h j
    have : Fact (0 ≤ lam) := ⟨h⟩
    exact ⟨inferInstanceAs (IsProbabilityMeasure (parentU lam (piD lam j) (pairMap lam))),
      inferInstanceAs (IsProbabilityMeasure (parentD lam (piU lam j) (piD lam j) (pairMap lam)))⟩

/-- The likelihood ratio of the deeper tree is the density of `piU` against `piD`. -/
theorem pi_consistent {lam : ℝ} (h : 0 < lam) : ∀ j, Consistent (piU lam j) (piD lam j) Prod.snd
  | 0 => by
    have h0 : Consistent (Measure.dirac (1 : ℝ≥0∞)) (Measure.dirac 1) id := nu_consistent h 0
    exact h0.parent measurable_id h (measurable_baseMap lam)
      (fun k σ y ↦ by simp only [baseMap, ellMap_perm]) measurable_snd fun k y ↦ rfl
  | j + 1 => by
    obtain ⟨h1, h2⟩ := pi_prob h.le j
    refine (pi_consistent h j).parent measurable_snd h (measurable_pairMap lam)
      (fun k σ y ↦ ?_) measurable_snd fun k y ↦ rfl
    have e1 := ellMap_perm lam k σ fun i ↦ (y i).1
    have e2 := ellMap_perm lam k σ fun i ↦ (y i).2
    simp only [pairMap, Function.comp_def] at e1 e2 ⊢
    rw [e1, e2]

theorem parentU_const {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] {lam : ℝ}
    (h : 0 ≤ lam) (κ : Measure E) [IsProbabilityMeasure κ] (c : E') :
    parentU lam κ (fun _ _ ↦ c) = Measure.dirac c := by
  refine Measure.ext fun s hs ↦ ?_
  rw [parentU, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, Measure.map_const, measure_univ, one_smul, smul_eq_mul]
  rw [ENNReal.tsum_mul_right, poWe_tsum h, one_mul]

theorem parentD_const {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] {lam : ℝ}
    (h : 0 ≤ lam) (κU κD : Measure E) [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    (c : E') : parentD lam κU κD (fun _ _ ↦ c) = Measure.dirac c := by
  refine Measure.ext fun s hs ↦ ?_
  rw [parentD, Measure.sum_apply _ hs]
  simp only [Measure.smul_apply, Measure.map_const, measure_univ, one_smul, smul_eq_mul]
  rw [ENNReal.tsum_mul_right, poWe_tsum h, one_mul]

theorem pi_snd {lam : ℝ} (h : 0 ≤ lam) : ∀ j,
    (piU lam j).map Prod.snd = nuU lam (j + 1) ∧ (piD lam j).map Prod.snd = nuD lam (j + 1)
  | 0 => ⟨parentU_map lam _ (measurable_baseMap lam) measurable_snd,
      parentD_map lam _ _ (measurable_baseMap lam) measurable_snd⟩
  | j + 1 => by
    obtain ⟨e1, e2⟩ := pi_snd h j
    obtain ⟨p1, p2⟩ := pi_prob h j
    constructor
    · show (parentU lam (piD lam j) (pairMap lam)).map Prod.snd = _
      rw [parentU_map lam _ (measurable_pairMap lam) measurable_snd, nuU_succ, ← e2,
        parentU_of_map lam _ measurable_snd (measurable_ellMap lam)]
      rfl
    · show (parentD lam (piU lam j) (piD lam j) (pairMap lam)).map Prod.snd = _
      rw [parentD_map lam _ _ (measurable_pairMap lam) measurable_snd, nuD_succ, ← e1, ← e2,
        parentD_of_map lam _ _ measurable_snd (measurable_ellMap lam)]
      rfl

theorem pi_fst {lam : ℝ} (h : 0 ≤ lam) : ∀ j,
    (piU lam j).map Prod.fst = nuU lam j ∧ (piD lam j).map Prod.fst = nuD lam j
  | 0 => by
    constructor
    · show (parentU lam (Measure.dirac 1) (baseMap lam)).map Prod.fst = Measure.dirac 1
      rw [parentU_map lam _ (measurable_baseMap lam) measurable_fst]
      exact parentU_const h _ _
    · show (parentD lam (Measure.dirac 1) (Measure.dirac 1) (baseMap lam)).map Prod.fst
        = Measure.dirac 1
      rw [parentD_map lam _ _ (measurable_baseMap lam) measurable_fst]
      exact parentD_const h _ _ _
  | j + 1 => by
    obtain ⟨e1, e2⟩ := pi_fst h j
    obtain ⟨p1, p2⟩ := pi_prob h j
    constructor
    · show (parentU lam (piD lam j) (pairMap lam)).map Prod.fst = _
      rw [parentU_map lam _ (measurable_pairMap lam) measurable_fst, nuU_succ, ← e2,
        parentU_of_map lam _ measurable_fst (measurable_ellMap lam)]
      rfl
    · show (parentD lam (piU lam j) (piD lam j) (pairMap lam)).map Prod.fst = _
      rw [parentD_map lam _ _ (measurable_pairMap lam) measurable_fst, nuD_succ, ← e1, ← e2,
        parentD_of_map lam _ _ measurable_fst (measurable_ellMap lam)]
      rfl

end LatinAsymptotics
