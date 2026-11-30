import LatinAsymptotics.Tree.LimLaws
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Weak convergence of sequences of measures on compact spaces

A light interface: `WTendsto κ μ` says that integrals of continuous functions converge. On a
compact space this is weak convergence; products, maps and compound Poisson sums preserve it.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace LatinAsymptotics

variable {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace E'] [MeasurableSpace E'] [BorelSpace E']

/-- Integrals of continuous functions converge. -/
def WTendsto (κ : ℕ → Measure E) (μ : Measure E) : Prop :=
  ∀ f : E → ℝ, Continuous f → Tendsto (fun j ↦ ∫ x, f x ∂κ j) atTop (𝓝 (∫ x, f x ∂μ))

/-- A probability measure, bundled. -/
def mkP (μ : Measure E) (h : IsProbabilityMeasure μ) : ProbabilityMeasure E := ⟨μ, h⟩

theorem wTendsto_iff [CompactSpace E] {κ : ℕ → Measure E} {μ : Measure E}
    (hκ : ∀ j, IsProbabilityMeasure (κ j)) (hμ : IsProbabilityMeasure μ) :
    WTendsto κ μ ↔ Tendsto (fun j ↦ mkP (κ j) (hκ j)) atTop
      (𝓝 (mkP μ hμ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact ⟨fun h f ↦ h f f.continuous,
    fun h f hf ↦ h (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)⟩

/-- Weak limits of finite measures are unique. -/
theorem WTendsto.unique [CompactSpace E] [HasOuterApproxClosed E] {κ : ℕ → Measure E}
    {μ μ' : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (h : WTendsto κ μ)
    (h' : WTendsto κ μ') : μ = μ' :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
    tendsto_nhds_unique (h f f.continuous) (h' f f.continuous)

theorem WTendsto.map [SecondCountableTopology E'] {κ : ℕ → Measure E} {μ : Measure E}
    (h : WTendsto κ μ) {φ : E → E'} (hφ : Continuous φ) :
    WTendsto (fun j ↦ (κ j).map φ) (μ.map φ) := by
  intro f hf
  have e : ∀ ν : Measure E, ∫ x, f x ∂ν.map φ = ∫ x, f (φ x) ∂ν := fun ν ↦
    integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable
  simp_rw [e]
  exact h _ (hf.comp hφ)

theorem WTendsto.prod [CompactSpace E] [CompactSpace E'] [SecondCountableTopology E]
    [SecondCountableTopology E'] [PseudoMetrizableSpace E] [PseudoMetrizableSpace E']
    {κ : ℕ → Measure E} {μ : Measure E} {κ' : ℕ → Measure E'} {μ' : Measure E'}
    (hκ : ∀ j, IsProbabilityMeasure (κ j)) (hμ : IsProbabilityMeasure μ)
    (hκ' : ∀ j, IsProbabilityMeasure (κ' j)) (hμ' : IsProbabilityMeasure μ')
    (h : WTendsto κ μ) (h' : WTendsto κ' μ') :
    WTendsto (fun j ↦ (κ j).prod (κ' j)) (μ.prod μ') := by
  have h1 := (wTendsto_iff hκ hμ).1 h
  have h2 := (wTendsto_iff hκ' hμ').1 h'
  have h3 := (ProbabilityMeasure.continuous_prod.tendsto
    (mkP μ hμ, mkP μ' hμ')).comp
    (h1.prodMk_nhds h2)
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3
  intro f hf
  exact h4 (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

theorem WTendsto.iid [CompactSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E]
    {κ : ℕ → Measure E} {μ : Measure E}
    (hκ : ∀ j, IsProbabilityMeasure (κ j)) (hμ : IsProbabilityMeasure μ)
    (h : WTendsto κ μ) (k : ℕ) : WTendsto (fun j ↦ iid (κ j) k) (iid μ k) := by
  have h1 := (wTendsto_iff hκ hμ).1 h
  have h3 := ((ProbabilityMeasure.continuous_pi (ι := Fin k) (α := fun _ ↦ E)).tendsto
    (fun _ ↦ mkP μ hμ)).comp
    (tendsto_pi_nhds.2 fun _ ↦ h1)
  have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h3
  intro f hf
  exact h4 (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_bound_of_continuous [CompactSpace E] {f : E → ℝ} (hf : Continuous f) :
    ∃ B : ℝ, ∀ x, |f x| ≤ B :=
  ⟨‖BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩‖, fun x ↦
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).norm_coe_le_norm x⟩

theorem integrable_of_continuous [CompactSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] {f : E → ℝ} (hf : Continuous f) : Integrable f μ := by
  obtain ⟨B, hB⟩ := exists_bound_of_continuous hf
  exact (integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall hB)

theorem continuous_finSum (k : ℕ) : Continuous fun y : Fin k → ℝ≥0∞ ↦ ∑ i, y i :=
  continuous_finsetSum _ fun i _ ↦ continuous_apply i

section parent

variable [CompactSpace E] [SecondCountableTopology E] [PseudoMetrizableSpace E]
  [CompactSpace E'] [SecondCountableTopology E']

omit [CompactSpace E] [PseudoMetrizableSpace E] in
/-- The integral against the law of a U-parent as a series. -/
theorem integral_parentU_series {lam : ℝ} (h : 0 ≤ lam) (κ : Measure E) [IsProbabilityMeasure κ]
    {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Continuous (g k)) {f : E' → ℝ} (hf : Continuous f) :
    ∫ s, f s ∂parentU lam κ g = ∑' k, poW lam k * ∫ y, f (g k y) ∂iid κ k := by
  have : Fact (0 ≤ lam) := ⟨h⟩
  have : Fact (∀ k, Measurable (g k)) := ⟨fun k ↦ (hg k).measurable⟩
  have hi : Integrable f (parentU lam κ g) := integrable_of_continuous _ hf
  unfold parentU at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, integral_map (hg k).measurable.aemeasurable
    hf.aestronglyMeasurable, poWe, ENNReal.toReal_ofReal (poW_nonneg h k), smul_eq_mul]

omit [CompactSpace E] [PseudoMetrizableSpace E] in
/-- The integral against the law of a D-parent as a series. -/
theorem integral_parentD_series {lam : ℝ} (h : 0 ≤ lam) (κU κ : Measure E) [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κ]
    {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Continuous (g k)) {f : E' → ℝ} (hf : Continuous f) :
    ∫ s, f s ∂parentD lam κU κ g
      = ∑' k, poW lam k * ∫ p, f (g (k + 1) (Fin.cons p.1 p.2)) ∂κU.prod (iid κ k) := by
  have : Fact (0 ≤ lam) := ⟨h⟩
  have : Fact (∀ k, Measurable (g k)) := ⟨fun k ↦ (hg k).measurable⟩
  have hi : Integrable f (parentD lam κU κ g) := integrable_of_continuous _ hf
  unfold parentD at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun k ↦ ?_
  have hm : Measurable fun p : E × (Fin k → E) ↦ g (k + 1) (Fin.cons p.1 p.2) :=
    (hg _).measurable.comp (measurable_finCons k)
  rw [integral_smul_measure, integral_map hm.aemeasurable
    hf.aestronglyMeasurable, poWe, ENNReal.toReal_ofReal (poW_nonneg h k), smul_eq_mul]

theorem WTendsto.parentU {lam : ℝ} (h : 0 ≤ lam) {κ : ℕ → Measure E} {μ : Measure E}
    (hκ : ∀ j, IsProbabilityMeasure (κ j)) (hμ : IsProbabilityMeasure μ)
    (hw : WTendsto κ μ) {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Continuous (g k)) :
    WTendsto (fun j ↦ LatinAsymptotics.parentU lam (κ j) g)
      (LatinAsymptotics.parentU lam μ g) := by
  intro f hf
  obtain ⟨B, hB⟩ := exists_bound_of_continuous hf
  have e : ∀ ν : Measure E, IsProbabilityMeasure ν →
      ∫ s, f s ∂LatinAsymptotics.parentU lam ν g
        = ∑' k, poW lam k * ∫ y, f (g k y) ∂LatinAsymptotics.iid ν k :=
    fun ν _ ↦ integral_parentU_series h ν hg hf
  rw [e μ hμ]
  have e' : (fun j ↦ ∫ s, f s ∂LatinAsymptotics.parentU lam (κ j) g)
      = fun j ↦ ∑' k, poW lam k * ∫ y, f (g k y) ∂LatinAsymptotics.iid (κ j) k :=
    funext fun j ↦ e (κ j) (hκ j)
  rw [e']
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ poW lam k * B)
    ((poW_summable lam).mul_right B) (fun k ↦ ?_) (Eventually.of_forall fun j k ↦ ?_)
  · exact (hw.iid hκ hμ k _ (hf.comp (hg k))).const_mul _
  · have := hκ j
    rw [norm_mul, Real.norm_of_nonneg (poW_nonneg h k)]
    refine mul_le_mul_of_nonneg_left ?_ (poW_nonneg h k)
    have := norm_integral_le_of_norm_le_const (μ := LatinAsymptotics.iid (κ j) k)
      (f := fun y ↦ f (g k y)) (C := B) (Eventually.of_forall fun y ↦ hB _)
    simpa using this

theorem WTendsto.parentD {lam : ℝ} (h : 0 ≤ lam) {κU : ℕ → Measure E} {μU : Measure E}
    {κ : ℕ → Measure E} {μ : Measure E}
    (hκU : ∀ j, IsProbabilityMeasure (κU j)) (hμU : IsProbabilityMeasure μU)
    (hκ : ∀ j, IsProbabilityMeasure (κ j)) (hμ : IsProbabilityMeasure μ)
    (hwU : WTendsto κU μU) (hw : WTendsto κ μ)
    {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Continuous (g k)) :
    WTendsto (fun j ↦ LatinAsymptotics.parentD lam (κU j) (κ j) g)
      (LatinAsymptotics.parentD lam μU μ g) := by
  intro f hf
  obtain ⟨B, hB⟩ := exists_bound_of_continuous hf
  have e : ∀ νU ν : Measure E, IsProbabilityMeasure νU → IsProbabilityMeasure ν →
      ∫ s, f s ∂LatinAsymptotics.parentD lam νU ν g
        = ∑' k, poW lam k * ∫ p, f (g (k + 1) (Fin.cons p.1 p.2))
            ∂νU.prod (LatinAsymptotics.iid ν k) :=
    fun νU ν _ _ ↦ integral_parentD_series h νU ν hg hf
  rw [e μU μ hμU hμ]
  have e' : (fun j ↦ ∫ s, f s ∂LatinAsymptotics.parentD lam (κU j) (κ j) g)
      = fun j ↦ ∑' k, poW lam k * ∫ p, f (g (k + 1) (Fin.cons p.1 p.2))
            ∂(κU j).prod (LatinAsymptotics.iid (κ j) k) :=
    funext fun j ↦ e (κU j) (κ j) (hκU j) (hκ j)
  rw [e']
  refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ poW lam k * B)
    ((poW_summable lam).mul_right B) (fun k ↦ ?_) (Eventually.of_forall fun j k ↦ ?_)
  · have hc : Continuous fun p : E × (Fin k → E) ↦ f (g (k + 1) (Fin.cons p.1 p.2)) :=
      hf.comp ((hg _).comp (Continuous.finCons (A := fun _ ↦ E) continuous_fst continuous_snd))
    have hp : ∀ ν : Measure E, IsProbabilityMeasure ν →
        IsProbabilityMeasure (LatinAsymptotics.iid ν k) := fun ν _ ↦ by
      unfold LatinAsymptotics.iid; infer_instance
    exact (WTendsto.prod hκU hμU (fun j ↦ hp _ (hκ j)) (hp _ hμ) hwU
      (hw.iid hκ hμ k) _ hc).const_mul _
  · have := hκ j
    have := hκU j
    rw [norm_mul, Real.norm_of_nonneg (poW_nonneg h k)]
    refine mul_le_mul_of_nonneg_left ?_ (poW_nonneg h k)
    have := norm_integral_le_of_norm_le_const
      (μ := (κU j).prod (LatinAsymptotics.iid (κ j) k))
      (f := fun p ↦ f (g (k + 1) (Fin.cons p.1 p.2))) (C := B)
      (Eventually.of_forall fun y ↦ hB _)
    simpa using this

end parent

theorem continuous_ellMap {lam : ℝ} (k : ℕ) : Continuous (ellMap lam k) := by
  unfold ellMap
  simp_rw [div_eq_mul_inv]
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    (continuous_inv.comp (continuous_finSum k))

theorem wTendsto_nuU {lam : ℝ} (h : 0 < lam) : WTendsto (nuU lam) (nuULim lam) :=
  fun _ hf ↦ tendsto_integral_nuU h hf

theorem wTendsto_nuD {lam : ℝ} (h : 0 < lam) : WTendsto (nuD lam) (nuDLim lam) :=
  fun _ hf ↦ tendsto_integral_nuD h hf

omit [BorelSpace E] in
theorem WTendsto.succ {κ : ℕ → Measure E} {μ : Measure E} (h : WTendsto κ μ) :
    WTendsto (fun j ↦ κ (j + 1)) μ :=
  fun f hf ↦ (h f hf).comp (tendsto_add_atTop_nat 1)

/-- The limit laws solve the recursion. -/
theorem nuULim_fixed {lam : ℝ} (h : 0 < lam) :
    nuULim lam = parentU lam (nuDLim lam) (ellMap lam) := by
  have hD := nuDLim_prob h
  have : Fact (0 ≤ lam) := ⟨h.le⟩
  have h1 : WTendsto (fun j ↦ nuU lam (j + 1)) (nuULim lam) := (wTendsto_nuU h).succ
  have h2 := (wTendsto_nuD h).parentU h.le (fun j ↦ (nu_prob h.le j).2) hD
    (g := ellMap lam) continuous_ellMap
  exact h1.unique h2

theorem nuDLim_fixed {lam : ℝ} (h : 0 < lam) :
    nuDLim lam = parentD lam (nuULim lam) (nuDLim lam) (ellMap lam) := by
  have hD := nuDLim_prob h
  have hU := nuULim_prob h
  have : Fact (0 ≤ lam) := ⟨h.le⟩
  have h1 : WTendsto (fun j ↦ nuD lam (j + 1)) (nuDLim lam) := (wTendsto_nuD h).succ
  have h2 := WTendsto.parentD h.le (fun j ↦ (nu_prob h.le j).1) hU
    (fun j ↦ (nu_prob h.le j).2) hD (wTendsto_nuU h) (wTendsto_nuD h)
    (g := ellMap lam) continuous_ellMap
  exact h1.unique h2

end LatinAsymptotics
