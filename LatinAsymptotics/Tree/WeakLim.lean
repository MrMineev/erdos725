import LatinAsymptotics.Tree.Limit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The weak limit of the posterior law

The laws `(nuU + nuD) / 2` at height `j` are probability measures on the compact space `[0, ∞]`.
Their moments in `M = ℓ / (1 + ℓ)` converge, so by compactness and the Stone–Weierstrass theorem
they converge weakly.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem continuous_Mfun : Continuous Mfun := by
  unfold Mfun
  exact (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp
    (continuous_inv.comp (continuous_const_add (1 : ℝ≥0∞)))

theorem continuous_Mr : Continuous Mr :=
  ENNReal.continuousOn_toReal.comp_continuous continuous_Mfun fun x ↦ Mfun_ne_top x

theorem Mr_injective : Function.Injective Mr := by
  intro x y h
  have h1 : Mfun x = Mfun y := (ENNReal.toReal_eq_toReal_iff' (Mfun_ne_top x) (Mfun_ne_top y)).1 h
  unfold Mfun at h1
  have hx : (1 + x)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have hy : (1 + y)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have h2 : (1 + x)⁻¹ = (1 + y)⁻¹ := (ENNReal.sub_right_inj ENNReal.one_ne_top hx hy).1 h1
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (inv_inj.1 h2)

/-- `M` as a continuous map. -/
noncomputable def MrC : C(ℝ≥0∞, ℝ) := ⟨Mr, continuous_Mr⟩

theorem integrable_cont (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ] (f : C(ℝ≥0∞, ℝ)) :
    Integrable (fun x ↦ f x) μ :=
  (map_continuous f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A finite measure on `[0, ∞]` is determined, on polynomials in `M`, by its moments. -/
theorem integral_aeval_eq {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ x, Mr x ^ n ∂μ = ∫ x, Mr x ^ n ∂ν) (p : Polynomial ℝ) :
    ∫ x, (Polynomial.aeval MrC p) x ∂μ = ∫ x, (Polynomial.aeval MrC p) x ∂ν := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, ContinuousMap.add_apply]
    rw [integral_add (integrable_cont μ _) (integrable_cont μ _),
      integral_add (integrable_cont ν _) (integrable_cont ν _), hp, hq]
  | monomial n a =>
    have e : ∀ x, (Polynomial.aeval MrC (Polynomial.monomial n a)) x = a * Mr x ^ n := by
      intro x
      simp [Polynomial.aeval_monomial, MrC]
    simp_rw [e]
    rw [integral_const_mul, integral_const_mul, h n]

/-- Two probability measures on `[0, ∞]` with the same moments in `M` are equal. -/
theorem eq_of_moments {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ n : ℕ, ∫ x, Mr x ^ n ∂μ = ∫ x, Mr x ^ n ∂ν) : μ = ν := by
  let A : Subalgebra ℝ C(ℝ≥0∞, ℝ) := Algebra.adjoin ℝ {MrC}
  have hA : A.SeparatesPoints := by
    intro x y hxy
    exact ⟨Mr, ⟨MrC, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩, Mr_injective.ne hxy⟩
  have key : ∀ f : C(ℝ≥0∞, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
    intro f
    by_contra hne
    have hpos : 0 < |∫ x, f x ∂μ - ∫ x, f x ∂ν| / 3 := by
      have : 0 < |∫ x, f x ∂μ - ∫ x, f x ∂ν| := abs_pos.2 (sub_ne_zero.2 hne)
      linarith
    obtain ⟨g, hg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA f _ hpos
    have hgA : (g : C(ℝ≥0∞, ℝ)) ∈ (Polynomial.aeval (R := ℝ) MrC).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval ℝ MrC]; exact g.2
    obtain ⟨p, hp⟩ := (AlgHom.mem_range _).1 hgA
    have hgeq : ∫ x, (g : C(ℝ≥0∞, ℝ)) x ∂μ = ∫ x, (g : C(ℝ≥0∞, ℝ)) x ∂ν := by
      have := integral_aeval_eq h p
      rw [show Polynomial.aeval MrC p = (g : C(ℝ≥0∞, ℝ)) from hp] at this
      exact this
    have bd : ∀ (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ],
        |∫ x, f x ∂κ - ∫ x, (g : C(ℝ≥0∞, ℝ)) x ∂κ| ≤ ‖(g : C(ℝ≥0∞, ℝ)) - f‖ := by
      intro κ _
      rw [← integral_sub (integrable_cont κ f) (integrable_cont κ _)]
      have := norm_integral_le_of_norm_le_const (μ := κ)
        (f := fun x ↦ f x - (g : C(ℝ≥0∞, ℝ)) x) (C := ‖(g : C(ℝ≥0∞, ℝ)) - f‖)
        (Eventually.of_forall fun x ↦ by
          have := ContinuousMap.norm_coe_le_norm ((g : C(ℝ≥0∞, ℝ)) - f) x
          rw [ContinuousMap.sub_apply] at this
          rw [norm_sub_rev]; exact this)
      simpa using this
    have b1 := bd μ
    have b2 := bd ν
    have tri : |∫ x, f x ∂μ - ∫ x, f x ∂ν|
        ≤ |∫ x, f x ∂μ - ∫ x, (g : C(ℝ≥0∞, ℝ)) x ∂μ|
          + |∫ x, f x ∂ν - ∫ x, (g : C(ℝ≥0∞, ℝ)) x ∂ν| := by
      rw [hgeq]
      have := abs_sub_le (∫ x, f x ∂μ) (∫ x, (g : C(ℝ≥0∞, ℝ)) x ∂ν) (∫ x, f x ∂ν)
      rwa [abs_sub_comm (∫ x, (g : C(ℝ≥0∞, ℝ)) x ∂ν)] at this
    linarith
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ key f.toContinuousMap

/-- A cluster point of a sequence takes, under a continuous map, the limit value. -/
theorem MapClusterPt.eq_of_tendsto {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {l : Filter ι} {u : ι → X} {x : X} (hc : MapClusterPt x l u) {I : X → Y}
    (hI : ContinuousAt I x) {c : Y} (ht : Tendsto (fun i ↦ I (u i)) l (𝓝 c)) : I x = c := by
  have h1 : NeBot (𝓝 x ⊓ map u l) := hc
  have h2 := h1.map I
  refine eq_of_nhds_neBot (h2.mono (le_inf ?_ ?_))
  · exact hI.mono_left inf_le_left
  · exact (tendsto_map'_iff.2 ht).mono_left inf_le_right

/-- The normalised posterior law at height `j`, as a probability measure on `[0, ∞]`. -/
noncomputable def rhoP (lam : ℝ) (h : 0 ≤ lam) (j : ℕ) : ProbabilityMeasure ℝ≥0∞ :=
  ⟨(2 : ℝ≥0∞)⁻¹ • nuMix lam j, by
    obtain ⟨h1, h2⟩ := nu_prob h j
    constructor
    rw [Measure.smul_apply, nuMix, Measure.add_apply, measure_univ, measure_univ,
      one_add_one_eq_two, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

theorem integral_rhoP (lam : ℝ) (h : 0 ≤ lam) (j : ℕ) (f : ℝ≥0∞ → ℝ) :
    ∫ x, f x ∂(rhoP lam h j : Measure ℝ≥0∞) = 2⁻¹ * ∫ x, f x ∂nuMix lam j := by
  change ∫ x, f x ∂((2 : ℝ≥0∞)⁻¹ • nuMix lam j) = _
  rw [integral_smul_measure]
  simp

/-- The normalised posterior laws converge weakly as the height tends to infinity. -/
theorem exists_rho_limit {lam : ℝ} (h : 0 < lam) :
    ∃ μ : ProbabilityMeasure ℝ≥0∞, Tendsto (rhoP lam h.le) atTop (𝓝 μ) := by
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map (rhoP lam h.le) atTop)
  have val : ∀ μ' : ProbabilityMeasure ℝ≥0∞, MapClusterPt μ' atTop (rhoP lam h.le) →
      ∀ n : ℕ, ∫ x, Mr x ^ n ∂(μ' : Measure ℝ≥0∞) = 2⁻¹ * momLim n lam := by
    intro μ' hc n
    let f : BoundedContinuousFunction ℝ≥0∞ ℝ :=
      BoundedContinuousFunction.mkOfCompact (MrC ^ n)
    have hI : ContinuousAt (fun ν : ProbabilityMeasure ℝ≥0∞ ↦ ∫ x, f x ∂(ν : Measure ℝ≥0∞)) μ' :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id f
    have ht : Tendsto (fun j ↦ ∫ x, f x ∂(rhoP lam h.le j : Measure ℝ≥0∞)) atTop
        (𝓝 (2⁻¹ * momLim n lam)) := by
      have e : ∀ j, ∫ x, f x ∂(rhoP lam h.le j : Measure ℝ≥0∞) = 2⁻¹ * mom n lam j := by
        intro j
        rw [integral_rhoP, mom_eq]
        rfl
      simp_rw [e]
      exact (mom_tendsto h n).const_mul _
    exact MapClusterPt.eq_of_tendsto hc hI ht
  refine ⟨μ, isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall fun _ ↦
    Set.mem_univ _) fun μ' _ hc ↦ ?_⟩
  have := eq_of_moments (μ := (μ' : Measure ℝ≥0∞)) (ν := (μ : Measure ℝ≥0∞))
    fun n ↦ (val μ' hc n).trans (val μ hμ n).symm
  exact Subtype.ext this

/-- The limit of the normalised posterior law. -/
noncomputable def rhoLim (lam : ℝ) : Measure ℝ≥0∞ :=
  if h : 0 < lam then ((exists_rho_limit h).choose : Measure ℝ≥0∞) else Measure.dirac 0

instance (lam : ℝ) : IsProbabilityMeasure (rhoLim lam) := by
  unfold rhoLim
  split_ifs <;> infer_instance

/-- Weak convergence of the posterior laws: integrals of continuous functions converge. -/
theorem tendsto_integral_nuMix {lam : ℝ} (h : 0 < lam) {f : ℝ≥0∞ → ℝ} (hf : Continuous f) :
    Tendsto (fun j ↦ ∫ x, f x ∂nuMix lam j) atTop (𝓝 (2 * ∫ x, f x ∂rhoLim lam)) := by
  have hs := (exists_rho_limit h).choose_spec
  let F : BoundedContinuousFunction ℝ≥0∞ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hs F).const_mul 2
  have e : ∀ j, 2 * ∫ x, F x ∂(rhoP lam h.le j : Measure ℝ≥0∞) = ∫ x, f x ∂nuMix lam j := by
    intro j
    rw [integral_rhoP]
    change 2 * (2⁻¹ * ∫ x, f x ∂nuMix lam j) = _
    ring
  simp_rw [e] at h1
  have hF : ∀ x, F x = f x := fun _ ↦ rfl
  simp_rw [hF] at h1
  simpa [rhoLim, h] using h1

theorem integral_Mr_pow_rhoLim {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    2 * ∫ x, Mr x ^ n ∂rhoLim lam = momLim n lam := by
  have h1 := tendsto_integral_nuMix h (f := fun x ↦ Mr x ^ n) (continuous_Mr.pow n)
  have e : (fun j ↦ ∫ x, Mr x ^ n ∂nuMix lam j) = mom n lam :=
    funext fun j ↦ (mom_eq n lam j).symm
  rw [e] at h1
  exact tendsto_nhds_unique h1 (mom_tendsto h n)

end LatinAsymptotics
