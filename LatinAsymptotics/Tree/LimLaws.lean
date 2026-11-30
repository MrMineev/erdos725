import LatinAsymptotics.Tree.WeakLim

/-!
# The limit laws of the likelihood ratio

`nuU = M · (nuU + nuD)` and `nuD = (1 - M) · (nuU + nuD)`, so the weak limit of `nuU + nuD` gives
weak limits `nuULim`, `nuDLim` of the two laws, and these are again consistent.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem one_sub_Mfun (x : ℝ≥0∞) : 1 - Mfun x = (1 + x)⁻¹ := by
  unfold Mfun
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.inv_le_one.2 le_self_add)

theorem measurable_one_sub_Mfun : Measurable fun x ↦ 1 - Mfun x :=
  measurable_const.sub measurable_Mfun

theorem one_sub_Mfun_mul {x : ℝ≥0∞} (hx : x ≠ ∞) : x * (1 - Mfun x) + (1 - Mfun x) = 1 := by
  rw [one_sub_Mfun]
  have h1 : (1 + x) ≠ 0 := by simp
  have h2 : (1 + x) ≠ ∞ := by simp [hx]
  calc x * (1 + x)⁻¹ + (1 + x)⁻¹ = (1 + x) * (1 + x)⁻¹ := by ring
    _ = 1 := ENNReal.mul_inv_cancel h1 h2

theorem mul_one_sub_Mfun {x : ℝ≥0∞} (hx : x ≠ ∞) : x * (1 - Mfun x) = Mfun x := by
  have h := one_sub_Mfun_mul hx
  rw [one_sub_Mfun] at h ⊢
  unfold Mfun
  exact ENNReal.eq_sub_of_add_eq (by simp) h

theorem toReal_one_sub_Mfun (x : ℝ≥0∞) : (1 - Mfun x).toReal = 1 - Mr x := by
  rw [ENNReal.toReal_sub_of_le (Mfun_le_one x) ENNReal.one_ne_top]
  rfl

section Density

variable {κU κD : Measure ℝ≥0∞}

/-- The D-law has density `1 - M` with respect to the sum of the two laws. -/
theorem Consistent.lintegral_D (h : Consistent κU κD id) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (1 - Mfun x) * f x ∂(κU + κD) = ∫⁻ x, f x ∂κD := by
  have hg : Measurable fun x ↦ (1 - Mfun x) * f x := measurable_one_sub_Mfun.mul hf
  have hs : MeasurableSet {x : ℝ≥0∞ | id x = ∞} := measurableSet_singleton ∞
  have h0 : ∫⁻ x in {x : ℝ≥0∞ | id x = ∞}, (1 - Mfun x) * f x ∂κU = 0 := by
    rw [setLIntegral_congr_fun hs (g := fun _ ↦ 0)]
    · simp
    · intro x hx
      have hx' : x = ∞ := hx
      simp [hx', Mfun_top]
  have hxg : Measurable fun x : ℝ≥0∞ ↦ id x * ((1 - Mfun x) * f x) := measurable_id.mul hg
  rw [lintegral_add_measure, h.lintegral measurable_id hg, h0, add_zero,
    ← lintegral_add_left hxg]
  refine lintegral_congr_ae ?_
  filter_upwards [h.fin] with x hx
  have hx' : x ≠ ∞ := hx
  simp only [id]
  rw [← mul_assoc, ← add_mul, one_sub_Mfun_mul hx', one_mul]

/-- The U-law has density `M` with respect to the sum of the two laws. -/
theorem Consistent.lintegral_U (h : Consistent κU κD id) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, Mfun x * f x ∂(κU + κD) = ∫⁻ x, f x ∂κU := by
  rw [lintegral_add_measure]
  exact h.bayes measurable_id hf

theorem Consistent.eq_withDensity_D (h : Consistent κU κD id) :
    κD = (κU + κD).withDensity fun x ↦ 1 - Mfun x :=
  measure_ext_lintegral fun f hf ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_one_sub_Mfun hf]
    exact (h.lintegral_D hf).symm

theorem Consistent.eq_withDensity_U (h : Consistent κU κD id) :
    κU = (κU + κD).withDensity Mfun :=
  measure_ext_lintegral fun f hf ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_Mfun hf]
    exact (h.lintegral_U hf).symm

theorem Consistent.integral_D (h : Consistent κU κD id) (f : ℝ≥0∞ → ℝ) :
    ∫ x, f x ∂κD = ∫ x, (1 - Mr x) * f x ∂(κU + κD) := by
  conv_lhs => rw [h.eq_withDensity_D]
  rw [integral_withDensity_eq_integral_toReal_smul measurable_one_sub_Mfun
    (Eventually.of_forall fun x ↦ lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)]
  simp only [toReal_one_sub_Mfun, smul_eq_mul]

theorem Consistent.integral_U (h : Consistent κU κD id) (f : ℝ≥0∞ → ℝ) :
    ∫ x, f x ∂κU = ∫ x, Mr x * f x ∂(κU + κD) := by
  conv_lhs => rw [h.eq_withDensity_U]
  rw [integral_withDensity_eq_integral_toReal_smul measurable_Mfun
    (Eventually.of_forall fun x ↦ (Mfun_ne_top x).lt_top)]
  rfl

end Density

/-- The limit of the U-law as the height tends to infinity. -/
noncomputable def nuULim (lam : ℝ) : Measure ℝ≥0∞ :=
  (rhoLim lam).withDensity fun x ↦ 2 * Mfun x

/-- The limit of the D-law as the height tends to infinity. -/
noncomputable def nuDLim (lam : ℝ) : Measure ℝ≥0∞ :=
  (rhoLim lam).withDensity fun x ↦ 2 * (1 - Mfun x)

theorem integral_nuULim (lam : ℝ) (f : ℝ≥0∞ → ℝ) :
    ∫ x, f x ∂nuULim lam = 2 * ∫ x, Mr x * f x ∂rhoLim lam := by
  rw [nuULim, integral_withDensity_eq_integral_toReal_smul (measurable_Mfun.const_mul 2)
    (Eventually.of_forall fun x ↦ ENNReal.mul_lt_top (by simp) (Mfun_ne_top x).lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_mul, smul_eq_mul, Mr]
  simp [mul_assoc]

theorem integral_nuDLim (lam : ℝ) (f : ℝ≥0∞ → ℝ) :
    ∫ x, f x ∂nuDLim lam = 2 * ∫ x, (1 - Mr x) * f x ∂rhoLim lam := by
  rw [nuDLim, integral_withDensity_eq_integral_toReal_smul (measurable_one_sub_Mfun.const_mul 2)
    (Eventually.of_forall fun x ↦ ENNReal.mul_lt_top (by simp)
      (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [ENNReal.toReal_mul, smul_eq_mul, toReal_one_sub_Mfun]
  simp [mul_assoc]

/-- Weak convergence of the U-laws. -/
theorem tendsto_integral_nuU {lam : ℝ} (h : 0 < lam) {f : ℝ≥0∞ → ℝ} (hf : Continuous f) :
    Tendsto (fun j ↦ ∫ x, f x ∂nuU lam j) atTop (𝓝 (∫ x, f x ∂nuULim lam)) := by
  rw [integral_nuULim]
  have e : ∀ j, ∫ x, f x ∂nuU lam j = ∫ x, Mr x * f x ∂nuMix lam j := fun j ↦
    (nu_consistent h j).integral_U f
  simp_rw [e]
  exact tendsto_integral_nuMix h (continuous_Mr.mul hf)

/-- Weak convergence of the D-laws. -/
theorem tendsto_integral_nuD {lam : ℝ} (h : 0 < lam) {f : ℝ≥0∞ → ℝ} (hf : Continuous f) :
    Tendsto (fun j ↦ ∫ x, f x ∂nuD lam j) atTop (𝓝 (∫ x, f x ∂nuDLim lam)) := by
  rw [integral_nuDLim]
  have e : ∀ j, ∫ x, f x ∂nuD lam j = ∫ x, (1 - Mr x) * f x ∂nuMix lam j := fun j ↦
    (nu_consistent h j).integral_D f
  simp_rw [e]
  exact tendsto_integral_nuMix h ((continuous_const.sub continuous_Mr).mul hf)

instance nuULim_finite (lam : ℝ) : IsFiniteMeasure (nuULim lam) := by
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ x, 2 * Mfun x ∂rhoLim lam ≤ ∫⁻ _, 2 ∂rhoLim lam :=
        lintegral_mono fun x ↦ by simpa using mul_le_mul_right (Mfun_le_one x) (2 : ℝ≥0∞)
    _ < ∞ := by simp

instance nuDLim_finite (lam : ℝ) : IsFiniteMeasure (nuDLim lam) := by
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc ∫⁻ x, 2 * (1 - Mfun x) ∂rhoLim lam ≤ ∫⁻ _, 2 ∂rhoLim lam :=
        lintegral_mono fun x ↦ by
          simpa using mul_le_mul_right (tsub_le_self : 1 - Mfun x ≤ 1) (2 : ℝ≥0∞)
    _ < ∞ := by simp

private theorem prob_of_tendsto {μ : Measure ℝ≥0∞} [IsFiniteMeasure μ] {κ : ℕ → Measure ℝ≥0∞}
    (hκ : ∀ j, IsProbabilityMeasure (κ j))
    (ht : Tendsto (fun j ↦ ∫ _, (1 : ℝ) ∂κ j) atTop (𝓝 (∫ _, (1 : ℝ) ∂μ))) :
    IsProbabilityMeasure μ := by
  have e : ∀ j, ∫ _, (1 : ℝ) ∂κ j = 1 := fun j ↦ by
    have := hκ j
    simp
  simp_rw [e] at ht
  have h1 : ∫ _, (1 : ℝ) ∂μ = 1 := (tendsto_nhds_unique tendsto_const_nhds ht).symm
  rw [integral_const, smul_eq_mul, mul_one] at h1
  constructor
  have h2 : (μ Set.univ).toReal = 1 := h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), h2, ENNReal.ofReal_one]

theorem nuULim_prob {lam : ℝ} (h : 0 < lam) : IsProbabilityMeasure (nuULim lam) :=
  prob_of_tendsto (fun j ↦ (nu_prob h.le j).1) (tendsto_integral_nuU h continuous_const)

theorem nuDLim_prob {lam : ℝ} (h : 0 < lam) : IsProbabilityMeasure (nuDLim lam) :=
  prob_of_tendsto (fun j ↦ (nu_prob h.le j).2) (tendsto_integral_nuD h continuous_const)

/-- The limit laws are consistent: `nuULim = ℓ · nuDLim` on `ℓ < ∞`. -/
theorem nuLim_consistent (lam : ℝ) : Consistent (nuULim lam) (nuDLim lam) id := by
  have hs : MeasurableSet {x : ℝ≥0∞ | id x ≠ ∞} := (measurableSet_singleton ∞).compl
  have hU : Measurable fun x : ℝ≥0∞ ↦ 2 * Mfun x := measurable_Mfun.const_mul 2
  have hD : Measurable fun x : ℝ≥0∞ ↦ 2 * (1 - Mfun x) := measurable_one_sub_Mfun.const_mul 2
  constructor
  · rw [nuDLim, ae_withDensity_iff hD]
    refine Eventually.of_forall fun x hx ↦ ?_
    intro hx'
    have : x = ∞ := hx'
    simp [this, Mfun_top] at hx
  · refine measure_ext_lintegral fun f hf ↦ ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ measurable_id hf, nuDLim,
      lintegral_withDensity_eq_lintegral_mul _ hD (measurable_id.mul hf),
      ← lintegral_indicator hs, nuULim,
      lintegral_withDensity_eq_lintegral_mul _ hU (hf.indicator hs)]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, id]
    by_cases hx : x = ∞
    · simp [hx, Mfun_top]
    · have hm : x ∈ {x : ℝ≥0∞ | x ≠ ∞} := hx
      rw [Set.indicator_of_mem hm]
      calc 2 * Mfun x * f x = 2 * (x * (1 - Mfun x)) * f x := by rw [mul_one_sub_Mfun hx]
        _ = 2 * (1 - Mfun x) * (x * f x) := by ring

end LatinAsymptotics
