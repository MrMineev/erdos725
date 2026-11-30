import LatinAsymptotics.Tree.Bethe
import LatinAsymptotics.Tree.Mecke
import LatinAsymptotics.Tree.Weak

/-!
# The Bethe functional

For a law `ν` on `[0, ∞]` with mean at most one, `Psi lam ν ν' = E log (1 + σ σ' / lam)` for
independent compound Poisson sums of `ν` and `ν'`, and `Bf lam ν ν' = E log (1 + ℓ ℓ' / lam)`.
Both have Laplace forms, and the limit law satisfies `J = Û · e`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

/-- A probability law on `[0, ∞]` with mean at most one. -/
structure GoodLaw (ν : Measure ℝ≥0∞) : Prop where
  prob : IsProbabilityMeasure ν
  mean : ∫⁻ y, y ∂ν ≤ 1

theorem top_of_lintegral {μ : Measure ℝ≥0∞} (h : ∫⁻ y, y ∂μ ≠ ∞) : μ {∞} = 0 := by
  have := ae_lt_top measurable_id h
  rw [ae_iff] at this
  simpa using this

theorem GoodLaw.top {ν : Measure ℝ≥0∞} (h : GoodLaw ν) : ν {∞} = 0 :=
  top_of_lintegral ((h.mean.trans_lt ENNReal.one_lt_top).ne)

theorem nuDLim_good {lam : ℝ} (h : 0 < lam) : GoodLaw (nuDLim lam) := by
  have hU := nuULim_prob h
  refine ⟨nuDLim_prob h, ?_⟩
  have e := (nuLim_consistent lam).eq
  have : ∫⁻ y, y ∂nuDLim lam = (nuDLim lam).withDensity id Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ]; simp
  rw [this, ← e, Measure.restrict_apply MeasurableSet.univ]
  exact prob_le_one

/-- `y ↦ lam / y`. -/
noncomputable def iv (lam : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal lam / y

theorem measurable_iv (lam : ℝ) : Measurable (iv lam) := measurable_const.div measurable_id

theorem iv_iv {lam : ℝ} (h : 0 < lam) (y : ℝ≥0∞) : iv lam (iv lam y) = y :=
  ENNReal.div_div_cancel (by simpa using h) ENNReal.ofReal_ne_top

theorem iv_eq_zero {lam : ℝ} (h : 0 < lam) {y : ℝ≥0∞} : iv lam y = 0 ↔ y = ∞ := by
  simp [iv, ENNReal.div_eq_zero_iff, h.not_ge]

theorem map_iv_zero {lam : ℝ} (h : 0 < lam) (μ : Measure ℝ≥0∞) (hμ : μ {∞} = 0) :
    μ.map (iv lam) {0} = 0 := by
  rw [Measure.map_apply (measurable_iv lam) (measurableSet_singleton 0)]
  have : iv lam ⁻¹' {0} = {∞} := by
    ext y; simp [iv_eq_zero h]
  rw [this, hμ]

theorem csum_good_top {lam : ℝ} (h : 0 ≤ lam) {ν : Measure ℝ≥0∞} (hν : GoodLaw ν) :
    csum lam ν {∞} = 0 := by
  have := hν.prob
  refine top_of_lintegral ?_
  rw [lintegral_csum_id h ν]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hν.mean.trans_lt ENNReal.one_lt_top).ne)

/-- The law of `lam / σ`, with `σ` a compound Poisson sum. -/
noncomputable def Ulaw (lam : ℝ) (ν : Measure ℝ≥0∞) : Measure ℝ≥0∞ := (csum lam ν).map (iv lam)

/-- The law of `lam / ℓ`. -/
noncomputable def Jlaw (lam : ℝ) (ν : Measure ℝ≥0∞) : Measure ℝ≥0∞ := ν.map (iv lam)

theorem Ulaw_eq (lam : ℝ) (ν : Measure ℝ≥0∞) : Ulaw lam ν = parentU lam ν (ellMap lam) :=
  parentU_map lam ν (fun k ↦ measurable_finSum k) (measurable_iv lam)

theorem nuULim_eq {lam : ℝ} (h : 0 < lam) : nuULim lam = Ulaw lam (nuDLim lam) := by
  rw [Ulaw_eq, ← nuULim_fixed h]

/-- `E log (1 + σ σ' / lam)`. -/
noncomputable def Psi (lam : ℝ) (ν ν' : Measure ℝ≥0∞) : ℝ≥0∞ := Kf (Ulaw lam ν') (csum lam ν)

/-- `E log (1 + ℓ ℓ' / lam)`. -/
noncomputable def Bf (lam : ℝ) (ν ν' : Measure ℝ≥0∞) : ℝ≥0∞ := Kf (Jlaw lam ν') ν

theorem div_iv {lam : ℝ} (h : 0 < lam) (b x : ℝ≥0∞) : b / iv lam x = b * x / ENNReal.ofReal lam := by
  rw [iv, div_eq_mul_inv b, ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (by simpa using h)), mul_div_assoc]

theorem Kf_map_iv {lam : ℝ} (h : 0 < lam) (α β : Measure ℝ≥0∞) :
    Kf (α.map (iv lam)) β = ∫⁻ b, ∫⁻ x, elog (b * x / ENNReal.ofReal lam) ∂α ∂β := by
  unfold Kf
  refine lintegral_congr fun b ↦ ?_
  rw [lintegral_map (f := fun x ↦ elog (b / x))
    (measurable_elog.comp (measurable_const.div measurable_id)) (measurable_iv lam)]
  simp_rw [div_iv h]

theorem Kf_map_iv_comm {lam : ℝ} (h : 0 < lam) (α β : Measure ℝ≥0∞) [SFinite α] [SFinite β] :
    Kf (α.map (iv lam)) β = Kf (β.map (iv lam)) α := by
  rw [Kf_map_iv h, Kf_map_iv h, lintegral_lintegral_swap]
  · simp_rw [mul_comm]
  · exact (measurable_elog.comp ((measurable_fst.mul measurable_snd).div_const _)).aemeasurable

theorem Psi_comm {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    Psi lam ν ν' = Psi lam ν' ν := by
  have := hν.prob
  have := hν'.prob
  have := csum_prob h.le ν
  have := csum_prob h.le ν'
  exact Kf_map_iv_comm h _ _

theorem Bf_comm {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    Bf lam ν ν' = Bf lam ν' ν := by
  have := hν.prob
  have := hν'.prob
  exact Kf_map_iv_comm h _ _

theorem lintegral_inv_map_iv {lam : ℝ} (h : 0 < lam) (μ : Measure ℝ≥0∞) :
    ∫⁻ x, x⁻¹ ∂μ.map (iv lam) = (∫⁻ y, y ∂μ) / ENNReal.ofReal lam := by
  rw [lintegral_map measurable_inv (measurable_iv lam)]
  have : ∀ y, (iv lam y)⁻¹ = y * (ENNReal.ofReal lam)⁻¹ := fun y ↦ by
    rw [iv, ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top) (Or.inr (by simpa using h)),
      div_eq_mul_inv]
  simp_rw [this]
  rw [div_eq_mul_inv]
  exact lintegral_mul_const _ measurable_id

theorem Psi_le {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    Psi lam ν ν' ≤ ENNReal.ofReal lam := by
  have := hν.prob
  have := hν'.prob
  have h0 : ENNReal.ofReal lam ≠ 0 := by simpa using h
  refine (Kf_le _ _).trans ?_
  rw [Ulaw, lintegral_inv_map_iv h, lintegral_csum_id h.le, lintegral_csum_id h.le]
  have e : ENNReal.ofReal lam * (∫⁻ l, l ∂ν') / ENNReal.ofReal lam = ∫⁻ l, l ∂ν' := by
    rw [mul_comm, ENNReal.mul_div_cancel_right h0 ENNReal.ofReal_ne_top]
  rw [e]
  calc ENNReal.ofReal lam * (∫⁻ l, l ∂ν) * ∫⁻ l, l ∂ν'
      ≤ ENNReal.ofReal lam * 1 * 1 := by gcongr <;> first | exact hν.mean | exact hν'.mean
    _ = ENNReal.ofReal lam := by simp

theorem Bf_le {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    Bf lam ν ν' ≤ (ENNReal.ofReal lam)⁻¹ := by
  refine (Kf_le _ _).trans ?_
  rw [Jlaw, lintegral_inv_map_iv h, div_eq_mul_inv]
  calc (∫⁻ l, l ∂ν) * ((∫⁻ l, l ∂ν') * (ENNReal.ofReal lam)⁻¹)
      ≤ 1 * (1 * (ENNReal.ofReal lam)⁻¹) := by gcongr <;> first | exact hν.mean | exact hν'.mean
    _ = _ := by simp

theorem Psi_laplace {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    Psi lam ν ν' = ∫⁻ τ in Ioi (0 : ℝ),
      Lap (Ulaw lam ν') τ * (1 - Lap (csum lam ν) τ) / ENNReal.ofReal τ := by
  have := hν.prob
  have := hν'.prob
  have := csum_prob h.le ν
  have := csum_prob h.le ν'
  have : IsProbabilityMeasure (Ulaw lam ν') :=
    Measure.isProbabilityMeasure_map (measurable_iv lam).aemeasurable
  exact Kf_laplace _ _ (map_iv_zero h _ (csum_good_top h.le hν')) (csum_good_top h.le hν)

theorem Bf_laplace {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    Bf lam ν ν' = ∫⁻ τ in Ioi (0 : ℝ),
      Lap (Jlaw lam ν') τ * (1 - Lap ν τ) / ENNReal.ofReal τ := by
  have := hν.prob
  have := hν'.prob
  have : IsProbabilityMeasure (Jlaw lam ν') :=
    Measure.isProbabilityMeasure_map (measurable_iv lam).aemeasurable
  exact Kf_laplace _ _ (map_iv_zero h _ hν'.top) hν.top

/-- The fixed-point equation of the limit law in Laplace form: `J = Û · e`. -/
theorem Lap_Jlaw_nuDLim {lam : ℝ} (h : 0 < lam) (τ : ℝ) :
    Lap (Jlaw lam (nuDLim lam)) τ
      = Lap (Ulaw lam (nuDLim lam)) τ * Lap (csum lam (nuDLim lam)) τ := by
  have hD := nuDLim_prob h
  have hU := nuULim_prob h
  have hm : Measurable fun y ↦ ee τ (iv lam y) := (measurable_ee_right τ).comp (measurable_iv lam)
  rw [Lap, Jlaw, lintegral_map (measurable_ee_right τ) (measurable_iv lam)]
  conv_lhs => rw [nuDLim_fixed h]
  rw [lintegral_parentD lam _ _ (measurable_ellMap lam) hm, ← nuULim_eq h]
  have e : ∀ k, ∫⁻ z, ∫⁻ y, ee τ (iv lam (ellMap lam (k + 1) (Fin.cons z y)))
      ∂iid (nuDLim lam) k ∂nuULim lam = Lap (nuULim lam) τ * sumI (nuDLim lam) k (ee τ) := by
    intro k
    have : ∀ (z : ℝ≥0∞) (y : Fin k → ℝ≥0∞),
        ee τ (iv lam (ellMap lam (k + 1) (Fin.cons z y))) = ee τ z * ee τ (∑ i, y i) := by
      intro z y
      have : ellMap lam (k + 1) (Fin.cons z y) = iv lam (z + ∑ i, y i) := by
        simp [ellMap, iv, Fin.sum_univ_succ]
      rw [this, iv_iv h, ee_add]
    simp_rw [this]
    have : ∀ z : ℝ≥0∞, ∫⁻ y, ee τ z * ee τ (∑ i, y i) ∂iid (nuDLim lam) k
        = ee τ z * sumI (nuDLim lam) k (ee τ) := fun z ↦
      lintegral_const_mul _ ((measurable_ee_right τ).comp (measurable_finSum k))
    simp_rw [this]
    exact lintegral_mul_const _ (measurable_ee_right τ)
  simp_rw [e]
  have e2 : ∀ k, poWe lam k * (Lap (nuULim lam) τ * sumI (nuDLim lam) k (ee τ))
      = Lap (nuULim lam) τ * (poWe lam k * sumI (nuDLim lam) k (ee τ)) := fun k ↦ by ring
  simp_rw [e2]
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact (lintegral_csum lam _ (measurable_ee_right τ)).symm

end LatinAsymptotics
