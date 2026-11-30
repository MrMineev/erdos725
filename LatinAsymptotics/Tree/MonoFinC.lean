import LatinAsymptotics.Tree.MonoFinB
import LatinAsymptotics.Tree.Deriv

/-!
# The planted-family inequality in terms of the marginal laws
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

theorem log_pt {l z c : ℝ} (hl : 0 < l) (hz : 0 ≤ z) (hc : 0 < c) :
    Real.log (1 + l / (c + z)) ≤ l * (Real.log (1 + (z + l) / c) / (z + l)) := by
  have hs : 0 < z + l := by linarith
  have hT : 0 < c + z + l := by linarith
  have hcz : 0 < c + z := by linarith
  have ha : 0 < c / (c + z + l) := div_pos hc hT
  have hu0 : 0 ≤ l / (z + l) := (div_pos hl hs).le
  have hu1 : 0 ≤ 1 - l / (z + l) := by
    rw [sub_nonneg, div_le_one hs]; linarith
  have key := strictConcaveOn_log_Ioi.concaveOn.2 (x := c / (c + z + l)) (y := 1)
    (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 one_pos) hu0 hu1 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at key
  have e3 : l / (z + l) * (c / (c + z + l)) + (1 - l / (z + l)) = (c + z) / (c + z + l) := by
    field_simp; ring
  rw [e3] at key
  have e1 : 1 + l / (c + z) = ((c + z) / (c + z + l))⁻¹ := by field_simp
  have e2 : 1 + (z + l) / c = (c / (c + z + l))⁻¹ := by field_simp; ring
  rw [e1, e2, Real.log_inv, Real.log_inv]
  have : l * (-Real.log (c / (c + z + l)) / (z + l))
      = -(l / (z + l) * Real.log (c / (c + z + l))) := by ring
  rw [this]; linarith

theorem mecke_pt {l Z c : ℝ≥0∞} (hl : l ≠ ∞) (hZ : Z ≠ ∞) :
    elog (l / (c + Z)) ≤ l * (elog ((Z + l) / c) / (Z + l)) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  have hs0 : Z + l ≠ 0 := by simp [hl0]
  have hsT : Z + l ≠ ∞ := ENNReal.add_ne_top.2 ⟨hZ, hl⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [ENNReal.div_zero hs0, elog_top, ENNReal.top_div_of_ne_top hsT, ENNReal.mul_top hl0]
    exact le_top
  rcases eq_or_ne c ∞ with rfl | hcT
  · simp
  have hl' : 0 < l.toReal := ENNReal.toReal_pos hl0 hl
  have hc' : 0 < c.toReal := ENNReal.toReal_pos hc0 hcT
  have hz' : 0 ≤ Z.toReal := ENNReal.toReal_nonneg
  have := log_pt hl' hz' hc'
  rw [← ENNReal.ofReal_toReal hl, ← ENNReal.ofReal_toReal hZ, ← ENNReal.ofReal_toReal hcT,
    ← ENNReal.ofReal_add hc'.le hz', ← ENNReal.ofReal_add hz' hl'.le,
    ← ENNReal.ofReal_div_of_pos (by linarith), ← ENNReal.ofReal_div_of_pos hc',
    elog_ofReal (by positivity), elog_ofReal (by positivity),
    ← ENNReal.ofReal_div_of_pos (by linarith), ← ENNReal.ofReal_mul hl'.le]
  exact ENNReal.ofReal_le_ofReal this

theorem ae_csum_ne_top (mu : ℝ) (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ]
    (hκ : ∀ᵐ x ∂κ, x ≠ ∞) : ∀ᵐ s ∂csum mu κ, s ≠ ∞ := by
  rw [ae_iff]
  simp only [not_not, Set.ofPred_eq_eq_singleton]
  have := lintegral_csum mu κ (f := ({∞} : Set ℝ≥0∞).indicator 1)
    (measurable_one.indicator (measurableSet_singleton _))
  rw [lintegral_indicator_one (measurableSet_singleton _)] at this
  rw [this]
  refine ENNReal.tsum_eq_zero.2 fun k ↦ mul_eq_zero.2 (Or.inr ?_)
  unfold sumI
  have hmeas : Measurable fun y : Fin k → ℝ≥0∞ ↦ ({∞} : Set ℝ≥0∞).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (∑ i, y i) :=
    (measurable_one.indicator (measurableSet_singleton _)).comp (measurable_finSum k)
  rw [lintegral_eq_zero_iff hmeas]
  filter_upwards [ae_iid_sum_ne_top κ (L := id) hκ k] with y hy
  simp only [id] at hy
  simp [hy]

/-- Mecke inequality for the logarithm. -/
theorem mecke_log {mu : ℝ} (hm : 0 ≤ mu) (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ]
    (hκ : ∀ᵐ x ∂κ, x ≠ ∞) (c : ℝ≥0∞) :
    ENNReal.ofReal mu * ∫⁻ l, ∫⁻ Z, elog (l / (c + Z)) ∂csum mu κ ∂κ
      ≤ ∫⁻ Z, elog (Z / c) ∂csum mu κ := by
  have hf : Measurable fun s : ℝ≥0∞ ↦ elog (s / c) / s :=
    (measurable_elog.comp (measurable_id.div_const c)).div measurable_id
  calc ENNReal.ofReal mu * ∫⁻ l, ∫⁻ Z, elog (l / (c + Z)) ∂csum mu κ ∂κ
      ≤ ENNReal.ofReal mu * ∫⁻ l, ∫⁻ Z, l * (elog ((Z + l) / c) / (Z + l)) ∂csum mu κ ∂κ := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) _
        filter_upwards [hκ] with l hl
        refine lintegral_mono_ae ?_
        filter_upwards [ae_csum_ne_top mu κ hκ] with Z hZ
        exact mecke_pt hl hZ
    _ = ∫⁻ s, s * (elog (s / c) / s) ∂csum mu κ := (mecke hm κ hf).symm
    _ ≤ ∫⁻ Z, elog (Z / c) ∂csum mu κ := lintegral_mono fun s ↦ ENNReal.mul_div_le

/-- The planted-family inequality at rates `lam` and `lam + mu`. -/
theorem score_marg {κU κD : Measure (ℝ≥0∞ × ℝ≥0∞)} [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] (hc : Consistent κU κD Prod.fst) (hU : ∀ᵐ z ∂κU, z.2 ≠ 0)
    (hD : ∀ᵐ x ∂κD, x.2 ≠ ∞) {lam mu : ℝ} (h : 0 ≤ lam) (hm : 0 ≤ mu) :
    ∫⁻ z, ∫⁻ t, elog (t / z.1) ∂csum lam (κD.map Prod.fst) ∂κU
        + ENNReal.ofReal (lam + mu) * ∫⁻ z, ∫⁻ m, ∫⁻ s, elog (m.2 / (z.2 + s))
            ∂csum (lam + mu) (κD.map Prod.snd) ∂κD ∂κU
      ≤ ∫⁻ z, ∫⁻ s, elog (s / z.2) ∂csum (lam + mu) (κD.map Prod.snd) ∂κU
        + ENNReal.ofReal lam * ∫⁻ z, ∫⁻ m, ∫⁻ t, elog (m.1 / (z.1 + t))
            ∂csum lam (κD.map Prod.fst) ∂κD ∂κU := by
  set Db := κD.map Prod.snd with hDb
  have : IsProbabilityMeasure Db := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hDb' : ∀ᵐ x ∂Db, x ≠ ∞ :=
    (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_singleton (∞ : ℝ≥0∞)).compl).2 hD
  have := csum_prob hm Db
  have := csum_prob h Db
  have H := score_sum hc hU hD (ζ := csum mu Db) (ae_csum_ne_top mu Db hDb') h
  have E1 : ∀ z : ℝ≥0∞ × ℝ≥0∞, ∫⁻ t, ∫⁻ Z, elog ((t + Z) / z.2) ∂csum mu Db ∂csum lam Db
      = ∫⁻ s, elog (s / z.2) ∂csum (lam + mu) Db := fun z ↦
    lintegral_csum_add h hm Db (f := fun s ↦ elog (s / z.2))
      (measurable_elog.comp (measurable_id.div_const _))
  have E4 : ∀ (c l : ℝ≥0∞), ∫⁻ t, ∫⁻ Z, elog (l / (c + t + Z)) ∂csum mu Db ∂csum lam Db
      = ∫⁻ s, elog (l / (c + s)) ∂csum (lam + mu) Db := fun c l ↦ by
    simp_rw [add_assoc]
    exact lintegral_csum_add h hm Db (f := fun s ↦ elog (l / (c + s)))
      (measurable_elog.comp (measurable_const.div (measurable_const.add measurable_id)))
  have E4' : ∀ z m : ℝ≥0∞ × ℝ≥0∞,
      ∫⁻ t, ∫⁻ Z, elog (m.2 / (z.2 + t + Z)) ∂csum mu Db ∂csum lam Db
        = ∫⁻ s, elog (m.2 / (z.2 + s)) ∂csum (lam + mu) Db := fun z m ↦ E4 _ _
  rw [← hDb] at H
  simp only [E1, E4'] at H
  have I : ∀ z : ℝ≥0∞ × ℝ≥0∞,
      ENNReal.ofReal mu * ∫⁻ m, ∫⁻ s, elog (m.2 / (z.2 + s)) ∂csum (lam + mu) Db ∂κD
        ≤ ∫⁻ t, ∫⁻ Z, elog (Z / (z.2 + t)) ∂csum mu Db ∂csum lam Db := fun z ↦ by
    simp_rw [← E4]
    have hj : Measurable fun p : ((ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞) × ℝ≥0∞ ↦
        elog (p.1.1.2 / (z.2 + p.1.2 + p.2)) := by fun_prop
    rw [lintegral_lintegral_swap hj.lintegral_prod_right'.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t ↦ ?_
    have hg : Measurable fun l : ℝ≥0∞ ↦ ∫⁻ Z, elog (l / (z.2 + t + Z)) ∂csum mu Db :=
      Measurable.lintegral_prod_right' (f := fun p : ℝ≥0∞ × ℝ≥0∞ ↦
        elog (p.1 / (z.2 + t + p.2))) (by fun_prop)
    have := mecke_log hm Db hDb' (z.2 + t)
    rwa [hDb, lintegral_map hg measurable_snd, ← hDb] at this
  have I' : ENNReal.ofReal mu * ∫⁻ z, ∫⁻ m, ∫⁻ s, elog (m.2 / (z.2 + s))
        ∂csum (lam + mu) Db ∂κD ∂κU
      ≤ ∫⁻ z, ∫⁻ t, ∫⁻ Z, elog (Z / (z.2 + t)) ∂csum mu Db ∂csum lam Db ∂κU := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono I
  rw [ENNReal.ofReal_add h hm, add_mul]
  exact (add_le_add le_rfl (add_le_add le_rfl I')).trans H

end LatinAsymptotics
