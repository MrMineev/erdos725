import LatinAsymptotics.Tree.DerivPt
import LatinAsymptotics.Tree.Mecke
import LatinAsymptotics.Tree.Remainder
import LatinAsymptotics.Tree.PoBin

/-!
# The derivative in the rate of the Bethe functional at a fixed law (lower bound)
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

attribute [fun_prop] measurable_elog measurable_iv

theorem ae_ne_top' {μ : Measure ℝ≥0∞} (hμ : μ {∞} = 0) : ∀ᵐ x ∂μ, x ≠ ∞ := by
  rw [ae_iff]; simpa using hμ

theorem csum_one_le (h : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Measurable g) : poWe h 1 * ∫⁻ l, g l ∂ν ≤ ∫⁻ z, g z ∂csum h ν := by
  rw [lintegral_csum h ν hg]
  have : sumI ν 1 g = ∫⁻ l, g l ∂ν := by
    rw [sumI_succ ν 0 hg]; simp [sumI_zero]
  rw [← this]
  exact ENNReal.le_tsum 1

section
variable {lam h : ℝ} {ν : Measure ℝ≥0∞}

/-- `E log(1 + t σ / M)`. -/
noncomputable def Pf (lam M : ℝ) (ν : Measure ℝ≥0∞) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ σ, elog (t * σ / ENNReal.ofReal M) ∂csum lam ν

/-- `E log(1 + ℓ t / (M + σ t))`. -/
noncomputable def Rf (lam M : ℝ) (ν : Measure ℝ≥0∞) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ σ, ∫⁻ l, elog (l * t / (ENNReal.ofReal M + σ * t)) ∂ν ∂csum lam ν

theorem measurable_Pf (lam M : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (hlam : 0 ≤ lam) :
    Measurable (Pf lam M ν) := by
  have := csum_prob hlam ν
  have : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ elog (p.1 * p.2 / ENNReal.ofReal M) := by fun_prop
  exact this.lintegral_prod_right'

theorem measurable_Rf_inner (M : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦
      ∫⁻ l, elog (l * p.1 / (ENNReal.ofReal M + p.2 * p.1)) ∂ν := by
  have : Measurable fun r : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦
      elog (r.2 * r.1.1 / (ENNReal.ofReal M + r.1.2 * r.1.1)) := by fun_prop
  exact this.lintegral_prod_right'

theorem measurable_Rf (lam M : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (hlam : 0 ≤ lam) :
    Measurable (Rf lam M ν) := by
  have := csum_prob hlam ν
  exact (measurable_Rf_inner M ν).lintegral_prod_right'

theorem stepA (hlam : 0 < lam) (hh : 0 ≤ h) (hν : GoodLaw ν) {t : ℝ≥0∞} (ht : t ≠ ∞) :
    Pf lam (lam + h) ν t + poWe h 1 * Rf lam (lam + h) ν t
      ≤ ∫⁻ s, elog (t * s / ENNReal.ofReal (lam + h)) ∂csum (lam + h) ν := by
  have := hν.prob
  have := csum_prob hlam.le ν
  have := csum_prob hh ν
  have hμ : 0 < lam + h := by linarith
  obtain ⟨t, ht0, rfl⟩ := exists_ofReal ht
  have m0 : Measurable fun s : ℝ≥0∞ ↦
      elog (ENNReal.ofReal t * s / ENNReal.ofReal (lam + h)) := by fun_prop
  rw [← lintegral_csum_add hlam.le hh ν m0, Pf, Rf]
  calc _ ≤ ∫⁻ σ, elog (ENNReal.ofReal t * σ / ENNReal.ofReal (lam + h))
        + poWe h 1 * ∫⁻ l, elog (l * ENNReal.ofReal t
          / (ENNReal.ofReal (lam + h) + σ * ENNReal.ofReal t)) ∂ν ∂csum lam ν := by
        rw [lintegral_add_left m0]
        exact add_le_add le_rfl (lintegral_const_mul_le _ _)
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with σ hσ
      obtain ⟨a, ha, rfl⟩ := exists_ofReal hσ
      have mg : Measurable fun z : ℝ≥0∞ ↦ elog (z * ENNReal.ofReal t
          / (ENNReal.ofReal (lam + h) + ENNReal.ofReal a * ENNReal.ofReal t)) := by fun_prop
      calc _ ≤ ∫⁻ z, (elog (ENNReal.ofReal t * ENNReal.ofReal a / ENNReal.ofReal (lam + h))
            + elog (z * ENNReal.ofReal t
              / (ENNReal.ofReal (lam + h) + ENNReal.ofReal a * ENNReal.ofReal t))) ∂csum h ν := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
            exact add_le_add le_rfl (csum_one_le h ν mg)
        _ = _ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_ne_top' (csum_good_top hh hν)] with z hz
          obtain ⟨z, hz0, rfl⟩ := exists_ofReal hz
          rw [mul_comm (ENNReal.ofReal t) (ENNReal.ofReal a + ENNReal.ofReal z),
            mul_comm (ENNReal.ofReal t) (ENNReal.ofReal a)]
          exact (pt_a hμ ha hz0 ht0).symm

theorem Rf_mono (hlam : 0 < lam) (hh : 0 ≤ h) (hν : GoodLaw ν) :
    ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν ≤ ∫⁻ t, Rf lam (lam + h) ν t ∂csum (lam + h) ν := by
  have := hν.prob
  have := csum_prob hlam.le ν
  have := csum_prob hh ν
  have hμ : 0 < lam + h := by linarith
  rw [← lintegral_csum_add hlam.le hh ν (measurable_Rf lam (lam + h) ν hlam.le)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with t ht
  obtain ⟨t, ht0, rfl⟩ := exists_ofReal ht
  calc Rf lam (lam + h) ν (ENNReal.ofReal t)
      = ∫⁻ _, Rf lam (lam + h) ν (ENNReal.ofReal t) ∂csum h ν := by simp
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_ne_top' (csum_good_top hh hν)] with z hz
      obtain ⟨z, hz0, rfl⟩ := exists_ofReal hz
      unfold Rf
      refine lintegral_mono_ae ?_
      filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with σ hσ
      obtain ⟨a, ha, rfl⟩ := exists_ofReal hσ
      refine lintegral_mono_ae ?_
      filter_upwards [ae_ne_top' hν.top] with l hl
      obtain ⟨l, hl0, rfl⟩ := exists_ofReal hl
      rw [← ENNReal.ofReal_add ht0 hz0]
      exact pt_b hμ ha hl0 ht0 (by linarith)

/-- `Ψ` in product form. -/
theorem Psi_eq (hlam : 0 < lam) (ν : Measure ℝ≥0∞) :
    Psi lam ν ν = ∫⁻ t, Pf lam lam ν t ∂csum lam ν := by
  rw [Psi, Ulaw, Kf_map_iv hlam]; rfl

theorem Psi_ge (hlam : 0 < lam) (hh : 0 ≤ h) (hν : GoodLaw ν) :
    ∫⁻ t, Pf lam (lam + h) ν t ∂csum lam ν
        + 2 * (poWe h 1 * ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν)
      ≤ Psi (lam + h) ν ν := by
  have := hν.prob
  have := csum_prob hlam.le ν
  have hμ : 0 < lam + h := by linarith
  have := csum_prob hμ.le ν
  have mP := measurable_Pf lam (lam + h) ν hlam.le
  have mR := measurable_Rf lam (lam + h) ν hlam.le
  have s1 : ∫⁻ t, Pf lam (lam + h) ν t ∂csum (lam + h) ν
        + poWe h 1 * ∫⁻ t, Rf lam (lam + h) ν t ∂csum (lam + h) ν ≤ Psi (lam + h) ν ν := by
    rw [Psi_eq hμ]
    calc _ ≤ ∫⁻ t, Pf lam (lam + h) ν t + poWe h 1 * Rf lam (lam + h) ν t ∂csum (lam + h) ν := by
          rw [lintegral_add_left mP]
          exact add_le_add le_rfl (lintegral_const_mul_le _ _)
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_ne_top' (csum_good_top hμ.le hν)] with t ht
        exact stepA hlam hh hν ht
  have s2 : ∫⁻ t, Pf lam (lam + h) ν t ∂csum lam ν
        + poWe h 1 * ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν
      ≤ ∫⁻ t, Pf lam (lam + h) ν t ∂csum (lam + h) ν := by
    have hsw : ∫⁻ t, Pf lam (lam + h) ν t ∂csum (lam + h) ν
        = ∫⁻ σ, ∫⁻ t, elog (σ * t / ENNReal.ofReal (lam + h)) ∂csum (lam + h) ν ∂csum lam ν := by
      unfold Pf
      rw [lintegral_lintegral_swap]
      · simp_rw [mul_comm]
      · exact Measurable.aemeasurable (by fun_prop)
    rw [hsw]
    calc _ ≤ ∫⁻ t, Pf lam (lam + h) ν t + poWe h 1 * Rf lam (lam + h) ν t ∂csum lam ν := by
          rw [lintegral_add_left mP]
          exact add_le_add le_rfl (lintegral_const_mul_le _ _)
      _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with t ht
        exact stepA hlam hh hν ht
  have s3 := Rf_mono hlam hh hν
  calc _ = (∫⁻ t, Pf lam (lam + h) ν t ∂csum lam ν
        + poWe h 1 * ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν)
        + poWe h 1 * ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν := by ring
    _ ≤ _ := (add_le_add s2 (by gcongr)).trans s1

theorem lint2_lin (μ1 μ2 : Measure ℝ≥0∞) [SFinite μ1] [SFinite μ2]
    {F : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (G : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (hF : Measurable F) {c d : ℝ≥0∞}
    (hc : c ≠ ∞) (hd : d ≠ ∞) :
    ∫⁻ t, ∫⁻ σ, (c * F (t, σ) + d * G (t, σ)) ∂μ2 ∂μ1
      = c * ∫⁻ t, ∫⁻ σ, F (t, σ) ∂μ2 ∂μ1 + d * ∫⁻ t, ∫⁻ σ, G (t, σ) ∂μ2 ∂μ1 := by
  have e : ∀ t, ∫⁻ σ, (c * F (t, σ) + d * G (t, σ)) ∂μ2
      = c * ∫⁻ σ, F (t, σ) ∂μ2 + d * ∫⁻ σ, G (t, σ) ∂μ2 := fun t ↦ by
    rw [lintegral_add_left (f := fun σ ↦ c * F (t, σ))
        ((hF.comp measurable_prodMk_left).const_mul c),
      lintegral_const_mul' _ _ hc, lintegral_const_mul' _ _ hd]
  simp_rw [e]
  rw [lintegral_add_left (hF.lintegral_prod_right'.const_mul c), lintegral_const_mul' _ _ hc,
    lintegral_const_mul' _ _ hd]

/-- `E σσ' / (lam (lam + σσ'))`. -/
noncomputable def QPsi (lam : ℝ) (ν : Measure ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, ∫⁻ σ, t * σ / (ENNReal.ofReal lam * (ENNReal.ofReal lam + t * σ)) ∂csum lam ν ∂csum lam ν

/-- `E ℓℓ' / (lam + ℓℓ')`. -/
noncomputable def QB (lam : ℝ) (ν : Measure ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ b, ∫⁻ x, b * x / (ENNReal.ofReal lam + b * x) ∂ν ∂ν

/-- `E log(1 + ℓ / (lam/σ' + σ))`. -/
noncomputable def RR0 (lam : ℝ) (ν : Measure ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t, ∫⁻ σ, ∫⁻ l, elog (l / (iv lam t + σ)) ∂ν ∂csum lam ν ∂csum lam ν

theorem Psi_c (hlam : 0 < lam) (hh : 0 ≤ h) (hν : GoodLaw ν) :
    Psi lam ν ν ≤ ∫⁻ t, Pf lam (lam + h) ν t ∂csum lam ν + ENNReal.ofReal h * QPsi lam ν := by
  have := hν.prob
  have := csum_prob hlam.le ν
  have mF : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ elog (p.1 * p.2 / ENNReal.ofReal (lam + h)) := by
    fun_prop
  have key := lint2_lin (csum lam ν) (csum lam ν)
    (fun p ↦ p.1 * p.2 / (ENNReal.ofReal lam * (ENNReal.ofReal lam + p.1 * p.2))) mF
    ENNReal.one_ne_top (ENNReal.ofReal_ne_top (r := h))
  simp only [one_mul] at key
  rw [Psi_eq hlam]
  unfold Pf QPsi
  rw [← key]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with t ht
  obtain ⟨t, ht0, rfl⟩ := exists_ofReal ht
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with σ hσ
  obtain ⟨a, ha, rfl⟩ := exists_ofReal hσ
  exact pt_c hlam hh ht0 ha

theorem Rf_d (hlam : 0 < lam) (hh : 0 ≤ h) (hν : GoodLaw ν) :
    ENNReal.ofReal (lam / (lam + h)) * RR0 lam ν ≤ ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν := by
  have := hν.prob
  unfold RR0 Rf
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with t ht
  obtain ⟨t, ht0, rfl⟩ := exists_ofReal ht
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' (csum_good_top hlam.le hν)] with σ hσ
  obtain ⟨a, ha, rfl⟩ := exists_ofReal hσ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' hν.top] with l hl
  obtain ⟨l, hl0, rfl⟩ := exists_ofReal hl
  exact pt_d hlam hh ha ht0 hl0

/-- `B` in product form. -/
theorem Bf_eq {L : ℝ} (hL : 0 < L) (ν : Measure ℝ≥0∞) :
    Bf L ν ν = ∫⁻ b, ∫⁻ x, elog (b * x / ENNReal.ofReal L) ∂ν ∂ν := by
  rw [Bf, Jlaw, Kf_map_iv hL]

theorem Bf_c (hlam : 0 < lam) (hh : 0 ≤ h) (hν : GoodLaw ν) :
    ENNReal.ofReal (lam + h) * Bf (lam + h) ν ν + ENNReal.ofReal h * QB lam ν
      ≤ ENNReal.ofReal (lam + h) * Bf lam ν ν := by
  have := hν.prob
  have hμ : 0 < lam + h := by linarith
  have mF : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ elog (p.1 * p.2 / ENNReal.ofReal (lam + h)) := by
    fun_prop
  have key := lint2_lin ν ν
    (fun p ↦ p.1 * p.2 / (ENNReal.ofReal lam + p.1 * p.2)) mF
    (ENNReal.ofReal_ne_top (r := lam + h)) (ENNReal.ofReal_ne_top (r := h))
  rw [Bf_eq hμ, Bf_eq hlam]
  unfold QB
  rw [← key, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' hν.top] with t ht
  obtain ⟨t, ht0, rfl⟩ := exists_ofReal ht
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_top' hν.top] with σ hσ
  obtain ⟨a, ha, rfl⟩ := exists_ofReal hσ
  exact pt_e hlam hh ht0 ha

theorem QB_le_one (lam : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] : QB lam ν ≤ 1 := by
  unfold QB
  calc _ ≤ ∫⁻ _, ∫⁻ _, (1 : ℝ≥0∞) ∂ν ∂ν :=
        lintegral_mono fun b ↦ lintegral_mono fun x ↦
          ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
    _ = 1 := by simp

end

/-- The fixed-point equation of the limit law, in integral form. -/
theorem lintegral_nuDLim_fix {lam : ℝ} (h : 0 < lam) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂nuDLim lam
      = ∫⁻ t, ∫⁻ σ, f (iv lam (iv lam t + σ)) ∂csum lam (nuDLim lam) ∂csum lam (nuDLim lam) := by
  have hD := nuDLim_prob h
  have hU := nuULim_prob h
  have := csum_prob h.le (nuDLim lam)
  conv_lhs => rw [nuDLim_fixed h]
  rw [lintegral_parentD lam _ _ (measurable_ellMap lam) hf]
  have mj : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (iv lam (p.1 + p.2)) := by fun_prop
  have e : ∀ k, ∫⁻ z, ∫⁻ y, f (ellMap lam (k + 1) (Fin.cons z y)) ∂iid (nuDLim lam) k ∂nuULim lam
      = ∫⁻ z, sumI (nuDLim lam) k (fun s ↦ f (iv lam (z + s))) ∂nuULim lam := by
    intro k
    refine lintegral_congr fun z ↦ ?_
    unfold sumI
    refine lintegral_congr fun y ↦ ?_
    simp [ellMap, iv, Fin.sum_univ_succ]
  simp_rw [e]
  have e2 : ∀ k, poWe lam k * ∫⁻ z, sumI (nuDLim lam) k (fun s ↦ f (iv lam (z + s))) ∂nuULim lam
      = ∫⁻ z, poWe lam k * sumI (nuDLim lam) k (fun s ↦ f (iv lam (z + s))) ∂nuULim lam :=
    fun k ↦ (lintegral_const_mul _ (measurable_sumI _ k mj)).symm
  simp_rw [e2]
  rw [← lintegral_tsum fun k ↦ ((measurable_sumI _ k mj).const_mul _).aemeasurable]
  have e3 : ∀ z, ∑' k, poWe lam k * sumI (nuDLim lam) k (fun s ↦ f (iv lam (z + s)))
      = ∫⁻ s, f (iv lam (z + s)) ∂csum lam (nuDLim lam) := fun z ↦
    (lintegral_csum lam _ (f := fun s ↦ f (iv lam (z + s))) (by fun_prop)).symm
  simp_rw [e3]
  rw [nuULim_eq h, Ulaw, lintegral_map mj.lintegral_prod_right' (measurable_iv lam)]

theorem RR0_eq {lam : ℝ} (h : 0 < lam) : RR0 lam (nuDLim lam) = Bf lam (nuDLim lam) (nuDLim lam) := by
  have hD := nuDLim_prob h
  have := csum_prob h.le (nuDLim lam)
  rw [Bf, Jlaw, Kf]
  have e : ∀ b : ℝ≥0∞, ∫⁻ x, elog (b / x) ∂(nuDLim lam).map (iv lam)
      = ∫⁻ t, ∫⁻ σ, elog (b / (iv lam t + σ)) ∂csum lam (nuDLim lam) ∂csum lam (nuDLim lam) := by
    intro b
    rw [lintegral_map (by fun_prop) (measurable_iv lam),
      lintegral_nuDLim_fix h (f := fun x ↦ elog (b / iv lam x)) (by fun_prop)]
    simp_rw [iv_iv h]
  simp_rw [e]
  unfold RR0
  have m3 : Measurable fun r : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ elog (r.1.1 / (iv lam r.1.2 + r.2)) := by
    fun_prop
  have m2 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦
      ∫⁻ σ, elog (p.1 / (iv lam p.2 + σ)) ∂csum lam (nuDLim lam) := m3.lintegral_prod_right'
  rw [lintegral_lintegral_swap (f := fun b t ↦
    ∫⁻ σ, elog (b / (iv lam t + σ)) ∂csum lam (nuDLim lam)) m2.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  rw [lintegral_lintegral_swap]
  exact Measurable.aemeasurable (by fun_prop)

theorem QPsi_eq {lam : ℝ} (h : 0 < lam) : QPsi lam (nuDLim lam) = QB lam (nuDLim lam) := by
  have hD := nuDLim_prob h
  have hν := nuDLim_good h
  have := csum_prob h.le (nuDLim lam)
  set Λ := ENNReal.ofReal lam with hΛ
  set S := csum lam (nuDLim lam) with hS
  have mq : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.2 / (Λ * (Λ + p.1 * p.2)) := by fun_prop
  have mf : Measurable fun t : ℝ≥0∞ ↦ ∫⁻ σ, σ / (Λ * (Λ + t * σ)) ∂S := mq.lintegral_prod_right'
  have e1 : QPsi lam (nuDLim lam) = ∫⁻ t, t * ∫⁻ σ, σ / (Λ * (Λ + t * σ)) ∂S ∂S := by
    unfold QPsi
    refine lintegral_congr fun t ↦ ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    simp_rw [mul_div_assoc]
    rfl
  rw [e1, mecke h.le _ mf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have e2 : QB lam (nuDLim lam) = ∫⁻ l, ∫⁻ t, ∫⁻ σ,
      l * iv lam (iv lam t + σ) / (Λ + l * iv lam (iv lam t + σ)) ∂S ∂S ∂nuDLim lam := by
    unfold QB
    refine lintegral_congr fun b ↦ ?_
    exact lintegral_nuDLim_fix h (f := fun x ↦ b * x / (Λ + b * x)) (by fun_prop)
  rw [e2]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_top' hν.top] with l hl
  obtain ⟨l, hl0, rfl⟩ := exists_ofReal hl
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_top' (csum_good_top h.le hν)] with s hs
  obtain ⟨a, ha, rfl⟩ := exists_ofReal hs
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_top' (csum_good_top h.le hν)] with σ hσ
  obtain ⟨c, hc, rfl⟩ := exists_ofReal hσ
  exact pt_q h ha hc hl0

/-- The value `A(lam) = E log(1 + ℓℓ'/lam)` at the fixed point. -/
noncomputable def Astar (lam : ℝ) : ℝ := (Bf lam (nuDLim lam) (nuDLim lam)).toReal

/-- Lower bound for the derivative in the rate at the fixed law. -/
theorem deriv_lower {lam h : ℝ} (hlam : 0 < lam) (hh : 0 ≤ h) :
    h * Astar lam * (2 * Real.exp (-h) * (lam / (lam + h)) - 1)
      ≤ Fr (lam + h) (nuDLim lam) - Fr lam (nuDLim lam) := by
  have hν := nuDLim_good hlam
  have := hν.prob
  have hμ : 0 < lam + h := by linarith
  set ν := nuDLim lam with hνdef
  have f1 : Psi lam ν ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Psi_le hlam hν hν)
  have f2 : Psi (lam + h) ν ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Psi_le hμ hν hν)
  have f3 : Bf lam ν ν ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (by simpa using hlam)) (Bf_le hlam hν hν)
  have f4 : Bf (lam + h) ν ν ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (by simpa using hμ)) (Bf_le hμ hν hν)
  have f5 : QB lam ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (QB_le_one lam ν)
  have I : Psi lam ν ν + 2 * (poWe h 1 * (ENNReal.ofReal (lam / (lam + h)) * Bf lam ν ν))
      ≤ Psi (lam + h) ν ν + ENNReal.ofReal h * QB lam ν := by
    have a1 := Psi_c hlam hh hν
    have a2 := Psi_ge hlam hh hν
    have a3 := Rf_d hlam hh hν
    rw [RR0_eq hlam] at a3
    rw [QPsi_eq hlam] at a1
    calc _ ≤ (∫⁻ t, Pf lam (lam + h) ν t ∂csum lam ν + ENNReal.ofReal h * QB lam ν)
          + 2 * (poWe h 1 * ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν) := by gcongr
      _ = (∫⁻ t, Pf lam (lam + h) ν t ∂csum lam ν
          + 2 * (poWe h 1 * ∫⁻ t, Rf lam (lam + h) ν t ∂csum lam ν))
          + ENNReal.ofReal h * QB lam ν := by ring
      _ ≤ _ := by gcongr
  have III := Bf_c hlam hh hν
  have I' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨f2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top f5⟩) I
  have III' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f3) III
  have hp : poWe h 1 = ENNReal.ofReal (h * Real.exp (-h)) := by rw [poWe, poW_one']
  have g1 : poWe h 1 * (ENNReal.ofReal (lam / (lam + h)) * Bf lam ν ν) ≠ ∞ := by
    rw [hp]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f3)
  rw [ENNReal.toReal_add f1 (ENNReal.mul_ne_top ENNReal.ofNat_ne_top g1),
    ENNReal.toReal_add f2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f5)] at I'
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f4)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f5)] at III'
  simp only [ENNReal.toReal_mul, hp, ENNReal.toReal_ofReal hh, ENNReal.toReal_ofReal hμ.le,
    ENNReal.toReal_ofReal (mul_nonneg hh (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (div_nonneg hlam.le hμ.le), ENNReal.toReal_ofNat] at I' III'
  unfold Fr Astar
  rw [← hνdef]
  nlinarith

end LatinAsymptotics
