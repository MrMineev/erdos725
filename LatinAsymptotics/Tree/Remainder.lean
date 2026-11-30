import LatinAsymptotics.Tree.BetheF
import LatinAsymptotics.Tree.KeyInt

/-!
# The second-order remainder of the Bethe functional

`Fr lam ν = Ψ(ν, ν) - lam B(ν, ν)`.  If `νs` satisfies the fixed-point equation `J = Û e` in Laplace
form, then `Fr lam ν - Fr lam νs ≤ |T1| + lam |T3|` with two explicit one-dimensional integrals.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

theorem measurable_Lap (κ : Measure ℝ≥0∞) [SFinite κ] : Measurable (Lap κ) :=
  Measurable.lintegral_prod_right' measurable_ee

/-- The real Laplace transform. -/
noncomputable def lap (κ : Measure ℝ≥0∞) (τ : ℝ) : ℝ := (Lap κ τ).toReal

theorem lap_nonneg (κ : Measure ℝ≥0∞) (τ : ℝ) : 0 ≤ lap κ τ := ENNReal.toReal_nonneg

theorem lap_le_one (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] {τ : ℝ} (hτ : 0 ≤ τ) :
    lap κ τ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using Lap_le_one κ hτ)

theorem measurable_lap (κ : Measure ℝ≥0∞) [SFinite κ] : Measurable (lap κ) :=
  (measurable_Lap κ).ennreal_toReal

theorem Lap_eq_lap (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] {τ : ℝ} (hτ : 0 ≤ τ) :
    Lap κ τ = ENNReal.ofReal (lap κ τ) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (Lap_le_one κ hτ))).symm

theorem kf_real (α β : Measure ℝ≥0∞) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hK : ∫⁻ τ in Ioi (0 : ℝ), Lap α τ * (1 - Lap β τ) / ENNReal.ofReal τ ≠ ∞) :
    IntegrableOn (fun τ ↦ lap α τ * (1 - lap β τ) / τ) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), lap α τ * (1 - lap β τ) / τ
        = (∫⁻ τ in Ioi (0 : ℝ), Lap α τ * (1 - Lap β τ) / ENNReal.ofReal τ).toReal := by
  have e : ∫⁻ τ in Ioi (0 : ℝ), Lap α τ * (1 - Lap β τ) / ENNReal.ofReal τ
      = ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (lap α τ * (1 - lap β τ) / τ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ' : (0 : ℝ) < τ := hτ
    rw [ENNReal.ofReal_div_of_pos hτ', ENNReal.ofReal_mul (lap_nonneg _ _),
      ENNReal.ofReal_sub _ (lap_nonneg _ _), ENNReal.ofReal_one, ← Lap_eq_lap α hτ'.le,
      ← Lap_eq_lap β hτ'.le]
  have hm : AEStronglyMeasurable (fun τ ↦ lap α τ * (1 - lap β τ) / τ)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((measurable_lap α).mul (measurable_const.sub (measurable_lap β))).div
      measurable_id).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun τ ↦ lap α τ * (1 - lap β τ) / τ := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    have hτ' : (0 : ℝ) < τ := hτ
    exact div_nonneg (mul_nonneg (lap_nonneg _ _) (sub_nonneg.2 (lap_le_one β hτ'.le))) hτ'.le
  rw [e] at hK ⊢
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hm h0).1 hK,
    integral_eq_lintegral_of_nonneg_ae h0 hm⟩

theorem int4 {μ : Measure ℝ} {f1 f2 f3 f4 : ℝ → ℝ} (I1 : Integrable f1 μ) (I2 : Integrable f2 μ)
    (I3 : Integrable f3 μ) (I4 : Integrable f4 μ) :
    ∫ x, (f1 x - f2 x - f3 x + f4 x) ∂μ = ∫ x, f1 x ∂μ - ∫ x, f2 x ∂μ - ∫ x, f3 x ∂μ + ∫ x, f4 x ∂μ := by
  have I12 : Integrable (fun x ↦ f1 x - f2 x) μ := I1.sub I2
  have I123 : Integrable (fun x ↦ f1 x - f2 x - f3 x) μ := I12.sub I3
  rw [integral_add I123 I4, integral_sub I12 I3, integral_sub I1 I2]

theorem intR {μ : Measure ℝ} {f2 f4 g2 g4 : ℝ → ℝ} (c : ℝ) (I2 : Integrable f2 μ)
    (I4 : Integrable f4 μ) (J2 : Integrable g2 μ) (J4 : Integrable g4 μ) :
    ∫ x, (f2 x - f4 x - c * (g2 x - g4 x)) ∂μ
      = ∫ x, f2 x ∂μ - ∫ x, f4 x ∂μ - c * (∫ x, g2 x ∂μ - ∫ x, g4 x ∂μ) := by
  have I24 : Integrable (fun x ↦ f2 x - f4 x) μ := I2.sub I4
  have J24 : Integrable (fun x ↦ g2 x - g4 x) μ := J2.sub J4
  have J24' : Integrable (fun x ↦ c * (g2 x - g4 x)) μ := J24.const_mul c
  rw [integral_sub I24 J24', integral_sub I2 I4, integral_const_mul, integral_sub J2 J4]

/-- The algebraic remainder identity, in terms of real transforms. -/
theorem rem_alg {lam : ℝ} {u us e es j js l ls : ℝ → ℝ}
    (I1 : IntegrableOn (fun τ ↦ u τ * (1 - e τ) / τ) (Ioi 0))
    (I2 : IntegrableOn (fun τ ↦ us τ * (1 - e τ) / τ) (Ioi 0))
    (I3 : IntegrableOn (fun τ ↦ u τ * (1 - es τ) / τ) (Ioi 0))
    (I4 : IntegrableOn (fun τ ↦ us τ * (1 - es τ) / τ) (Ioi 0))
    (J1 : IntegrableOn (fun τ ↦ j τ * (1 - l τ) / τ) (Ioi 0))
    (J2 : IntegrableOn (fun τ ↦ js τ * (1 - l τ) / τ) (Ioi 0))
    (J3 : IntegrableOn (fun τ ↦ j τ * (1 - ls τ) / τ) (Ioi 0))
    (J4 : IntegrableOn (fun τ ↦ js τ * (1 - ls τ) / τ) (Ioi 0))
    (symI : ∫ τ in Ioi (0 : ℝ), us τ * (1 - e τ) / τ = ∫ τ in Ioi (0 : ℝ), u τ * (1 - es τ) / τ)
    (symJ : ∫ τ in Ioi (0 : ℝ), js τ * (1 - l τ) / τ = ∫ τ in Ioi (0 : ℝ), j τ * (1 - ls τ) / τ)
    (hfix : ∀ τ, 0 < τ → js τ = us τ * es τ)
    (he : ∀ τ, 0 < τ → e τ = Real.exp (-lam * (1 - l τ)))
    (hes : ∀ τ, 0 < τ → es τ = Real.exp (-lam * (1 - ls τ)))
    (hus : ∀ τ, 0 < τ → 0 ≤ us τ) :
    (∫ τ in Ioi (0 : ℝ), u τ * (1 - e τ) / τ) - lam * (∫ τ in Ioi (0 : ℝ), j τ * (1 - l τ) / τ)
        - ((∫ τ in Ioi (0 : ℝ), us τ * (1 - es τ) / τ)
          - lam * ∫ τ in Ioi (0 : ℝ), js τ * (1 - ls τ) / τ)
      ≤ |∫ τ in Ioi (0 : ℝ), (u τ - us τ) * (es τ - e τ) / τ|
        + |lam| * |∫ τ in Ioi (0 : ℝ), (j τ - js τ) * (ls τ - l τ) / τ| := by
  have hT1 : ∫ τ in Ioi (0 : ℝ), (u τ - us τ) * (es τ - e τ) / τ
      = (∫ τ in Ioi (0 : ℝ), u τ * (1 - e τ) / τ) - (∫ τ in Ioi (0 : ℝ), us τ * (1 - e τ) / τ)
        - (∫ τ in Ioi (0 : ℝ), u τ * (1 - es τ) / τ)
        + ∫ τ in Ioi (0 : ℝ), us τ * (1 - es τ) / τ := by
    rw [← int4 I1 I2 I3 I4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    beta_reduce; ring
  have hT3 : ∫ τ in Ioi (0 : ℝ), (j τ - js τ) * (ls τ - l τ) / τ
      = (∫ τ in Ioi (0 : ℝ), j τ * (1 - l τ) / τ) - (∫ τ in Ioi (0 : ℝ), js τ * (1 - l τ) / τ)
        - (∫ τ in Ioi (0 : ℝ), j τ * (1 - ls τ) / τ)
        + ∫ τ in Ioi (0 : ℝ), js τ * (1 - ls τ) / τ := by
    rw [← int4 J1 J2 J3 J4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
    beta_reduce; ring
  have hR : (∫ τ in Ioi (0 : ℝ), us τ * (1 - e τ) / τ) - (∫ τ in Ioi (0 : ℝ), us τ * (1 - es τ) / τ)
      - lam * ((∫ τ in Ioi (0 : ℝ), js τ * (1 - l τ) / τ)
        - ∫ τ in Ioi (0 : ℝ), js τ * (1 - ls τ) / τ) ≤ 0 := by
    rw [← intR lam I2 I4 J2 J4]
    refine setIntegral_nonpos measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ' : (0 : ℝ) < τ := hτ
    have hx := Real.add_one_le_exp (lam * (l τ - ls τ))
    have hee : e τ = es τ * Real.exp (lam * (l τ - ls τ)) := by
      rw [he τ hτ', hes τ hτ', ← Real.exp_add]; congr 1; ring
    have : us τ * (1 - e τ) / τ - us τ * (1 - es τ) / τ
        - lam * (js τ * (1 - l τ) / τ - js τ * (1 - ls τ) / τ)
        = us τ * es τ * (lam * (l τ - ls τ) + 1 - Real.exp (lam * (l τ - ls τ))) / τ := by
      rw [hfix τ hτ', hee]; ring
    rw [this]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hus τ hτ') ?_) (by linarith)) hτ'.le
    rw [hes τ hτ']; exact (Real.exp_pos _).le
  have a1 := le_abs_self (∫ τ in Ioi (0 : ℝ), (u τ - us τ) * (es τ - e τ) / τ)
  have a2 : -(lam * ∫ τ in Ioi (0 : ℝ), (j τ - js τ) * (ls τ - l τ) / τ)
      ≤ |lam| * |∫ τ in Ioi (0 : ℝ), (j τ - js τ) * (ls τ - l τ) / τ| := by
    rw [← abs_mul]; exact neg_le_abs _
  rw [symI] at hT1
  rw [symJ] at hT3
  nth_rewrite 1 [hT1] at a1
  nth_rewrite 1 [hT3] at a2
  rw [symI, symJ] at hR
  linarith

/-- The Bethe functional `Ψ(ν, ν) - lam B(ν, ν)`, as a real number. -/
noncomputable def Fr (lam : ℝ) (ν : Measure ℝ≥0∞) : ℝ :=
  (Psi lam ν ν).toReal - lam * (Bf lam ν ν).toReal

theorem Ulaw_prob {lam : ℝ} (h : 0 ≤ lam) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (Ulaw lam ν) :=
  have := csum_prob h ν
  Measure.isProbabilityMeasure_map (measurable_iv lam).aemeasurable

theorem Jlaw_prob (lam : ℝ) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (Jlaw lam ν) :=
  Measure.isProbabilityMeasure_map (measurable_iv lam).aemeasurable

theorem Psi_real {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    IntegrableOn (fun τ ↦ lap (Ulaw lam ν') τ * (1 - lap (csum lam ν) τ) / τ) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), lap (Ulaw lam ν') τ * (1 - lap (csum lam ν) τ) / τ
        = (Psi lam ν ν').toReal := by
  have := hν.prob
  have := hν'.prob
  have := csum_prob h.le ν
  have := Ulaw_prob h.le ν'
  have hK := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Psi_le h hν hν')
  rw [Psi_laplace h hν hν'] at hK ⊢
  exact kf_real _ _ hK

theorem Bf_real {lam : ℝ} (h : 0 < lam) {ν ν' : Measure ℝ≥0∞} (hν : GoodLaw ν) (hν' : GoodLaw ν') :
    IntegrableOn (fun τ ↦ lap (Jlaw lam ν') τ * (1 - lap ν τ) / τ) (Ioi 0) ∧
      ∫ τ in Ioi (0 : ℝ), lap (Jlaw lam ν') τ * (1 - lap ν τ) / τ = (Bf lam ν ν').toReal := by
  have := hν.prob
  have := hν'.prob
  have := Jlaw_prob lam ν'
  have hK := ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (by simpa using h)) (Bf_le h hν hν')
  rw [Bf_laplace h hν hν'] at hK ⊢
  exact kf_real _ _ hK

theorem lap_csum {lam : ℝ} (h : 0 ≤ lam) (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] {τ : ℝ}
    (hτ : 0 ≤ τ) : lap (csum lam ν) τ = Real.exp (-lam * (1 - lap ν τ)) := by
  rw [lap, Lap_csum h ν hτ, ENNReal.toReal_ofReal (Real.exp_pos _).le]; rfl

/-- **Remainder bound.** -/
theorem remainder {lam : ℝ} (h : 0 < lam) {ν νs : Measure ℝ≥0∞} (hν : GoodLaw ν) (hs : GoodLaw νs)
    (hfix : ∀ τ, Lap (Jlaw lam νs) τ = Lap (Ulaw lam νs) τ * Lap (csum lam νs) τ) :
    Fr lam ν - Fr lam νs
      ≤ |∫ τ in Ioi (0 : ℝ), (lap (Ulaw lam ν) τ - lap (Ulaw lam νs) τ)
            * (lap (csum lam νs) τ - lap (csum lam ν) τ) / τ|
        + lam * |∫ τ in Ioi (0 : ℝ), (lap (Jlaw lam ν) τ - lap (Jlaw lam νs) τ)
            * (lap νs τ - lap ν τ) / τ| := by
  have := hν.prob
  have := hs.prob
  have P11 := Psi_real h hν hν
  have P12 := Psi_real h hν hs
  have P21 := Psi_real h hs hν
  have P22 := Psi_real h hs hs
  have B11 := Bf_real h hν hν
  have B12 := Bf_real h hν hs
  have B21 := Bf_real h hs hν
  have B22 := Bf_real h hs hs
  have key := rem_alg (lam := lam) P11.1 P12.1 P21.1 P22.1 B11.1 B12.1 B21.1 B22.1
    (by rw [P12.2, P21.2, Psi_comm h hν hs]) (by rw [B12.2, B21.2, Bf_comm h hν hs])
    (fun τ _ ↦ by simp only [lap]; rw [hfix, ENNReal.toReal_mul])
    (fun τ hτ ↦ lap_csum h.le ν hτ.le) (fun τ hτ ↦ lap_csum h.le νs hτ.le)
    (fun τ _ ↦ lap_nonneg _ _)
  rw [P11.2, P22.2, B11.2, B22.2, abs_of_pos h] at key
  exact key

end LatinAsymptotics
