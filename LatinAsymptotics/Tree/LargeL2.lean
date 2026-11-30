import LatinAsymptotics.Tree.LargeL1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The depth-one Bethe functional as a Poisson sum
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

/-- The majorant of `φ(λ(1 - L(τ))) / τ`. -/
noncomputable def gB (lam τ : ℝ) : ℝ :=
  (phiB (lam * τ) - lam ^ 2 * (τ ^ 3 / 2) * Real.exp (-((lam + 2) * τ))) / τ

theorem measurable_gB (lam : ℝ) : Measurable (gB lam) := by
  unfold gB phiB
  fun_prop

theorem gB_nonneg {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ) : 0 ≤ gB lam τ := by
  have s0 : 0 ≤ 1 - Real.exp (-τ) := by
    have : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  exact div_nonneg ((phiB_nonneg (mul_nonneg hlam s0)).trans (phiB_key hlam hτ.le)) hτ.le

/-- The depth-one functional in Laplace form. -/
theorem Gd_zero_eq {lam : ℝ} (h : 0 < lam) :
    IntegrableOn (fun τ ↦ lap (nuU lam 1) τ * phiB (lam * (1 - lap (nuD lam 1) τ)) / τ) (Ioi 0) ∧
    Gd lam 0 = ∫ τ in Ioi (0 : ℝ), lap (nuU lam 1) τ * phiB (lam * (1 - lap (nuD lam 1) τ)) / τ := by
  have g0 := nuD_good h 0
  have g1 := nuD_good h 1
  have g2 := nuD_good h 2
  have := g1.prob
  obtain ⟨i1, e1⟩ := Psi_real h g1 g0
  obtain ⟨i2, e2⟩ := Bf_real h g1 g2
  have hU : Ulaw lam (nuD lam 0) = nuU lam 1 := (Ulaw_eq lam _).trans (nuU_succ lam 0).symm
  rw [hU] at i1 e1
  have pt : ∀ τ ∈ Ioi (0 : ℝ),
      lap (nuU lam 1) τ * (1 - lap (csum lam (nuD lam 1)) τ) / τ
        - lam * (lap (Jlaw lam (nuD lam 2)) τ * (1 - lap (nuD lam 1) τ) / τ)
      = lap (nuU lam 1) τ * phiB (lam * (1 - lap (nuD lam 1) τ)) / τ := by
    intro τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    have hJ : lap (Jlaw lam (nuD lam 2)) τ = lap (nuU lam 1) τ * lap (csum lam (nuD lam 1)) τ := by
      unfold lap
      rw [lap_Jlaw_succ h 1 τ, ENNReal.toReal_mul]
    rw [hJ, lap_csum h.le _ hτ'.le]
    have : -lam * (1 - lap (nuD lam 1) τ) = -(lam * (1 - lap (nuD lam 1) τ)) := by ring
    rw [this]
    unfold phiB
    field_simp
    ring
  have hi := i1.sub (i2.const_mul lam)
  refine ⟨hi.congr_fun pt measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi pt]
  have := integral_sub i1 (i2.const_mul lam)
  rw [integral_const_mul] at this
  rw [this, e1, e2]
  rfl

theorem Lap_nuU_one {lam : ℝ} (τ : ℝ) :
    Lap (nuU lam 1) τ = ∑' k : ℕ, poWe lam k * ee τ (ENNReal.ofReal lam / k) := by
  have hF : Measurable fun s : ℝ≥0∞ ↦ ee τ (ENNReal.ofReal lam / s) :=
    (measurable_ee_right τ).comp (measurable_const.div measurable_id)
  rw [Lap, lintegral_nuU_succ lam 0 (measurable_ee_right τ), lintegral_csum lam _ hF]
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hd : nuD lam 0 = Measure.dirac 1 := rfl
  rw [hd]
  have key : ∀ (f : ℝ≥0∞ → ℝ≥0∞), Measurable f → ∀ (k : ℕ) (c : ℝ≥0∞),
      sumI (Measure.dirac 1) k (fun t ↦ f (c + t)) = f (c + k) := by
    intro f hf k
    induction k with
    | zero => intro c; simp [sumI_zero]
    | succ k ih =>
      intro c
      rw [sumI_succ _ k (f := fun t ↦ f (c + t)) (hf.comp (measurable_const.add measurable_id)),
        lintegral_dirac]
      have := ih (c + 1)
      simp only [add_assoc] at this
      rw [this]
      push_cast
      congr 1
      ring
  simpa using key _ hF k 0

theorem lintegral_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1) * Real.exp (-(r * τ)))
      = ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have pos : 0 < (1 / r) ^ a * Real.Gamma a :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)
  have hint : IntegrableOn (fun x ↦ x ^ (a - 1) * Real.exp (-(r * x))) (Ioi 0) :=
    .of_integral_ne_zero (by rw [key]; exact pos.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hint, key]
  exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (le_of_lt hx) _) (Real.exp_pos _).le

/-- The explicit bound of the `τ`-integral. -/
noncomputable def Bq (lam u : ℝ) : ℝ :=
  Real.log (1 + lam / u) - lam / (u + lam) - lam ^ 2 / (lam + 2 + u) ^ 3

theorem lintegral_gB {lam u : ℝ} (h : 0 < lam) (hu : 0 < u) :
    0 ≤ Bq lam u ∧
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ * u)) * ENNReal.ofReal (gB lam τ)
      ≤ ENNReal.ofReal (Bq lam u) := by
  set I := ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-τ * u)) * ENNReal.ofReal (gB lam τ)
  have hA : ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-((u + lam) * τ)))
      = ENNReal.ofReal (lam / (u + lam)) := by
    have := lintegral_gamma (a := 1) one_pos (add_pos hu h)
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at this
    simp_rw [ENNReal.ofReal_mul h.le]
    rw [lintegral_const_mul _ (by fun_prop), this, ← ENNReal.ofReal_mul h.le]
    congr 1; ring
  have hB : ∫⁻ τ in Ioi (0 : ℝ),
      ENNReal.ofReal (lam ^ 2 / 2 * (τ ^ 2 * Real.exp (-((lam + 2 + u) * τ))))
      = ENNReal.ofReal (lam ^ 2 / (lam + 2 + u) ^ 3) := by
    have hr : 0 < lam + 2 + u := by linarith
    have := lintegral_gamma (a := 3) (by norm_num) hr
    have hG : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [hG, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have e : ∀ τ ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ 2 / 2 * (τ ^ 2 * Real.exp (-((lam + 2 + u) * τ))))
        = ENNReal.ofReal (lam ^ 2 / 2)
          * ENNReal.ofReal (τ ^ (((3 : ℕ) : ℝ) - 1) * Real.exp (-((lam + 2 + u) * τ))) := by
      intro τ hτ
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : τ ^ (((3 : ℕ) : ℝ) - 1) = τ ^ 2 := by
        rw [show ((3 : ℕ) : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [this]
    rw [setLIntegral_congr_fun measurableSet_Ioi e,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, this, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hsum : I + ENNReal.ofReal (lam / (u + lam)) + ENNReal.ofReal (lam ^ 2 / (lam + 2 + u) ^ 3)
      = ENNReal.ofReal (Real.log (1 + lam / u)) := by
    rw [← hA, ← hB, ← frullani hu h.le]
    have m1 : Measurable fun τ : ℝ ↦
        ENNReal.ofReal (Real.exp (-τ * u)) * ENNReal.ofReal (gB lam τ) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (ENNReal.measurable_ofReal.comp (measurable_gB lam))
    have m2 : Measurable fun τ : ℝ ↦ ENNReal.ofReal (lam * Real.exp (-((u + lam) * τ))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have m3 : Measurable fun τ : ℝ ↦
        ENNReal.ofReal (lam ^ 2 / 2 * (τ ^ 2 * Real.exp (-((lam + 2 + u) * τ)))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [← lintegral_add_right _ m2, ← lintegral_add_right _ m3]
    refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hτ' : (0 : ℝ) < τ := hτ
    have hg := gB_nonneg h.le hτ'
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hg) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have x1 : Real.exp (-((u + lam) * τ)) = Real.exp (-τ * u) * Real.exp (-τ * lam) := by
      rw [← Real.exp_add]; congr 1; ring
    have x2 : Real.exp (-((lam + 2 + u) * τ))
        = Real.exp (-τ * u) * Real.exp (-((lam + 2) * τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have x3 : Real.exp (-(lam * τ)) = Real.exp (-τ * lam) := by congr 1; ring
    rw [x1, x2]
    unfold gB phiB
    rw [x3]
    field_simp
    ring
  have hlog : 0 ≤ Real.log (1 + lam / u) :=
    Real.log_nonneg (by have : 0 ≤ lam / u := by positivity
                        linarith)
  have a0 : 0 ≤ lam / (u + lam) := by positivity
  have b0 : 0 ≤ lam ^ 2 / (lam + 2 + u) ^ 3 := by positivity
  have hle : ENNReal.ofReal (lam / (u + lam) + lam ^ 2 / (lam + 2 + u) ^ 3)
      ≤ ENNReal.ofReal (Real.log (1 + lam / u)) := by
    rw [ENNReal.ofReal_add a0 b0, ← hsum]
    exact le_add_self.trans (add_assoc I _ _).symm.le
  rw [ENNReal.ofReal_le_ofReal_iff hlog] at hle
  refine ⟨by unfold Bq; linarith, ?_⟩
  have : I = ENNReal.ofReal (Real.log (1 + lam / u))
      - (ENNReal.ofReal (lam / (u + lam)) + ENNReal.ofReal (lam ^ 2 / (lam + 2 + u) ^ 3)) := by
    refine ENNReal.eq_sub_of_add_eq (by simp) ?_
    rw [← add_assoc]; exact hsum
  rw [this, ← ENNReal.ofReal_add a0 b0, ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold Bq; linarith

/-- **The depth-one functional is bounded by a Poisson sum.** -/
theorem Gd_zero_le {lam : ℝ} (h : 0 < lam) :
    ENNReal.ofReal (Gd lam 0)
      ≤ ∑' k : ℕ, poWe lam (k + 1) * ENNReal.ofReal (Bq lam (lam / (k + 1 : ℕ))) := by
  obtain ⟨hi, he⟩ := Gd_zero_eq h
  have g1 := nuD_good h 1
  have := g1.prob
  obtain ⟨hU, -⟩ := nu_prob h.le 1
  have hpos : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ 1 - lap (nuD lam 1) τ := fun τ hτ ↦ by
    have := lap_le_one (nuD lam 1) (le_of_lt hτ); linarith
  rw [he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
      div_nonneg (mul_nonneg (lap_nonneg _ _) (phiB_nonneg (mul_nonneg h.le (hpos τ hτ))))
        (le_of_lt hτ))]
  have step : ∀ τ ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (lap (nuU lam 1) τ * phiB (lam * (1 - lap (nuD lam 1) τ)) / τ)
        ≤ ∑' k : ℕ, poWe lam k * ee τ (ENNReal.ofReal lam / k) * ENNReal.ofReal (gB lam τ) := by
    intro τ hτ
    have hτ' : (0 : ℝ) < τ := hτ
    rw [ENNReal.tsum_mul_right, ← Lap_nuU_one, Lap_eq_lap _ hτ'.le,
      ← ENNReal.ofReal_mul (lap_nonneg _ _), mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (lap_nonneg _ _))
    have hL := lap_ge_exp (nuD lam 1) g1.mean hτ'
    have h1 : phiB (lam * (1 - lap (nuD lam 1) τ)) ≤ phiB (lam * (1 - Real.exp (-τ))) :=
      phiB_mono (mul_nonneg h.le (hpos τ hτ)) (mul_le_mul_of_nonneg_left (by linarith) h.le)
    unfold gB
    exact div_le_div_of_nonneg_right (h1.trans (phiB_key h.le hτ'.le)) hτ'.le
  refine (setLIntegral_mono' measurableSet_Ioi step).trans ?_
  have hm : ∀ k : ℕ, Measurable fun τ : ℝ ↦
      poWe lam k * ee τ (ENNReal.ofReal lam / k) * ENNReal.ofReal (gB lam τ) := fun k ↦
    (measurable_const.mul (measurable_ee.comp (measurable_id.prodMk measurable_const))).mul
      (ENNReal.measurable_ofReal.comp (measurable_gB lam))
  rw [lintegral_tsum fun k ↦ (hm k).aemeasurable, tsum_eq_zero_add' ENNReal.summable]
  have z : ∫⁻ τ in Ioi (0 : ℝ),
      poWe lam 0 * ee τ (ENNReal.ofReal lam / (0 : ℕ)) * ENNReal.ofReal (gB lam τ) = 0 := by
    have : ENNReal.ofReal lam / ((0 : ℕ) : ℝ≥0∞) = ∞ := by
      simp [ENNReal.div_zero, h]
    simp only [this, ee_top, mul_zero, zero_mul, lintegral_zero]
  rw [z, zero_add]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hu : 0 < lam / ((k + 1 : ℕ) : ℝ) := div_pos h hk
  have e : ∀ τ : ℝ, ee τ (ENNReal.ofReal lam / ((k + 1 : ℕ) : ℝ≥0∞))
      = ENNReal.ofReal (Real.exp (-τ * (lam / ((k + 1 : ℕ) : ℝ)))) := fun τ ↦ by
    have : ENNReal.ofReal lam / ((k + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (lam / ((k + 1 : ℕ) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_natCast]
    rw [this, ee_of_ne_top τ ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hu.le]
  simp_rw [e, mul_assoc]
  rw [lintegral_const_mul' _ _ (by simp [poWe])]
  gcongr
  exact (lintegral_gB h hu).2

end LatinAsymptotics
