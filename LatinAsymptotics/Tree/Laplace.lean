import LatinAsymptotics.Tree.Compound
import LatinAsymptotics.Tree.Frullani

/-!
# Laplace transforms of laws on `[0, ∞]`

`ee τ y = e^{-τ y}` (zero at `y = ∞`), `Lap κ τ = ∫ e^{-τ y} dκ`, and the Laplace transform of a
compound Poisson sum: `Lap (csum lam κ) τ = exp (-lam (1 - Lap κ τ))`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

/-- `e^{-τ y}` on `[0, ∞]`, zero at `∞`. -/
noncomputable def ee (τ : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = ∞ then 0 else ENNReal.ofReal (Real.exp (-τ * y.toReal))

@[simp] theorem ee_top (τ : ℝ) : ee τ ∞ = 0 := by simp [ee]

@[simp] theorem ee_zero (τ : ℝ) : ee τ 0 = 1 := by simp [ee]

theorem ee_of_ne_top (τ : ℝ) {y : ℝ≥0∞} (hy : y ≠ ∞) :
    ee τ y = ENNReal.ofReal (Real.exp (-τ * y.toReal)) := by simp [ee, hy]

theorem ee_add (τ : ℝ) (a b : ℝ≥0∞) : ee τ (a + b) = ee τ a * ee τ b := by
  rcases eq_or_ne a ∞ with rfl | ha
  · simp
  rcases eq_or_ne b ∞ with rfl | hb
  · simp
  rw [ee_of_ne_top τ ha, ee_of_ne_top τ hb, ee_of_ne_top τ (ENNReal.add_ne_top.2 ⟨ha, hb⟩),
    ENNReal.toReal_add ha hb, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem ee_le_one {τ : ℝ} (hτ : 0 ≤ τ) (y : ℝ≥0∞) : ee τ y ≤ 1 := by
  unfold ee
  split_ifs
  · exact bot_le
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by
      have := mul_nonneg hτ (ENNReal.toReal_nonneg (a := y)); linarith))

theorem measurable_ee : Measurable fun p : ℝ × ℝ≥0∞ ↦ ee p.1 p.2 := by
  unfold ee
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_fst.neg).mul measurable_snd.ennreal_toReal))

theorem measurable_ee_right (τ : ℝ) : Measurable (ee τ) :=
  measurable_ee.comp (measurable_const.prodMk measurable_id)

/-- The Laplace transform of a law on `[0, ∞]`. -/
noncomputable def Lap (κ : Measure ℝ≥0∞) (τ : ℝ) : ℝ≥0∞ := ∫⁻ y, ee τ y ∂κ

theorem Lap_le_one (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] {τ : ℝ} (hτ : 0 ≤ τ) :
    Lap κ τ ≤ 1 := by
  calc Lap κ τ ≤ ∫⁻ _, 1 ∂κ := lintegral_mono fun y ↦ ee_le_one hτ y
    _ = 1 := by simp

theorem sumI_ee (κ : Measure ℝ≥0∞) [SigmaFinite κ] (τ : ℝ) :
    ∀ (k : ℕ) (c : ℝ≥0∞), sumI κ k (fun t ↦ c * ee τ t) = c * Lap κ τ ^ k
  | 0, c => by simp [sumI_zero]
  | k + 1, c => by
    rw [sumI_succ κ k ((measurable_ee_right τ).const_mul c)]
    have : ∀ x, sumI κ k (fun t ↦ c * ee τ (x + t)) = c * ee τ x * Lap κ τ ^ k := fun x ↦ by
      simp_rw [ee_add, ← mul_assoc]
      exact sumI_ee κ τ k _
    simp_rw [this]
    rw [lintegral_mul_const _ ((measurable_ee_right τ).const_mul c),
      lintegral_const_mul _ (measurable_ee_right τ), Lap, pow_succ]
    ring

theorem tsum_poWe_pow {lam : ℝ} (h : 0 ≤ lam) {l : ℝ} (hl : 0 ≤ l) :
    ∑' k, poWe lam k * ENNReal.ofReal l ^ k = ENNReal.ofReal (Real.exp (-lam * (1 - l))) := by
  have e : ∀ k, poWe lam k * ENNReal.ofReal l ^ k
      = ENNReal.ofReal (Real.exp (-lam) * ((lam * l) ^ k / k.factorial)) := fun k ↦ by
    rw [poWe, ← ENNReal.ofReal_pow hl, ← ENNReal.ofReal_mul (poW_nonneg h k), poW, mul_pow]
    congr 1; ring
  simp_rw [e]
  have hs : Summable fun k : ℕ ↦ Real.exp (-lam) * ((lam * l) ^ k / k.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (mul_nonneg h hl) k) (Nat.cast_nonneg _))) hs, tsum_mul_left]
  have : ∑' k : ℕ, (lam * l) ^ k / (k.factorial : ℝ) = Real.exp (lam * l) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [this, ← Real.exp_add]
  congr 2; ring

/-- The Laplace transform of a compound Poisson sum. -/
theorem Lap_csum {lam : ℝ} (h : 0 ≤ lam) (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] {τ : ℝ}
    (hτ : 0 ≤ τ) :
    Lap (csum lam κ) τ = ENNReal.ofReal (Real.exp (-lam * (1 - (Lap κ τ).toReal))) := by
  have hne : Lap κ τ ≠ ∞ := ((Lap_le_one κ hτ).trans_lt ENNReal.one_lt_top).ne
  rw [Lap, lintegral_csum lam κ (measurable_ee_right τ)]
  have : ∀ k, sumI κ k (ee τ) = ENNReal.ofReal (Lap κ τ).toReal ^ k := fun k ↦ by
    have := sumI_ee κ τ k 1
    simpa [ENNReal.ofReal_toReal hne] using this
  simp_rw [this]
  exact tsum_poWe_pow h ENNReal.toReal_nonneg

end LatinAsymptotics
