import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An integral bound

If `|p τ| ≤ min 1 (A √τ)` and `|q τ| ≤ min 1 (B / √τ)` then
`∫_0^∞ |p q| dτ/τ ≤ 4 (A √B + √A B)`.
-/

open MeasureTheory Set

namespace LatinAsymptotics

theorem min_one_le_sqrt {x y : ℝ} (_hy : 0 ≤ y) (h1 : x ≤ 1) (h2 : x ≤ y) (hx : 0 ≤ x) :
    x ≤ √y := by
  calc x = √(x * x) := (Real.sqrt_mul_self hx).symm
    _ ≤ √(1 * y) := Real.sqrt_le_sqrt (mul_le_mul h1 h2 hx zero_le_one)
    _ = √y := by rw [one_mul]

theorem sqrt_eq_rpow' {τ : ℝ} : √τ = τ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow τ

theorem sqrt_sqrt_eq {τ : ℝ} (hτ : 0 ≤ τ) : √(√τ) = τ ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hτ]; norm_num

theorem small_bound {A B τ P Q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hτ : 0 < τ)
    (_hP : 0 ≤ P) (hQ : 0 ≤ Q) (hP2 : P ≤ A * √τ) (hQ1 : Q ≤ 1) (hQ2 : Q ≤ B / √τ) :
    P * Q / τ ≤ A * √B * τ ^ (-3 / 4 : ℝ) := by
  have hs : 0 < √τ := Real.sqrt_pos.2 hτ
  have q : Q ≤ √(B / √τ) := min_one_le_sqrt (by positivity) hQ1 hQ2 hQ
  have e : A * √τ * √(B / √τ) / τ = A * √B * τ ^ (-3 / 4 : ℝ) := by
    rw [Real.sqrt_div' _ hs.le, sqrt_sqrt_eq hτ.le, Real.sqrt_eq_rpow τ]
    have : τ ^ (-3 / 4 : ℝ) = τ ^ (1 / 2 : ℝ) / τ ^ (1 / 4 : ℝ) / τ := by
      rw [← Real.rpow_sub hτ, ← Real.rpow_sub_one hτ.ne']; norm_num
    rw [this]; ring
  rw [← e]
  gcongr

theorem large_bound {A B τ P Q : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hτ : 0 < τ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hP1 : P ≤ 1) (hP2 : P ≤ A * √τ) (hQ2 : Q ≤ B / √τ) :
    P * Q / τ ≤ √A * B * τ ^ (-5 / 4 : ℝ) := by
  have hs : 0 < √τ := Real.sqrt_pos.2 hτ
  have p : P ≤ √(A * √τ) := min_one_le_sqrt (by positivity) hP1 hP2 hP
  have e : √(A * √τ) * (B / √τ) / τ = √A * B * τ ^ (-5 / 4 : ℝ) := by
    rw [Real.sqrt_mul hA, sqrt_sqrt_eq hτ.le, Real.sqrt_eq_rpow τ]
    have : τ ^ (-5 / 4 : ℝ) = τ ^ (1 / 4 : ℝ) / τ ^ (1 / 2 : ℝ) / τ := by
      rw [← Real.rpow_sub hτ, ← Real.rpow_sub_one hτ.ne']; norm_num
    rw [this]; ring
  rw [← e]
  gcongr

theorem integral_small : ∫ τ in Ioc (0 : ℝ) 1, τ ^ (-3 / 4 : ℝ) = 4 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
  norm_num

theorem integrable_small : IntegrableOn (fun τ : ℝ ↦ τ ^ (-3 / 4 : ℝ)) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num))

theorem integral_large : ∫ τ in Ioi (1 : ℝ), τ ^ (-5 / 4 : ℝ) = 4 := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

theorem integrable_large : IntegrableOn (fun τ : ℝ ↦ τ ^ (-5 / 4 : ℝ)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one

/-- The integral bound. -/
theorem key_int {p q : ℝ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : Measurable p)
    (hq : Measurable q) (p1 : ∀ τ, 0 < τ → |p τ| ≤ 1) (p2 : ∀ τ, 0 < τ → |p τ| ≤ A * √τ)
    (q1 : ∀ τ, 0 < τ → |q τ| ≤ 1) (q2 : ∀ τ, 0 < τ → |q τ| ≤ B / √τ) :
    IntegrableOn (fun τ ↦ p τ * q τ / τ) (Ioi 0) ∧
      |∫ τ in Ioi (0 : ℝ), p τ * q τ / τ| ≤ 4 * (A * √B + √A * B) := by
  have hm : Measurable fun τ ↦ p τ * q τ / τ := (hp.mul hq).div measurable_id
  have nrm : ∀ τ, 0 < τ → ‖p τ * q τ / τ‖ = |p τ| * |q τ| / τ := fun τ hτ ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hτ]
  have b1 : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) 1),
      ‖p τ * q τ / τ‖ ≤ A * √B * τ ^ (-3 / 4 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [nrm τ hτ.1]
      exact small_bound hA hB hτ.1 (abs_nonneg _) (abs_nonneg _) (p2 τ hτ.1) (q1 τ hτ.1)
        (q2 τ hτ.1))
  have b2 : ∀ᵐ τ ∂volume.restrict (Ioi (1 : ℝ)),
      ‖p τ * q τ / τ‖ ≤ √A * B * τ ^ (-5 / 4 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ ↦ by
      have h0 : (0 : ℝ) < τ := zero_lt_one.trans hτ
      rw [nrm τ h0]
      exact large_bound hA hB h0 (abs_nonneg _) (abs_nonneg _) (p1 τ h0) (p2 τ h0) (q2 τ h0))
  have i1 : IntegrableOn (fun τ ↦ p τ * q τ / τ) (Ioc 0 1) :=
    (integrable_small.const_mul (A * √B)).mono' hm.aestronglyMeasurable b1
  have i2 : IntegrableOn (fun τ ↦ p τ * q τ / τ) (Ioi 1) :=
    (integrable_large.const_mul (√A * B)).mono' hm.aestronglyMeasurable b2
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have n1 := norm_integral_le_of_norm_le (integrable_small.const_mul (A * √B)) b1
  have n2 := norm_integral_le_of_norm_le (integrable_large.const_mul (√A * B)) b2
  rw [integral_const_mul, integral_small, Real.norm_eq_abs] at n1
  rw [integral_const_mul, integral_large, Real.norm_eq_abs] at n2
  refine ⟨hu ▸ i1.union i2, ?_⟩
  rw [← hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2]
  calc |(∫ τ in Ioc (0 : ℝ) 1, p τ * q τ / τ) + ∫ τ in Ioi (1 : ℝ), p τ * q τ / τ|
      ≤ |∫ τ in Ioc (0 : ℝ) 1, p τ * q τ / τ| + |∫ τ in Ioi (1 : ℝ), p τ * q τ / τ| :=
        abs_add_le _ _
    _ ≤ 4 * (A * √B + √A * B) := by linarith

end LatinAsymptotics
