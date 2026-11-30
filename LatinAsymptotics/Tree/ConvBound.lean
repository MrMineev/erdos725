import LatinAsymptotics.Tree.ConvOrd
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A bound for test functions in terms of one monotone quantity

`sW lam = ∫ √(M (1 - M)) dρ_lam` is non-decreasing in `lam`, and for `F` on `[0, ∞)` with
`|F''(y)| ≤ C y^{-3/2}` the integral of `F` against the limit D-law moves by at most
`8 C` times the increment of `sW`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LatinAsymptotics

/-- The perspective `(1 - m) F (m / (1 - m))`. -/
noncomputable def persp (F : ℝ → ℝ) (m : ℝ) : ℝ := (1 - m) * F (m / (1 - m))

theorem persp_convex {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ioi 0) g) : ConvexOn ℝ (Ioo 0 1) (persp g) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, persp]
  set z := a * x + b * y with hz
  have hz1 : 0 < 1 - z := by
    have : 1 - z = a * (1 - x) + b * (1 - y) := by rw [hz]; linear_combination -hab
    rw [this]
    rcases ha.lt_or_eq with ha' | ha'
    · have := mul_pos ha' (sub_pos.2 hx.2)
      have := mul_nonneg hb (sub_pos.2 hy.2).le
      linarith
    · have hb1 : b = 1 := by linarith
      rw [← ha', hb1]; simpa using hy.2
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  have hy1 : 0 < 1 - y := sub_pos.2 hy.2
  have hX : x / (1 - x) ∈ Ioi (0 : ℝ) := div_pos hx.1 hx1
  have hY : y / (1 - y) ∈ Ioi (0 : ℝ) := div_pos hy.1 hy1
  have key := hg.2 hX hY
    (div_nonneg (mul_nonneg ha hx1.le) hz1.le) (div_nonneg (mul_nonneg hb hy1.le) hz1.le)
    (by rw [← add_div, div_eq_one_iff_eq hz1.ne', hz]; linear_combination hab)
  simp only [smul_eq_mul] at key
  have e : a * (1 - x) / (1 - z) * (x / (1 - x)) + b * (1 - y) / (1 - z) * (y / (1 - y))
      = z / (1 - z) := by
    field_simp
    exact hz.symm
  rw [e] at key
  have := mul_le_mul_of_nonneg_left key hz1.le
  calc (1 - z) * g (z / (1 - z))
      ≤ (1 - z) * (a * (1 - x) / (1 - z) * g (x / (1 - x))
        + b * (1 - y) / (1 - z) * g (y / (1 - y))) := this
    _ = a * ((1 - x) * g (x / (1 - x))) + b * ((1 - y) * g (y / (1 - y))) := by
      field_simp

theorem persp_diff {g : ℝ → ℝ} (hg : ∀ y, 0 < y → DifferentiableAt ℝ g y) :
    DifferentiableOn ℝ (persp g) (Ioo 0 1) := by
  intro m hm
  have h1 : (1 - m) ≠ 0 := (sub_pos.2 hm.2).ne'
  have hq : DifferentiableAt ℝ (fun m : ℝ ↦ m / (1 - m)) m :=
    differentiableAt_id.div (by fun_prop) h1
  have := (hg (m / (1 - m)) (div_pos hm.1 (sub_pos.2 hm.2))).comp m hq
  exact (DifferentiableAt.mul (by fun_prop) this).differentiableWithinAt

theorem persp_cont {F : ℝ → ℝ} {Bd : ℝ} (hF : ContinuousOn F (Ici 0))
    (hb : ∀ y, 0 ≤ y → |F y| ≤ Bd) : ContinuousOn (persp F) (Icc 0 1) := by
  have hBd : 0 ≤ Bd := (abs_nonneg _).trans (hb 0 le_rfl)
  have hco : ContinuousOn (persp F) (Ico 0 1) := by
    have hq : ContinuousOn (fun m : ℝ ↦ m / (1 - m)) (Ico 0 1) :=
      continuousOn_id.div (by fun_prop) fun m hm ↦ (sub_pos.2 hm.2).ne'
    have : ContinuousOn (fun m : ℝ ↦ F (m / (1 - m))) (Ico 0 1) :=
      hF.comp hq fun m hm ↦ div_nonneg hm.1 (sub_pos.2 hm.2).le
    exact ContinuousOn.mul (by fun_prop) this
  intro x hx
  rcases hx.2.lt_or_eq with h1 | h1
  · refine (hco x ⟨hx.1, h1⟩).mono_of_mem_nhdsWithin ?_
    have : Ico (0 : ℝ) 1 = Icc 0 1 ∩ Iio 1 := by
      ext t; simp only [mem_Ico, mem_inter_iff, mem_Icc, mem_Iio]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [this]
    exact inter_mem_nhdsWithin _ (Iio_mem_nhds h1)
  · subst h1
    have h0 : persp F 1 = 0 := by simp [persp]
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun m : ℝ ↦ Bd * (1 - m)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with m hm
      rw [Real.norm_eq_abs, persp, abs_mul, abs_of_nonneg (sub_nonneg.2 hm.2), mul_comm]
      rcases hm.2.lt_or_eq with h | h
      · exact mul_le_mul_of_nonneg_right (hb _ (div_nonneg hm.1 (sub_pos.2 h).le))
          (sub_nonneg.2 hm.2)
      · simp [h]
    · have : Tendsto (fun m : ℝ ↦ Bd * (1 - m)) (𝓝 1) (𝓝 (Bd * (1 - 1))) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds

/-- The monotone quantity. -/
noncomputable def sW (lam : ℝ) : ℝ := ∫ x, √(Mr x * (1 - Mr x)) ∂rhoLim lam

theorem persp_sqrt {m : ℝ} (_h0 : 0 ≤ m) (h1 : m ≤ 1) : persp (fun y ↦ √y) m = √(m * (1 - m)) := by
  rcases h1.lt_or_eq with h | h
  · have h' : 0 < 1 - m := sub_pos.2 h
    have : m * (1 - m) = (1 - m) ^ 2 * (m / (1 - m)) := by field_simp
    rw [persp, this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h'.le]
  · simp [persp, h]

theorem convex_aux {F F' F'' : ℝ → ℝ} {C : ℝ} (h1 : ∀ y, 0 < y → HasDerivAt F (F' y) y)
    (h2 : ∀ y, 0 < y → HasDerivAt F' (F'' y) y) (h3 : ∀ y, 0 < y → |F'' y| * (y * √y) ≤ C) :
    ConvexOn ℝ (Ioi 0) fun y ↦ -(4 * C) * √y + F y := by
  have d1 : ∀ y, 0 < y → HasDerivAt (fun y ↦ -(4 * C) * √y + F y)
      (-(2 * C) * (√y)⁻¹ + F' y) y := fun y hy ↦ by
    have := ((Real.hasDerivAt_sqrt hy.ne').const_mul (-(4 * C))).add (h1 y hy)
    exact this.congr_deriv (by ring)
  have d2 : ∀ y, 0 < y → HasDerivAt (fun y ↦ -(2 * C) * (√y)⁻¹ + F' y)
      (C / (y * √y) + F'' y) y := fun y hy ↦ by
    have hs : √y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
    have := (((Real.hasDerivAt_sqrt hy.ne').inv hs).const_mul (-(2 * C))).add (h2 y hy)
    have t : HasDerivAt (fun y ↦ -(2 * C) * (√y)⁻¹ + F' y)
        (-(2 * C) * (-(1 / (2 * √y)) / √y ^ 2) + F'' y) y := this
    convert t using 1
    have e : √y ^ 2 = y := Real.sq_sqrt hy.le
    rw [e]; field_simp
  have hint : interior (Ioi (0 : ℝ)) = Ioi 0 := interior_Ioi
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun y hy ↦ (d1 y hy).continuousAt.continuousWithinAt)
    (by rw [hint]; exact fun y hy ↦ (d1 y hy).differentiableAt.differentiableWithinAt) ?_
  rw [hint]
  have hm : MonotoneOn (fun y ↦ -(2 * C) * (√y)⁻¹ + F' y) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun y hy ↦ (d2 y hy).continuousAt.continuousWithinAt)
      (by rw [hint]; exact fun y hy ↦ (d2 y hy).differentiableAt.differentiableWithinAt) ?_
    rw [hint]
    intro y hy
    rw [(d2 y hy).deriv]
    have hp : 0 < y * √y := mul_pos hy (Real.sqrt_pos.2 hy)
    have : |F'' y| ≤ C / (y * √y) := (le_div_iff₀ hp).2 (h3 y hy)
    linarith [neg_abs_le (F'' y)]
  exact hm.congr fun y hy ↦ ((d1 y hy).deriv).symm

theorem co_aux {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {F F' F'' : ℝ → ℝ} {C Bd : ℝ}
    (hFc : ContinuousOn F (Ici 0)) (hb : ∀ y, 0 ≤ y → |F y| ≤ Bd)
    (h1 : ∀ y, 0 < y → HasDerivAt F (F' y) y) (h2 : ∀ y, 0 < y → HasDerivAt F' (F'' y) y)
    (h3 : ∀ y, 0 < y → |F'' y| * (y * √y) ≤ C) :
    ∫ x, persp F (Mr x) ∂rhoLim (lam + mu) - ∫ x, persp F (Mr x) ∂rhoLim lam
      ≤ 4 * C * (sW (lam + mu) - sW lam) := by
  set Φ : ℝ → ℝ := fun m ↦ -(4 * C) * √(m * (1 - m)) + persp F m with hΦ
  have hpc := persp_cont hFc hb
  have hc : ContinuousOn Φ (Icc 0 1) := ContinuousOn.add (by fun_prop) hpc
  have heq : EqOn (persp fun y ↦ -(4 * C) * √y + F y) Φ (Ioo 0 1) := fun m hm ↦ by
    have := persp_sqrt hm.1.le hm.2.le
    simp only [persp] at this ⊢
    rw [hΦ]; simp only [persp]; rw [← this]; ring
  have hconv : ConvexOn ℝ (Ioo 0 1) Φ := (persp_convex (convex_aux h1 h2 h3)).congr heq
  have hd : DifferentiableOn ℝ Φ (Ioo 0 1) :=
    (persp_diff (g := fun y ↦ -(4 * C) * √y + F y) fun y hy ↦
      (((Real.hasDerivAt_sqrt hy.ne').const_mul (-(4 * C))).add (h1 y hy)).differentiableAt).congr
      fun m hm ↦ (heq hm).symm
  have key := co_limit h hm hc hconv hd
  have hI : ∀ x : ℝ≥0∞, Mr x ∈ Icc (0 : ℝ) 1 := fun x ↦ ⟨Mr_nonneg x, Mr_le_one x⟩
  have c1 : Continuous fun x : ℝ≥0∞ ↦ √(Mr x * (1 - Mr x)) := by
    have := continuous_Mr; fun_prop
  have c2 : Continuous fun x : ℝ≥0∞ ↦ persp F (Mr x) := hpc.comp_continuous continuous_Mr hI
  have split : ∀ l : ℝ, ∫ x, Φ (Mr x) ∂rhoLim l
      = -(4 * C) * sW l + ∫ x, persp F (Mr x) ∂rhoLim l := fun l ↦ by
    rw [sW, ← integral_const_mul, ← integral_add ((integrable_of_continuous _ c1).const_mul _)
      (integrable_of_continuous _ c2)]
  rw [split, split] at key
  linarith

/-- Test functions with `|F''(y)| ≤ C y^{-3/2}` are controlled by the increment of `sW`. -/
theorem co_bound {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {F F' F'' : ℝ → ℝ} {C Bd : ℝ}
    (hFc : ContinuousOn F (Ici 0)) (hb : ∀ y, 0 ≤ y → |F y| ≤ Bd)
    (h1 : ∀ y, 0 < y → HasDerivAt F (F' y) y) (h2 : ∀ y, 0 < y → HasDerivAt F' (F'' y) y)
    (h3 : ∀ y, 0 < y → |F'' y| * (y * √y) ≤ C) :
    |∫ x, persp F (Mr x) ∂rhoLim (lam + mu) - ∫ x, persp F (Mr x) ∂rhoLim lam|
      ≤ 4 * C * (sW (lam + mu) - sW lam) := by
  have a := co_aux h hm hFc hb h1 h2 h3
  have b := co_aux h hm (F := fun y ↦ -F y) (F' := fun y ↦ -F' y) (F'' := fun y ↦ -F'' y)
    hFc.neg (fun y hy ↦ by simpa using hb y hy) (fun y hy ↦ (h1 y hy).neg)
    (fun y hy ↦ (h2 y hy).neg) (fun y hy ↦ by simpa using h3 y hy)
  have e : ∀ l : ℝ, ∫ x, persp (fun y ↦ -F y) (Mr x) ∂rhoLim l
      = -∫ x, persp F (Mr x) ∂rhoLim l := fun l ↦ by
    rw [← integral_neg]; congr 1; funext x; simp [persp]
  rw [e, e] at b
  rw [abs_le]
  constructor <;> linarith

/-- `sW` is non-decreasing. -/
theorem sW_mono {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) : sW lam ≤ sW (lam + mu) := by
  have := co_aux h hm (F := fun _ ↦ 0) (F' := fun _ ↦ 0) (F'' := fun _ ↦ 0) (C := 1) (Bd := 0)
    continuousOn_const (by simp) (fun y _ ↦ hasDerivAt_const y 0) (fun y _ ↦ hasDerivAt_const y 0)
    (fun y _ ↦ by simp)
  simp only [persp, mul_zero, integral_zero, sub_self] at this
  linarith

theorem sW_nonneg (lam : ℝ) : 0 ≤ sW lam := integral_nonneg fun _ ↦ Real.sqrt_nonneg _

theorem sW_le (lam : ℝ) : sW lam ≤ 1 := by
  have : ∀ x : ℝ≥0∞, √(Mr x * (1 - Mr x)) ≤ 1 := fun x ↦ by
    refine (Real.sqrt_le_sqrt (?_ : Mr x * (1 - Mr x) ≤ 1)).trans (by simp)
    nlinarith [Mr_nonneg x, Mr_le_one x]
  calc sW lam ≤ ∫ _, (1 : ℝ) ∂rhoLim lam :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
          (integrable_const _) (Eventually.of_forall this)
    _ = 1 := by simp

/-- Integrals against the limit D-law, in the posterior coordinate. -/
theorem integral_nuDLim_persp (lam : ℝ) (F : ℝ → ℝ) :
    ∫ x, F x.toReal ∂nuDLim lam = 2 * ∫ x, persp F (Mr x) ∂rhoLim lam := by
  rw [integral_nuDLim]
  congr 2
  funext x
  rcases eq_or_ne x ∞ with rfl | hx
  · have : Mr ∞ = 1 := by simp [Mr, Mfun_top]
    simp [persp, this]
  · have e1 : 1 - Mr x = (1 + x.toReal)⁻¹ := by
      rw [← toReal_one_sub_Mfun, one_sub_Mfun, ENNReal.toReal_inv,
        ENNReal.toReal_add ENNReal.one_ne_top hx, ENNReal.toReal_one]
    have hp : (0 : ℝ) < 1 + x.toReal := by positivity
    have e2 : Mr x = x.toReal / (1 + x.toReal) := by
      have : Mr x = 1 - (1 + x.toReal)⁻¹ := by linarith
      rw [this]; field_simp; ring
    rw [persp, e1]
    congr 2
    rw [e2]; field_simp

end LatinAsymptotics
