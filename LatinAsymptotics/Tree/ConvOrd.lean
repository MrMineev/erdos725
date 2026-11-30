import LatinAsymptotics.Tree.Weak
import Mathlib.Analysis.Convex.Deriv

/-!
# Convex order in the rate, for the limit laws

For `Φ` continuous on `[0, 1]`, convex and differentiable on `(0, 1)`, the integral of `Φ (Mr x)`
against the limit posterior law `rhoLim lam` is non-increasing in `lam`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LatinAsymptotics

/-- The tangent line of a convex function lies below it. -/
theorem _root_.ConvexOn.tangent_le {S : Set ℝ} {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ S Φ) {u v d : ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (hd : HasDerivAt Φ d u) : Φ u + d * (v - u) ≤ Φ v := by
  rcases lt_trichotomy u v with h | h | h
  · have := hconv.le_slope_of_hasDerivAt hu hv h hd
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · subst h; simp
  · have := hconv.slope_le_of_hasDerivAt hv hu h hd
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    nlinarith

theorem affine_mem {η m : ℝ} (_h0 : 0 < η) (h1 : η < 1 / 2) (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    η ≤ η + (1 - 2 * η) * m ∧ η + (1 - 2 * η) * m ≤ 1 - η := by
  constructor <;> nlinarith

theorem co_fin {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {Φ : ℝ → ℝ}
    (hc : ContinuousOn Φ (Icc 0 1)) (hconv : ConvexOn ℝ (Ioo 0 1) Φ)
    (hd : DifferentiableOn ℝ Φ (Ioo 0 1)) {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 2) (j : ℕ) :
    Vphi (fun x ↦ Φ (η + (1 - 2 * η) * clamp x)) (lam + mu) j
      ≤ Vphi (fun x ↦ Φ (η + (1 - 2 * η) * clamp x)) lam j := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hu : ∀ x : ℝ, η ≤ η + (1 - 2 * η) * clamp x ∧ η + (1 - 2 * η) * clamp x ≤ 1 - η :=
    fun x ↦ affine_mem h0 h1 (clamp_nonneg x) (clamp_le_one x)
  have hI : ∀ x : ℝ, η + (1 - 2 * η) * clamp x ∈ Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨by linarith [(hu x).1], by linarith [(hu x).2]⟩
  have hO : ∀ x : ℝ, η + (1 - 2 * η) * clamp x ∈ Ioo (0 : ℝ) 1 :=
    fun x ↦ ⟨by linarith [(hu x).1], by linarith [(hu x).2]⟩
  have hcl : Continuous clamp := by unfold clamp; fun_prop
  have hcont : Continuous fun x : ℝ ↦ Φ (η + (1 - 2 * η) * clamp x) :=
    hc.comp_continuous (by fun_prop) hI
  have hder : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (deriv Φ u) u := fun u hu ↦
    ((hd u hu).differentiableAt (Ioo_mem_nhds hu.1 hu.2)).hasDerivAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hbd : ∀ u : ℝ, η ≤ u → u ≤ 1 - η → |deriv Φ u| ≤ 4 * C / η := by
    intro u hu1 hu2
    have huO : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ha : η / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hb : 1 - η / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have t1 := hconv.tangent_le huO ha (hder u huO)
    have t2 := hconv.tangent_le huO hb (hder u huO)
    have b1 := abs_le.1 (hC u ⟨huO.1.le, huO.2.le⟩)
    have b2 := abs_le.1 (hC (η / 2) ⟨ha.1.le, ha.2.le⟩)
    have b3 := abs_le.1 (hC (1 - η / 2) ⟨hb.1.le, hb.2.le⟩)
    have k1 : deriv Φ u * (η / 2) ≤ 2 * C := by
      rcases le_or_gt (deriv Φ u) 0 with hneg | hpos
      · nlinarith
      · nlinarith
    have k2 : -(2 * C) ≤ deriv Φ u * (η / 2) := by
      rcases le_or_gt 0 (deriv Φ u) with hpos | hneg
      · nlinarith
      · nlinarith
    rw [abs_le]
    constructor
    · rw [neg_le, le_div_iff₀ h0]; linarith
    · rw [le_div_iff₀ h0]; linarith
  refine Vphi_anti h hm (φ' := fun x ↦ (1 - 2 * η) * deriv Φ (η + (1 - 2 * η) * clamp x))
    hcont.measurable ?_ ⟨C, fun x ↦ hC _ (hI x)⟩ ⟨4 * C / η, fun x ↦ ?_⟩ ?_ j
  · exact ((measurable_deriv Φ).comp (by fun_prop : Measurable fun x : ℝ ↦
      η + (1 - 2 * η) * clamp x)).const_mul _
  · rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 - 2 * η)]
    have := hbd _ (hu x).1 (hu x).2
    have h4 : 0 ≤ 4 * C / η := by positivity
    nlinarith [abs_nonneg (deriv Φ (η + (1 - 2 * η) * clamp x))]
  · intro a b a0 a1 b0 b1
    rw [clamp_of_mem a0 a1, clamp_of_mem b0 b1]
    have ua := affine_mem h0 h1 a0 a1
    have ub := affine_mem h0 h1 b0 b1
    have := hconv.tangent_le (u := η + (1 - 2 * η) * a) (v := η + (1 - 2 * η) * b)
      ⟨by linarith [ua.1], by linarith [ua.2]⟩ ⟨by linarith [ub.1], by linarith [ub.2]⟩
      (hder _ ⟨by linarith [ua.1], by linarith [ua.2]⟩)
    linarith

/-- Convex order in the rate for the limit posterior laws. -/
theorem co_limit {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {Φ : ℝ → ℝ}
    (hc : ContinuousOn Φ (Icc 0 1)) (hconv : ConvexOn ℝ (Ioo 0 1) Φ)
    (hd : DifferentiableOn ℝ Φ (Ioo 0 1)) :
    ∫ x, Φ (Mr x) ∂rhoLim (lam + mu) ≤ ∫ x, Φ (Mr x) ∂rhoLim lam := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3) with hη
  have η0 : ∀ n, 0 < η n := fun n ↦ by positivity
  have η1 : ∀ n, η n < 1 / 2 := fun n ↦ by
    rw [hη]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  have ηt : Tendsto η atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 := this.comp (tendsto_add_atTop_nat 2)
    refine h3.congr fun n ↦ ?_
    simp only [Function.comp_apply, hη]; push_cast; ring_nf
  have hI : ∀ n (x : ℝ≥0∞), η n + (1 - 2 * η n) * Mr x ∈ Icc (0 : ℝ) 1 := fun n x ↦ by
    have := affine_mem (η0 n) (η1 n) (Mr_nonneg x) (Mr_le_one x)
    exact ⟨by linarith [this.1, η0 n], by linarith [this.2, η0 n]⟩
  have hcont : ∀ n, Continuous fun x : ℝ≥0∞ ↦ Φ (η n + (1 - 2 * η n) * Mr x) := fun n ↦
    hc.comp_continuous (by have := continuous_Mr; fun_prop) (hI n)
  have step : ∀ n, ∫ x, Φ (η n + (1 - 2 * η n) * Mr x) ∂rhoLim (lam + mu)
      ≤ ∫ x, Φ (η n + (1 - 2 * η n) * Mr x) ∂rhoLim lam := by
    intro n
    have t1 := tendsto_integral_nuMix (lam := lam + mu) (by linarith) (hcont n)
    have t2 := tendsto_integral_nuMix h (hcont n)
    have := le_of_tendsto_of_tendsto' t1 t2 fun j ↦ by
      have := co_fin h hm hc hconv hd (η0 n) (η1 n) j
      simpa [Vphi, clamp_Mr] using this
    linarith
  have lim : ∀ l : ℝ, Tendsto (fun n ↦ ∫ x, Φ (η n + (1 - 2 * η n) * Mr x) ∂rhoLim l) atTop
      (𝓝 (∫ x, Φ (Mr x) ∂rhoLim l)) := by
    intro l
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hcont n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ Eventually.of_forall fun x ↦ hC _ (hI n x)) (Eventually.of_forall fun x ↦ ?_)
    have hx : Mr x ∈ Icc (0 : ℝ) 1 := ⟨Mr_nonneg x, Mr_le_one x⟩
    have ht : Tendsto (fun n ↦ η n + (1 - 2 * η n) * Mr x) atTop (𝓝 (Mr x)) := by
      have := ηt.add (((tendsto_const_nhds (x := (1 : ℝ))).sub (ηt.const_mul 2)).mul_const (Mr x))
      simpa using this
    exact ((hc (Mr x) hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨ht, Eventually.of_forall fun n ↦ hI n x⟩))
  exact le_of_tendsto_of_tendsto' (lim _) (lim _) step

end LatinAsymptotics
