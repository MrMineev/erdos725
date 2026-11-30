import Mathlib

/-!
# Two families of test functions

`y ↦ e^{-τ y}` and `y ↦ e^{-c/(s+y)}` (zero where `s + y ≤ 0`), with the bounds
`|F''(y)| y^{3/2} ≤ √τ` and `≤ 3/√c` needed for the convex-order estimate.
-/

open Set Filter Topology

namespace LatinAsymptotics

theorem sqrt_exp_bound {v : ℝ} (hv : 0 ≤ v) : v * √v * Real.exp (-v) ≤ 1 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hv
  have h2 : √v ≤ (1 + v) / 2 := by
    have := Real.sq_sqrt hv; nlinarith [sq_nonneg (√v - 1), Real.sqrt_nonneg v]
  have h3 := mul_le_mul_of_nonneg_left h2 hv
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos v)]
  nlinarith

theorem expF_bound {τ : ℝ} (hτ : 0 < τ) {y : ℝ} (hy : 0 < y) :
    |τ ^ 2 * Real.exp (-τ * y)| * (y * √y) ≤ √τ := by
  have hs := Real.mul_self_sqrt hτ.le
  have := sqrt_exp_bound (v := τ * y) (by positivity)
  rw [Real.sqrt_mul hτ.le] at this
  rw [abs_of_nonneg (by positivity)]
  calc τ ^ 2 * Real.exp (-τ * y) * (y * √y)
      = (√τ * √τ) * τ * Real.exp (-τ * y) * (y * √y) := by rw [hs]; ring
    _ = √τ * (τ * y * (√τ * √y) * Real.exp (-(τ * y))) := by rw [neg_mul]; ring
    _ ≤ √τ * 1 := by gcongr
    _ = √τ := mul_one _

/-- `e^{-c/x}` for `x > 0`, and `0` for `x ≤ 0`. -/
noncomputable def Ec (c x : ℝ) : ℝ := if x ≤ 0 then 0 else Real.exp (-c * x⁻¹)

theorem Ec_of_pos (c : ℝ) {x : ℝ} (hx : 0 < x) : Ec c x = Real.exp (-c * x⁻¹) := by
  simp [Ec, not_le.2 hx]

theorem Ec_of_nonpos (c : ℝ) {x : ℝ} (hx : x ≤ 0) : Ec c x = 0 := by simp [Ec, hx]

theorem Ec_nonneg (c x : ℝ) : 0 ≤ Ec c x := by
  unfold Ec; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem Ec_le_one {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : Ec c x ≤ 1 := by
  unfold Ec; split_ifs with h
  · exact zero_le_one
  · have hx : 0 < x := not_le.1 h
    exact Real.exp_le_one_iff.2 (by have := mul_nonneg hc (inv_pos.2 hx).le; linarith)

theorem Ec_le {c : ℝ} (hc : 0 < c) (x : ℝ) : Ec c x ≤ |x| / c := by
  unfold Ec; split_ifs with h
  · positivity
  · have hx : 0 < x := not_le.1 h
    have hv : 0 < c * x⁻¹ := by positivity
    have h1 := Real.add_one_le_exp (c * x⁻¹)
    rw [neg_mul, Real.exp_neg, abs_of_pos hx]
    calc (Real.exp (c * x⁻¹))⁻¹ ≤ (c * x⁻¹)⁻¹ := inv_anti₀ hv (by linarith)
      _ = x / c := by field_simp

theorem continuous_Ec {c : ℝ} (hc : 0 < c) : Continuous (Ec c) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact (Ec_of_nonpos c (le_of_lt hz)).symm
  · unfold ContinuousAt
    rw [Ec_of_nonpos c le_rfl]
    refine squeeze_zero_norm (a := fun x ↦ |x| / c) (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (Ec_nonneg c t)]; exact Ec_le hc t
    · have : Continuous fun x : ℝ ↦ |x| / c := continuous_abs.div_const c
      simpa using this.tendsto 0
  · have : ContinuousAt (fun x : ℝ ↦ Real.exp (-c * x⁻¹)) x :=
      (continuousAt_const.mul (continuousAt_inv₀ hx.ne')).rexp
    refine this.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact (Ec_of_pos c hz).symm

/-- First derivative of `y ↦ e^{-c/(s+y)}`. -/
noncomputable def G1 (c s y : ℝ) : ℝ := Real.exp (-c * (s + y)⁻¹) * (c * ((s + y)⁻¹) ^ 2)

/-- Second derivative of `y ↦ e^{-c/(s+y)}`. -/
noncomputable def G2 (c s y : ℝ) : ℝ :=
  Real.exp (-c * (s + y)⁻¹) * (c ^ 2 * ((s + y)⁻¹) ^ 4 - 2 * c * ((s + y)⁻¹) ^ 3)

theorem hasDerivAt_G (c : ℝ) {s y : ℝ} (h : s + y ≠ 0) :
    HasDerivAt (fun y ↦ Real.exp (-c * (s + y)⁻¹)) (G1 c s y) y := by
  have hw : HasDerivAt (fun y ↦ s + y) 1 y := (hasDerivAt_id' y).const_add s
  have hi := hw.inv h
  have := (hi.const_mul (-c)).exp
  simp only [Pi.inv_apply] at this
  refine this.congr_deriv ?_
  unfold G1; field_simp

theorem hasDerivAt_G1 (c : ℝ) {s y : ℝ} (h : s + y ≠ 0) :
    HasDerivAt (G1 c s) (G2 c s y) y := by
  have hw : HasDerivAt (fun y ↦ s + y) 1 y := (hasDerivAt_id' y).const_add s
  have hi := hw.inv h
  have := (hasDerivAt_G c h).mul ((hi.pow 2).const_mul c)
  simp only [Pi.inv_apply, Pi.pow_apply] at this
  refine this.congr_deriv ?_
  unfold G1 G2
  norm_num
  field_simp
  ring

theorem hasDerivAt_Ec (c : ℝ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    HasDerivAt (fun y ↦ Ec c (s + y)) (G1 c s y) y := by
  refine (hasDerivAt_G c (by linarith : s + y ≠ 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz
  exact Ec_of_pos c (by have : (0 : ℝ) < z := hz; linarith)

theorem cube_exp_bound {v : ℝ} (hv : 0 ≤ v) : Real.exp (-v) * (v ^ 2 + 2 * v) * √v ≤ 3 := by
  have h1 : 1 + v + v ^ 2 / 2 + v ^ 3 / 6 ≤ Real.exp v := by
    have := Real.sum_le_exp_of_nonneg hv 4
    simpa [Finset.sum_range_succ, Nat.factorial] using this
  have h2 : √v ≤ (1 + v) / 2 := by
    have := Real.sq_sqrt hv; nlinarith [sq_nonneg (√v - 1), Real.sqrt_nonneg v]
  have h3 : (v ^ 2 + 2 * v) * √v ≤ (v ^ 2 + 2 * v) * ((1 + v) / 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (v ^ 2 + 2 * v) * √v ≤ 3 * Real.exp v := by nlinarith [pow_nonneg hv 2, pow_nonneg hv 3]
  rw [Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos v)]
  linarith

theorem G2_bound {c s y : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hy : 0 < y) :
    |G2 c s y| * (y * √y) ≤ 3 / √c := by
  have hw : 0 < s + y := by linarith
  have hr : 0 < √(s + y) := Real.sqrt_pos.2 hw
  have hq : 0 < √c := Real.sqrt_pos.2 hc
  have hw2 : √(s + y) * √(s + y) = s + y := Real.mul_self_sqrt hw.le
  have hv0 : 0 ≤ c * (s + y)⁻¹ := by positivity
  have hv : √(c * (s + y)⁻¹) = √c * (√(s + y))⁻¹ := by
    rw [Real.sqrt_mul hc.le, Real.sqrt_inv]
  have key := cube_exp_bound hv0
  rw [hv] at key
  have hA : |G2 c s y| ≤ Real.exp (-(c * (s + y)⁻¹))
      * ((c * (s + y)⁻¹) ^ 2 + 2 * (c * (s + y)⁻¹)) * ((s + y)⁻¹) ^ 2 := by
    have e : G2 c s y = Real.exp (-(c * (s + y)⁻¹))
        * ((c * (s + y)⁻¹) ^ 2 - 2 * (c * (s + y)⁻¹)) * ((s + y)⁻¹) ^ 2 := by
      unfold G2; rw [neg_mul]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((s + y)⁻¹) ^ 2)]
    gcongr
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (c * (s + y)⁻¹)]
  have hB : y * √y ≤ (s + y) * √(s + y) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) hw.le
  have alg : ∀ X r q : ℝ, 0 < r → 0 < q →
      X * ((r * r)⁻¹) ^ 2 * (r * r * r) = X * (q * r⁻¹) / q := fun X r q hr hq ↦ by
    field_simp
  calc |G2 c s y| * (y * √y)
      ≤ (Real.exp (-(c * (s + y)⁻¹)) * ((c * (s + y)⁻¹) ^ 2 + 2 * (c * (s + y)⁻¹))
          * ((s + y)⁻¹) ^ 2) * ((s + y) * √(s + y)) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = Real.exp (-(c * (s + y)⁻¹)) * ((c * (s + y)⁻¹) ^ 2 + 2 * (c * (s + y)⁻¹))
          * (√c * (√(s + y))⁻¹) / √c := by
        rw [← alg _ _ _ hr hq, hw2]
    _ ≤ 3 / √c := div_le_div_of_nonneg_right key hq.le

end LatinAsymptotics
