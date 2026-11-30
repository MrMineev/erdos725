import LatinAsymptotics.Tree.LapClose

/-!
# The second-order remainder is `O(ε^{3/2})`

`Fr (lam + mu) (nuDLim lam) - Fr (lam + mu) (nuDLim (lam + mu)) ≤ remK (lam + mu) · ε √ε` with
`ε = dW lam mu`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

/-- The constant in the remainder bound. -/
noncomputable def remK (L : ℝ) : ℝ :=
  4 * (8 * L * √(24 * √L) + √(8 * L) * (24 * √L))
    + L * (4 * (8 * √(24 / √L) + √8 * (24 / √L)))

theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |a - b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith

theorem rem_bound {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) :
    Fr (lam + mu) (nuDLim lam) - Fr (lam + mu) (nuDLim (lam + mu))
      ≤ remK (lam + mu) * (dW lam mu * √(dW lam mu)) := by
  have hL : 0 < lam + mu := by linarith
  set L := lam + mu with hLdef
  set ε := dW lam mu with hε
  have hε0 : 0 ≤ ε := dW_nonneg h hm
  have := nuDLim_prob h
  have := nuDLim_prob hL
  have := Ulaw_prob hL.le (nuDLim lam)
  have := Ulaw_prob hL.le (nuDLim L)
  have := Jlaw_prob L (nuDLim lam)
  have := Jlaw_prob L (nuDLim L)
  have := csum_prob hL.le (nuDLim lam)
  have := csum_prob hL.le (nuDLim L)
  have hsL : 0 < √L := Real.sqrt_pos.2 hL
  have key := remainder hL (nuDLim_good h) (nuDLim_good hL) (Lap_Jlaw_nuDLim hL)
  -- T1
  have k1 := key_int (A := 8 * L * ε) (B := 24 * √L * ε)
    (p := fun τ ↦ lap (csum L (nuDLim L)) τ - lap (csum L (nuDLim lam)) τ)
    (q := fun τ ↦ lap (Ulaw L (nuDLim lam)) τ - lap (Ulaw L (nuDLim L)) τ)
    (by positivity) (by positivity)
    ((measurable_lap _).sub (measurable_lap _)) ((measurable_lap _).sub (measurable_lap _))
    (fun τ hτ ↦ abs_sub_le_one (lap_nonneg _ _) (lap_le_one _ hτ.le) (lap_nonneg _ _)
      (lap_le_one _ hτ.le))
    (fun τ hτ ↦ by
      have := lapS_close h hm hL hτ
      calc _ ≤ L * (8 * √τ * dW lam mu) := this
        _ = _ := by ring)
    (fun τ hτ ↦ abs_sub_le_one (lap_nonneg _ _) (lap_le_one _ hτ.le) (lap_nonneg _ _)
      (lap_le_one _ hτ.le))
    (fun τ hτ ↦ by
      have := lapU_close h hm hL hτ
      rw [abs_sub_comm] at this
      have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
      have e := Real.mul_self_sqrt hL.le
      calc _ ≤ L * (8 * (3 / √(τ * L)) * dW lam mu) := this
        _ = (√L * √L) * (8 * (3 / (√τ * √L)) * ε) := by rw [Real.sqrt_mul hτ.le, e]
        _ = _ := by field_simp; ring)
  -- T3
  have k3 := key_int (A := 8 * ε) (B := 24 / √L * ε)
    (p := fun τ ↦ lap (nuDLim L) τ - lap (nuDLim lam) τ)
    (q := fun τ ↦ lap (Jlaw L (nuDLim lam)) τ - lap (Jlaw L (nuDLim L)) τ)
    (by positivity) (by positivity)
    ((measurable_lap _).sub (measurable_lap _)) ((measurable_lap _).sub (measurable_lap _))
    (fun τ hτ ↦ abs_sub_le_one (lap_nonneg _ _) (lap_le_one _ hτ.le) (lap_nonneg _ _)
      (lap_le_one _ hτ.le))
    (fun τ hτ ↦ by
      have := lap_close h hm hτ
      calc _ ≤ 8 * √τ * dW lam mu := this
        _ = _ := by ring)
    (fun τ hτ ↦ abs_sub_le_one (lap_nonneg _ _) (lap_le_one _ hτ.le) (lap_nonneg _ _)
      (lap_le_one _ hτ.le))
    (fun τ hτ ↦ by
      have := lapJ_close h hm hL hτ
      rw [abs_sub_comm] at this
      have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ
      calc _ ≤ 8 * (3 / √(τ * L)) * dW lam mu := this
        _ = 8 * (3 / (√τ * √L)) * ε := by rw [Real.sqrt_mul hτ.le]
        _ = _ := by field_simp; ring)
  have c1 : (fun τ ↦ (lap (Ulaw L (nuDLim lam)) τ - lap (Ulaw L (nuDLim L)) τ)
      * (lap (csum L (nuDLim L)) τ - lap (csum L (nuDLim lam)) τ) / τ)
      = fun τ ↦ (lap (csum L (nuDLim L)) τ - lap (csum L (nuDLim lam)) τ)
        * (lap (Ulaw L (nuDLim lam)) τ - lap (Ulaw L (nuDLim L)) τ) / τ := by
    funext τ; ring
  have c3 : (fun τ ↦ (lap (Jlaw L (nuDLim lam)) τ - lap (Jlaw L (nuDLim L)) τ)
      * (lap (nuDLim L) τ - lap (nuDLim lam) τ) / τ)
      = fun τ ↦ (lap (nuDLim L) τ - lap (nuDLim lam) τ)
        * (lap (Jlaw L (nuDLim lam)) τ - lap (Jlaw L (nuDLim L)) τ) / τ := by
    funext τ; ring
  rw [c1, c3] at key
  have e1 : 4 * (8 * L * ε * √(24 * √L * ε) + √(8 * L * ε) * (24 * √L * ε))
      + L * (4 * (8 * ε * √(24 / √L * ε) + √(8 * ε) * (24 / √L * ε)))
      = remK L * (ε * √ε) := by
    rw [Real.sqrt_mul (by positivity) ε, Real.sqrt_mul (by positivity) ε,
      Real.sqrt_mul (by positivity) ε, Real.sqrt_mul (by norm_num) ε, remK]
    ring
  rw [← e1]
  have := mul_le_mul_of_nonneg_left k3.2 hL.le
  linarith [k1.2]

end LatinAsymptotics
