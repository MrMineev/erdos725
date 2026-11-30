import Erdos725Target

/-!
# The target statement for `k ≤ n / 2`

`Erdos725Target.Statement` restricted to functions `k` with `2 k(n) ≤ n`, from the closed form
`LatinAsymptotics.Switching.log_L_sub_log_closedForm`.
-/

open Filter Asymptotics Topology

namespace Erdos725Proof

open Erdos725Target

theorem closedForm_eq (k n : ℕ) :
    closedForm k n = LatinAsymptotics.Switching.closedForm n k
      * Real.exp (-(k : ℝ) / 2 + k / (3 * (n : ℝ))) := rfl

theorem switching_closedForm_pos (k n : ℕ) : 0 < LatinAsymptotics.Switching.closedForm n k := by
  unfold LatinAsymptotics.Switching.closedForm
  positivity

theorem closedForm_pos (k n : ℕ) : 0 < closedForm k n := by
  rw [closedForm_eq]
  exact mul_pos (switching_closedForm_pos k n) (Real.exp_pos _)

theorem log_closedForm (k n : ℕ) :
    Real.log (closedForm k n) = Real.log (LatinAsymptotics.Switching.closedForm n k)
      - (k : ℝ) / 2 + k / (3 * (n : ℝ)) := by
  rw [closedForm_eq, Real.log_mul (switching_closedForm_pos k n).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-- The error bound of the closed form at `λ ≤ 2`. -/
noncomputable def halfErr (n : ℕ) : ℝ :=
  450 * 2 ^ 6 * Real.exp 16 * (1 + Real.log n) / ((n : ℝ) - 1)

theorem abs_log_sub_le_halfErr {k n : ℕ} (hk : 2 * k ≤ n) (hn : 3 ≤ n) :
    |Real.log (Erdos725.L k n : ℝ) - Real.log (closedForm k n)| ≤ halfErr n := by
  have hkn : k < n := by omega
  have key := LatinAsymptotics.Switching.log_L_sub_log_closedForm k n hkn hn
  rw [log_closedForm]
  refine key.trans ?_
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk2 : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
  have hd : 0 < (n : ℝ) - k := by linarith
  have hlam0 : 0 ≤ (n : ℝ) / ((n : ℝ) - k) := div_nonneg (by linarith) hd.le
  have hlam : (n : ℝ) / ((n : ℝ) - k) ≤ 2 := by
    rw [div_le_iff₀ hd]
    linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  unfold halfErr
  have h6 : ((n : ℝ) / ((n : ℝ) - k)) ^ 6 ≤ 2 ^ 6 := pow_le_pow_left₀ hlam0 hlam 6
  have he : Real.exp (8 * ((n : ℝ) / ((n : ℝ) - k))) ≤ Real.exp 16 :=
    Real.exp_le_exp.mpr (by linarith)
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  gcongr

theorem tendsto_halfErr : Tendsto halfErr atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 0 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h := ((h0.add h1).const_mul (450 * 2 ^ 6 * Real.exp 16))
  simp only [add_zero, mul_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, halfErr, pow_zero, pow_one, one_mul]
  ring

/-- **The target for `k ≤ n / 2`.** -/
theorem statement_of_le_half (k : ℕ → ℕ) (hk : ∀ n, 2 * k n ≤ n) :
    (fun n ↦ (Erdos725.L (k n) n : ℝ)) ~[atTop] fun n ↦ answer (k n) n := by
  apply isEquivalent_of_tendsto_one
  have hexp : Tendsto (fun n ↦ Real.exp (Real.log (Erdos725.L (k n) n : ℝ)
      - Real.log (closedForm (k n) n))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    refine (Real.continuous_exp.tendsto 0).comp ?_
    refine squeeze_zero_norm' ?_ tendsto_halfErr
    filter_upwards [eventually_ge_atTop 3] with n hn
    exact abs_log_sub_le_halfErr (hk n) hn
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hkn : k n < n := by have := hk n; omega
  have hL : (0 : ℝ) < Erdos725.L (k n) n := LatinAsymptotics.L_pos_of_le hkn.le
  simp only [Pi.div_apply, answer, if_pos hkn]
  rw [Real.exp_sub, Real.exp_log hL, Real.exp_log (closedForm_pos _ _)]

end Erdos725Proof
