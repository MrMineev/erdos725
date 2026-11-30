import LatinAsymptotics.Switching.Row2
import LatinAsymptotics.Switching.Dense

/-!
# The closed form for Latin rectangles

For `k < n`, `n ≥ 3` and `λ = n / (n - k)`,
`|ln L(k, n) - (ln (closedForm n k) - k / 2 + k / (3 n))| ≤ 450 λ⁶ exp (8 λ) (1 + ln n) / (n - 1)`.
In particular, for `k ≤ (1 - η) n` the error is `O_η (ln n / n)`.
-/

open Finset

namespace LatinAsymptotics.Switching

/-- The error bound of the row ratio to second order, as a function of `x = n - m`. -/
noncomputable def rowErr2 (n : ℕ) (x : ℝ) : ℝ :=
  300 * ((n : ℝ) / x) ^ 6 * Real.exp (8 * ((n : ℝ) / x)) * (1 + Real.log n) / ((n : ℝ) - 1) ^ 2

theorem rowErr2_anti {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    rowErr2 n y ≤ rowErr2 n x := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) / y ≤ n / x := div_le_div_of_nonneg_left (by linarith) hx hxy
  have h0 : 0 ≤ (n : ℝ) / y := div_nonneg (by linarith) (hx.le.trans hxy)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  unfold rowErr2
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 6) (by norm_num))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le ?_
  have := h0.trans h1
  positivity

theorem rowFactor_pos {n m : ℕ} (hm : m < n) : 0 < rowFactor n m := by
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  unfold rowFactor
  have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (0 : ℝ) < ((n - m - 1) * n).factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 : (0 : ℝ) < ((n - m) * n).factorial := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- The accumulated bound. -/
theorem abs_log_L_sub_sum2 (n : ℕ) (hn : 3 ≤ n) : ∀ k, k < n →
    |Real.log (Erdos725.L k n : ℝ)
        - ∑ m ∈ range k, (Real.log (rowFactor n m) - 1 / 2 + 1 / (3 * (n : ℝ)))|
      ≤ ∑ m ∈ range k, rowErr2 n ((n : ℝ) - m)
  | 0, _ => by
    have h1 : Erdos725.L 0 n = 1 := L_zero n
    simp [h1]
  | k + 1, hk => by
    have ih := abs_log_L_sub_sum2 n hn k (by omega)
    have hrow := log_row_ratio2 (m := k) (n := n) (by omega) hn
    change _ ≤ rowErr2 n ((n : ℝ) - k) at hrow
    have hL : (0 : ℝ) < Erdos725.L k n := L_pos_of_le (by omega)
    have hL' : (0 : ℝ) < Erdos725.L (k + 1) n := L_pos_of_le (by omega)
    rw [Real.log_div hL'.ne' hL.ne'] at hrow
    rw [sum_range_succ, sum_range_succ]
    rw [abs_le] at ih hrow ⊢
    constructor <;> linarith [ih.1, ih.2, hrow.1, hrow.2]

/-- **The closed form for Latin rectangles.** -/
theorem log_L_sub_log_closedForm (k n : ℕ) (hk : k < n) (hn : 3 ≤ n) :
    |Real.log (Erdos725.L k n : ℝ) - (Real.log (closedForm n k) - (k : ℝ) / 2 + k / (3 * (n : ℝ)))|
      ≤ 450 * ((n : ℝ) / ((n : ℝ) - k)) ^ 6 * Real.exp (8 * ((n : ℝ) / ((n : ℝ) - k)))
        * (1 + Real.log n) / ((n : ℝ) - 1) := by
  have key := abs_log_L_sub_sum2 n hn k hk
  have hkr : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - k := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hsum : ∑ m ∈ range k, (Real.log (rowFactor n m) - 1 / 2 + 1 / (3 * (n : ℝ)))
      = Real.log (closedForm n k) - (k : ℝ) / 2 + k / (3 * (n : ℝ)) := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
      nsmul_eq_mul, ← prod_rowFactor n k hk.le, Real.log_prod]
    · ring
    · exact fun m hm ↦ (rowFactor_pos ((mem_range.mp hm).trans hk)).ne'
  rw [hsum] at key
  refine key.trans ?_
  have hle : ∑ m ∈ range k, rowErr2 n ((n : ℝ) - m) ≤ k * rowErr2 n ((n : ℝ) - k) := by
    have : ∀ m ∈ range k, rowErr2 n ((n : ℝ) - m) ≤ rowErr2 n ((n : ℝ) - k) := by
      intro m hm
      have : (m : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hm).le
      exact rowErr2_anti hn hd (by linarith)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  refine hle.trans ?_
  unfold rowErr2
  set A : ℝ := ((n : ℝ) / ((n : ℝ) - k)) ^ 6 * Real.exp (8 * ((n : ℝ) / ((n : ℝ) - k)))
    * (1 + Real.log n) with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ (n : ℝ) / ((n : ℝ) - k) := div_nonneg (by linarith) hd.le
    rw [hA]; positivity
  have hs : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have e1 : (k : ℝ) * (300 * ((n : ℝ) / ((n : ℝ) - k)) ^ 6
      * Real.exp (8 * ((n : ℝ) / ((n : ℝ) - k))) * (1 + Real.log n) / ((n : ℝ) - 1) ^ 2)
      = 300 * A * (k / ((n : ℝ) - 1)) / ((n : ℝ) - 1) := by
    rw [hA]; field_simp
  have e2 : 450 * ((n : ℝ) / ((n : ℝ) - k)) ^ 6 * Real.exp (8 * ((n : ℝ) / ((n : ℝ) - k)))
      * (1 + Real.log n) / ((n : ℝ) - 1) = 300 * A * (3 / 2) / ((n : ℝ) - 1) := by
    rw [hA]; ring
  rw [e1, e2]
  refine div_le_div_of_nonneg_right ?_ hs.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hs]
  linarith

end LatinAsymptotics.Switching
