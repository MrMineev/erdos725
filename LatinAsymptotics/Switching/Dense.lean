import LatinAsymptotics.Switching.RowRatio
import LatinAsymptotics.RectSharp

/-!
# The Godsil–McKay formula up to a bounded factor

For `k < n`, `n ≥ 3` and `λ = n / (n - k)`,
`|ln L(k, n) - ln GM(k, n)| ≤ 9 λ⁴ exp (4 λ)`.
In particular the error is bounded for `k ≤ (1 - η) n`.
-/

open Finset

namespace LatinAsymptotics.Switching

/-- The error bound of the row ratio, as a function of `x = n - m`. -/
noncomputable def rowErr (n : ℕ) (x : ℝ) : ℝ :=
  8 * ((n : ℝ) / x) ^ 4 * Real.exp (4 * ((n : ℝ) / x)) / ((n : ℝ) - 1)

theorem rowErr_anti {n : ℕ} (hn : 3 ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    rowErr n y ≤ rowErr n x := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) / y ≤ n / x := div_le_div_of_nonneg_left (by linarith) hx hxy
  have h0 : 0 ≤ (n : ℝ) / y := div_nonneg (by linarith) (hx.le.trans hxy)
  unfold rowErr
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 4) (by norm_num))
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le ?_
  have := h0.trans h1
  positivity

/-- One more row, compared with the Godsil–McKay formula. -/
theorem abs_log_L_sub_succ' (m n : ℕ) (hm : m + 1 < n) (hn : 3 ≤ n) (B : ℝ)
    (h : |Real.log (Erdos725.L m n : ℝ) - Real.log (godsilMcKay m n)| ≤ B) :
    |Real.log (Erdos725.L (m + 1) n : ℝ) - Real.log (godsilMcKay (m + 1) n)|
      ≤ B + rowErr n ((n : ℝ) - m)
        + (n : ℝ) / 2 * (1 / ((n : ℝ) - m - 1) - 1 / ((n : ℝ) - m)) := by
  have hΔ := log_godsilMcKay_succ m n hm
  have hrow := log_row_ratio (m := m) (n := n) (by omega) hn
  have hL : (0 : ℝ) < Erdos725.L m n := L_pos_of_le (by omega)
  have hL' : (0 : ℝ) < Erdos725.L (m + 1) n := L_pos_of_le (by omega)
  have hc1 : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub (by omega)]
  have hc2 : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc1, hc2] at hΔ
  have hmr : (m : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : m + 2 ≤ n)
  set D : ℝ := (n : ℝ) - m with hD
  have hD2 : 2 ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [Real.log_div hL'.ne' hL.ne', Real.log_mul hf.ne' (by positivity), Real.log_pow,
    Real.log_div hD0.ne' hn0.ne'] at hrow
  change _ ≤ rowErr n D at hrow
  -- the logarithm
  have hlog1 : 1 / D ≤ Real.log D - Real.log (D - 1) := by
    rw [← Real.log_div hD0.ne' hD1.ne']
    have := Real.one_sub_inv_le_log_of_pos (div_pos hD0 hD1)
    have e : 1 - (D / (D - 1))⁻¹ = 1 / D := by field_simp; ring
    linarith
  have hlog2 : Real.log D - Real.log (D - 1) ≤ 1 / (D - 1) := by
    rw [← Real.log_div hD0.ne' hD1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hD0 hD1)
    have e : D / (D - 1) - 1 = 1 / (D - 1) := by field_simp; ring
    linarith
  have hmD : (m : ℝ) / (2 * D) = (n : ℝ) / 2 * (1 / D) - 1 / 2 := by
    have hm' : (m : ℝ) = n - D := by rw [hD]; ring
    rw [hm']; field_simp
  have hn2 : 0 ≤ (n : ℝ) / 2 := by positivity
  have g1 := mul_le_mul_of_nonneg_left hlog1 hn2
  have g2 := mul_le_mul_of_nonneg_left hlog2 hn2
  rw [abs_le] at h hrow ⊢
  constructor <;> nlinarith [h.1, h.2, hrow.1, hrow.2]

/-- The accumulated bound. -/
theorem abs_log_L_sub_le_sum' (n : ℕ) (hn : 3 ≤ n) : ∀ k, k < n →
    |Real.log (Erdos725.L k n : ℝ) - Real.log (godsilMcKay k n)|
      ≤ ∑ m ∈ range k, rowErr n ((n : ℝ) - m) + (n : ℝ) / 2 * (1 / ((n : ℝ) - k) - 1 / n)
  | 0, _ => by
    have h1 : Erdos725.L 0 n = 1 := L_zero n
    simp [h1, godsilMcKay]
  | k + 1, hk => by
    have ih := abs_log_L_sub_le_sum' n hn k (by omega)
    have := abs_log_L_sub_succ' k n hk hn _ ih
    rw [sum_range_succ]
    push_cast
    have e : (n : ℝ) - (k + 1) = (n : ℝ) - k - 1 := by ring
    rw [e]
    linarith

/-- **The Godsil–McKay formula up to a bounded factor.** For `k < n`, `n ≥ 3` and
`λ = n / (n - k)`: `|ln L(k, n) - ln GM(k, n)| ≤ 9 λ⁴ exp (4 λ)`. -/
theorem log_L_sub_log_godsilMcKay_le_dense (k n : ℕ) (hk : k < n) (hn : 3 ≤ n) :
    |Real.log (Erdos725.L k n : ℝ) - Real.log (godsilMcKay k n)|
      ≤ 9 * ((n : ℝ) / ((n : ℝ) - k)) ^ 4 * Real.exp (4 * ((n : ℝ) / ((n : ℝ) - k))) := by
  refine (abs_log_L_sub_le_sum' n hn k hk).trans ?_
  have hkr : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - k := by linarith
  set lam : ℝ := (n : ℝ) / ((n : ℝ) - k) with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ hd]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hE1 : 1 ≤ Real.exp (4 * lam) := Real.one_le_exp (by linarith)
  have hsum : ∑ m ∈ range k, rowErr n ((n : ℝ) - m) ≤ k * rowErr n ((n : ℝ) - k) := by
    have : ∀ m ∈ range k, rowErr n ((n : ℝ) - m) ≤ rowErr n ((n : ℝ) - k) := by
      intro m hm
      have : (m : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hm).le
      exact rowErr_anti hn hd (by linarith)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hk1 : (k : ℝ) * rowErr n ((n : ℝ) - k) ≤ 8 * lam ^ 4 * Real.exp (4 * lam) := by
    unfold rowErr
    rw [← hlam, ← mul_div_assoc, div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ 8 * lam ^ 4 * Real.exp (4 * lam) := by positivity
    nlinarith
  have h2 : (n : ℝ) / 2 * (1 / ((n : ℝ) - k) - 1 / n) ≤ lam / 2 := by
    have : 0 ≤ (n : ℝ) / 2 * (1 / n) := by positivity
    have e : (n : ℝ) / 2 * (1 / ((n : ℝ) - k)) = lam / 2 := by rw [hlam]; ring
    linarith [mul_sub ((n : ℝ) / 2) (1 / ((n : ℝ) - k)) (1 / n)]
  have h3 : lam / 2 ≤ lam ^ 4 * Real.exp (4 * lam) := by
    have : lam ≤ lam ^ 4 := by
      calc lam = lam ^ 1 := (pow_one _).symm
        _ ≤ lam ^ 4 := pow_le_pow_right₀ hlam1 (by norm_num)
    nlinarith [pow_pos (by linarith : 0 < lam) 4]
  linarith

end LatinAsymptotics.Switching
