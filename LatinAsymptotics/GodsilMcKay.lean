import LatinAsymptotics.RectanglesClosed
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Latin rectangles and the Godsil–McKay formula

For `k < n`, the logarithm of the number `Erdos725.L k n` of `k × n` Latin rectangles and the
logarithm of the Godsil–McKay formula
`(n!)^k ((n)_k / n^k)^n (1 - k/n)^(-n/2) e^(-k/2)` differ by `o(n ln n)`, uniformly in `k`.
-/

open Filter Asymptotics

namespace LatinAsymptotics

/-- The Godsil–McKay formula `(n!)^k ((n)_k / n^k)^n (1 - k/n)^(-n/2) e^(-k/2)`, where
`(n)_k = n (n-1) ⋯ (n-k+1)`. -/
noncomputable def godsilMcKay (k n : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ k * ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) ^ n
    * (1 - (k : ℝ) / n) ^ (-(n : ℝ) / 2) * Real.exp (-(k : ℝ) / 2)

theorem godsilMcKay_pos (k n : ℕ) (hk : k < n) : 0 < godsilMcKay k n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (0 : ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.2 hk.le
  have h3 : (0 : ℝ) < 1 - (k : ℝ) / n := by rw [sub_pos, div_lt_one hn]; exact hkn
  unfold godsilMcKay
  have := Real.rpow_pos_of_pos h3 (-(n : ℝ) / 2)
  have := Real.exp_pos (-(k : ℝ) / 2)
  positivity

theorem log_godsilMcKay (k n : ℕ) (hk : k < n) :
    Real.log (godsilMcKay k n)
      = (k : ℝ) * Real.log n.factorial
        + (n : ℝ) * (Real.log n.factorial - Real.log (n - k).factorial - k * Real.log n)
        + (n : ℝ) / 2 * (Real.log n - Real.log ((n - k : ℕ) : ℝ)) - k / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hkn : (k : ℝ) < n := by exact_mod_cast hk
  have h1 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h1' : (0 : ℝ) < (n - k).factorial := by exact_mod_cast (n - k).factorial_pos
  have h2 : (0 : ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.2 hk.le
  have h3 : (0 : ℝ) < 1 - (k : ℝ) / n := by rw [sub_pos, div_lt_one hn]; exact hkn
  have h4 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hd : (n.descFactorial k : ℝ) = (n.factorial : ℝ) / (n - k).factorial := by
    rw [eq_div_iff h1'.ne', mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hk.le
  have h5 : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk.le]
    field_simp
  have hr := Real.rpow_pos_of_pos h3 (-(n : ℝ) / 2)
  unfold godsilMcKay
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hr.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div h2.ne' (by positivity), Real.log_pow, Real.log_rpow h3, Real.log_exp, h5,
    Real.log_div h4.ne' hn.ne', hd, Real.log_div h1.ne' h1'.ne']
  ring

theorem harmonic_sub_log_bound (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    |((harmonic n : ℝ) - (harmonic m : ℝ)) - (Real.log n - Real.log m)| ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
  have h1 := log_add_one_le_harmonic n
  have h2 := harmonic_le_one_add_log n
  have h3 := log_add_one_le_harmonic m
  have h4 := harmonic_le_one_add_log m
  have h5 : Real.log m ≤ Real.log ((m : ℝ) + 1) := Real.log_le_log hm' (by linarith)
  have h6 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hn' (by linarith)
  push_cast at h1 h3
  rw [abs_le]
  constructor <;> linarith

theorem log_godsilMcKay_closed (k n : ℕ) (hk : k < n) :
    |rectClosed n k - Real.log (godsilMcKay k n)| ≤ (n : ℝ) / 2 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have h := abs_le.1 (harmonic_sub_log_bound n (n - k) (by omega) (Nat.sub_le n k))
  have e : rectClosed n k - Real.log (godsilMcKay k n)
      = (n : ℝ) / 2 * (((harmonic n : ℝ) - (harmonic (n - k) : ℝ))
          - (Real.log n - Real.log ((n - k : ℕ) : ℝ))) := by
    rw [log_godsilMcKay k n hk]
    unfold rectClosed
    ring
  rw [e, abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (abs_le.2 h)

/-- Explicit version: for all `k < n`,
`|ln L(k,n) - ln godsilMcKay k n| ≤ (303/2) n ln n + 198 n`. -/
theorem log_L_sub_log_godsilMcKay_le (k n : ℕ) (hk : k < n) :
    |Real.log (Erdos725.L k n : ℝ) - Real.log (godsilMcKay k n)|
      ≤ 303 / 2 * (n : ℝ) * Real.log n + 198 * n := by
  have h1 := abs_le.1 (rect_closed_explicit n k (by omega) hk.le)
  have h2 := abs_le.1 (log_godsilMcKay_closed k n hk)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Latin rectangles.** Let `k n < n` for all `n ≥ 1`. Then
`ln L(k n, n) = ln [(n!)^k ((n)_k / n^k)^n (1 - k/n)^(-n/2) e^(-k/2)] + o(n ln n)`. -/
theorem latinRectangle_asymptotic (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ n → k n < n) :
    (fun n : ℕ ↦ Real.log (Erdos725.L (k n) n : ℝ) - Real.log (godsilMcKay (k n) n))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  rw [isLittleO_iff]
  intro c hc
  have hlog : ∀ᶠ n : ℕ in atTop, 1 / c ≤ Real.log n :=
    (tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) (1 / c)
  filter_upwards [rect_closed_asymptotic (c / 2) (half_pos hc), hlog, eventually_ge_atTop 1]
    with n hn hl hn1
  have h1 := abs_le.1 (hn (k n) (hk n hn1).le)
  have h2 := abs_le.1 (log_godsilMcKay_closed (k n) n (hk n hn1))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have h4 : (n : ℝ) / 2 ≤ c / 2 * ((n : ℝ) * Real.log n) := by
    have : 1 ≤ c * Real.log n := by
      rw [div_le_iff₀ hc] at hl
      linarith
    nlinarith
  have h5 : c * ((n : ℝ) * Real.log n) ≤ c * |(n : ℝ) * Real.log n| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Example: half as many rows as columns. -/
example :
    (fun n : ℕ ↦ Real.log (Erdos725.L (n / 2) n : ℝ) - Real.log (godsilMcKay (n / 2) n))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  latinRectangle_asymptotic (fun n ↦ n / 2) fun n hn ↦ by omega

end LatinAsymptotics
