import LatinAsymptotics.Switching.LogSum2

/-!
# Auxiliary real analysis for the second-order summation
-/

open Finset

namespace LatinAsymptotics.Switching

theorem log_one_add_second {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 9 * x ^ 3 := by
  have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  rcases le_or_gt x (1 / 2) with h | h
  · have hlt : |-x| < 1 := by rw [abs_neg, abs_of_nonneg hx]; linarith
    have key := Real.abs_log_sub_add_sum_range_le hlt 2
    have e : ∑ i ∈ range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1) = -x + x ^ 2 / 2 := by
      simp [sum_range_succ]; ring
    rw [e, sub_neg_eq_add, abs_neg, abs_of_nonneg hx] at key
    have e2 : Real.log (1 + x) - (x - x ^ 2 / 2) = -x + x ^ 2 / 2 + Real.log (1 + x) := by ring
    rw [e2]
    refine key.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have e3 : x ^ (2 + 1) = x ^ 3 := by norm_num
    rw [e3]
    nlinarith [mul_nonneg h3 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  · have h1 : Real.log (1 + x) ≤ x := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x); linarith
    have h2 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have h4 : x ≤ 4 * x ^ 3 := by nlinarith [mul_nonneg hx (by nlinarith : (0 : ℝ) ≤ 4 * x ^ 2 - 1)]
    have h5 : x ^ 2 ≤ 2 * x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 2 * x - 1)]
    rw [abs_le]
    constructor <;> nlinarith

theorem sum_range_mul_pred (k : ℕ) :
    ∑ J ∈ range k, (J : ℝ) * ((J : ℝ) - 1) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 3 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_sq (k : ℕ) :
    ∑ J ∈ range k, (J : ℝ) ^ 2 = ((k : ℝ) - 1) * (k : ℝ) * (2 * (k : ℝ) - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_inv_succ_le (k : ℕ) :
    ∑ i ∈ range (k + 1), 1 / ((i : ℝ) + 1) ≤ 1 + Real.log ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have h := Real.one_sub_inv_le_log_of_pos
      (by positivity : (0 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1))
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : 1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ = 1 / ((k : ℝ) + 2) := by
      field_simp; ring
    rw [e] at h
    push_cast
    have e2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [e2]
    linarith

theorem sum_inv_sub_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ J ∈ range n, 1 / ((n : ℝ) - J) ≤ 1 + Real.log n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := sum_inv_succ_le k
  rw [← sum_range_reflect] at h
  have e : ∀ J ∈ range (k + 1), 1 / ((((k + 1 - 1 - J : ℕ)) : ℝ) + 1)
      = 1 / (((k + 1 : ℕ) : ℝ) - J) := by
    intro J hJ
    have hJ' : J ≤ k := by have := mem_range.mp hJ; omega
    rw [Nat.add_sub_cancel, Nat.cast_sub hJ']
    push_cast; ring_nf
  rw [sum_congr rfl e] at h
  exact_mod_cast h

theorem abs_div_le_of {a b c : ℝ} (hb : 0 < b) (h : |a| ≤ c * b) : |a / b| ≤ c := by
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; exact h

set_option maxHeartbeats 1600000 in
/-- The second-order expansion of one level ratio. Here `lam = 1 + ρ`, `n = (1 + ρ) * d` and
`m = ρ * d`. -/
theorem term2_real {d ρ j s x x' tt C q a n m : ℝ} (hd : 0 < d) (hρ : 0 ≤ ρ)
    (hn : n = (1 + ρ) * d) (hm : m = ρ * d) (hs1 : 1 ≤ s) (hj1 : 1 ≤ j) (hjs : j ≤ s)
    (hjn : j ≤ n) (hq : 0 < q) (hx' : 0 ≤ x')
    (hxx : x * (1 + x') = j * (1 + ρ) / d * tt)
    (hy' : |x' - (j - 1) * ρ / s ^ 2| ≤ a)
    (ht : |n * s ^ 2 * tt - m * d + 2 * (j - 1) * m * (n - 2 * m) / s ^ 2| * q ≤ C * n) :
    |x - (j * ρ / s ^ 2 - j * (j - 1) * ρ * (2 - ρ) / s ^ 4)|
      ≤ (1 + ρ) ^ 2 * C / (s ^ 2 * q) + 3 * (1 + ρ) ^ 3 / s ^ 3 + 4 * (1 + ρ) ^ 2 / s * a := by
  subst hn hm
  have hs0 : 0 < s := by linarith
  have hj0 : 0 ≤ j := by linarith
  have hl1 : 1 ≤ 1 + ρ := by linarith
  have hl0 : 0 < 1 + ρ := by linarith
  have ha0 : 0 ≤ a := (abs_nonneg _).trans hy'
  generalize hδ : (1 + ρ) * d * s ^ 2 * tt - ρ * d * d
    + 2 * (j - 1) * (ρ * d) * ((1 + ρ) * d - 2 * (ρ * d)) / s ^ 2 = δ at ht
  have hCn : 0 ≤ C * ((1 + ρ) * d) := (mul_nonneg (abs_nonneg _) hq.le).trans ht
  have h2ρ : |2 - ρ| ≤ 3 * (1 + ρ) := by rw [abs_le]; constructor <;> linarith
  have hρl : ρ ≤ 1 + ρ := by linarith
  have hj1s : j - 1 ≤ s := by linarith
  have hj10 : 0 ≤ j - 1 := by linarith
  have ident : (x - (j * ρ / s ^ 2 - j * (j - 1) * ρ * (2 - ρ) / s ^ 4)) * (1 + x')
      = j * δ / (d ^ 2 * s ^ 2) + j * (j - 1) ^ 2 * ρ ^ 2 * (2 - ρ) / s ^ 6
        - (j * ρ / s ^ 2 - j * (j - 1) * ρ * (2 - ρ) / s ^ 4) * (x' - (j - 1) * ρ / s ^ 2) := by
    rw [sub_mul, hxx, ← hδ]
    field_simp
    ring
  have b1 : |j * δ / (d ^ 2 * s ^ 2)| ≤ (1 + ρ) ^ 2 * C / (s ^ 2 * q) := by
    refine abs_div_le_of (by positivity) ?_
    rw [abs_mul, abs_of_nonneg hj0, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc j * |δ| * (s ^ 2 * q) = s ^ 2 * (j * (|δ| * q)) := by ring
      _ ≤ s ^ 2 * ((1 + ρ) * d * (C * ((1 + ρ) * d))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hjn ht (mul_nonneg (abs_nonneg _) hq.le) (by positivity)
      _ = (1 + ρ) ^ 2 * C * (d ^ 2 * s ^ 2) := by ring
  have b2 : |j * (j - 1) ^ 2 * ρ ^ 2 * (2 - ρ) / s ^ 6| ≤ 3 * (1 + ρ) ^ 3 / s ^ 3 := by
    refine abs_div_le_of (by positivity) ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ j * (j - 1) ^ 2 * ρ ^ 2)]
    calc j * (j - 1) ^ 2 * ρ ^ 2 * |2 - ρ| ≤ s * s ^ 2 * (1 + ρ) ^ 2 * (3 * (1 + ρ)) := by
          gcongr
      _ = 3 * (1 + ρ) ^ 3 / s ^ 3 * s ^ 6 := by field_simp
  have b3 : |j * ρ / s ^ 2 - j * (j - 1) * ρ * (2 - ρ) / s ^ 4| ≤ 4 * (1 + ρ) ^ 2 / s := by
    have c1 : |j * ρ / s ^ 2| ≤ (1 + ρ) ^ 2 / s := by
      refine abs_div_le_of (by positivity) ?_
      rw [abs_of_nonneg (by positivity)]
      calc j * ρ ≤ s * ((1 + ρ) * (1 + ρ)) := by
            refine mul_le_mul hjs ?_ hρ hs0.le
            nlinarith
        _ = (1 + ρ) ^ 2 / s * s ^ 2 := by field_simp
    have c2 : |j * (j - 1) * ρ * (2 - ρ) / s ^ 4| ≤ 3 * (1 + ρ) ^ 2 / s := by
      refine abs_div_le_of (by positivity) ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ j * (j - 1) * ρ)]
      calc j * (j - 1) * ρ * |2 - ρ| ≤ s * s * (1 + ρ) * (3 * (1 + ρ)) := by
            gcongr
        _ = 3 * (1 + ρ) ^ 2 * s ^ 2 := by ring
        _ ≤ 3 * (1 + ρ) ^ 2 * s ^ 2 * s := by
            have : 0 ≤ 3 * (1 + ρ) ^ 2 * s ^ 2 := by positivity
            nlinarith
        _ = 3 * (1 + ρ) ^ 2 / s * s ^ 4 := by field_simp
    have := abs_sub (j * ρ / s ^ 2) (j * (j - 1) * ρ * (2 - ρ) / s ^ 4)
    have e : 4 * (1 + ρ) ^ 2 / s = (1 + ρ) ^ 2 / s + 3 * (1 + ρ) ^ 2 / s := by ring
    linarith
  generalize j * ρ / s ^ 2 - j * (j - 1) * ρ * (2 - ρ) / s ^ 4 = y at *
  have b4 : |y * (x' - (j - 1) * ρ / s ^ 2)| ≤ 4 * (1 + ρ) ^ 2 / s * a := by
    rw [abs_mul]
    exact mul_le_mul b3 hy' (abs_nonneg _) (by positivity)
  have b5 : |(x - y) * (1 + x')| ≤ (1 + ρ) ^ 2 * C / (s ^ 2 * q) + 3 * (1 + ρ) ^ 3 / s ^ 3
      + 4 * (1 + ρ) ^ 2 / s * a := by
    rw [ident]
    have t1 := abs_sub (j * δ / (d ^ 2 * s ^ 2) + j * (j - 1) ^ 2 * ρ ^ 2 * (2 - ρ) / s ^ 6)
      (y * (x' - (j - 1) * ρ / s ^ 2))
    have t2 := abs_add_le (j * δ / (d ^ 2 * s ^ 2)) (j * (j - 1) ^ 2 * ρ ^ 2 * (2 - ρ) / s ^ 6)
    linarith
  refine le_trans ?_ b5
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + x')]
  have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 1 + x') (abs_nonneg (x - y))
  linarith

end LatinAsymptotics.Switching
