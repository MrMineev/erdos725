import LatinAsymptotics.Switching.ClosedForm
import LatinAsymptotics.Switching.LogSum3

/-!
# The logarithm of the row factor to second order
-/

open Finset

namespace LatinAsymptotics.Switching

theorem neg_log_one_sub {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    |-Real.log (1 - x) - (x + x ^ 2 / 2)| ≤ 2 * x ^ 3 := by
  have hlt : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have key := Real.abs_log_sub_add_sum_range_le hlt 2
  have e : ∑ i ∈ range 2, x ^ (i + 1) / ((i : ℝ) + 1) = x + x ^ 2 / 2 := by
    simp [sum_range_succ]; ring
  rw [e, abs_of_nonneg hx] at key
  have e2 : -Real.log (1 - x) - (x + x ^ 2 / 2) = -(x + x ^ 2 / 2 + Real.log (1 - x)) := by ring
  rw [e2, abs_neg]
  refine key.trans ?_
  have h3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  rw [div_le_iff₀ (by linarith)]
  have e3 : x ^ (2 + 1) = x ^ 3 := by norm_num
  rw [e3]
  nlinarith [mul_nonneg h3 (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]

/-- The polynomial comparison of the two second-order expansions. -/
theorem expansion_compare {s ρ : ℝ} (hs : 1 ≤ s) (hρ : 0 ≤ ρ) :
    |(s * (1 + ρ) / (2 * (s + 1)) + s * (2 * (s + 1) - 1) * (1 + ρ) ^ 2 / (12 * (s + 1) ^ 3)
        - 1 / 2 + 1 / (3 * (s + 1)))
      - ((s + 1) * ρ / (2 * s) - (s + 1) * ((s + 1) - 2) * ρ * (2 - ρ) / (3 * s ^ 3)
          - ρ ^ 2 * (s + 1) * (2 * (s + 1) - 1) / (12 * s ^ 3))|
      ≤ 11 * (1 + ρ) ^ 2 / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have e : (s * (1 + ρ) / (2 * (s + 1)) + s * (2 * (s + 1) - 1) * (1 + ρ) ^ 2 / (12 * (s + 1) ^ 3)
        - 1 / 2 + 1 / (3 * (s + 1)))
      - ((s + 1) * ρ / (2 * s) - (s + 1) * ((s + 1) - 2) * ρ * (2 - ρ) / (3 * s ^ 3)
          - ρ ^ 2 * (s + 1) * (2 * (s + 1) - 1) / (12 * s ^ 3))
      = (-2 * (s ^ 4 * ρ ^ 2) + 8 * (s ^ 3 * ρ ^ 2) + 22 * (s ^ 2 * ρ ^ 2) + 18 * (s ^ 1 * ρ ^ 2)
          + 5 * (s ^ 0 * ρ ^ 2) - 4 * (s ^ 4 * ρ ^ 1) - 8 * (s ^ 3 * ρ ^ 1) - 22 * (s ^ 2 * ρ ^ 1)
          - 24 * (s ^ 1 * ρ ^ 1) - 8 * (s ^ 0 * ρ ^ 1) - 3 * (s ^ 4 * ρ ^ 0) - 2 * (s ^ 3 * ρ ^ 0))
        / (12 * (s + 1) ^ 3 * s ^ 3) := by
    field_simp
    ring
  rw [e]
  have B : ∀ a b : ℕ, a ≤ 4 → b ≤ 2 →
      0 ≤ s ^ a * ρ ^ b ∧ s ^ a * ρ ^ b ≤ s ^ 4 * (1 + ρ) ^ 2 := fun a b ha hb ↦ by
    refine ⟨by positivity, mul_le_mul (pow_le_pow_right₀ hs ha) ?_ (by positivity) (by positivity)⟩
    exact (pow_le_pow_left₀ hρ (by linarith) b).trans (pow_le_pow_right₀ (by linarith) hb)
  have b42 := B 4 2 (by norm_num) (by norm_num)
  have b32 := B 3 2 (by norm_num) (by norm_num)
  have b22 := B 2 2 (by norm_num) (by norm_num)
  have b12 := B 1 2 (by norm_num) (by norm_num)
  have b02 := B 0 2 (by norm_num) (by norm_num)
  have b41 := B 4 1 (by norm_num) (by norm_num)
  have b31 := B 3 1 (by norm_num) (by norm_num)
  have b21 := B 2 1 (by norm_num) (by norm_num)
  have b11 := B 1 1 (by norm_num) (by norm_num)
  have b01 := B 0 1 (by norm_num) (by norm_num)
  have b40 := B 4 0 (by norm_num) (by norm_num)
  have b30 := B 3 0 (by norm_num) (by norm_num)
  refine abs_div_le_of (by positivity) ?_
  have h1 : 11 * (1 + ρ) ^ 2 / s ^ 2 * (12 * (s + 1) ^ 3 * s ^ 3)
      = 132 * (s ^ 4 * (1 + ρ) ^ 2) * ((s + 1) ^ 3 / s ^ 3) := by field_simp; ring
  have h2 : 1 ≤ (s + 1) ^ 3 / s ^ 3 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_left₀ hs0.le (by linarith) 3
  have h3 : 132 * (s ^ 4 * (1 + ρ) ^ 2) * 1 ≤ 132 * (s ^ 4 * (1 + ρ) ^ 2) * ((s + 1) ^ 3 / s ^ 3) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [h1, abs_le]
  constructor <;> linarith [b42.1, b42.2, b32.1, b32.2, b22.1, b22.2, b12.1, b12.2, b02.1, b02.2,
    b41.1, b41.2, b31.1, b31.2, b21.1, b21.2, b11.1, b11.2, b01.1, b01.2, b40.1, b40.2, b30.1,
    b30.2]

theorem log_rowFactor_sum {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hDn : D ≤ n) :
    Real.log (rowFactor n (n - D)) - Real.log (n.factorial : ℝ)
        - n * Real.log ((D : ℝ) / n)
      = ∑ i ∈ range n, -Real.log (1 - (i : ℝ) / ((D : ℝ) * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have e1 : n - (n - D) = D := by omega
  have e2 : ((n : ℝ) - ((n - D : ℕ) : ℝ)) = D := by rw [Nat.cast_sub hDn]; ring
  have hle : n ≤ D * n := Nat.le_mul_of_pos_left n hD
  have e3 : (D - 1) * n = D * n - n := by rw [Nat.sub_mul, one_mul]
  have hfac := Nat.factorial_mul_descFactorial hle
  have hdesc : (((D * n).descFactorial n : ℕ) : ℝ) = ∏ i ∈ range n, ((D : ℝ) * n - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [Nat.cast_sub (by have := mem_range.mp hi; omega)]
    push_cast; ring
  have hpos : ∀ i ∈ range n, (0 : ℝ) < (D : ℝ) * n - i := fun i hi ↦ by
    have hi' : (i : ℝ) < n := by exact_mod_cast mem_range.mp hi
    have : (n : ℝ) ≤ (D : ℝ) * n := by exact_mod_cast hle
    linarith
  have hf1 : (((D * n - n).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : (∏ i ∈ range n, ((D : ℝ) * n - i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi ↦ (hpos i hi).ne'
  have hrf : rowFactor n (n - D)
      = (n.factorial : ℝ) * (D : ℝ) ^ (2 * n) / ∏ i ∈ range n, ((D : ℝ) * n - i) := by
    unfold rowFactor
    rw [e2, e1, e3, ← hfac, Nat.cast_mul, hdesc]
    field_simp
  have hnf : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hrf, Real.log_div (by positivity) hprod, Real.log_mul hnf (by positivity), Real.log_pow,
    Real.log_prod (fun i hi ↦ (hpos i hi).ne'), Real.log_div hD0.ne' hn0.ne']
  have e4 : ∀ i ∈ range n, Real.log ((D : ℝ) * n - i)
      = Real.log D + Real.log n + Real.log (1 - (i : ℝ) / ((D : ℝ) * n)) := fun i hi ↦ by
    have h := hpos i hi
    have : (D : ℝ) * n - i = (D : ℝ) * n * (1 - (i : ℝ) / ((D : ℝ) * n)) := by field_simp
    have h1 : 0 < 1 - (i : ℝ) / ((D : ℝ) * n) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    rw [this, Real.log_mul (by positivity) h1.ne', Real.log_mul hD0.ne' hn0.ne']
  rw [sum_congr rfl e4, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_neg_distrib]
  push_cast
  ring

/-- The logarithm of the row factor to second order. -/
theorem log_rowFactor {n D : ℕ} (hn : 3 ≤ n) (hD : 2 ≤ D) (hDn : D ≤ n) {m lam : ℝ}
    (hm : m = (n : ℝ) - D) (hlam : lam = (n : ℝ) / D) :
    |Real.log (rowFactor n (n - D)) - 1 / 2 + 1 / (3 * (n : ℝ)) - Real.log (n.factorial : ℝ)
        - n * Real.log ((D : ℝ) / n)
        - ((n : ℝ) * (m / D) / (2 * ((n : ℝ) - 1))
          - (n : ℝ) * ((n : ℝ) - 2) * (m / D) * (2 - m / D) / (3 * ((n : ℝ) - 1) ^ 3)
          - (m / D) ^ 2 * (n : ℝ) * (2 * (n : ℝ) - 1) / (12 * ((n : ℝ) - 1) ^ 3))|
      ≤ 13 * lam ^ 3 / ((n : ℝ) - 1) ^ 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hDn' : (D : ℝ) ≤ n := by exact_mod_cast hDn
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hD0]; linarith
  have hρ0 : 0 ≤ m / D := div_nonneg (by linarith) hD0.le
  have h1ρ : 1 + m / D = lam := by rw [hlam, hm]; field_simp; ring
  have hsum := log_rowFactor_sum (by omega : 1 ≤ n) (by omega : 1 ≤ D) hDn
  have hterm : ∀ i ∈ range n,
      |-Real.log (1 - (i : ℝ) / ((D : ℝ) * n))
          - ((i : ℝ) / ((D : ℝ) * n) + ((i : ℝ) / ((D : ℝ) * n)) ^ 2 / 2)|
        ≤ 2 / (D : ℝ) ^ 3 := fun i hi ↦ by
    have hi' : (i : ℝ) < n := by exact_mod_cast mem_range.mp hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hx0 : 0 ≤ (i : ℝ) / ((D : ℝ) * n) := by positivity
    have hx1 : (i : ℝ) / ((D : ℝ) * n) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]; nlinarith
    have hx2 : (1 : ℝ) / D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD2
    refine (neg_log_one_sub hx0 (hx1.trans hx2)).trans ?_
    have := pow_le_pow_left₀ hx0 hx1 3
    rw [one_div, inv_pow] at this
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hA := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← hsum] at hA
  have hS : ∑ i ∈ range n, ((i : ℝ) / ((D : ℝ) * n) + ((i : ℝ) / ((D : ℝ) * n)) ^ 2 / 2)
      = ((n : ℝ) - 1) * (1 + m / D) / (2 * (((n : ℝ) - 1) + 1))
        + ((n : ℝ) - 1) * (2 * (((n : ℝ) - 1) + 1) - 1) * (1 + m / D) ^ 2
          / (12 * (((n : ℝ) - 1) + 1) ^ 3) := by
    have e : ∀ i ∈ range n, ((i : ℝ) / ((D : ℝ) * n) + ((i : ℝ) / ((D : ℝ) * n)) ^ 2 / 2)
        = (i : ℝ) * (1 / ((D : ℝ) * n)) + (i : ℝ) ^ 2 * (1 / (2 * ((D : ℝ) * n) ^ 2)) :=
      fun i _ ↦ by field_simp
    rw [sum_congr rfl e, sum_add_distrib, ← sum_mul, ← sum_mul, sum_range_cast, sum_range_sq,
      hm]
    have e5 : (n : ℝ) - 1 + 1 = n := by ring
    rw [e5]
    field_simp
    ring
  rw [hS] at hA
  have hB := expansion_compare (s := (n : ℝ) - 1) (ρ := m / D) (by linarith) hρ0
  have e5 : (n : ℝ) - 1 + 1 = n := by ring
  rw [e5] at hA hB
  rw [h1ρ] at hA hB
  have hC : (n : ℝ) * (2 / (D : ℝ) ^ 3) ≤ 2 * lam ^ 3 / ((n : ℝ) - 1) ^ 2 := by
    have : (n : ℝ) * (2 / (D : ℝ) ^ 3) = 2 * lam ^ 3 / (n : ℝ) ^ 2 := by
      rw [hlam]; field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by nlinarith)
  have hE : 11 * lam ^ 2 / ((n : ℝ) - 1) ^ 2 ≤ 11 * lam ^ 3 / ((n : ℝ) - 1) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : lam ^ 2 ≤ lam ^ 3 := pow_le_pow_right₀ hlam1 (by norm_num)
    linarith
  have e6 : 13 * lam ^ 3 / ((n : ℝ) - 1) ^ 2
      = 2 * lam ^ 3 / ((n : ℝ) - 1) ^ 2 + 11 * lam ^ 3 / ((n : ℝ) - 1) ^ 2 := by ring
  rw [abs_le] at hA hB ⊢
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]

end LatinAsymptotics.Switching
