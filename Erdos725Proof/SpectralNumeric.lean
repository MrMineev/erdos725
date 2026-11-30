import Erdos725Proof.Matchings
import LatinAsymptotics.LowerBound
import LatinAsymptotics.ProductAsymptotics
import LatinAsymptotics.Upper.DenseInt
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Section 8, Lemma `lem:S`, step (1): the numerical comparison

The Brègman upper bound `∏_{j ≤ m} (j!)^{n/j}` for the number of decompositions of an
`m`-regular graph is at most `exp(2 n ln² n) · (p^d (1-p)^m)^n · ∏_{k < m} ((n-k)/e)^n`
(`p = d/n`, `d = n - m`), and the last product is a lower bound for `L(m, n)`.
-/

open Finset

namespace Erdos725Proof.Spectral

theorem exp_neg_one_le_gurvitsG (k : ℕ) : Real.exp (-1) ≤ LatinAsymptotics.gurvitsG k := by
  unfold LatinAsymptotics.gurvitsG
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have : k - 1 = 0 := by omega
    rw [this, pow_zero]
    exact Real.exp_le_one_iff.2 (by norm_num)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : ((k : ℝ) / (k - 1)) ^ (k - 1) ≤ Real.exp 1 := by
    have h2 : (k : ℝ) / (k - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
      have := Real.add_one_le_exp (1 / ((k : ℝ) - 1))
      have e : (k : ℝ) / (k - 1) = 1 / ((k : ℝ) - 1) + 1 := by field_simp; ring
      rw [e]; exact this
    calc ((k : ℝ) / (k - 1)) ^ (k - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          rw [Nat.cast_sub (by omega)]
          push_cast
          field_simp
  have e : (((k : ℝ) - 1) / k) ^ (k - 1) = (((k : ℝ) / (k - 1)) ^ (k - 1))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [e, Real.exp_neg]
  exact inv_anti₀ (by positivity) h1

theorem pow_le_rowBound (n d : ℕ) :
    ((d : ℝ) * Real.exp (-1)) ^ n ≤ LatinAsymptotics.rowBound n d := by
  unfold LatinAsymptotics.rowBound
  calc ((d : ℝ) * Real.exp (-1)) ^ n = ∏ _i : Fin n, ((d : ℝ) * Real.exp (-1)) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ ↦ by positivity) fun i _ ↦
        mul_le_mul_of_nonneg_left (exp_neg_one_le_gurvitsG _) (by positivity)

/-- `L(m, n) ≥ ∏_{k < m} ((n - k)/e)^n`. -/
theorem prod_le_L (n m : ℕ) (hm : m ≤ n) :
    ∏ k ∈ range m, (((n - k : ℕ) : ℝ) * Real.exp (-1)) ^ n ≤ (Erdos725.L m n : ℝ) :=
  (prod_le_prod (fun _ _ ↦ by positivity) fun _ _ ↦ pow_le_rowBound _ _).trans
    (LatinAsymptotics.L_ge_prod_aux n m hm)

theorem sum_log_succ (m : ℕ) :
    ∑ i ∈ range m, Real.log ((i + 1 : ℕ) : ℝ) = Real.log m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

theorem sum_log_sub (n m : ℕ) (hm : m ≤ n) :
    ∑ k ∈ range m, Real.log ((n - k : ℕ) : ℝ)
      = Real.log n.factorial - Real.log (n - m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    have : n - m = (n - (m + 1)) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring_nf

theorem log_ineq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hL : 3 ≤ Real.log n) :
    ∑ i ∈ range m, (n : ℝ) / ((i + 1 : ℕ) : ℝ) * Real.log (i + 1).factorial
      ≤ 2 * n * Real.log n ^ 2
        + n * (((n - m : ℕ) : ℝ) * Real.log ((n - m : ℕ) : ℝ) + m * Real.log m - n * Real.log n)
        + ∑ k ∈ range m, (n : ℝ) * (Real.log ((n - k : ℕ) : ℝ) - 1) := by
  set L := Real.log n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ i ∈ range m, (n : ℝ) / ((i + 1 : ℕ) : ℝ) * Real.log (i + 1).factorial
      ≤ n * (Real.log ((i + 1 : ℕ) : ℝ) - 1) + n * (1 / 2 * L + 1) * ((i + 1 : ℕ) : ℝ)⁻¹ := by
    intro i hi
    have hj : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have h := LatinAsymptotics.log_factorial_le (i + 1) (by omega)
    have hlog : Real.log ((i + 1 : ℕ) : ℝ) ≤ L :=
      Real.log_le_log hj (by exact_mod_cast (by have := mem_range.mp hi; omega : i + 1 ≤ n))
    have h' : Real.log (i + 1).factorial
        ≤ ((i + 1 : ℕ) : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - 1) + (1 / 2 * L + 1) := by linarith
    calc (n : ℝ) / ((i + 1 : ℕ) : ℝ) * Real.log (i + 1).factorial
        ≤ (n : ℝ) / ((i + 1 : ℕ) : ℝ)
          * (((i + 1 : ℕ) : ℝ) * (Real.log ((i + 1 : ℕ) : ℝ) - 1) + (1 / 2 * L + 1)) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by field_simp
  have hH : ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + L := by
    have h := harmonic_le_one_add_log m
    have e : ((harmonic m : ℚ) : ℝ) = ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ)⁻¹ := by
      simp [harmonic]
    rw [e] at h
    have : Real.log m ≤ L := Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn.le)
    linarith
  have hd1 : 1 ≤ n - m := by omega
  have hd0 : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast hd1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have fm := LatinAsymptotics.log_factorial_le m hm1
  have fd := LatinAsymptotics.log_factorial_le (n - m) hd1
  have fn := LatinAsymptotics.log_factorial_ge n (by omega)
  have lm : Real.log m ≤ L := Real.log_le_log hm0 (by exact_mod_cast hmn.le)
  have ld : Real.log ((n - m : ℕ) : ℝ) ≤ L :=
    Real.log_le_log hd0 (by exact_mod_cast Nat.sub_le n m)
  have s1 : ∑ k ∈ range m, (n : ℝ) * (Real.log ((n - k : ℕ) : ℝ) - 1)
      = n * (Real.log n.factorial - Real.log (n - m).factorial) - n * m := by
    rw [← mul_sum, sum_sub_distrib, sum_log_sub n m hmn.le]
    simp; ring
  have s2 : ∑ i ∈ range m, (n * (Real.log ((i + 1 : ℕ) : ℝ) - 1)
        + n * (1 / 2 * L + 1) * ((i + 1 : ℕ) : ℝ)⁻¹)
      = n * (Real.log m.factorial - m) + n * (1 / 2 * L + 1) * ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ)⁻¹ := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_log_succ]
    simp
  refine (sum_le_sum hterm).trans ?_
  rw [s1, s2]
  have h3 : (n : ℝ) * (1 / 2 * L + 1) * ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ)⁻¹
      ≤ n * ((1 / 2 * L + 1) * (1 + L)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by linarith)) hn0.le
  have key : Real.log m.factorial - m + (1 / 2 * L + 1) * (1 + L)
      ≤ 2 * L ^ 2 + (((n - m : ℕ) : ℝ) * Real.log ((n - m : ℕ) : ℝ) + m * Real.log m - n * L)
        + (Real.log n.factorial - Real.log (n - m).factorial) - m := by
    have hc : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn.le]
    rw [hc] at fd ld ⊢
    nlinarith
  have := mul_le_mul_of_nonneg_left key hn0.le
  nlinarith

/-- The numerical comparison of step (1) of Lemma `lem:S`. -/
theorem brègman_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) (hL : 3 ≤ Real.log n) :
    ∏ i ∈ range m, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ))
      ≤ Real.exp (2 * n * Real.log n ^ 2)
        * (((((n - m : ℕ) : ℝ) / n) ^ (n - m) * ((m : ℝ) / n) ^ m) ^ n
          * ∏ k ∈ range m, (((n - k : ℕ) : ℝ) * Real.exp (-1)) ^ n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd0 : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have e1 : ∏ i ∈ range m, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ))
      = Real.exp (∑ i ∈ range m, (n : ℝ) / ((i + 1 : ℕ) : ℝ) * Real.log (i + 1).factorial) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  have e2 : ∏ k ∈ range m, (((n - k : ℕ) : ℝ) * Real.exp (-1)) ^ n
      = Real.exp (∑ k ∈ range m, (n : ℝ) * (Real.log ((n - k : ℕ) : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun k hk ↦ ?_
    have hk0 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      exact_mod_cast (by have := mem_range.mp hk; omega : 0 < n - k)
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hk0, Real.exp_neg, div_eq_mul_inv]
  have e3 : ((((n - m : ℕ) : ℝ) / n) ^ (n - m) * ((m : ℝ) / n) ^ m) ^ n
      = Real.exp (n * (((n - m : ℕ) : ℝ) * Real.log ((n - m : ℕ) : ℝ) + m * Real.log m
          - n * Real.log n)) := by
    rw [Real.exp_nat_mul]
    congr 1
    have a : (((n - m : ℕ) : ℝ) / n) ^ (n - m)
        = Real.exp (((n - m : ℕ) : ℝ) * (Real.log ((n - m : ℕ) : ℝ) - Real.log n)) := by
      rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hd0, Real.exp_log hn0]
    have b : ((m : ℝ) / n) ^ m = Real.exp (m * (Real.log m - Real.log n)) := by
      rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hm0, Real.exp_log hn0]
    rw [a, b, ← Real.exp_add]
    congr 1
    have hc : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := by rw [Nat.cast_sub hmn.le]
    rw [hc]; ring
  rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have := log_ineq hm1 hmn hL
  linarith

end Erdos725Proof.Spectral
