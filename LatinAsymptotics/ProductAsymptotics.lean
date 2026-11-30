import LatinAsymptotics.Gurvits.Univariate
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Elementary estimates for the product in the lower bound
-/

open Finset

namespace LatinAsymptotics

theorem log_le_half_sub_inv {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (y - y⁻¹) / 2 := by
  rw [← Real.sinh_log (by linarith)]
  exact Real.self_le_sinh_iff.2 (Real.log_nonneg hy)

theorem gurvitsG_succ (j : ℕ) : gurvitsG (j + 1) = ((j : ℝ) / (j + 1)) ^ j := by
  simp [gurvitsG]

theorem log_gurvitsG_ge (d : ℕ) (hd : 1 ≤ d) : -1 + 1 / (2 * (d : ℝ)) ≤ Real.log (gurvitsG d) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  rw [gurvitsG_succ, Real.log_pow]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [Real.log_div hj'.ne' (by positivity)]
  have hA := log_le_half_sub_inv (y := ((j : ℝ) + 1) / j) (by rw [le_div_iff₀ hj']; linarith)
  rw [Real.log_div (by positivity) hj'.ne'] at hA
  have h2 : (j : ℝ) * ((((j : ℝ) + 1) / j - (((j : ℝ) + 1) / j)⁻¹) / 2)
      = 1 - 1 / (2 * ((j : ℝ) + 1)) := by
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left hA hj'.le
  rw [h2] at h3
  push_cast
  linarith

theorem prod_gurvitsG_range (d : ℕ) :
    ∏ i ∈ range d, gurvitsG (i + 1) = (d.factorial : ℝ) / (d : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prod_range_succ, ih, gurvitsG_succ, Nat.factorial_succ]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    push_cast
    rw [div_pow, pow_succ ((d : ℝ) + 1)]
    field_simp

theorem prod_gurvitsG_min (d n : ℕ) (h : d ≤ n) :
    ∏ i ∈ range n, gurvitsG (min (i + 1) d)
      = (∏ i ∈ range d, gurvitsG (i + 1)) * gurvitsG d ^ (n - d) := by
  induction n, h using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, pow_zero, mul_one]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [min_eq_left (by have := mem_range.1 hi; omega)]
  | succ n hn ih =>
    rw [prod_range_succ, ih, min_eq_right (by omega), Nat.succ_sub hn, pow_succ, mul_assoc]

theorem log_factorial_ge (d : ℕ) (hd : 1 ≤ d) :
    (d : ℝ) * Real.log d - d + 1 / 2 * Real.log d ≤ Real.log d.factorial := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Stirling.sqrt_pi_le_stirlingSeq (n := d) (by omega)
  unfold Stirling.stirlingSeq at h
  have hpos : 0 < √(2 * (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d := by positivity
  rw [le_div_iff₀ hpos] at h
  have h1 : (1 : ℝ) ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have h2 : √(d : ℝ) ≤ √(2 * (d : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have h3 : √(d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d ≤ d.factorial := by
    refine le_trans ?_ h
    calc √(d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d
        ≤ √(2 * (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := le_mul_of_one_le_left hpos.le h1
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_sqrt hd'.le, Real.log_pow,
    Real.log_div hd'.ne' (Real.exp_pos 1).ne', Real.log_exp] at h4
  linarith

theorem sum_log_succ (n : ℕ) : ∑ j ∈ range n, Real.log ((j : ℝ) + 1) = Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring

theorem log_le_sum_inv (n : ℕ) (hn : 1 ≤ n) :
    Real.log n ≤ ∑ j ∈ range n, 1 / ((j : ℝ) + 1) := by
  have h := log_add_one_le_harmonic n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (Real.log_le_log hn' (by push_cast; linarith)).trans (h.trans (le_of_eq ?_))
  simp [harmonic]

end LatinAsymptotics
