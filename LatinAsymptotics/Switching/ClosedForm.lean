import Mathlib

/-!
# The closed form as a product of row factors

The closed form `(n!)^k (n!/(n-k)!)^{2n} ((n-k)n)!/(n^2)!` is the product over `m < k` of the
row factors `n! (n-m)^{2n} ((n-m-1)n)!/((n-m)n)!`.
-/

open Finset

namespace LatinAsymptotics.Switching

/-- The row factor for adding row `m + 1` to `m` rows. -/
noncomputable def rowFactor (n m : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((n : ℝ) - m) ^ (2 * n) * ((((n - m - 1) * n).factorial : ℕ) : ℝ)
    / ((((n - m) * n).factorial : ℕ) : ℝ)

/-- The closed form. -/
noncomputable def closedForm (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ k * ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) ^ (2 * n)
    * ((((n - k) * n).factorial : ℕ) : ℝ) / (((n * n).factorial : ℕ) : ℝ)

theorem prod_rowFactor (n : ℕ) : ∀ k, k ≤ n → ∏ m ∈ range k, rowFactor n m = closedForm n k := by
  intro k
  induction k with
  | zero =>
    intro _
    have p : ((n.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have q : (((n * n).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [closedForm, div_self p, div_self q]
  | succ k ih =>
    intro hk
    rw [prod_range_succ, ih (by omega), closedForm, closedForm, rowFactor]
    have e1 : n - k = (n - (k + 1)) + 1 := by omega
    have e2 : (n - k) * n = (n - (k + 1)) * n + n := by rw [e1]; ring
    have e3 : n - k - 1 = n - (k + 1) := by omega
    have hf : ((n - k).factorial : ℝ) = ((n : ℝ) - k) * ((n - (k + 1)).factorial : ℝ) := by
      rw [e1, Nat.factorial_succ]; push_cast
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e3, hf]
    have p1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have p2 : (((n - k) * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have p3 : (((n * n).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have p4 : (n : ℝ) - k ≠ 0 := by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      linarith
    simp only [div_pow, mul_pow]
    field_simp
    ring

end LatinAsymptotics.Switching
