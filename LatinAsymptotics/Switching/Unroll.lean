import Mathlib

/-!
# Unrolling a linear recursion with shrinking denominators

If `u (J + 1) ≤ b + a / (N - J) * u J` for `J < N` and `u 0 ≤ b`, then `u J ≤ b * exp a`
for all `J ≤ N`. The last steps, where `a / (N - J)` exceeds one, need no separate treatment.
-/

open Finset

namespace LatinAsymptotics.Switching

theorem unroll_aux {a b : ℝ} (ha : 0 ≤ a) (N : ℕ) (u : ℕ → ℝ) (h0 : u 0 ≤ b)
    (hstep : ∀ J < N, u (J + 1) ≤ b + a / ((N : ℝ) - J) * u J) (J : ℕ) (hJ : J ≤ N) :
    u J ≤ b * ∑ k ∈ range (J + 1),
      a ^ k * ((N - J).factorial : ℝ) / ((N - J + k).factorial : ℝ) := by
  induction J with
  | zero =>
    have hN : ((N.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    simpa [hN] using h0
  | succ J ih =>
    obtain ⟨q, hq⟩ : ∃ q, N - J = q + 1 := ⟨N - J - 1, by omega⟩
    have hq' : N - (J + 1) = q := by omega
    have hcast : (N : ℝ) - J = q + 1 := by
      have : (N : ℝ) = J + (q + 1 : ℕ) := by exact_mod_cast (by omega : N = J + (q + 1))
      rw [this]; push_cast; ring
    have h1 := hstep J (by omega)
    have h2 := ih (by omega)
    rw [hq] at h2
    rw [hcast] at h1
    have hpos : (0 : ℝ) < q + 1 := by positivity
    have h3 : u (J + 1) ≤ b + a / (q + 1) * (b * ∑ k ∈ range (J + 1),
        a ^ k * ((q + 1).factorial : ℝ) / ((q + 1 + k).factorial : ℝ)) :=
      h1.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left h2 (div_nonneg ha hpos.le)) _)
    refine h3.trans (le_of_eq ?_)
    rw [hq', sum_range_succ' _ (J + 1)]
    have hterm : ∀ k ∈ range (J + 1),
        a / (q + 1) * (a ^ k * ((q + 1).factorial : ℝ) / ((q + 1 + k).factorial : ℝ))
          = a ^ (k + 1) * (q.factorial : ℝ) / ((q + (k + 1)).factorial : ℝ) := by
      intro k _
      have e : q + 1 + k = q + (k + 1) := by omega
      rw [e, Nat.factorial_succ q]
      have hf : (((q + (k + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp
      ring
    have hq0 : ((q.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    rw [← sum_congr rfl hterm, ← mul_sum]
    simp only [pow_zero, add_zero, one_mul, div_self hq0]
    ring

/-- The recursion `u (J + 1) ≤ b + a / (N - J) * u J` gives `u J ≤ b * exp a`. -/
theorem unroll {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) (u : ℕ → ℝ) (h0 : u 0 ≤ b)
    (hstep : ∀ J < N, u (J + 1) ≤ b + a / ((N : ℝ) - J) * u J) (J : ℕ) (hJ : J ≤ N) :
    u J ≤ b * Real.exp a := by
  refine (unroll_aux ha N u h0 hstep J hJ).trans (mul_le_mul_of_nonneg_left ?_ hb)
  refine le_trans (sum_le_sum fun k _ ↦ ?_) (Real.sum_le_exp_of_nonneg ha (J + 1))
  have h1 : k.factorial * (N - J).factorial ≤ (N - J + k).factorial := by
    rw [add_comm (N - J) k]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have h2 : ((k.factorial : ℕ) : ℝ) * ((N - J).factorial : ℝ) ≤ ((N - J + k).factorial : ℝ) := by
    exact_mod_cast h1
  have hk : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hd : (0 : ℝ) < ((N - J + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hd hk]
  nlinarith [pow_nonneg ha k]

end LatinAsymptotics.Switching
