import LatinAsymptotics.LowerBound

/-!
# Reduction of the main statement to the upper bound
-/

open Filter Asymptotics

namespace LatinAsymptotics

/-- The upper bound; it follows from `IntercalateBound` (`Tree/PoFinal.lean`). -/
def UpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    Real.log (Erdos725.L n n : ℝ)
      ≤ (n : ℝ) ^ 2 * (Real.log n - 2) + (3 / 2 + ε) * (n : ℝ) * Real.log n

/-- The lower bound is proved, so the main statement follows from the upper bound. -/
theorem mainStatement_of_upperBound (h : UpperBound) : MainStatement := by
  unfold MainStatement
  rw [isLittleO_iff]
  intro c hc
  have hlog : ∀ᶠ n : ℕ in atTop, 1 / c ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / c)
  filter_upwards [h c hc, hlog, eventually_ge_atTop 1] with n hn hl hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hl
  have hlow := lower_bound n hn1
  have h1 : 1 ≤ c * Real.log (n : ℝ) := by
    rw [div_le_iff₀ hc] at hl
    linarith
  have h2 : (n : ℝ) ≤ c * ((n : ℝ) * Real.log n) := by nlinarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mul_pos hn' hL), abs_le]
  constructor <;> nlinarith

end LatinAsymptotics
