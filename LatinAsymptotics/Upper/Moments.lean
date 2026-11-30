import LatinAsymptotics.Upper.InvMoments
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Central moments of the binomial distribution and an upper bound for `E ln(1 + B)`
-/

open Finset

namespace LatinAsymptotics

/-- The expectation of a cubic polynomial in `B_k - a`. -/
theorem binE_cubic (s c0 c1 c2 c3 : ℝ) : ∀ (k : ℕ) (a : ℝ),
    binE s k (fun j ↦ c0 + c1 * ((j : ℝ) - a) + c2 * ((j : ℝ) - a) ^ 2 + c3 * ((j : ℝ) - a) ^ 3)
      = c0 + c1 * (k * s - a) + c2 * (k * s * (1 - s) + (k * s - a) ^ 2)
        + c3 * (k * s * (1 - s) * (1 - 2 * s) + 3 * (k * s * (1 - s)) * (k * s - a)
          + (k * s - a) ^ 3)
  | 0, a => by simp [binE]
  | k + 1, a => by
    have h1 := binE_cubic s c0 c1 c2 c3 k (a - 1)
    have h2 := binE_cubic s c0 c1 c2 c3 k a
    have e : (fun j : ℕ ↦ c0 + c1 * (((j + 1 : ℕ) : ℝ) - a) + c2 * (((j + 1 : ℕ) : ℝ) - a) ^ 2
          + c3 * (((j + 1 : ℕ) : ℝ) - a) ^ 3)
        = fun j : ℕ ↦ c0 + c1 * ((j : ℝ) - (a - 1)) + c2 * ((j : ℝ) - (a - 1)) ^ 2
          + c3 * ((j : ℝ) - (a - 1)) ^ 3 := by
      funext j; push_cast; ring
    simp only [binE]
    rw [e, h1, h2]
    push_cast
    ring

/-- `ln(1 + x) ≤ x - x²/2 + x³/3` for `x > -1`. -/
theorem log_one_add_le_cubic {x : ℝ} (hx : -1 < x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  set f : ℝ → ℝ := fun y ↦ y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y) with hf
  have hd : ∀ y : ℝ, -1 < y → HasDerivAt f (y ^ 3 / (1 + y)) y := by
    intro y hy
    have h1 : (1 : ℝ) + y ≠ 0 := by linarith
    have hl : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + y)) y := by
      have := ((hasDerivAt_id y).const_add 1).log h1
      simpa using this
    have hp : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2 + y ^ 3 / 3) (1 - y + y ^ 2) y := by
      have h := ((hasDerivAt_id' y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
        ((hasDerivAt_pow 3 y).div_const 3)
      refine h.congr_deriv ?_
      norm_num
    have e : y ^ 3 / (1 + y) = 1 - y + y ^ 2 - 1 / (1 + y) := by
      field_simp
      ring
    rw [e]
    exact hp.sub hl
  have h0 : f 0 = 0 := by simp [hf]
  suffices 0 ≤ f x by simp only [hf] at this; linarith
  rcases le_total 0 x with h | h
  · have hm : MonotoneOn f (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y hy ↦ (hd y (by linarith [Set.mem_Ici.1 hy])).continuousAt.continuousWithinAt)
        (fun y hy ↦ ?_) fun y hy ↦ ?_
      · rw [interior_Ici] at hy
        exact (hd y (by linarith [Set.mem_Ioi.1 hy])).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hy
        have hy' : 0 < y := hy
        rw [(hd y (by linarith)).deriv]
        positivity
    rw [← h0]
    exact hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
  · have hm : AntitoneOn f (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
        (fun y hy ↦ (hd y hy.1).continuousAt.continuousWithinAt)
        (fun y hy ↦ ?_) fun y hy ↦ ?_
      · rw [interior_Ioc] at hy
        exact (hd y hy.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hy
        rw [(hd y hy.1).deriv]
        have h3 : y ^ 3 ≤ 0 := by nlinarith [hy.2, sq_nonneg y, mul_pos_of_neg_of_neg hy.2 hy.2]
        exact div_nonpos_of_nonpos_of_nonneg h3 (by linarith [hy.1])
    rw [← h0]
    exact hm ⟨hx, h⟩ ⟨by norm_num, le_rfl⟩ h

/-- `E ln(1 + B_k) ≤ ln(1+m) - mq/(2(1+m)²) + mq(1-2s)/(3(1+m)³)`, `m = ks`, `q = 1 - s`. -/
theorem binE_log_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    binE s k (fun j ↦ Real.log (1 + (j : ℝ)))
      ≤ Real.log (1 + k * s) - k * s * (1 - s) / (2 * (1 + k * s) ^ 2)
        + k * s * (1 - s) * (1 - 2 * s) / (3 * (1 + k * s) ^ 3) := by
  set m : ℝ := k * s with hm
  have hm0 : 0 ≤ m := by positivity
  have hpos : (0 : ℝ) < 1 + m := by linarith
  have key := binE_cubic s (Real.log (1 + m)) (1 / (1 + m)) (-(1 / (2 * (1 + m) ^ 2)))
    (1 / (3 * (1 + m) ^ 3)) k m
  have hle := binE_mono hs0 hs1 k (g := fun j ↦ Real.log (1 + (j : ℝ)))
    (h := fun j ↦ Real.log (1 + m) + 1 / (1 + m) * ((j : ℝ) - m)
      + -(1 / (2 * (1 + m) ^ 2)) * ((j : ℝ) - m) ^ 2 + 1 / (3 * (1 + m) ^ 3) * ((j : ℝ) - m) ^ 3)
    fun j ↦ by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hx : -1 < ((j : ℝ) - m) / (1 + m) := by
        rw [lt_div_iff₀ hpos]; linarith
      have h := log_one_add_le_cubic hx
      have e : 1 + ((j : ℝ) - m) / (1 + m) = (1 + (j : ℝ)) / (1 + m) := by
        field_simp; ring
      rw [e, Real.log_div (by positivity) hpos.ne'] at h
      have e2 : ((j : ℝ) - m) / (1 + m) - (((j : ℝ) - m) / (1 + m)) ^ 2 / 2
          + (((j : ℝ) - m) / (1 + m)) ^ 3 / 3
          = 1 / (1 + m) * ((j : ℝ) - m) + -(1 / (2 * (1 + m) ^ 2)) * ((j : ℝ) - m) ^ 2
            + 1 / (3 * (1 + m) ^ 3) * ((j : ℝ) - m) ^ 3 := by
        field_simp
        ring
      linarith
  rw [key] at hle
  refine hle.trans (le_of_eq ?_)
  rw [← hm]
  field_simp
  ring

end LatinAsymptotics
