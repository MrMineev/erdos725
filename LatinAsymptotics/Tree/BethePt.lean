import LatinAsymptotics.Tree.Mono
import LatinAsymptotics.Tree.RemBound
import LatinAsymptotics.Tree.Deriv

/-!
# The Bethe inequality: the pointwise difference inequality
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

/-- The Bethe functional at the fixed point, `c_*(lam) - lam A(lam)`. -/
noncomputable def Gs (lam : ℝ) : ℝ := Fr lam (nuDLim lam)

theorem Gs_mono {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) : Gs lam ≤ Gs (lam + mu) :=
  Fr_mono h hm

theorem remK_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ remK L := by
  unfold remK; positivity

set_option linter.unusedVariables false in
theorem bethe_pt {lam h ε0 K : ℝ} (hlam : 0 < lam) (hh : 0 ≤ h) (hε0 : 0 ≤ ε0)
    (hK : remK (lam + h) ≤ K) :
    (if dW lam h ≤ ε0 then h * Astar lam * (2 * Real.exp (-h) * (lam / (lam + h)) - 1) else 0)
      ≤ Gs (lam + h) - Gs lam + K * √ε0 * dW lam h := by
  have hK0 : 0 ≤ K := (remK_nonneg (by linarith)).trans hK
  have hd := dW_nonneg hlam hh
  split_ifs with hc
  · have h1 := rem_bound hlam hh
    have h2 := deriv_lower hlam hh
    have h3 : remK (lam + h) * (dW lam h * √(dW lam h)) ≤ K * √ε0 * dW lam h := by
      calc remK (lam + h) * (dW lam h * √(dW lam h)) ≤ K * (dW lam h * √ε0) := by
            gcongr
        _ = K * √ε0 * dW lam h := by ring
    unfold Gs
    linarith
  · have := Gs_mono hlam hh
    have : 0 ≤ K * √ε0 * dW lam h := by positivity
    linarith

end LatinAsymptotics
