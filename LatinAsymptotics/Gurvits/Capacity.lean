import LatinAsymptotics.Gurvits.Univariate
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Capacity of H-stable polynomials (Gurvits; Laurent–Schrijver)

The induction over the number of variables, given the one-variable step `Good.deriv0`.
-/

open Finset MvPolynomial

namespace LatinAsymptotics

variable {m : ℕ}

/-- No zero with all coordinates in the open right half-plane. -/
def HStable (p : MvPolynomial (Fin m) ℝ) : Prop :=
  ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).re) → aeval z p ≠ 0

/-- `c ≤ cap p`, i.e. `c * ∏ x_i ≤ p(x)` for all positive `x`. -/
def CapGe (p : MvPolynomial (Fin m) ℝ) (c : ℝ) : Prop :=
  ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → c * ∏ i, x i ≤ eval x p

/-- The hypotheses carried through the induction. -/
structure Good (p : MvPolynomial (Fin m) ℝ) (c : ℝ) : Prop where
  hom : p.IsHomogeneous m
  nonneg : ∀ s, 0 ≤ p.coeff s
  stable : HStable p
  cap : CapGe p c

/-- The coefficient of `x_0` (the derivative at `x_0 = 0`). -/
noncomputable def deriv0 (p : MvPolynomial (Fin (m + 1)) ℝ) : MvPolynomial (Fin m) ℝ :=
  (finSuccEquiv ℝ m p).coeff 1

/-- The all-ones exponent. -/
noncomputable def ones (m : ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ 1

theorem coeff_deriv0 (p : MvPolynomial (Fin (m + 1)) ℝ) (s : Fin m →₀ ℕ) :
    (deriv0 p).coeff s = p.coeff (s.cons 1) :=
  finSuccEquiv_coeff_coeff s p 1

theorem cons_ones : (ones m).cons 1 = ones (m + 1) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [ones]

theorem degreeOf_deriv0_le (p : MvPolynomial (Fin (m + 1)) ℝ) (j : Fin m) :
    degreeOf j (deriv0 p) ≤ degreeOf j.succ p := by
  classical
  rw [degreeOf_le_iff]
  intro s hs
  rw [mem_support_iff, coeff_deriv0] at hs
  have := (degreeOf_le_iff (n := j.succ)).1 le_rfl (s.cons 1) (mem_support_iff.2 hs)
  simpa using this

theorem degreeOf_le_of_isHomogeneous {p : MvPolynomial (Fin m) ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (j : Fin m) : degreeOf j p ≤ n :=
  (degreeOf_le_totalDegree p j).trans hp.totalDegree_le

end LatinAsymptotics
