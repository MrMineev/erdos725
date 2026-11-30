import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import LatinAsymptotics.Upper.BernoulliMore

/-!
# The derivative of a Bernoulli expectation in the parameter (Russo's formula)

`d/dx E_x f = Σ_u E_x [f(U ∪ {u}) − f(U)]`, and its integrated form, which telescopes the cost of
a block of columns revealed one at a time.
-/

open Finset

namespace LatinAsymptotics

variable {ι : Type*} [DecidableEq ι]

theorem Eb_one : ∀ (V : Finset ι) (f : Finset ι → ℝ), Eb 1 V f = f V := by
  intro V
  induction V using Finset.induction_on with
  | empty => intro f; exact Eb_empty 1 f
  | insert a V ha ih =>
    intro f
    rw [Eb_insert 1 ha, ih, ih]; ring

omit [DecidableEq ι] in
theorem continuous_Eb (V : Finset ι) (f : Finset ι → ℝ) : Continuous fun x : ℝ ↦ Eb x V f := by
  unfold Eb
  fun_prop

theorem hasDerivAt_Eb : ∀ (V : Finset ι) (f : Finset ι → ℝ) (x : ℝ),
    HasDerivAt (fun x ↦ Eb x V f)
      (∑ u ∈ V, Eb x (V.erase u) (fun B ↦ f (insert u B) - f B)) x := by
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro f x
    simp only [Eb_empty, sum_empty]
    exact hasDerivAt_const x _
  | insert a V ha ih =>
    intro f x
    have h1 := ih (fun U ↦ f (insert a U)) x
    have h2 := ih f x
    have h3 : HasDerivAt (fun x ↦ x * Eb x V (fun U ↦ f (insert a U)) + (1 - x) * Eb x V f)
        (1 * Eb x V (fun U ↦ f (insert a U))
          + x * (∑ u ∈ V, Eb x (V.erase u) (fun B ↦ f (insert a (insert u B)) - f (insert a B)))
          + ((-1) * Eb x V f
            + (1 - x) * ∑ u ∈ V, Eb x (V.erase u) (fun B ↦ f (insert u B) - f B))) x :=
      ((hasDerivAt_id x).mul h1).add ((((hasDerivAt_id x).const_sub 1)).mul h2)
    have hfun : (fun x ↦ Eb x (insert a V) f)
        = fun x ↦ x * Eb x V (fun U ↦ f (insert a U)) + (1 - x) * Eb x V f := by
      funext y; exact Eb_insert y ha f
    rw [hfun]
    convert h3 using 1
    rw [sum_insert ha, erase_insert ha]
    have : ∀ u ∈ V, Eb x ((insert a V).erase u) (fun B ↦ f (insert u B) - f B)
        = x * Eb x (V.erase u) (fun B ↦ f (insert a (insert u B)) - f (insert a B))
          + (1 - x) * Eb x (V.erase u) (fun B ↦ f (insert u B) - f B) := by
      intro u hu
      have hau : a ≠ u := fun h ↦ ha (h ▸ hu)
      rw [erase_insert_of_ne hau, Eb_insert x (fun h ↦ ha (mem_of_mem_erase h))]
      simp only [Finset.insert_comm a u]
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum,
      show (fun B ↦ f (insert a B) - f B) = fun B ↦ f (insert a B) + (-1) * f B from
        funext fun B ↦ by ring, Eb_add, Eb_const_mul]
    ring

/-- Integrated form: revealing the elements one at a time at rate `1`, the total decrease of
`f` between the times `a` and `1` is `E_a f − f(V)`. -/
theorem integral_sum_Eb_diff (V : Finset ι) (f : Finset ι → ℝ) (a : ℝ) :
    ∫ x in a..1, ∑ u ∈ V, Eb x (V.erase u) (fun B ↦ f B - f (insert u B))
      = Eb a V f - f V := by
  have hd : ∀ x ∈ Set.uIcc a 1, HasDerivAt (fun x ↦ -Eb x V f)
      (∑ u ∈ V, Eb x (V.erase u) (fun B ↦ f B - f (insert u B))) x := by
    intro x _
    have key : ∑ u ∈ V, Eb x (V.erase u) (fun B ↦ f B - f (insert u B))
        = -∑ u ∈ V, Eb x (V.erase u) (fun B ↦ f (insert u B) - f B) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [show (fun B ↦ f B - f (insert u B)) = fun B ↦ (-1) * (f (insert u B) - f B) from
        funext fun B ↦ by ring, Eb_const_mul]
      ring
    rw [key]
    exact (hasDerivAt_Eb V f x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd, Eb_one]
  · ring
  · exact (continuous_finsetSum _ fun u _ ↦ continuous_Eb _ _).intervalIntegrable _ _

end LatinAsymptotics
