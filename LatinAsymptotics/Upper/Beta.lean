import LatinAsymptotics.Upper.RandomOrder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Beta integral, and the random order as a mixture of Bernoulli sets
-/

open Finset intervalIntegral

namespace LatinAsymptotics

theorem integral_pow_mul_one_sub_pow (k j : ℕ) :
    ∫ s in (0 : ℝ)..1, s ^ k * (1 - s) ^ j
      = (k.factorial * j.factorial : ℝ) / (k + j + 1).factorial := by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, Nat.factorial_zero, Nat.cast_one,
      add_zero]
    rw [Nat.factorial_succ]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    simp
  | succ j ih =>
    have e : ∀ s : ℝ, s ^ k * (1 - s) ^ (j + 1) = s ^ k * (1 - s) ^ j - s ^ (k + 1) * (1 - s) ^ j :=
      fun s ↦ by ring
    simp only [e]
    rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ih k, ih (k + 1)]
    have e2 : k + 1 + j + 1 = (k + j + 1) + 1 := by ring
    have e3 : k + (j + 1) + 1 = (k + j + 1) + 1 := by ring
    rw [e2, e3, Nat.factorial_succ (k + j + 1), Nat.factorial_succ k, Nat.factorial_succ j]
    have : ((k + j + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

variable {C : Type*} [DecidableEq C]

/-- The set of points before `u` in a uniformly random order of `L ++ [u]` is distributed as the
set obtained by keeping each point of `L` independently with probability `1 - s`, where `s` is
uniform on `[0, 1]`. -/
theorem avg_before_eq_integral (u : C) (L : List C) (hnd : L.Nodup) (hu : u ∉ L)
    (F : Finset C → ℝ) :
    ((List.permutations' (L ++ [u])).map fun l ↦ F (before u l)).sum / (L.length + 1).factorial
      = ∫ s in (0 : ℝ)..1, ∑ R ∈ L.toFinset.powerset,
          (1 - s) ^ R.card * s ^ (L.length - R.card) * F R := by
  rw [sum_before_permutations' u L hnd hu,
    integral_finsetSum (fun R _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _), sum_div]
  refine sum_congr rfl fun R hR ↦ ?_
  have hle : R.card ≤ L.length :=
    (card_le_card (mem_powerset.1 hR)).trans (List.toFinset_card_le L)
  have e : ∀ s : ℝ, (1 - s) ^ R.card * s ^ (L.length - R.card) * F R
      = F R * (s ^ (L.length - R.card) * (1 - s) ^ R.card) := fun s ↦ by ring
  simp only [e]
  rw [integral_const_mul, integral_pow_mul_one_sub_pow, Nat.sub_add_cancel hle]
  push_cast
  ring

end LatinAsymptotics
