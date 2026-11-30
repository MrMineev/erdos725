import Erdos725Proof.Talagrand

/-!
# Talagrand's inequality in terms of Mathlib's product measure

`Talagrand.lean` states input `in:talagrand` of the paper with finite sums. Here the same
statement is given for Mathlib's product measure `Measure.pi μ` of probability measures `μ i` on
finite types `α i`: `prob_eq_measureReal` identifies the finite sum `prob` with the measure, and
`talagrand_convex_lipschitz_measure` is the inequality.
-/

set_option linter.unusedSectionVars false

namespace Erdos725Proof.Talagrand

open Finset Function MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]

/-- The finite sum `prob` is the product measure of the set. -/
theorem prob_eq_measureReal (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (A : Set (∀ i, α i)) :
    prob (fun i ω => (μ i).real {ω}) A = (Measure.pi μ).real A := by
  classical
  have hw : ∀ x : ∀ i, α i, weight (fun i ω => (μ i).real {ω}) x = (Measure.pi μ).real {x} := by
    intro x
    simp [weight, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  have hA : (Measure.pi μ).real A = ∑ x ∈ A.toFinset, (Measure.pi μ).real {x} := by
    rw [← measureReal_biUnion_finset (fun x _ y _ hxy => by simpa using hxy)
      (fun x _ => measurableSet_singleton x)]
    congr 1
    ext x
    simp
  rw [hA, prob, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ A)]
  have h2 : ∑ x ∈ univ.filter (fun x => ¬ x ∈ A),
      A.indicator (weight fun i ω => (μ i).real {ω}) x = 0 :=
    Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (by simpa using hx) _
  rw [h2, add_zero]
  refine Finset.sum_congr (by ext x; simp) fun x hx => ?_
  rw [Set.indicator_of_mem (by simpa using hx), hw]

/-- **Talagrand's concentration inequality for convex Lipschitz functions** (paper, Input
`in:talagrand`) for the product `Measure.pi μ` of probability measures on finite types: if the
`X i : α i → ℝ` take values in `[0, 1]`, `g` is convex on `[0, 1]^ι` and `1`-Lipschitz for the
Euclidean norm there, and `M` is a median of `g(X)`, then
`P(|g(X) - M| ≥ t) ≤ 4 exp(-t² / 4)` for all `t ≥ 0`. -/
theorem talagrand_convex_lipschitz_measure (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {X : ∀ i, α i → ℝ} {g : (ι → ℝ) → ℝ}
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) g)
    (hlip : ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, ∀ v ∈ Set.Icc (0 : ι → ℝ) 1,
      |g u - g v| ≤ Real.sqrt (∑ i, (u i - v i) ^ 2))
    {M : ℝ} (hM1 : 1 / 2 ≤ (Measure.pi μ).real {ω | g (eval X ω) ≤ M})
    (hM2 : 1 / 2 ≤ (Measure.pi μ).real {ω | M ≤ g (eval X ω)}) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {ω | t ≤ |g (eval X ω) - M|} ≤ 4 * Real.exp (-t ^ 2 / 4) := by
  have hp0 : ∀ i (ω : α i), 0 ≤ (μ i).real {ω} := fun i ω => measureReal_nonneg
  have hp1 : ∀ i, ∑ ω, (μ i).real {ω} = 1 := by
    intro i
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [← prob_eq_measureReal] at hM1 hM2 ⊢
  exact talagrand_convex_lipschitz hp0 hp1 hX hconv hlip hM1 hM2 ht

end Erdos725Proof.Talagrand
