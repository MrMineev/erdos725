import LatinAsymptotics.Upper.MatchGuess
import LatinAsymptotics.Upper.Russo

/-!
# The cost of the last block of columns (second part of Proposition "trunc")

If the columns revealed after time `a` are guessed by the conditional law of a uniformly random
perfect matching, their total cost is at most `ln 2 · Σ_γ (1 − a)^{ℓ(γ)}`, the sum being over the
`σ`-alternating cycles `γ` and `ℓ(γ)` being the number of columns of `γ`.
-/

open Finset

namespace LatinAsymptotics

theorem binE_zero_indicator (s : ℝ) :
    ∀ k, binE s k (fun j ↦ if j = 0 then (1 : ℝ) else 0) = (1 - s) ^ k
  | 0 => by simp [binE]
  | k + 1 => by
    have h0 : binE s k (fun _ ↦ (0 : ℝ)) = 0 := by
      have := binE_sub s k (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)
      simpa using this
    simp only [binE, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, h0,
      binE_zero_indicator s k]
    ring

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

omit [Fintype C] in
/-- A set `T` is missed by the random set with probability `(1 - s)^|T|`. -/
theorem Eb_disjoint {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {V T : Finset C} (hT : T ⊆ V) :
    Eb s V (fun U ↦ if Disjoint T U then (1 : ℝ) else 0) = (1 - s) ^ T.card := by
  rw [← binE_zero_indicator, ← Eb_card hs0 hs1 hT]
  refine Eb_congr s V fun U _ ↦ ?_
  simp only [card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_comm]

/-- Second part of Proposition "trunc": the columns revealed after time `a` (that is, `s₀ = 1 - a`)
cost at most `ln 2 · Σ_ℓ s₀^ℓ a_ℓ(G, σ)`. -/
theorem BGraph.block_cost_le (G : BGraph C S) (σ : C ≃ S) (hadj : ∀ c, G.Adj c (σ c))
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x in a..1, ∑ u, Eb x (univ.erase u)
        (fun B ↦ -Real.log (G.matchGuess.ρ u B σ (σ u)))
      ≤ Real.log 2 * ∑ γ ∈ G.altCycles σ ∅, (1 - a) ^ γ.support.card := by
  classical
  set f : Finset C → ℝ := fun B ↦ Real.log (G.extCount B σ) with hf
  have h1 : ∀ x : ℝ, ∑ u, Eb x (univ.erase u) (fun B ↦ -Real.log (G.matchGuess.ρ u B σ (σ u)))
      = ∑ u, Eb x (univ.erase u) (fun B ↦ f B - f (insert u B)) := by
    intro x
    refine sum_congr rfl fun u _ ↦ Eb_congr x _ fun B hB ↦ ?_
    exact (G.matchGuess_cost σ.injective hadj fun h ↦ notMem_erase u _ (hB h)).2
  simp_rw [h1]
  rw [integral_sum_Eb_diff]
  have hfu : f univ = 0 := by
    simp only [hf, G.extCount_univ σ.injective hadj, Nat.cast_one, Real.log_one]
  rw [hfu, sub_zero]
  have hle : ∀ B : Finset C, f B ≤ Real.log 2 *
      ∑ γ ∈ G.altCycles σ ∅, if Disjoint γ.support B then (1 : ℝ) else 0 := by
    intro B
    have hc : (G.altCycles σ ∅).filter (fun γ ↦ Disjoint γ.support B) = G.altCycles σ B := by
      ext γ
      simp only [BGraph.altCycles, mem_filter, mem_univ, true_and, disjoint_empty_right, and_true]
      tauto
    rw [← sum_filter, hc, sum_const, nsmul_eq_mul, mul_one, mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast G.extCount_pos σ.injective hadj B) ?_
    exact_mod_cast G.extCount_le σ B
  refine (Eb_mono ha0 ha1 univ fun B _ ↦ hle B).trans (le_of_eq ?_)
  rw [Eb_const_mul, Eb_sum]
  congr 1
  refine sum_congr rfl fun γ _ ↦ ?_
  exact Eb_disjoint ha0 ha1 (subset_univ _)

end LatinAsymptotics
