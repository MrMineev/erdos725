import LatinAsymptotics.Upper.Sequential
import LatinAsymptotics.Upper.BernoulliMore

/-!
# The guess of the row bound (Proposition "row", Step 1)

`G` is a bipartite graph between columns `C` and symbols `S`, given by its adjacency relation.
After the columns in `B` are revealed, the symbol `w` is guessed for the column `u` with
probability proportional to `1 / M_w`, where `M_w` is the number of unrevealed neighbours of `w`,
among the neighbours `w` of `u` not yet used.
-/

open Finset

namespace LatinAsymptotics

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- A bipartite graph between `C` and `S`. -/
structure BGraph (C S : Type*) where
  /-- adjacency -/
  Adj : C → S → Prop
  [dec : ∀ c w, Decidable (Adj c w)]

attribute [instance] BGraph.dec

/-- Neighbours of a column. -/
def BGraph.nbrC (G : BGraph C S) (u : C) : Finset S := univ.filter fun w ↦ G.Adj u w

/-- Neighbours of a symbol. -/
def BGraph.nbrS (G : BGraph C S) (w : S) : Finset C := univ.filter fun c ↦ G.Adj c w

/-- The symbols still available for `u` when the columns in `B` are revealed. -/
def BGraph.avail (G : BGraph C S) (u : C) (B : Finset C) (σ : C → S) : Finset S :=
  (G.nbrC u).filter fun w ↦ ∀ c ∈ B, σ c ≠ w

/-- The number of unrevealed neighbours of `w`. -/
def BGraph.unrev (G : BGraph C S) (B : Finset C) (w : S) : ℕ := ((G.nbrS w).filter (· ∉ B)).card

/-- The normalisation `Z`. -/
noncomputable def BGraph.Z (G : BGraph C S) (u : C) (B : Finset C) (σ : C → S) : ℝ :=
  ∑ w ∈ G.avail u B σ, (G.unrev B w : ℝ)⁻¹

/-- The guess of Proposition "row". -/
noncomputable def BGraph.rowGuess (G : BGraph C S) : Guess C S where
  ρ u B σ w := if w ∈ G.avail u B σ then (G.unrev B w : ℝ)⁻¹ / G.Z u B σ else 0
  nonneg u B σ w := by
    split_ifs
    · exact div_nonneg (by positivity) (sum_nonneg fun w _ ↦ by positivity)
    · exact le_rfl
  sum_le u B σ := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self_le_one _
  congr u B σ σ' h := by
    have hA : G.avail u B σ = G.avail u B σ' := by
      unfold BGraph.avail
      refine filter_congr fun w _ ↦ ?_
      constructor
      · intro hw c hc; rw [← h c hc]; exact hw c hc
      · intro hw c hc; rw [h c hc]; exact hw c hc
    funext w
    simp only [BGraph.Z, hA]

/-- The cost of the guess at a perfect matching `σ`. -/
theorem BGraph.rowGuess_cost (G : BGraph C S) {σ : C → S} (hσ : Function.Injective σ)
    (hadj : ∀ c, G.Adj c (σ c)) {u : C} {B : Finset C} (hu : u ∉ B) :
    0 < G.rowGuess.ρ u B σ (σ u) ∧
      -Real.log (G.rowGuess.ρ u B σ (σ u))
        = Real.log (G.unrev B (σ u)) + Real.log (G.Z u B σ) := by
  have hmem : σ u ∈ G.avail u B σ := by
    simp only [BGraph.avail, BGraph.nbrC, mem_filter, mem_univ, true_and]
    exact ⟨hadj u, fun c hc h ↦ hu (hσ h ▸ hc)⟩
  have hM : 0 < G.unrev B (σ u) := by
    refine card_pos.2 ⟨u, ?_⟩
    simp only [BGraph.nbrS, mem_filter, mem_univ, true_and]
    exact ⟨hadj u, hu⟩
  have hM' : (0 : ℝ) < G.unrev B (σ u) := by exact_mod_cast hM
  have hZ : 0 < G.Z u B σ := by
    refine lt_of_lt_of_le (inv_pos.2 hM') ?_
    exact single_le_sum (f := fun w ↦ (G.unrev B w : ℝ)⁻¹) (fun w _ ↦ by positivity) hmem
  have hρ : G.rowGuess.ρ u B σ (σ u) = (G.unrev B (σ u) : ℝ)⁻¹ / G.Z u B σ := if_pos hmem
  rw [hρ]
  refine ⟨div_pos (inv_pos.2 hM') hZ, ?_⟩
  rw [Real.log_div (inv_pos.2 hM').ne' hZ.ne', Real.log_inv]
  ring

end LatinAsymptotics
