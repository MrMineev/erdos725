import LatinAsymptotics.Upper.RowGuess
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.BigOperators

/-!
# The cavity rule on a bipartite graph

After the columns in `B` are revealed, the *residual graph* consists of the unrevealed columns
and of the symbols not used by the revealed columns. The cavity rule with parameter `r` sends
messages `m ∈ [0, ∞]` towards the column `u`: a vertex at distance `r + 1` from `u` sends `1`,
and any nearer vertex sends the inverse of the sum of the messages of its other neighbours in
the residual graph (`m_v = 1 / ∑_w m_w`). It guesses the symbol `w` for `u` with probability
proportional to the message of `w`. So the symbols next to `u` send messages of depth `r`, and
the rule with parameter `r` reads the ball of radius `r + 1` around `u`: it is the rule of
radius `r + 1` of the paper.

To have a positive and bounded guess the rule is mixed with the uniform guess on the available
symbols (weight `ε`), and replaced by the uniform guess if there are more than `m` of them.
-/

open Finset
open scoped ENNReal

namespace LatinAsymptotics

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- The messages of depth `j`: of a column towards a symbol, and of a symbol towards a column. -/
noncomputable def BGraph.msgs (G : BGraph C S) (B : Finset C) (σ : C → S) :
    ℕ → (C → S → ℝ≥0∞) × (S → C → ℝ≥0∞)
  | 0 => (fun _ _ ↦ 1, fun _ _ ↦ 1)
  | j + 1 =>
    (fun c p ↦ (∑ w ∈ (G.avail c B σ).erase p, (BGraph.msgs G B σ j).2 w c)⁻¹,
     fun w p ↦ (∑ c ∈ ((G.nbrS w).filter (· ∉ B)).erase p, (BGraph.msgs G B σ j).1 c w)⁻¹)

theorem BGraph.avail_congr (G : BGraph C S) (u : C) (B : Finset C) {σ σ' : C → S}
    (h : ∀ c ∈ B, σ c = σ' c) : G.avail u B σ = G.avail u B σ' := by
  unfold BGraph.avail
  refine filter_congr fun w _ ↦ ?_
  constructor
  · intro hw c hc; rw [← h c hc]; exact hw c hc
  · intro hw c hc; rw [h c hc]; exact hw c hc

theorem BGraph.msgs_congr (G : BGraph C S) (B : Finset C) {σ σ' : C → S}
    (h : ∀ c ∈ B, σ c = σ' c) : ∀ j, G.msgs B σ j = G.msgs B σ' j
  | 0 => rfl
  | j + 1 => by
    simp only [BGraph.msgs, BGraph.msgs_congr G B h j, G.avail_congr _ B h]

/-- The weight of the symbol `w` for the column `u`: `m_w / ∑ m_w'`, written so that an infinite
message gets weight `1`. -/
noncomputable def BGraph.cavW (G : BGraph C S) (r : ℕ) (u : C) (B : Finset C) (σ : C → S)
    (w : S) : ℝ≥0∞ :=
  (1 + (∑ w' ∈ (G.avail u B σ).erase w, (G.msgs B σ r).2 w' u) * ((G.msgs B σ r).2 w u)⁻¹)⁻¹

/-- The guess of the cavity rule, normalised. -/
noncomputable def BGraph.cavP (G : BGraph C S) (r : ℕ) (u : C) (B : Finset C) (σ : C → S)
    (w : S) : ℝ :=
  (G.cavW r u B σ w).toReal / max 1 (∑ w' ∈ G.avail u B σ, (G.cavW r u B σ w').toReal)

theorem BGraph.cavW_le_one (G : BGraph C S) (r : ℕ) (u : C) (B : Finset C) (σ : C → S) (w : S) :
    G.cavW r u B σ w ≤ 1 := by
  unfold BGraph.cavW
  rw [ENNReal.inv_le_one]
  exact le_self_add

theorem BGraph.cavP_nonneg (G : BGraph C S) (r : ℕ) (u : C) (B : Finset C) (σ : C → S) (w : S) :
    0 ≤ G.cavP r u B σ w :=
  div_nonneg ENNReal.toReal_nonneg (le_trans zero_le_one (le_max_left _ _))

theorem BGraph.sum_cavP_le (G : BGraph C S) (r : ℕ) (u : C) (B : Finset C) (σ : C → S) :
    ∑ w ∈ G.avail u B σ, G.cavP r u B σ w ≤ 1 := by
  unfold BGraph.cavP
  rw [← sum_div]
  have h : (0 : ℝ) < max 1 (∑ w' ∈ G.avail u B σ, (G.cavW r u B σ w').toReal) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [div_le_one h]
  exact le_max_right _ _

/-- The mixed cavity rule with parameters `r` (radius), `ε` (weight of the uniform guess) and
`m` (the uniform guess is used if more than `m` symbols are available). -/
noncomputable def BGraph.cavGuess (G : BGraph C S) (r m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : Guess C S where
  ρ u B σ w :=
    if w ∈ G.avail u B σ then
      if (G.avail u B σ).card ≤ m then
        (1 - ε) * G.cavP r u B σ w + ε / (G.avail u B σ).card
      else 1 / (G.avail u B σ).card
    else 0
  nonneg u B σ w := by
    split_ifs
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 hε1) (G.cavP_nonneg r u B σ w))
        (div_nonneg hε0 (Nat.cast_nonneg _))
    · positivity
    · exact le_rfl
  sum_le u B σ := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    by_cases hA : (G.avail u B σ).card = 0
    · rw [card_eq_zero.1 hA]; simp
    have hA' : (0 : ℝ) < (G.avail u B σ).card := by exact_mod_cast Nat.pos_of_ne_zero hA
    split_ifs
    · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hA'.ne']
      have := mul_le_mul_of_nonneg_left (G.sum_cavP_le r u B σ) (sub_nonneg.2 hε1)
      linarith
    · rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hA'.ne']
  congr u B σ σ' h := by
    funext w
    have hA := G.avail_congr u B h
    have hW : G.cavW r u B σ = G.cavW r u B σ' := by
      funext w
      simp only [BGraph.cavW, hA, G.msgs_congr B h]
    simp only [hA, BGraph.cavP, hW]

/-- The mixed cavity rule gives positive probability to every available symbol. -/
theorem BGraph.cavGuess_pos (G : BGraph C S) (r m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u : C} {B : Finset C} {σ : C → S} {w : S} (hw : w ∈ G.avail u B σ) :
    0 < (G.cavGuess r m ε hε0.le hε1).ρ u B σ w := by
  have hA : (0 : ℝ) < (G.avail u B σ).card := by exact_mod_cast card_pos.2 ⟨w, hw⟩
  simp only [BGraph.cavGuess, if_pos hw]
  split_ifs
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 hε1) (G.cavP_nonneg r u B σ w)) (div_pos hε0 hA)
  · positivity

end LatinAsymptotics
