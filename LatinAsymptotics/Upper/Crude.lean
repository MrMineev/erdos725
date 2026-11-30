import LatinAsymptotics.Upper.EarlyInt

/-!
# The crude guess

Guessing a uniformly random neighbour of the column costs `ln d`. It is used on the boundedly
many rows with small `d`.
-/

open Finset intervalIntegral

namespace LatinAsymptotics

variable {n : ℕ}

/-- Guess a uniformly random neighbour of `u`. -/
noncomputable def BGraph.nbrGuess {C S : Type*} [Fintype S] (G : BGraph C S) : Guess C S where
  ρ u _ _ w := if G.Adj u w then ((G.nbrC u).card : ℝ)⁻¹ else 0
  nonneg u _ _ w := by split_ifs <;> positivity
  sum_le u _ _ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_inv_le_one
  congr _ _ _ _ _ := rfl

theorem nbrGuess_costAt (X : Rect n n) (k : Fin n) (u : Fin n) {x : ℝ} :
    (leftover (trunc X k k.2.le).1).nbrGuess.costAt (X.1 k) u x
      = Real.log ((n - k : ℕ) : ℝ) := by
  unfold Guess.costAt BGraph.nbrGuess
  simp only
  have hadj := leftover_adj_row X k u
  simp only [if_pos hadj, leftover_nbrC_card (trunc X k k.2.le).2, Real.log_inv, neg_neg]
  have h := Eb_const x (univ.erase u : Finset (Fin n)) (Real.log ((n - k : ℕ) : ℝ))
  unfold Eb at h
  rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at h
  exact h

theorem nbrGuess_pos {k : ℕ} (M : Rect k n) (σ : Ext M.1) (u : Fin n) (R : Finset (Fin n)) :
    0 < (leftover M.1).nbrGuess.ρ u R σ.1 (σ.1 u) := by
  have hadj : (leftover M.1).Adj u (σ.1 u) := fun i h ↦ σ.2.2 i u h.symm
  unfold BGraph.nbrGuess
  simp only [if_pos hadj]
  have : 0 < ((leftover M.1).nbrC u).card :=
    card_pos.2 ⟨σ.1 u, by simp [BGraph.nbrC, hadj]⟩
  positivity

/-- The crude guess on the whole time interval costs `n ln d` for the row. -/
theorem midCost_nbrGuess (hn : 0 < n) (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n))
    (a1 a2 : ℕ → ℝ) (k : Fin n) (hmid : mid k = fun M ↦ (leftover M.1).nbrGuess)
    (h1 : a1 k = 0) (h2 : a2 k = 1) :
    midCost mid a1 a2 k = n * Real.log ((n - k : ℕ) : ℝ) := by
  have hLpos : (0 : ℝ) < Erdos725.L n n :=
    lt_of_lt_of_le (prod_pos fun k hk ↦ rowBound_pos n (n - k)
      (Nat.sub_pos_of_lt (mem_range.1 hk))) (L_ge_prod n)
  have hL : (Erdos725.L n n : ℝ) = Fintype.card (Rect n n) := by
    rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
  unfold midCost
  rw [hmid, h1, h2]
  simp only [nbrGuess_costAt, integral_const, sub_zero, one_smul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← hL]
  field_simp

end LatinAsymptotics
