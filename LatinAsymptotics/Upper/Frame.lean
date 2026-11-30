import LatinAsymptotics.Upper.RowSum
import LatinAsymptotics.LowerBound

/-!
# The frame of the transfer theorem

`ln L_n ≤ Σ_rows [ ∫_0^{a₁} (n Φ_d(1-x) + errT) dx + (cost of the middle rule) + (cycles) ]`.
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- The cost of the guess `mid` on the time interval `[a₁, a₂]` of the row `k`, averaged over
the Latin squares. -/
noncomputable def midCost (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n)) (a1 a2 : ℕ → ℝ)
    (k : Fin n) : ℝ :=
  (∑ X : Rect n n, ∑ u, ∫ x in (a1 k)..(a2 k), (mid k (trunc X k k.2.le)).costAt (X.1 k) u x)
    / Erdos725.L n n

theorem log_L_le_frame (hn : 0 < n) {C : ℝ}
    (hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n)
    (a1 a2 : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a1 k) (h12 : ∀ k, a1 k ≤ a2 k)
    (h2 : ∀ k, a2 k ≤ 1) (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n))
    (hmid : ∀ k (M : Rect k n) (σ : Ext M.1), ∀ u R, u ∉ R → 0 < (mid k M).ρ u R σ.1 (σ.1 u))
    (hr : ∀ k : Fin n, (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ) < 1) :
    Real.log (Erdos725.L n n)
      ≤ ∑ k : Fin n,
          ((∫ x in (0 : ℝ)..(a1 k), (n * Phi (1 - x) (n - k) + errT C (1 - x) (n - k)))
            + midCost mid a1 a2 k
            + Real.log 2 * (n * (1 - a2 k) * ((1 - a2 k) * ((n - k - 1 : ℕ) : ℝ))
                / (1 - (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ)))) := by
  have hL : (Erdos725.L n n : ℝ) = Fintype.card (Rect n n) := by
    rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
  have hLpos : (0 : ℝ) < Erdos725.L n n :=
    lt_of_lt_of_le (prod_pos fun k hk ↦ rowBound_pos n (n - k)
      (Nat.sub_pos_of_lt (mem_range.1 hk))) (L_ge_prod n)
  refine (log_L_le_three a1 a2 h0 h12 h2 mid hmid).trans ?_
  rw [div_le_iff₀ hLpos, sum_comm, sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_add_distrib, sum_add_distrib, add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_comm]; exact sum_integral_costAt_le hn k hI (h0 k) ((h12 k).trans (h2 k))
  · unfold midCost; rw [div_mul_cancel₀ _ hLpos.ne']
  · rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
    refine (sum_le_sum (g := fun _ ↦ (n * (1 - a2 k) * ((1 - a2 k) * ((n - k - 1 : ℕ) : ℝ))
                / (1 - (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ)))) fun X _ ↦ ?_).trans ?_
    · have := (leftover (trunc X k k.2.le).1).sum_altCycles_le (rowEquiv X k)
        (leftover_adj_row X k) (d := n - k) (leftover_nbrS_card (trunc X k k.2.le).2)
        (t := 1 - a2 k) (by linarith [h2 k]) (hr k)
      simpa using this
    · rw [sum_const, card_univ, nsmul_eq_mul, ← hL, mul_comm]

end LatinAsymptotics
