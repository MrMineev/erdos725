import LatinAsymptotics.Upper.Frame
import LatinAsymptotics.Upper.DenseInt

/-!
# The frame with dense rows

The rows in a set `D` are guessed by the row rule on the whole time interval and cost
`n(ln d - 1) + ln d - ½ ln n + 137 n/d`; the other rows are treated as in `log_L_le_frame`.
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- The dense row bound as a function of `n` and `d`. -/
noncomputable def denseRow (n d : ℕ) : ℝ :=
  n * (Real.log d - 1) + Real.log d - 1 / 2 * Real.log n + 137 * ((n : ℝ) / d)

/-- The bound of `log_L_le_frame` for one row. -/
noncomputable def frameRow (C : ℝ) (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n)) (a1 a2 : ℕ → ℝ)
    (k : Fin n) : ℝ :=
  (∫ x in (0 : ℝ)..(a1 k), (n * Phi (1 - x) (n - k) + errT C (1 - x) (n - k)))
    + midCost mid a1 a2 k
    + Real.log 2 * (n * (1 - a2 k) * ((1 - a2 k) * ((n - k - 1 : ℕ) : ℝ))
        / (1 - (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ)))

theorem log_L_le_frame_dense (hn : 0 < n) {C : ℝ}
    (hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n)
    (a1 a2 : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a1 k) (h12 : ∀ k, a1 k ≤ a2 k)
    (h2 : ∀ k, a2 k ≤ 1) (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n))
    (hmid : ∀ k (M : Rect k n) (σ : Ext M.1), ∀ u R, u ∉ R → 0 < (mid k M).ρ u R σ.1 (σ.1 u))
    (hr : ∀ k : Fin n, (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ) < 1)
    (D : Fin n → Prop) [DecidablePred D] (hD : ∀ k, D k → a1 k = 1 ∧ 4 ≤ n - (k : ℕ)) :
    Real.log (Erdos725.L n n)
      ≤ ∑ k : Fin n, if D k then denseRow n (n - k) else frameRow C mid a1 a2 k := by
  have hL : (Erdos725.L n n : ℝ) = Fintype.card (Rect n n) := by
    rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
  have hLpos : (0 : ℝ) < Erdos725.L n n :=
    lt_of_lt_of_le (prod_pos fun k hk ↦ rowBound_pos n (n - k)
      (Nat.sub_pos_of_lt (mem_range.1 hk))) (L_ge_prod n)
  have hcyc : ∀ k : Fin n, ∑ X : Rect n n,
      Real.log 2 * ∑ γ ∈ (leftover (trunc X k k.2.le).1).altCycles (rowEquiv X k) ∅,
        (1 - a2 k) ^ γ.support.card
      ≤ Real.log 2 * (n * (1 - a2 k) * ((1 - a2 k) * ((n - k - 1 : ℕ) : ℝ))
        / (1 - (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ))) * Erdos725.L n n := by
    intro k
    rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
    refine (sum_le_sum (g := fun _ ↦ (n * (1 - a2 k) * ((1 - a2 k) * ((n - k - 1 : ℕ) : ℝ))
                / (1 - (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ)))) fun X _ ↦ ?_).trans ?_
    · have := (leftover (trunc X k k.2.le).1).sum_altCycles_le (rowEquiv X k)
        (leftover_adj_row X k) (d := n - k) (leftover_nbrS_card (trunc X k k.2.le).2)
        (t := 1 - a2 k) (by linarith [h2 k]) (hr k)
      simpa using this
    · rw [sum_const, card_univ, nsmul_eq_mul, ← hL, mul_comm]
  refine (log_L_le_three a1 a2 h0 h12 h2 mid hmid).trans ?_
  rw [div_le_iff₀ hLpos, sum_comm, sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_add_distrib, sum_add_distrib]
  by_cases hk : D k
  · obtain ⟨ha1, hd⟩ := hD k hk
    have ha2 : a2 k = 1 := le_antisymm (h2 k) (ha1 ▸ h12 k)
    rw [if_pos hk]
    have hc := hcyc k
    have hm : ∑ X : Rect n n, ∑ u, ∫ x in (a1 k)..(a2 k),
        (mid k (trunc X k k.2.le)).costAt (X.1 k) u x = 0 := by
      simp [ha1, ha2]
    have hd' := sum_integral_dense_le k hd
    rw [hm]
    rw [ha1]
    rw [ha2] at hc ⊢
    simp only [sub_self, mul_zero, zero_mul, zero_div] at hc
    unfold denseRow
    simp only [sub_self]
    linarith
  · rw [if_neg hk]
    unfold frameRow
    rw [add_mul, add_mul]
    refine add_le_add (add_le_add ?_ ?_) (hcyc k)
    · rw [mul_comm]; exact sum_integral_costAt_le hn k hI (h0 k) ((h12 k).trans (h2 k))
    · unfold midCost; rw [div_mul_cancel₀ _ hLpos.ne']

end LatinAsymptotics
