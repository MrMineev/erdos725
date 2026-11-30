import LatinAsymptotics.Upper.DenseCost
import LatinAsymptotics.Upper.RowSum

/-!
# Dense row bound, summed over the columns and over all Latin squares (Steps A–E)

With `Ψ = Φ + (d-1) a₀ + (d³+d²)/n · a`, the cost at time `x` (`s = 1 - x`) of the row rule,
averaged over the Latin squares and summed over the columns, is at most
`n (2 β_d(s) - β_n(s) + ln Ψ(s))`.
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- `Ψ(s)` of Proposition "dense". -/
noncomputable def RowConst.PsiD (s : ℝ) (d n : ℕ) : ℝ :=
  PhiD s d n + ((d : ℝ) - 1) * a0D s d n + ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / n * aD s d n

theorem RowConst.a0D_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 2 ≤ d) {m : ℝ}
    (hm : (d : ℝ) ≤ m) : 0 ≤ a0D s d m := by
  unfold a0D
  have h1 : 0 ≤ e1 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have h2 : 0 ≤ e1 s d - e2 s d := sub_nonneg.2 (e2_le_e1 hs0 hs1 hd)
  have h3 := kappa0_nonneg hs0 hs1 d
  have h4 : 0 ≤ 1 - s := sub_nonneg.2 hs1
  have h5 : 0 ≤ m - d := sub_nonneg.2 hm
  positivity

theorem RowConst.aD_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 3 ≤ d) {m : ℝ}
    (hm : (d : ℝ) ≤ m) : 0 ≤ aD s d m := by
  unfold aD
  have h1 : 0 ≤ e2 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have h2 : 0 ≤ e2 s d - e3 s d := sub_nonneg.2 (e3_le_e2 hs0 hs1 hd)
  have h3 := kappa_nonneg hs0 hs1 d
  have h4 : 0 ≤ 1 - s := sub_nonneg.2 hs1
  have h5 : 0 ≤ m - d := sub_nonneg.2 hm
  positivity

/-- `dense_cost_le` for the column `u` of the row `k` of a Latin square. -/
theorem dense_cost_le_latin (X : Rect n n) (k : Fin n) (hd : 4 ≤ n - (k : ℕ)) (u : Fin n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {c : ℝ} (hc : 0 < c) :
    (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ 2 * beta (1 - x) (n - k) - beta (1 - x) n + Real.log c - 1
        + 1 / c * (PhiD (1 - x) (n - k) n
          + (leftover (trunc X k k.2.le).1).c0 (rowEquiv X k) u * a0D (1 - x) (n - k) n
          + (∑ w ∈ ((leftover (trunc X k k.2.le).1).nbrC u).erase (X.1 k u),
                ((leftover (trunc X k k.2.le).1).cw (rowEquiv X k) u w : ℝ))
              * aD (1 - x) (n - k) n) := by
  set G := leftover (trunc X k k.2.le).1
  have hadj : ∀ c, G.Adj c (rowEquiv X k c) := leftover_adj_row X k
  have h := G.dense_cost_le (rowEquiv X k) u hadj (d := n - k) hd
    (leftover_nbrC_card (trunc X k k.2.le).2) (leftover_nbrS_card (trunc X k k.2.le).2)
    (s := 1 - x) (by linarith) (by linarith) hc
  rw [sub_sub_cancel, Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  rw [Guess.costAt_eq_Eb]
  refine Eb_congr x _ fun B hB ↦ ?_
  have hu : u ∉ B := fun h ↦ (mem_erase.1 (hB h)).1 rfl
  have := (G.rowGuess_cost (σ := X.1 k) (X.2.1 k) hadj hu).2
  rw [this]
  rfl

theorem sum_dense_le_pointwise (X : Rect n n) (k : Fin n) (hd : 4 ≤ n - (k : ℕ)) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∑ u, (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ n * (2 * beta (1 - x) (n - k) - beta (1 - x) n + Real.log c - 1)
        + 1 / c * (n * PhiD (1 - x) (n - k) n + (Q0row X k : ℝ) * a0D (1 - x) (n - k) n
          + (Qrow X k : ℝ) * aD (1 - x) (n - k) n) := by
  refine (sum_le_sum fun u _ ↦ dense_cost_le_latin X k hd u hx0 hx1 hc).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul, ← sum_mul]
  unfold Q0row Qrow
  push_cast
  ring

/-- **Steps A–E of Proposition "dense"**, summed over the columns and all Latin squares. -/
theorem sum_dense_le (k : Fin n) (hd : 4 ≤ n - (k : ℕ)) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hΨ : 0 < PsiD (1 - x) (n - k) n) :
    ∑ X : Rect n n, ∑ u, (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ Erdos725.L n n * (n * (2 * beta (1 - x) (n - k) - beta (1 - x) n
          + Real.log (PsiD (1 - x) (n - k) n))) := by
  have hL : (Erdos725.L n n : ℝ) = Fintype.card (Rect n n) := by
    rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) ≤ 1 - x := by linarith
  have hs1 : (1 : ℝ) - x ≤ 1 := by linarith
  have hdn : (((n - k : ℕ) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have ha0 := a0D_nonneg hs0 hs1 (show 2 ≤ n - (k : ℕ) by omega) hdn
  have ha := aD_nonneg hs0 hs1 (show 3 ≤ n - (k : ℕ) by omega) hdn
  set Ψ := PsiD (1 - x) (n - k) n with hΨdef
  have hinv : 0 ≤ 1 / Ψ := (one_div_pos.2 hΨ).le
  have hQ := sum_Qrow_le k
  have hQ0 : ∀ X : Rect n n, (Q0row X k : ℝ) ≤ n * (((n - k : ℕ) : ℝ) - 1) := by
    intro X
    have h := Q0row_le_mul X k
    have h' : (Q0row X k : ℝ) ≤ ((n * (n - k - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    simpa using h'
  refine (sum_le_sum fun X _ ↦ sum_dense_le_pointwise X k hd hx0 hx1 hΨ).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hL, ← mul_sum, sum_add_distrib,
    sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hL, ← sum_mul, ← sum_mul]
  have hA : (∑ X : Rect n n, (Q0row X k : ℝ)) * a0D (1 - x) (n - k) n
      ≤ (Erdos725.L n n * (n * (((n - k : ℕ) : ℝ) - 1))) * a0D (1 - x) (n - k) n := by
    refine mul_le_mul_of_nonneg_right ?_ ha0
    refine (sum_le_sum fun X _ ↦ hQ0 X).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hL]
  have hB := mul_le_mul_of_nonneg_right hQ ha
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hA
    (Erdos725.L n n * (n * PhiD (1 - x) (n - k) n))) hB) hinv
  have hid : 1 / Ψ * (Erdos725.L n n * (n * PhiD (1 - x) (n - k) n)
        + (Erdos725.L n n * (n * (((n - k : ℕ) : ℝ) - 1))) * a0D (1 - x) (n - k) n
        + (((n - k : ℕ) : ℝ) ^ 3 + ((n - k : ℕ) : ℝ) ^ 2) * Erdos725.L n n
          * aD (1 - x) (n - k) n)
      = Erdos725.L n n * n := by
    have e : Erdos725.L n n * (n * PhiD (1 - x) (n - k) n)
        + (Erdos725.L n n * (n * (((n - k : ℕ) : ℝ) - 1))) * a0D (1 - x) (n - k) n
        + (((n - k : ℕ) : ℝ) ^ 3 + ((n - k : ℕ) : ℝ) ^ 2) * Erdos725.L n n
          * aD (1 - x) (n - k) n = Erdos725.L n n * n * Ψ := by
      rw [hΨdef]; unfold PsiD; field_simp
    rw [e]; field_simp
  linarith

end LatinAsymptotics
