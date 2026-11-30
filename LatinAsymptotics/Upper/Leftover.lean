import LatinAsymptotics.Upper.RowBoundMain
import LatinAsymptotics.Upper.RowCost

/-!
# The leftover graph of a Latin rectangle

`leftover M` is the bipartite graph `G_i` of Section 3 of the paper: the column `c` is adjacent
to the symbol `w` if `w` does not occur in the column `c` of `M`. It is `(n - k)`-regular, and
row `k` of a Latin square is a perfect matching of the leftover graph of its first `k` rows.
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {k n : ℕ}

/-- The leftover graph of a rectangle. -/
def leftover (M : Fin k → Fin n → Fin n) : BGraph (Fin n) (Fin n) where
  Adj c w := ∀ i, M i c ≠ w

theorem leftover_nbrC_card {M : Fin k → Fin n → Fin n} (hM : Erdos725.IsLatinRectangle M)
    (c : Fin n) : ((leftover M).nbrC c).card = n - k :=
  card_filter_forall_ne (fun i ↦ M i c) (hM.2 c)

theorem leftover_nbrS_card {M : Fin k → Fin n → Fin n} (hM : Erdos725.IsLatinRectangle M)
    (w : Fin n) : ((leftover M).nbrS w).card = n - k := by
  have h := avail_row_sum hM w
  unfold avail at h
  rw [Finset.sum_boole] at h
  exact_mod_cast h

/-- Row `k` of a Latin square, as a bijection from columns to symbols. -/
noncomputable def rowEquiv (X : Rect n n) (k : Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (X.1 k) (Finite.injective_iff_bijective.1 (X.2.1 k))

@[simp] theorem rowEquiv_apply (X : Rect n n) (k : Fin n) (c : Fin n) :
    rowEquiv X k c = X.1 k c := rfl

theorem leftover_adj_row (X : Rect n n) (k : Fin n) (c : Fin n) :
    (leftover (trunc X k k.2.le).1).Adj c (X.1 k c) :=
  fun i h ↦ (rowExt X k).2.2 i c h.symm

/-- The cost of the guess of Proposition "row" for the column `u` of the row `k` of a Latin
square, when every other column is revealed with probability `x`. -/
theorem row_cost_le_latin (X : Rect n n) (k : Fin n) (u : Fin n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    ∑ B ∈ (univ.erase u).powerset, x ^ B.card * (1 - x) ^ (n - 1 - B.card)
        * -Real.log ((leftover (trunc X k k.2.le).1).rowGuess.ρ u B (X.1 k) (X.1 k u))
      ≤ 2 * beta (1 - x) (n - k) + Real.log (cE (1 - x) (n - k))
        + 1 / cE (1 - x) (n - k) * x
          * ((leftover (trunc X k k.2.le).1).c0 (rowEquiv X k) u * (1 - x) * kappa0 (1 - x) (n - k)
            + (∑ w ∈ ((leftover (trunc X k k.2.le).1).nbrC u).erase (X.1 k u),
                ((leftover (trunc X k k.2.le).1).cw (rowEquiv X k) u w : ℝ))
              * (1 - x) ^ 2 * kappa (1 - x) (n - k)) := by
  set G := leftover (trunc X k k.2.le).1
  have hadj : ∀ c, G.Adj c (rowEquiv X k c) := leftover_adj_row X k
  have h := G.row_cost_le (rowEquiv X k) u hadj (d := n - k)
    (leftover_nbrC_card (trunc X k k.2.le).2) (leftover_nbrS_card (trunc X k k.2.le).2)
    (s := 1 - x) (by linarith) (by linarith)
  rw [sub_sub_cancel] at h
  refine le_trans (le_of_eq ?_) h
  unfold Eb
  rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  refine sum_congr rfl fun B hB ↦ ?_
  have hu : u ∉ B := fun h ↦ (mem_erase.1 (mem_powerset.1 hB h)).1 rfl
  have := (G.rowGuess_cost (σ := X.1 k) (X.2.1 k) hadj hu).2
  rw [this]
  rfl

end LatinAsymptotics
