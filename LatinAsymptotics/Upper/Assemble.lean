import LatinAsymptotics.Upper.Leftover
import LatinAsymptotics.Upper.AltCount
import LatinAsymptotics.Upper.Trunc

/-!
# The master inequality with three time intervals

For the row `k` the time axis `[0, 1]` is cut at `a₁ k ≤ a₂ k`. Columns revealed before `a₁` are
guessed by the rule of Proposition "row", columns revealed in `[a₁, a₂]` by an arbitrary guess
`mid`, and the columns revealed after `a₂` by a uniformly random perfect matching, which costs at
most `ln 2 · Σ_γ (1 - a₂)^{ℓ(γ)}` over the alternating cycles `γ` (Proposition "trunc").
This is the frame of the proof of Theorem "transfer".
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- The cost at time `x` of a guess `g` for the column `u` of the row `σ`. -/
noncomputable def Guess.costAt (g : Guess (Fin n) (Fin n)) (σ : Fin n → Fin n) (u : Fin n)
    (x : ℝ) : ℝ :=
  ∑ B ∈ (univ.erase u).powerset, x ^ B.card * (1 - x) ^ (n - 1 - B.card)
    * -Real.log (g.ρ u B σ (σ u))

theorem Guess.costAt_continuous (g : Guess (Fin n) (Fin n)) (σ : Fin n → Fin n) (u : Fin n) :
    Continuous (g.costAt σ u) := by
  unfold Guess.costAt
  fun_prop

theorem Guess.costAt_eq_Eb (g : Guess (Fin n) (Fin n)) (σ : Fin n → Fin n) (u : Fin n) (x : ℝ) :
    g.costAt σ u x = Eb x (univ.erase u) fun B ↦ -Real.log (g.ρ u B σ (σ u)) := by
  unfold Guess.costAt Eb
  rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]

private noncomputable def brk (a1 a2 : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => a1
  | 2 => a2
  | _ => 1

open intervalIntegral in
/-- The master inequality with three intervals. -/
theorem log_L_le_three (a1 a2 : ℕ → ℝ) (h0 : ∀ k, 0 ≤ a1 k) (h12 : ∀ k, a1 k ≤ a2 k)
    (h2 : ∀ k, a2 k ≤ 1) (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n))
    (hmid : ∀ k (M : Rect k n) (σ : Ext M.1), ∀ u R, u ∉ R → 0 < (mid k M).ρ u R σ.1 (σ.1 u)) :
    Real.log (Erdos725.L n n)
      ≤ (∑ X : Rect n n, ∑ k : Fin n,
          ((∑ u, ∫ x in (0 : ℝ)..(a1 k),
              (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x)
            + (∑ u, ∫ x in (a1 k)..(a2 k), (mid k (trunc X k k.2.le)).costAt (X.1 k) u x)
            + Real.log 2 * ∑ γ ∈ (leftover (trunc X k k.2.le).1).altCycles (rowEquiv X k) ∅,
                (1 - a2 k) ^ γ.support.card))
        / Erdos725.L n n := by
  classical
  have hadj : ∀ k (M : Rect k n) (σ : Ext M.1) c, (leftover M.1).Adj c (σ.1 c) :=
    fun k M σ c i h ↦ σ.2.2 i c h.symm
  have key := log_L_le_of_guesses (n := n) 3 (fun k ↦ brk (a1 k) (a2 k))
    (fun k ↦ monotone_nat_of_le_succ fun i ↦ by
      match i with
      | 0 => exact h0 k
      | 1 => exact h12 k
      | 2 => exact h2 k
      | _ + 3 => exact le_rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun k M i ↦ if i = 0 then (leftover M.1).rowGuess else
      if i = 1 then mid k M else (leftover M.1).matchGuess)
    (fun k M i hi σ u R hu ↦ by
      match i, hi with
      | 0, _ => exact ((leftover M.1).rowGuess_cost σ.2.1 (hadj k M σ) hu).1
      | 1, _ => exact hmid k M σ u R hu
      | 2, _ => exact ((leftover M.1).matchGuess_cost σ.2.1 (hadj k M σ) hu).1)
  refine key.trans ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun X _ ↦ sum_le_sum fun k _ ↦ ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, brk, if_true, one_ne_zero, if_false,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, sum_add_distrib]
  refine add_le_add (add_le_add (le_of_eq rfl) (le_of_eq rfl)) ?_
  set G := leftover (trunc X k k.2.le).1
  have hb := G.block_cost_le (rowEquiv X k) (leftover_adj_row X k)
    ((h0 k).trans (h12 k)) (h2 k)
  refine le_trans (le_of_eq ?_) hb
  have e : (∑ u, ∫ x in (a2 k)..1, G.matchGuess.costAt (X.1 k) u x)
      = ∫ x in (a2 k)..1, ∑ u, G.matchGuess.costAt (X.1 k) u x :=
    (integral_finsetSum fun u _ ↦
      ((G.matchGuess.costAt_continuous (X.1 k) u).intervalIntegrable _ _)).symm
  refine e.trans (integral_congr fun x _ ↦ ?_)
  exact sum_congr rfl fun u _ ↦ by
    rw [Guess.costAt_eq_Eb]; rfl

end LatinAsymptotics
