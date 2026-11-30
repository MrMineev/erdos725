import LatinAsymptotics.Transfer.Words
import LatinAsymptotics.Transfer.GraphModel
import LatinAsymptotics.Upper.Assemble
import LatinAsymptotics.Upper.RowPerm

/-!
# The cavity rule on the leftover graph of a Latin square

The leftover graph before the row `k` is the union of the rows `k, …, n - 1`, so its edges are
coloured by `Fin (n - k)`, the colour `0` being the row `k`. Hence the cost of the cavity rule for
the column `u` is the graph-model expectation of a decision tree `cavTree` which depends only on
`n - k` and on the parameters of the rule (`costAt_cavGuess`).
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- The row `k + j`. -/
def lateRow (k : Fin n) (j : Fin (n - k)) : Fin n := ⟨k + j, by omega⟩

theorem lateRow_injective (k : Fin n) : Function.Injective (lateRow k) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [lateRow] at this
  exact Fin.ext (by omega)

/-- The colour of the row `k`. -/
def rowZero (k : Fin n) : Fin (n - k) := ⟨0, by omega⟩

@[simp] theorem lateRow_rowZero (k : Fin n) : lateRow k (rowZero k) = k := Fin.ext (by simp [lateRow, rowZero])

/-- The leftover graph is the union of the late rows. -/
noncomputable def latinColouring (X : Rect n n) (k : Fin n) :
    Colouring (leftover (trunc X k k.2.le).1) (Fin (n - k)) where
  ρ j := rowEquiv X (lateRow k j)
  adj c w := by
    constructor
    · intro h
      have hk : (k : ℕ) ≤ rowOf X c w := by
        by_contra hlt
        push Not at hlt
        refine h ⟨rowOf X c w, hlt⟩ ?_
        have : Fin.castLE k.2.le ⟨(rowOf X c w : ℕ), hlt⟩ = rowOf X c w := Fin.ext rfl
        simp only [trunc, this, apply_rowOf]
      refine ⟨⟨rowOf X c w - k, by omega⟩, ?_⟩
      have : lateRow k ⟨rowOf X c w - k, by omega⟩ = rowOf X c w :=
        Fin.ext (by simp only [lateRow]; omega)
      simp only [rowEquiv_apply, this, apply_rowOf]
    · rintro ⟨j, rfl⟩ i h
      simp only [trunc, rowEquiv_apply] at h
      have := congrArg Fin.val (X.2.2 c h)
      simp only [lateRow, Fin.val_castLE] at this
      omega
  inj c i j h := lateRow_injective k (X.2.2 c h)

/-- The decision tree of the mixed cavity rule on the tree of words in `Fin d`: its value is
the cost `-ln` of the guess. -/
noncomputable def cavTree {d : ℕ} (o : Fin d) (N r m : ℕ) (ε : ℝ) : DTree (List (Fin d)) ℝ :=
  DTree.map (fun O : Finset (List (Fin d)) ↦ -Real.log (guessT o (fun τ ↦ decide (τ ∈ O)) r m ε))
    (DTree.run (Req o) (Llist o N) ∅)

/-- The cost of the mixed cavity rule for the column `u` of the row `k` is the graph-model
expectation of `cavTree`. -/
theorem costAt_cavGuess (X : Rect n n) (k : Fin n) (u : Fin n) (x : ℝ) {N r : ℕ}
    (hr : r + 2 ≤ 2 * N) (m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((leftover (trunc X k k.2.le).1).cavGuess r m ε hε0 hε1).costAt (X.1 k) u x
      = DTree.graphE (1 - x) (posC (latinColouring X k).ρ u)
          (fun c ↦ if c = u then some true else none) (cavTree (rowZero k) N r m ε) := by
  rw [Guess.costAt_eq_Eb, ← DTree.Eb_eval_root]
  refine Eb_congr x _ fun B hB ↦ ?_
  have hu : u ∉ B := fun h ↦ (mem_erase.1 (hB h)).1 rfl
  have h := (latinColouring X k).cavGuess_eq (rowZero k) hu r m ε hε0 hε1
  have e : ⇑((latinColouring X k).ρ (rowZero k)) = X.1 k := by
    funext c
    show X.1 (lateRow k (rowZero k)) c = X.1 k c
    rw [lateRow_rowZero]
  rw [e] at h
  rw [h, guessT_eq_eval (rowZero k) _ hr m ε, cavTree, DTree.eval_map, DTree.eval_map]
  rfl

end LatinAsymptotics
