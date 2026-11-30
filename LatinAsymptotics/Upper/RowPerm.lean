import LatinAsymptotics.Upper.Leftover
import LatinAsymptotics.Upper.PermCount

/-!
# Row permutations of Latin squares

The set of Latin squares is invariant under permutations of the rows. `rowOf X c w` is the row in
which the symbol `w` occurs in the column `c`; in the leftover graph of the first `k` rows, `c` is
adjacent to `w` if and only if `k ≤ rowOf X c w`.
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- Permuting the rows of a Latin square. -/
def permRows (π : Equiv.Perm (Fin n)) : Rect n n ≃ Rect n n where
  toFun X := ⟨fun i ↦ X.1 (π i), fun i ↦ X.2.1 (π i), fun j _ _ h ↦ π.injective (X.2.2 j h)⟩
  invFun X := ⟨fun i ↦ X.1 (π.symm i), fun i ↦ X.2.1 (π.symm i),
    fun j _ _ h ↦ π.symm.injective (X.2.2 j h)⟩
  left_inv X := by ext; simp
  right_inv X := by ext; simp

@[simp] theorem permRows_apply (π : Equiv.Perm (Fin n)) (X : Rect n n) (i c : Fin n) :
    (permRows π X).1 i c = X.1 (π i) c := rfl

/-- Averaging over the orders of the rows. -/
theorem sum_rect_eq_sum_perm (f : Rect n n → ℝ) :
    (n.factorial : ℝ) * ∑ X : Rect n n, f X
      = ∑ X : Rect n n, ∑ π : Equiv.Perm (Fin n), f (permRows π X) := by
  rw [sum_comm]
  have : ∀ π : Equiv.Perm (Fin n), ∑ X : Rect n n, f (permRows π X) = ∑ X : Rect n n, f X :=
    fun π ↦ Equiv.sum_comp (permRows π) f
  simp only [this, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The column `c` of a Latin square, as a bijection from rows to symbols. -/
noncomputable def colEquiv (X : Rect n n) (c : Fin n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun i ↦ X.1 i c) (Finite.injective_iff_bijective.1 (X.2.2 c))

/-- The row in which `w` occurs in the column `c`. -/
noncomputable def rowOf (X : Rect n n) (c w : Fin n) : Fin n := (colEquiv X c).symm w

@[simp] theorem apply_rowOf (X : Rect n n) (c w : Fin n) : X.1 (rowOf X c w) c = w :=
  (colEquiv X c).apply_symm_apply w

@[simp] theorem rowOf_apply (X : Rect n n) (c i : Fin n) : rowOf X c (X.1 i c) = i :=
  (colEquiv X c).symm_apply_apply i

theorem rowOf_eq_iff (X : Rect n n) (c w i : Fin n) : rowOf X c w = i ↔ X.1 i c = w := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem rowOf_permRows (π : Equiv.Perm (Fin n)) (X : Rect n n) (c w : Fin n) :
    rowOf (permRows π X) c w = π.symm (rowOf X c w) := by
  rw [rowOf_eq_iff]; simp

/-- Adjacency in the leftover graph of the first `k` rows. -/
theorem leftover_adj_iff (X : Rect n n) (k : Fin n) (c w : Fin n) :
    (leftover (trunc X k k.2.le).1).Adj c w ↔ k ≤ rowOf X c w := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    refine h ⟨(rowOf X c w).1, hlt⟩ ?_
    show X.1 (Fin.castLE k.2.le ⟨(rowOf X c w).1, hlt⟩) c = w
    have : Fin.castLE k.2.le ⟨(rowOf X c w).1, hlt⟩ = rowOf X c w := Fin.ext rfl
    rw [this]; simp
  · intro h i hi
    have : rowOf X c w = Fin.castLE k.2.le i := (rowOf_eq_iff X c w _).2 hi
    rw [this] at h
    exact absurd (show (k : ℕ) ≤ i from h) (not_le.2 i.2)

end LatinAsymptotics
