import LatinAsymptotics.Upper.Leftover

/-!
# `4`-cycles in the leftover of a Latin rectangle

For a `(k+1) × n` Latin rectangle `X` let `R` be the bipartite graph of the pairs (column, symbol)
not used by `X`; it is `D`-regular with `D = n - (k+1)`. For a row `j` let `QR X j` be the number
of triples `(u, w, x)` with `R u w`, `R x w` and `R u (X j x)`. Summed over the rows `j` this is
`∑_{u,x} c(u,x) (D - c(u,x))`, where `c(u,x)` is the number of common neighbours of the columns
`u`, `x`, and the Cauchy–Schwarz inequality gives `∑_j QR X j ≤ (k+1) D³`. As the rows of a Latin
rectangle can be permuted, the average of `QR X (last)` over all rectangles is at most `D³`.
-/

open Finset

namespace LatinAsymptotics

variable {m n : ℕ}

/-- Indicator of the pairs (column, symbol) not used by the rectangle. -/
noncomputable def freeInd (X : Rect m n) (c w : Fin n) : ℝ :=
  if ∀ i, X.1 i c ≠ w then 1 else 0

theorem freeInd_nonneg (X : Rect m n) (c w : Fin n) : 0 ≤ freeInd X c w := by
  unfold freeInd; split_ifs <;> norm_num

theorem freeInd_mul_self (X : Rect m n) (c w : Fin n) :
    freeInd X c w * freeInd X c w = freeInd X c w := by
  unfold freeInd; split_ifs <;> norm_num

theorem sum_freeInd_symbols (X : Rect m n) (c : Fin n) :
    ∑ w, freeInd X c w = ((n - m : ℕ) : ℝ) := by
  unfold freeInd
  rw [Finset.sum_boole]
  exact_mod_cast leftover_nbrC_card X.2 c

theorem sum_freeInd_columns (X : Rect m n) (w : Fin n) :
    ∑ c, freeInd X c w = ((n - m : ℕ) : ℝ) := by
  unfold freeInd
  rw [Finset.sum_boole]
  exact_mod_cast leftover_nbrS_card X.2 w

/-- A sum over the symbols used in a column is a sum over the rows. -/
theorem sum_rows_eq (X : Rect m n) (x : Fin n) (f : Fin n → ℝ) :
    ∑ j, f (X.1 j x) = ∑ w, (1 - freeInd X x w) * f w := by
  classical
  have hinj : Function.Injective fun j ↦ X.1 j x := X.2.2 x
  rw [← Finset.sum_image (s := univ) (g := fun j ↦ X.1 j x) (f := f) fun a _ b _ h ↦ hinj h]
  rw [← Finset.sum_subset (subset_univ (univ.image fun j ↦ X.1 j x))]
  · refine sum_congr rfl fun w hw ↦ ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hw
    have : ¬ ∀ i, X.1 i x ≠ X.1 j x := fun h ↦ h j rfl
    simp [freeInd, this]
  · intro w _ hw
    have : ∀ i, X.1 i x ≠ w := fun i h ↦ hw (mem_image.2 ⟨i, mem_univ _, h⟩)
    simp [freeInd, this]

/-- The number of common free symbols of two columns. -/
noncomputable def coFree (X : Rect m n) (u x : Fin n) : ℝ :=
  ∑ w, freeInd X u w * freeInd X x w

/-- `QR X j`, as a sum of indicators. -/
noncomputable def QR (X : Rect m n) (j : Fin m) : ℝ :=
  ∑ u, ∑ x, ∑ w, freeInd X u w * freeInd X x w * freeInd X u (X.1 j x)

theorem sum_QR_eq (X : Rect m n) :
    ∑ j, QR X j = ∑ u, ∑ x, coFree X u x * (((n - m : ℕ) : ℝ) - coFree X u x) := by
  unfold QR
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp_rw [← sum_mul]
  rw [← mul_sum, sum_rows_eq X x (fun w ↦ freeInd X u w)]
  unfold coFree
  congr 1
  simp_rw [sub_mul, one_mul]
  rw [sum_sub_distrib, sum_freeInd_symbols]
  congr 1
  exact sum_congr rfl fun w _ ↦ mul_comm _ _

theorem sum_coFree (X : Rect m n) :
    ∑ u, ∑ x, coFree X u x = n * ((n - m : ℕ) : ℝ) ^ 2 := by
  unfold coFree
  have : ∀ u, ∑ x, ∑ w, freeInd X u w * freeInd X x w
      = ∑ w, freeInd X u w * ((n - m : ℕ) : ℝ) := by
    intro u
    rw [sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [← mul_sum, sum_freeInd_columns]
  simp_rw [this, ← sum_mul, sum_freeInd_symbols]
  simp
  ring

/-- **Cauchy–Schwarz**: `∑_j QR X j ≤ m D³`, for `m ≤ n`. -/
theorem sum_QR_le (X : Rect m n) (hm : m ≤ n) (hn : 0 < n) :
    ∑ j, QR X j ≤ m * ((n - m : ℕ) : ℝ) ^ 3 := by
  rw [sum_QR_eq]
  set D : ℝ := ((n - m : ℕ) : ℝ) with hD
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hDm : D = n - m := by rw [hD, Nat.cast_sub hm]
  have hsq : 0 ≤ ∑ u, ∑ x, (coFree X u x - D ^ 2 / n) ^ 2 :=
    sum_nonneg fun u _ ↦ sum_nonneg fun x _ ↦ sq_nonneg _
  have hexp : ∑ u, ∑ x, (coFree X u x - D ^ 2 / n) ^ 2
      = (∑ u, ∑ x, coFree X u x ^ 2) - 2 * (D ^ 2 / n) * (∑ u, ∑ x, coFree X u x)
        + (n : ℝ) * n * (D ^ 2 / n) ^ 2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← mul_sum, ← sum_mul]
    ring
  rw [hexp, sum_coFree] at hsq
  have h4 : D ^ 4 ≤ ∑ u, ∑ x, coFree X u x ^ 2 := by
    have e : 2 * (D ^ 2 / n) * (n * D ^ 2) - (n : ℝ) * n * (D ^ 2 / n) ^ 2 = D ^ 4 := by
      field_simp
      ring
    linarith
  have hsplit : ∑ u, ∑ x, coFree X u x * (D - coFree X u x)
      = D * (∑ u, ∑ x, coFree X u x) - ∑ u, ∑ x, coFree X u x ^ 2 := by
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun x _ ↦ mul_comm _ _
    · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun x _ ↦ (sq _).symm
  rw [hsplit, sum_coFree]
  have : (m : ℝ) * D ^ 3 = D * (n * D ^ 2) - D ^ 4 := by rw [hDm]; ring
  linarith

/-- Permuting the rows of a Latin rectangle. -/
def permRowsR (π : Equiv.Perm (Fin m)) : Rect m n ≃ Rect m n where
  toFun X := ⟨fun i ↦ X.1 (π i), fun i ↦ X.2.1 (π i), fun c ↦ (X.2.2 c).comp π.injective⟩
  invFun X := ⟨fun i ↦ X.1 (π.symm i), fun i ↦ X.2.1 (π.symm i),
    fun c ↦ (X.2.2 c).comp π.symm.injective⟩
  left_inv X := by ext; simp
  right_inv X := by ext; simp

theorem freeInd_permRowsR (π : Equiv.Perm (Fin m)) (X : Rect m n) (c w : Fin n) :
    freeInd (permRowsR π X) c w = freeInd X c w := by
  unfold freeInd
  have : (∀ i, (permRowsR π X).1 i c ≠ w) ↔ ∀ i, X.1 i c ≠ w :=
    ⟨fun h i ↦ by simpa [permRowsR] using h (π.symm i), fun h i ↦ h (π i)⟩
  simp only [this]

theorem QR_permRowsR (π : Equiv.Perm (Fin m)) (X : Rect m n) (j : Fin m) :
    QR (permRowsR π X) j = QR X (π j) := by
  unfold QR
  simp_rw [freeInd_permRowsR]
  rfl

/-- The sum of `QR X j` over all rectangles does not depend on the row `j`. -/
theorem sum_QR_row (j j' : Fin m) : ∑ X : Rect m n, QR X j = ∑ X : Rect m n, QR X j' := by
  rw [← Equiv.sum_comp (permRowsR (Equiv.swap j j')) fun X : Rect m n ↦ QR X j]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [QR_permRowsR, Equiv.swap_apply_left]

/-- **The `4`-cycle bound**: averaged over the `m × n` Latin rectangles, `QR X j ≤ D³`. -/
theorem sum_rect_QR_le (hm : m ≤ n) (hn : 0 < n) (j : Fin m) :
    ∑ X : Rect m n, QR X j ≤ ((n - m : ℕ) : ℝ) ^ 3 * Erdos725.L m n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  have h1 : (m : ℝ) * ∑ X : Rect m n, QR X j = ∑ X : Rect m n, ∑ j', QR X j' := by
    rw [sum_comm]
    rw [show (∑ j' : Fin m, ∑ X : Rect m n, QR X j') = ∑ _j' : Fin m, ∑ X : Rect m n, QR X j from
      sum_congr rfl fun j' _ ↦ sum_QR_row j' j]
    simp
  have h2 : ∑ X : Rect m n, ∑ j', QR X j' ≤ ∑ _X : Rect m n, (m : ℝ) * ((n - m : ℕ) : ℝ) ^ 3 :=
    sum_le_sum fun X _ ↦ sum_QR_le X hm hn
  rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h2
  have h3 : (Nat.card (Rect m n) : ℝ) = Erdos725.L m n := rfl
  rw [h3] at h2
  refine le_of_mul_le_mul_left ?_ hm0
  rw [h1]
  linarith

end LatinAsymptotics
