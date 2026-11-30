import LatinAsymptotics.Upper.DenseSum
import LatinAsymptotics.Upper.E1

/-!
# Dense row bound: positivity of `Φ` and `Ψ`
-/

open Finset

namespace LatinAsymptotics

open RowConst

theorem RowConst.PhiD_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 2 ≤ d) {m : ℝ}
    (hm : (d : ℝ) ≤ m) : 0 < PhiD s d m := by
  have h1 := e1_eq s (show 1 ≤ d by omega)
  have h2 := e2_eq s hd
  have he1 : 0 < e1 s d := binE_pos hs0 hs1 _ _ fun j ↦ by positivity
  have he1' : e1 s d ≤ 1 := binE_le_const hs0 hs1 _ _ fun j ↦ by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have he2 : 0 ≤ e2 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have he2' : e2 s d ≤ 1 / 2 := binE_le_const hs0 hs1 _ _ fun j ↦ by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hε : 0 ≤ (1 - s) ^ d := pow_nonneg (sub_nonneg.2 hs1) d
  have key : PhiD s d m = 2 * e1 s d * (1 - e1 s d) + e1 s d * ((1 - s) ^ d + s * e1 s d)
      + s * (1 - e1 s d) * e2 s d + (1 - e1 s d) * (1 - 2 * e2 s d)
      + s * (m - d) * (e1 s d ^ 2 + (1 - e1 s d) * e2 s d) := by
    unfold PhiD
    linear_combination (-e1 s d) * h1 + (-(1 - e1 s d)) * h2
  have hpos : 0 < (1 - s) ^ d + s * e1 s d := by
    rcases hs0.eq_or_lt with h | h
    · rw [← h]; simp
    · have := mul_pos h he1
      linarith
  have t1 : 0 ≤ 2 * e1 s d * (1 - e1 s d) := by nlinarith
  have t2 : 0 < e1 s d * ((1 - s) ^ d + s * e1 s d) := mul_pos he1 hpos
  have t3 : 0 ≤ s * (1 - e1 s d) * e2 s d :=
    mul_nonneg (mul_nonneg hs0 (by linarith)) he2
  have t4 : 0 ≤ (1 - e1 s d) * (1 - 2 * e2 s d) := mul_nonneg (by linarith) (by linarith)
  have t5 : 0 ≤ s * (m - d) * (e1 s d ^ 2 + (1 - e1 s d) * e2 s d) :=
    mul_nonneg (mul_nonneg hs0 (by linarith))
      (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) he2))
  linarith

theorem RowConst.PsiD_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d n : ℕ} (hd : 3 ≤ d)
    (hdn : d ≤ n) : 0 < PsiD s d n := by
  have hm : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have h1 := PhiD_pos hs0 hs1 (show 2 ≤ d by omega) hm
  have h2 := a0D_nonneg hs0 hs1 (show 2 ≤ d by omega) hm
  have h3 := aD_nonneg hs0 hs1 hd hm
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold PsiD
  have t1 := mul_nonneg hd1 h2
  have t2 : 0 ≤ ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / n * aD s d n := by positivity
  linarith

variable {n : ℕ}

/-- **Steps A–E of Proposition "dense"**, summed over the columns and all Latin squares. -/
theorem sum_dense_le' (k : Fin n) (hd : 4 ≤ n - (k : ℕ)) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ X : Rect n n, ∑ u, (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ Erdos725.L n n * (n * (2 * beta (1 - x) (n - k) - beta (1 - x) n
          + Real.log (PsiD (1 - x) (n - k) n))) :=
  sum_dense_le k hd hx0 hx1
    (PsiD_pos (by linarith) (by linarith) (by omega) (Nat.sub_le n k))

end LatinAsymptotics
