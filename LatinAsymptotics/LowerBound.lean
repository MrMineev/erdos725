import LatinAsymptotics.RowExtension
import LatinAsymptotics.Gurvits.ProductPolynomial
import LatinAsymptotics.ProductAsymptotics
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# Lower bound

`ln L_n ≥ n^2 (ln n - 2) + (3/2) n ln n - n` (Proposition "lower" of the paper).
-/

open Filter Asymptotics Finset

namespace LatinAsymptotics


/-- The lower bound for the number of perfect matchings of a `d`-regular bipartite graph that
the previous theorem gives. -/
noncomputable def rowBound (n d : ℕ) : ℝ := ∏ i : Fin n, ((d : ℝ) * gurvitsG (min (i.val + 1) d))

/-- Every `k × n` Latin rectangle has at least `rowBound n (n - k)` extensions by one row. -/
theorem card_ext_ge {n k : ℕ} (M : Rect k n) (hk : k < n) :
    rowBound n (n - k) ≤ (Nat.card (Ext M.1) : ℝ) := by
  rw [← permanent_avail]
  have hd : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  set d : ℝ := ((n - k : ℕ) : ℝ) with hd_def
  have hA : d⁻¹ • avail M.1 ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun s j ↦ ?_, fun s ↦ ?_, fun j ↦ ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul]
      apply mul_nonneg (inv_nonneg.2 hd.le)
      unfold avail; split_ifs <;> norm_num
    · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
      rw [avail_row_sum M.2 s]
      exact inv_mul_cancel₀ hd.ne'
    · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
      rw [avail_col_sum M.2 j]
      exact inv_mul_cancel₀ hd.ne'
  have hcol : ∀ j, (univ.filter fun i ↦ (d⁻¹ • avail M.1) i j ≠ 0).card ≤ n - k := by
    intro j
    rw [← avail_col_card M.2 j]
    apply card_le_card
    intro s
    simp only [mem_filter, mem_univ, true_and, Matrix.smul_apply, smul_eq_mul]
    intro h h0
    exact h (by rw [h0, mul_zero])
  have h := gurvits_permanent _ hA (n - k) hcol
  rw [Matrix.permanent_smul, Fintype.card_fin] at h
  unfold rowBound
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  calc d ^ n * ∏ i : Fin n, gurvitsG (min (i.val + 1) (n - k))
      ≤ d ^ n * (d⁻¹ ^ n * (avail M.1).permanent) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hd.le n)
    _ = (avail M.1).permanent := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd.ne', one_pow, one_mul]

/-- Adding one row to a `k × n` Latin rectangle. -/
theorem L_succ_ge (n k : ℕ) (hk : k < n) :
    (Erdos725.L k n : ℝ) * rowBound n (n - k) ≤ Erdos725.L (k + 1) n := by
  have key : ∀ M : Rect k n, rowBound n (n - k) ≤ (Nat.card (Ext M.1) : ℝ) :=
    fun M ↦ card_ext_ge M hk
  rw [L_succ_eq_sum, Nat.cast_sum]
  have hL : (Erdos725.L k n : ℝ) = ∑ _M : Rect k n, (1 : ℝ) := by
    unfold Erdos725.L
    rw [Nat.card_eq_fintype_card]
    simp
  rw [hL, sum_mul]
  apply sum_le_sum
  intro M _
  rw [one_mul]
  exact key M

theorem rowBound_pos (n d : ℕ) (hd : 0 < d) : 0 < rowBound n d := by
  unfold rowBound
  apply prod_pos
  intro i _
  have : (0 : ℝ) < d := by exact_mod_cast hd
  exact mul_pos this (gurvitsG_pos _)

theorem L_zero (n : ℕ) : Erdos725.L 0 n = 1 := by
  unfold Erdos725.L
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩, ⟨⟨fun i ↦ i.elim0, ?_, ?_⟩⟩⟩
  · intro i; exact i.elim0
  · intro j a; exact a.elim0

theorem L_ge_prod_aux (n m : ℕ) (hm : m ≤ n) :
    ∏ k ∈ range m, rowBound n (n - k) ≤ (Erdos725.L m n : ℝ) := by
  induction m with
  | zero => simp [L_zero]
  | succ m ih =>
    rw [prod_range_succ]
    have h1 := ih (by omega)
    have h2 := L_succ_ge n m (by omega)
    have h3 : 0 < rowBound n (n - m) := rowBound_pos n _ (by omega)
    calc _ ≤ (Erdos725.L m n : ℝ) * rowBound n (n - m) :=
          mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ _ := h2

theorem L_ge_prod (n : ℕ) : ∏ k ∈ range n, rowBound n (n - k) ≤ (Erdos725.L n n : ℝ) :=
  L_ge_prod_aux n n le_rfl

theorem rowBound_eq (n d : ℕ) (h : d ≤ n) :
    rowBound n d = (d : ℝ) ^ n * ((d.factorial : ℝ) / (d : ℝ) ^ d) * gurvitsG d ^ (n - d) := by
  unfold rowBound
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ (d : ℝ) * gurvitsG (min (i + 1) d)) n,
    prod_mul_distrib, prod_const, card_range, prod_gurvitsG_min d n h, prod_gurvitsG_range]
  ring

theorem log_rowBound_ge (n d : ℕ) (hd : 1 ≤ d) (h : d ≤ n) :
    ((n : ℝ) + 1 / 2) * Real.log d - n + n / (2 * (d : ℝ)) - 1 / 2 ≤ Real.log (rowBound n d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hg := gurvitsG_pos d
  rw [rowBound_eq n d h, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hfac.ne' (by positivity), Real.log_pow, Nat.cast_sub h]
  have hS := log_factorial_ge d hd
  have hG := log_gurvitsG_ge d hd
  have hnd : (0 : ℝ) ≤ (n : ℝ) - d := by
    have : (d : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h1 := mul_le_mul_of_nonneg_left hG hnd
  have e : ((n : ℝ) - d) * (-1 + 1 / (2 * (d : ℝ))) = -n + d + n / (2 * (d : ℝ)) - 1 / 2 := by
    field_simp
    ring
  rw [e] at h1
  linarith

/-- Asymptotics of the product. -/
theorem log_prod_rowBound (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (Real.log n - 2) + 3 / 2 * (n : ℝ) * Real.log n - n
      ≤ Real.log (∏ k ∈ range n, rowBound n (n - k)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_prod (fun k hk ↦ (rowBound_pos n _ (by have := mem_range.1 hk; omega)).ne')]
  set f : ℕ → ℝ := fun j ↦
    ((n : ℝ) + 1 / 2) * Real.log ((j : ℝ) + 1) - n + n / 2 * (1 / ((j : ℝ) + 1)) - 1 / 2 with hf
  have hterm : ∀ k ∈ range n, f (n - 1 - k) ≤ Real.log (rowBound n (n - k)) := by
    intro k hk
    have hk' := mem_range.1 hk
    have h := log_rowBound_ge n (n - k) (by omega) (by omega)
    have e : n - k = (n - 1 - k) + 1 := by omega
    rw [e] at h ⊢
    refine le_trans (le_of_eq ?_) h
    simp only [hf]
    push_cast
    field_simp
  refine le_trans ?_ (sum_le_sum hterm)
  rw [sum_range_reflect f n]
  simp only [hf, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, sum_log_succ]
  have hS := log_factorial_ge n hn
  have hH := log_le_sum_inv n hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h1 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)
  have h2 := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
  nlinarith [h1, h2, hL]

/-- The lower bound of the main statement. -/
theorem lower_bound (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (Real.log n - 2) + 3 / 2 * (n : ℝ) * Real.log n - n
      ≤ Real.log (Erdos725.L n n : ℝ) := by
  refine (log_prod_rowBound n hn).trans ?_
  apply Real.log_le_log _ (L_ge_prod n)
  apply prod_pos
  intro k hk
  exact rowBound_pos n _ (by have := mem_range.1 hk; omega)

end LatinAsymptotics
