import LatinAsymptotics.RowExtension

/-!
# Entropy set-up (Section 3 of the paper), in counting form

For a uniformly random Latin rectangle `X`, the chain rule and Gibbs' inequality give
`ln L ≤ E Σ_i -ln q_i(σ_i | σ_1, …, σ_{i-1})` for every family of conditional sub-probability
mass functions `q_i`. Here this is proved directly, without a general notion of entropy.
-/

open Finset

namespace LatinAsymptotics

/-- Gibbs' inequality for the uniform distribution on a finite type. -/
theorem gibbs_uniform {α : Type*} [Fintype α] [Nonempty α] (Q : α → ℝ) (hpos : ∀ x, 0 < Q x)
    (hsum : ∑ x, Q x ≤ 1) :
    Real.log (Fintype.card α) ≤ (∑ x, -Real.log (Q x)) / Fintype.card α := by
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hN]
  have h : ∀ x, Real.log (Fintype.card α) + Real.log (Q x) ≤ Fintype.card α * Q x - 1 := by
    intro x
    rw [← Real.log_mul hN.ne' (hpos x).ne']
    exact Real.log_le_sub_one_of_pos (mul_pos hN (hpos x))
  have h2 := sum_le_sum fun x (_ : x ∈ univ) ↦ h x
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← mul_sum] at h2
  rw [sum_neg_distrib]
  have h3 : (Fintype.card α : ℝ) * ∑ x, Q x ≤ Fintype.card α := by
    simpa using mul_le_mul_of_nonneg_left hsum hN.le
  linarith

variable {n : ℕ}

noncomputable instance {k : ℕ} (M : Fin k → Fin n → Fin n) : Fintype (Ext M) := Fintype.ofFinite _

/-- A rule that guesses each row given the previous rows: a family of positive conditional
sub-probability mass functions. -/
structure RowRule (n : ℕ) where
  /-- `q k M r`: probability assigned to the row `r` after the `k` rows `M`. -/
  q : ∀ k, Rect k n → (Fin n → Fin n) → ℝ
  pos : ∀ k (M : Rect k n) (r : Ext M.1), 0 < q k M r.1
  sum_le : ∀ k (M : Rect k n), ∑ r : Ext M.1, q k M r.1 ≤ 1

/-- The probability that the rule assigns to a rectangle. -/
noncomputable def RowRule.weight (R : RowRule n) : ∀ k, Rect k n → ℝ
  | 0, _ => 1
  | k + 1, X => R.weight k (rectSuccEquiv X).1 * R.q k (rectSuccEquiv X).1 (rectSuccEquiv X).2.1

/-- The cost `Σ_i -ln q_i(σ_i | σ_{<i})` of a rectangle. -/
noncomputable def RowRule.cost (R : RowRule n) : ∀ k, Rect k n → ℝ
  | 0, _ => 0
  | k + 1, X =>
    R.cost k (rectSuccEquiv X).1 - Real.log (R.q k (rectSuccEquiv X).1 (rectSuccEquiv X).2.1)

theorem RowRule.weight_pos (R : RowRule n) : ∀ k (X : Rect k n), 0 < R.weight k X
  | 0, _ => one_pos
  | k + 1, _ => mul_pos (R.weight_pos k _) (R.pos k _ _)

theorem RowRule.log_weight (R : RowRule n) : ∀ k (X : Rect k n),
    Real.log (R.weight k X) = -R.cost k X
  | 0, _ => by simp [RowRule.weight, RowRule.cost]
  | k + 1, _ => by
    rw [RowRule.weight, RowRule.cost, Real.log_mul (R.weight_pos k _).ne' (R.pos k _ _).ne',
      R.log_weight k]
    ring

theorem RowRule.sum_weight_le (R : RowRule n) : ∀ k, ∑ X : Rect k n, R.weight k X ≤ 1
  | 0 => by
    have : Subsingleton (Rect 0 n) := ⟨fun a b ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
    have hcard : (univ : Finset (Rect 0 n)).card ≤ 1 := Finset.card_le_one_of_subsingleton _
    simp only [RowRule.weight, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  | k + 1 => by
    rw [Fintype.sum_equiv rectSuccEquiv (fun X ↦ R.weight (k + 1) X)
      (fun p ↦ R.weight k p.1 * R.q k p.1 p.2.1) (fun X ↦ rfl), Fintype.sum_sigma]
    refine le_trans (sum_le_sum fun M _ ↦ ?_) (R.sum_weight_le k)
    show ∑ y : Ext M.1, R.weight k M * R.q k M y.1 ≤ R.weight k M
    rw [← mul_sum]
    exact mul_le_of_le_one_right (R.weight_pos k M).le (R.sum_le k M)

/-- Chain rule and Gibbs' inequality: `ln L(k, n) ≤ E cost`. -/
theorem RowRule.log_L_le (R : RowRule n) (k : ℕ) :
    Real.log (Erdos725.L k n) ≤ (∑ X : Rect k n, R.cost k X) / Erdos725.L k n := by
  have hL : Erdos725.L k n = Fintype.card (Rect k n) := Nat.card_eq_fintype_card
  rw [hL]
  rcases isEmpty_or_nonempty (Rect k n) with h | h
  · simp
  · have := gibbs_uniform (R.weight k) (R.weight_pos k) (R.sum_weight_le k)
    simpa [R.log_weight] using this

end LatinAsymptotics
