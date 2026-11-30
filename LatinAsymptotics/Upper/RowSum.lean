import LatinAsymptotics.Upper.Assemble
import LatinAsymptotics.Upper.ExchQ
import LatinAsymptotics.Upper.ExchQ0

/-!
# The row rule, summed over the columns and over all Latin squares

Combines `row_cost_le_latin` with the exchangeability lemma (`sum_Qrow_le`, `sum_Q0row_le`) and a
bound `Σ_X I(X) ≤ C n² L_n` for the number of intercalates.
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- The main term of the row bound, `Φ_d(s) = 2 β + ln c_E`. -/
noncomputable def RowConst.Phi (s : ℝ) (d : ℕ) : ℝ := 2 * beta s d + Real.log (cE s d)

/-- The error term of the row bound, summed over the columns and averaged over the Latin
squares. -/
noncomputable def RowConst.errT (C s : ℝ) (d : ℕ) : ℝ :=
  1 / cE s d * (1 - s) * (s * kappa0 s d * ((d : ℝ) ^ 2 + 4 * C * d)
    + s ^ 2 * kappa s d * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2))

theorem sum_costAt_le_pointwise (X : Rect n n) (k : Fin n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ u, (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ n * Phi (1 - x) (n - k) + 1 / cE (1 - x) (n - k) * x
          * ((Q0row X k : ℝ) * (1 - x) * kappa0 (1 - x) (n - k)
            + (Qrow X k : ℝ) * (1 - x) ^ 2 * kappa (1 - x) (n - k)) := by
  refine (sum_le_sum fun u _ ↦ row_cost_le_latin X k u hx0 hx1).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
  unfold Q0row Qrow Phi
  push_cast
  ring

theorem sum_costAt_le (hn : 0 < n) (k : Fin n) {C : ℝ}
    (hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ X : Rect n n, ∑ u, (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ Erdos725.L n n * (n * Phi (1 - x) (n - k) + errT C (1 - x) (n - k)) := by
  have hL : (Erdos725.L n n : ℝ) = Fintype.card (Rect n n) := by
    rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
  have hs0 : (0 : ℝ) ≤ 1 - x := by linarith
  have hs1 : (1 : ℝ) - x ≤ 1 := by linarith
  have hd : 1 ≤ n - (k : ℕ) := by have := k.2; omega
  have hcE : 0 ≤ 1 / cE (1 - x) (n - k) := (one_div_pos.2 (cE_pos hs0 hs1 hd)).le
  have hk0 : 0 ≤ kappa0 (1 - x) (n - k) := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
  have hk : 0 ≤ kappa (1 - x) (n - k) := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
  have hQ := sum_Qrow_le k
  have hQ0 : ∑ X : Rect n n, (Q0row X k : ℝ)
      ≤ (((n - k : ℕ) : ℝ) ^ 2 + 4 * C * ((n - k : ℕ) : ℝ)) * Erdos725.L n n := by
    have h := sum_Q0row_le k
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hd0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ hn2
    nlinarith [mul_le_mul_of_nonneg_left hI (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd0)]
  refine (sum_le_sum fun X _ ↦ sum_costAt_le_pointwise X k hx0 hx1).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hL, ← mul_sum, sum_add_distrib,
    ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
  have hA := mul_le_mul_of_nonneg_right hQ0 (mul_nonneg hs0 hk0)
  have hB := mul_le_mul_of_nonneg_right hQ (mul_nonneg (sq_nonneg (1 - x)) hk)
  have := mul_le_mul_of_nonneg_left (add_le_add hA hB) (mul_nonneg hcE hx0)
  unfold errT
  rw [sub_sub_cancel]
  nlinarith [this]

theorem binE_continuous : ∀ (k : ℕ) (g : ℕ → ℝ), Continuous fun s : ℝ ↦ binE s k g
  | 0, _ => continuous_const
  | k + 1, g =>
    (continuous_id.mul (binE_continuous k fun j ↦ g (j + 1))).add
      ((continuous_const.sub continuous_id).mul (binE_continuous k g))

theorem RowConst.cE_continuous (d : ℕ) : Continuous fun s : ℝ ↦ cE s d := by
  unfold cE e1 e2
  have h1 := binE_continuous (d - 1) fun j ↦ 1 / (1 + (j : ℝ))
  have h2 := binE_continuous (d - 2) fun j ↦ 1 / (2 + (j : ℝ))
  fun_prop

/-- The bound `n Φ_d(s) + errT` is continuous on `[0, 1]`. -/
theorem RowConst.rowBound_continuousOn (N C : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (fun s : ℝ ↦ N * Phi s d + errT C s d) (Set.Icc 0 1) := by
  have hc := (cE_continuous d).continuousOn (s := Set.Icc (0 : ℝ) 1)
  have hne : ∀ s ∈ Set.Icc (0 : ℝ) 1, cE s d ≠ 0 := fun s hs ↦ (cE_pos hs.1 hs.2 hd).ne'
  have hb : Continuous fun s : ℝ ↦ beta s d := binE_continuous _ _
  have hk0 : Continuous fun s : ℝ ↦ kappa0 s d := binE_continuous _ _
  have hk : Continuous fun s : ℝ ↦ kappa s d := binE_continuous _ _
  have hlog : ContinuousOn (fun s : ℝ ↦ Real.log (cE s d)) (Set.Icc 0 1) := hc.log hne
  have hinv : ContinuousOn (fun s : ℝ ↦ 1 / cE s d) (Set.Icc 0 1) := continuousOn_const.div hc hne
  unfold Phi errT
  fun_prop

open intervalIntegral in
/-- The row rule on the time interval `[0, a]`, summed over the columns and the Latin squares. -/
theorem sum_integral_costAt_le (hn : 0 < n) (k : Fin n) {C : ℝ}
    (hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∑ X : Rect n n, ∑ u, ∫ x in (0 : ℝ)..a,
        (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ Erdos725.L n n
        * ∫ x in (0 : ℝ)..a, (n * Phi (1 - x) (n - k) + errT C (1 - x) (n - k)) := by
  have hd : 1 ≤ n - (k : ℕ) := by have := k.2; omega
  have hint : ∀ (X : Rect n n) (u : Fin n), IntervalIntegrable
      ((leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u) MeasureTheory.volume 0 a :=
    fun X u ↦ (Guess.costAt_continuous _ _ _).intervalIntegrable _ _
  have hin : ∀ X : Rect n n, Continuous fun x : ℝ ↦ ∑ u,
      (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x :=
    fun X ↦ continuous_finsetSum _ fun u _ ↦ Guess.costAt_continuous _ _ _
  have e : (∑ X : Rect n n, ∑ u, ∫ x in (0 : ℝ)..a,
        (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x)
      = ∫ x in (0 : ℝ)..a, ∑ X : Rect n n, ∑ u,
        (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x := by
    rw [integral_finsetSum fun X _ ↦ (hin X).intervalIntegrable _ _]
    exact sum_congr rfl fun X _ ↦ (integral_finsetSum fun u _ ↦ hint X u).symm
  rw [e, ← integral_const_mul]
  have hcont : ContinuousOn (fun x : ℝ ↦ (Erdos725.L n n : ℝ)
      * (n * Phi (1 - x) (n - k) + errT C (1 - x) (n - k))) (Set.Icc 0 a) := by
    refine continuousOn_const.mul ?_
    refine (rowBound_continuousOn (n : ℝ) C hd).comp
      (continuousOn_const.sub continuousOn_id) fun x hx ↦ ?_
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine integral_mono_on ha0 ?_ ?_ fun x hx ↦ sum_costAt_le hn k hI hx.1 (hx.2.trans ha1)
  · exact (continuous_finsetSum _ fun X _ ↦ hin X).intervalIntegrable _ _
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha0]
    exact hcont.integrableOn_compact isCompact_Icc

end LatinAsymptotics
