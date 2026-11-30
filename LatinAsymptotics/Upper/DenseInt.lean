import LatinAsymptotics.Upper.DenseG
import LatinAsymptotics.Upper.Beta
import LatinAsymptotics.ProductAsymptotics

/-!
# Dense row bound: the integrals of `β` and Stirling's upper bound
-/

open Finset intervalIntegral

namespace LatinAsymptotics

/-- `∫_0^1 E g(B_k) ds` is the average of `g` over `{0, …, k}`. -/
theorem integral_binE (k : ℕ) (g : ℕ → ℝ) :
    ∫ s in (0 : ℝ)..1, binE s k g = (∑ j ∈ range (k + 1), g j) / (k + 1) := by
  have e : ∀ s ∈ Set.uIcc (0 : ℝ) 1, binE s k g
      = ∑ U ∈ (univ : Finset (Fin k)).powerset,
          s ^ U.card * (1 - s) ^ (k - U.card) * g U.card := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h := Eb_card hs.1 hs.2 (subset_refl (univ : Finset (Fin k))) g
    simp only [card_univ, Fintype.card_fin] at h
    rw [← h]
    unfold Eb
    refine sum_congr rfl fun U _ ↦ ?_
    simp
  rw [integral_congr e,
    integral_finsetSum (fun U _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e2 : ∀ U ∈ (univ : Finset (Fin k)).powerset,
      ∫ s in (0 : ℝ)..1, s ^ U.card * (1 - s) ^ (k - U.card) * g U.card
        = (fun j : ℕ ↦ (j.factorial * (k - j).factorial : ℝ) / (k + 1).factorial * g j)
            U.card := by
    intro U _
    have hle : U.card ≤ k := by simpa using card_le_univ U
    rw [integral_mul_const, integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hle]
  rw [sum_congr rfl e2]
  have hp := sum_powerset_apply_card (α := ℝ)
    (f := fun j : ℕ ↦ (j.factorial * (k - j).factorial : ℝ) / (k + 1).factorial * g j)
    (x := (univ : Finset (Fin k)))
  rw [hp, sum_div]
  simp only [card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
  have hc := Nat.choose_mul_factorial_mul_factorial hj'
  have hc' : ((k.choose j : ℝ) * j.factorial * (k - j).factorial) = k.factorial := by
    exact_mod_cast hc
  simp only [nsmul_eq_mul]
  rw [Nat.factorial_succ]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [← hc']
  have h1 : ((k.choose j : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj').ne'
  have h2 : (j.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((k - j).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `∫_0^1 β(s) ds = ln d! / d`. -/
theorem RowConst.integral_beta {d : ℕ} (hd : 1 ≤ d) :
    ∫ s in (0 : ℝ)..1, beta s d = Real.log d.factorial / d := by
  unfold beta
  rw [integral_binE]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have := sum_log_succ (m + 1)
  rw [← this]
  push_cast
  congr 1
  exact sum_congr rfl fun j _ ↦ by rw [add_comm]

/-- Stirling's upper bound `ln d! ≤ d ln d - d + (1/2) ln d + 1`. -/
theorem log_factorial_le (d : ℕ) (hd : 1 ≤ d) :
    Real.log d.factorial ≤ (d : ℝ) * Real.log d - d + 1 / 2 * Real.log d + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at h
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at h
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : Real.log (Real.exp 1 / √2) = 1 - 1 / 2 * Real.log 2 := by
    rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
      Real.log_sqrt (by norm_num)]
    ring
  have h2 : Real.log (2 * ((m + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_mul (by norm_num) hm.ne'
  rw [h1, h2, Real.log_div hm.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

end LatinAsymptotics

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- The integrand of the dense row bound. -/
noncomputable def RowConst.denseF (d n : ℕ) (s : ℝ) : ℝ :=
  n * (2 * beta s d - beta s n + Real.log (PsiD s d n))

theorem RowConst.denseF_continuousOn {d n : ℕ} (hd : 3 ≤ d) (hdn : d ≤ n) :
    ContinuousOn (denseF d n) (Set.Icc 0 1) := by
  have h1 : Continuous fun s : ℝ ↦ beta s d := binE_continuous _ _
  have h2 : Continuous fun s : ℝ ↦ beta s n := binE_continuous _ _
  unfold denseF
  exact continuousOn_const.mul
    (((continuous_const.mul h1).sub h2).continuousOn.add (log_PsiD_continuousOn hd hdn))

/-- The integrated dense row bound for the constants:
`∫_0^1 n(2β_d - β_n + ln Ψ) ≤ n(ln d - 1) + ln d - (1/2) ln n + 137 n/d`. -/
theorem RowConst.integral_denseF_le {d n : ℕ} (hd : 4 ≤ d) (hdn : d ≤ n) :
    ∫ s in (0 : ℝ)..1, denseF d n s
      ≤ n * (Real.log d - 1) + Real.log d - 1 / 2 * Real.log n + 137 * ((n : ℝ) / d) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd0 (by exact_mod_cast hdn)
  have h1 : Continuous fun s : ℝ ↦ beta s d := binE_continuous _ _
  have h2 : Continuous fun s : ℝ ↦ beta s n := binE_continuous _ _
  have h3 : IntervalIntegrable (fun s : ℝ ↦ Real.log (PsiD s d n)) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (log_PsiD_continuousOn (by omega) hdn).integrableOn_compact isCompact_Icc
  unfold denseF
  have i1 : IntervalIntegrable (fun s : ℝ ↦ 2 * beta s d) MeasureTheory.volume 0 1 :=
    (continuous_const.mul h1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s : ℝ ↦ beta s n) MeasureTheory.volume 0 1 :=
    h2.intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun s : ℝ ↦ 2 * beta s d - beta s n) MeasureTheory.volume 0 1 :=
    i1.sub i2
  rw [integral_const_mul, integral_add i3 h3, integral_sub i1 i2,
    integral_const_mul, integral_beta (by omega), integral_beta (by omega)]
  have hΨ := integral_log_PsiD_le hd hdn
  have hu := log_factorial_le d (by omega)
  have hl := log_factorial_ge n (by omega)
  rw [Real.log_div hn0.ne' hd0.ne'] at hΨ
  have hu' : Real.log d.factorial / d ≤ Real.log d - 1 + 1 / 2 * Real.log d / d + 1 / d := by
    rw [div_le_iff₀ hd0]
    have : (Real.log d - 1 + 1 / 2 * Real.log d / d + 1 / d) * d
        = d * Real.log d - d + 1 / 2 * Real.log d + 1 := by field_simp
    linarith
  have hl' : Real.log n - 1 + 1 / 2 * Real.log n / n ≤ Real.log n.factorial / n := by
    rw [le_div_iff₀ hn0]
    have : (Real.log n - 1 + 1 / 2 * Real.log n / n) * n
        = n * Real.log n - n + 1 / 2 * Real.log n := by field_simp
    linarith
  have key : 2 * (Real.log d.factorial / d) - Real.log n.factorial / n
      + ∫ s in (0 : ℝ)..1, Real.log (PsiD s d n)
      ≤ Real.log d - 1 + Real.log d / n - 1 / 2 * Real.log n / n + 137 / d := by
    have e : (1 / (d : ℝ) - 1 / n) * Real.log d = Real.log d / d - Real.log d / n := by ring
    have e2 : 1 / 2 * Real.log d / d = Real.log d / d / 2 := by ring
    have e3 : (137 : ℝ) / d = 135 / d + 2 * (1 / d) := by ring
    linarith
  calc (n : ℝ) * (2 * (Real.log d.factorial / d) - Real.log n.factorial / n
        + ∫ s in (0 : ℝ)..1, Real.log (PsiD s d n))
      ≤ n * (Real.log d - 1 + Real.log d / n - 1 / 2 * Real.log n / n + 137 / d) :=
        mul_le_mul_of_nonneg_left key hn0.le
    _ = _ := by field_simp

/-- The row rule on the whole time interval `[0, 1]`, summed over the columns and the Latin
squares, for a dense row (`d = n - k ≥ 4`). -/
theorem sum_integral_dense_le (k : Fin n) (hd : 4 ≤ n - (k : ℕ)) :
    ∑ X : Rect n n, ∑ u, ∫ x in (0 : ℝ)..1,
        (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x
      ≤ Erdos725.L n n
        * (n * (Real.log ((n - k : ℕ) : ℝ) - 1) + Real.log ((n - k : ℕ) : ℝ)
          - 1 / 2 * Real.log n + 137 * ((n : ℝ) / ((n - k : ℕ) : ℝ))) := by
  have hdn : n - (k : ℕ) ≤ n := Nat.sub_le _ _
  have hint : ∀ (X : Rect n n) (u : Fin n), IntervalIntegrable
      ((leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u) MeasureTheory.volume 0 1 :=
    fun X u ↦ (Guess.costAt_continuous _ _ _).intervalIntegrable _ _
  have hin : ∀ X : Rect n n, Continuous fun x : ℝ ↦ ∑ u,
      (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x :=
    fun X ↦ continuous_finsetSum _ fun u _ ↦ Guess.costAt_continuous _ _ _
  have e : (∑ X : Rect n n, ∑ u, ∫ x in (0 : ℝ)..1,
        (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x)
      = ∫ x in (0 : ℝ)..1, ∑ X : Rect n n, ∑ u,
        (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x := by
    rw [integral_finsetSum fun X _ ↦ (hin X).intervalIntegrable _ _]
    exact sum_congr rfl fun X _ ↦ (integral_finsetSum fun u _ ↦ hint X u).symm
  have hcont : ContinuousOn (fun x : ℝ ↦ denseF (n - k) n (1 - x)) (Set.Icc 0 1) :=
    (denseF_continuousOn (by omega) hdn).comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmono : (∫ x in (0 : ℝ)..1, ∑ X : Rect n n, ∑ u,
        (leftover (trunc X k k.2.le).1).rowGuess.costAt (X.1 k) u x)
      ≤ ∫ x in (0 : ℝ)..1, (Erdos725.L n n : ℝ) * denseF (n - k) n (1 - x) := by
    refine integral_mono_on zero_le_one ?_ ?_ fun x hx ↦ sum_dense_le' k hd hx.1 hx.2
    · exact (continuous_finsetSum _ fun X _ ↦ hin X).intervalIntegrable _ _
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact (continuousOn_const.mul hcont).integrableOn_compact isCompact_Icc
  rw [e]
  refine hmono.trans ?_
  rw [integral_const_mul, integral_comp_sub_left (denseF (n - k) n) 1]
  simp only [sub_self, sub_zero]
  exact mul_le_mul_of_nonneg_left (integral_denseF_le hd hdn) (Nat.cast_nonneg _)

end LatinAsymptotics
