import LatinAsymptotics.Tree.PoCompare
import LatinAsymptotics.Transfer.Reduce

/-!
# Reduction of the tree limit to the Poisson tree
-/

open MeasureTheory

namespace LatinAsymptotics

/-- The statement on the Poisson tree: for a suitable radius `r`,
truncation `m` and smoothing `ε`, the integral of the cost of the cavity rule over
`[θ, Λ]`, plus the tail, is at most `Λ ln Λ - Λ + 1/2 + δ/2`. Proved as `poissonLimit` in
`Tree/PoFinal.lean`. -/
def PoissonLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ θ Λ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.log 2 * (θ ^ 2 / (1 - θ)) ≤ δ ∧
    4 ≤ Λ ∧ 16 / Λ ≤ δ ∧ ∃ (r m : ℕ) (ε : ℝ), 0 < m ∧ 0 < ε ∧ ε ≤ 1 ∧
      IntervalIntegrable (costP r m ε) volume θ Λ ∧
      (∫ l in θ..Λ, costP r m ε l) + (Λ - θ) * ((Λ + (Λ + 1) ^ 2) / m)
        ≤ Λ * Real.log Λ - Λ + 1 / 2 + δ / 2

theorem poErr_eq (Λ s : ℝ) : ∀ j, poErr Λ s j = s * poErr Λ 1 j
  | 0 => by simp [poErr]
  | j + 1 => by
    show (1 + Λ) * poErr Λ s j + (2 * Λ + 12) * s
      = s * ((1 + Λ) * poErr Λ 1 j + (2 * Λ + 12) * 1)
    rw [poErr_eq Λ s j]; ring

theorem tailBound_le {d m : ℕ} {s Λ : ℝ} (hs0 : 0 ≤ s) (hΛ : d * s ≤ Λ) :
    tailBound d m s ≤ (Λ + (Λ + 1) ^ 2) / m := by
  have h0 : 0 ≤ ((d - 1 : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0
  have h1 : ((d - 1 : ℕ) : ℝ) * s ≤ Λ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) hs0).trans hΛ
  unfold tailBound
  rw [one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have a : ((d - 1 : ℕ) : ℝ) * s * (1 - s) ≤ Λ := by
    have : ((d - 1 : ℕ) : ℝ) * s * (1 - s) ≤ ((d - 1 : ℕ) : ℝ) * s * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    linarith
  have b : (((d - 1 : ℕ) : ℝ) * s + 1) ^ 2 ≤ (Λ + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith

theorem treeLimit_of_poissonLimit (hP : PoissonLimit) : TreeLimit := by
  intro δ hδ
  obtain ⟨θ, Λ, hθ0, hθ1, hθδ, hΛ, hΛδ, r, m, ε, hm, hε0, hε1, hint, hbound⟩ := hP δ hδ
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  set T : ℝ := (Λ + (Λ + 1) ^ 2) / m with hT
  set B : ℝ := Real.log (m / ε) with hB
  set A : ℝ := poErr Λ 1 (r + 1) with hA
  have hA0 : 0 ≤ A := poErr_nonneg hΛ0.le zero_le_one _
  have hB0 : 0 ≤ B := Real.log_nonneg ((one_le_div hε0).2
    (hε1.trans (by exact_mod_cast hm)))
  obtain ⟨d₀, hd₀⟩ := exists_nat_ge (max (max 2 Λ) (4 * Λ ^ 2 * A * B / δ))
  refine ⟨θ, Λ, hθ0, hθ1, hθδ, hΛ, hΛδ, fun l ↦ costP r m ε l + T, ?_, ?_, r + 1, r, m, ε,
    by omega, hm, hε0, hε1, d₀, ?_⟩
  · exact hint.add intervalIntegrable_const
  · rw [intervalIntegral.integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    exact hbound
  · intro d hd hdd s hs1 hs2
    have hdR : (d₀ : ℝ) ≤ d := Nat.cast_le.2 hdd
    have hd2 : (2 : ℝ) ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans (hd₀.trans hdR)
    have hdΛ : Λ ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans (hd₀.trans hdR)
    have hdA : 4 * Λ ^ 2 * A * B / δ ≤ d := (le_max_right _ _).trans (hd₀.trans hdR)
    have hd0 : (0 : ℝ) < d := by linarith
    have hs0 : 0 ≤ s := (div_pos hθ0 hd0).le.trans hs1
    have hs1' : s ≤ 1 := hs2.trans ((div_le_one hd0).2 hdΛ)
    have hds : (d : ℝ) * s ≤ Λ := by
      rw [le_div_iff₀ hd0] at hs2; linarith
    have h1 := treeCost_poisson (⟨0, hd⟩ : Fin d) (N := r + 1) (r := r) (by omega) m hε0 hε1
      hs0 hs1' (by exact_mod_cast hd2) hds
    have h2 := tailBound_le (m := m) hs0 hds
    rw [poErr_eq] at h1
    have h3 : s * A * B ≤ δ / (4 * Λ) := by
      have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
      have e1 : s * A * B ≤ Λ / d * (A * B) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hs2 hAB
      have e2 : Λ / d * (A * B) ≤ δ / (4 * Λ) := by
        rw [div_le_iff₀ hδ] at hdA
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hd0 (by positivity)]
        nlinarith
      linarith
    have := (abs_le.1 h1).2
    show _ ≤ costP r m ε (d * s) + T + δ / (4 * Λ)
    linarith

/-- The asymptotic formula, from Kwan–Sah–Sawhney and the statement on the Poisson tree. -/
theorem mainStatement_of_poissonLimit (hP : PoissonLimit) :
    MainStatement :=
  mainStatement_of_treeLimit (treeLimit_of_poissonLimit hP)

end LatinAsymptotics
