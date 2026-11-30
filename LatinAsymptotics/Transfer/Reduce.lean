import LatinAsymptotics.Transfer.TransferThm
import LatinAsymptotics.Upper.Middle

/-!
# Reduction of `PointwiseMiddle` to a statement about the tree of words

`TreeLimit` is a statement about the cost `treeCost` of the cavity rule on the tree of words
over `Fin d` with independent answers; no Latin square occurs in it. `pointwiseMiddle_of_treeLimit`
derives `PointwiseMiddle` from it and the theorem of Kwan, Sah and Sawhney, by the transfer
theorem. `TreeLimit` is **not** proved in this project.
-/

open Finset MeasureTheory

namespace LatinAsymptotics

/-- The cost of the cavity rule on the tree of words (binomial to Poisson and the tree limit).
Proved as `treeLimit_of_poissonLimit poissonLimit` (`Tree/PoLimit.lean`, `Tree/PoFinal.lean`). -/
def TreeLimit : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ θ Λ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.log 2 * (θ ^ 2 / (1 - θ)) ≤ δ ∧
    4 ≤ Λ ∧ 16 / Λ ≤ δ ∧ ∃ c : ℝ → ℝ, IntervalIntegrable c volume θ Λ ∧
      (∫ l in θ..Λ, c l) ≤ Λ * Real.log Λ - Λ + 1 / 2 + δ / 2 ∧
      ∃ (N r m : ℕ) (ε : ℝ), r + 2 ≤ 2 * N ∧ 0 < m ∧ 0 < ε ∧ ε ≤ 1 ∧ ∃ d₀ : ℕ,
        ∀ (d : ℕ) (hd : 0 < d), d₀ ≤ d → ∀ s : ℝ, θ / d ≤ s → s ≤ Λ / d →
          treeCost (⟨0, hd⟩ : Fin d) N r m ε s + tailBound d m s
            ≤ c ((d : ℝ) * s) + δ / (4 * Λ)

theorem pointwiseMiddle_of_treeLimit (hT : TreeLimit) :
    PointwiseMiddle := by
  intro δ hδ
  obtain ⟨θ, Λ, hθ0, hθ1, hθδ, hΛ, hΛδ, c, hc, hcint, N, r, m, ε, hr, hm, hε0, hε1, d₀, htree⟩ :=
    hT δ hδ
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  obtain ⟨M, M₁, hM0, hM10, hM⟩ := transfer hr hm hε0 hε1 Λ
  set q : ℝ := δ / (16 * Λ * (M + 1)) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨d₂, hd₂⟩ := one_add_log_pow_le 2
    (show (0 : ℝ) < δ / (8 * Λ * (496 * (M₁ + 1))) by positivity)
  obtain ⟨d₁', hd₁'⟩ := exists_nat_ge (max Λ (1 / q))
  obtain ⟨d₁, hd₁, hd₁₂⟩ : ∃ d₁ : ℕ, max Λ (1 / q) ≤ d₁ ∧ d₂ ≤ d₁ :=
    ⟨max d₁' d₂, hd₁'.trans (by exact_mod_cast le_max_left d₁' d₂), le_max_right _ _⟩
  refine ⟨θ, Λ, hθ0, hθ1, hθδ, hΛ, hΛδ, c, hc, hcint, max d₀ d₁, q, hq0, fun n ↦ ?_⟩
  refine ⟨fun k M ↦ (leftover M.1).cavGuess r m ε hε0.le hε1, ?_, ?_⟩
  · intro k M σ u R hu
    refine BGraph.cavGuess_pos _ r m hε0 hε1 ?_
    simp only [BGraph.avail, BGraph.nbrC, mem_filter, mem_univ, true_and]
    exact ⟨fun i ↦ (σ.2.2 i u).symm, fun c hc h ↦ hu (by rw [← σ.2.1 h]; exact hc)⟩
  · intro k hk1 hk2 x hx1 hx2
    set D : ℝ := ((n - k : ℕ) : ℝ) with hD
    have hdpos : 0 < n - (k : ℕ) := Nat.sub_pos_of_lt k.2
    have hD0 : 0 < D := by rw [hD]; exact_mod_cast hdpos
    have hn0 : (0 : ℝ) < n := by
      have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.2
      exact_mod_cast this
    have hDd₁ : (d₁ : ℝ) ≤ D := by
      rw [hD]; exact_mod_cast (le_max_right d₀ d₁).trans hk1
    have hDΛ : Λ ≤ D := (le_max_left _ _).trans (hd₁.trans hDd₁)
    have hDq : 1 / q ≤ D := (le_max_right _ _).trans (hd₁.trans hDd₁)
    have hx0 : 0 ≤ x := by
      have : Λ / D ≤ 1 := (div_le_one hD0).2 hDΛ
      linarith
    have hx1' : x ≤ 1 := by
      have : 0 ≤ θ / D := by positivity
      linarith
    have hs1 : θ / D ≤ 1 - x := by linarith
    have hs2 : 1 - x ≤ Λ / D := by linarith
    have hsΛ : (1 - x) * D ≤ Λ := by rwa [le_div_iff₀ hD0] at hs2
    have hnd₂ : d₂ ≤ n := (hd₁₂.trans ((le_max_right d₀ d₁).trans hk1)).trans (Nat.sub_le _ _)
    have hC0 : (0 : ℝ) ≤ 496 * (1 + Real.log n) ^ 2 := by positivity
    have hI : ∑ X : Rect n n, (intercalates X.1 : ℝ)
        ≤ 496 * (1 + Real.log n) ^ 2 * (n : ℝ) ^ 2 * Erdos725.L n n :=
      (intercalate_log_bound n).trans (le_of_eq (by ring))
    have hM1C : M₁ * (496 * (1 + Real.log n) ^ 2) ≤ n * (δ / (8 * Λ)) := by
      have h := (hd₂ n hnd₂).2
      have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 496 * M₁ by positivity)
      have e : δ / (8 * Λ * (496 * (M₁ + 1))) = δ / (8 * Λ) / (496 * (M₁ + 1)) := by
        rw [div_div]
      have h2 : 496 * M₁ * (δ / (8 * Λ) / (496 * (M₁ + 1))) ≤ δ / (8 * Λ) := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : 0 ≤ δ / (8 * Λ) := by positivity
        nlinarith
      rw [e] at h'
      have h3 := mul_le_mul_of_nonneg_right h2 hn0.le
      linarith only [h', h3]
    have h1 := hM n _ hC0 hI k x hx0 hx1' hsΛ
    have h2 := htree (n - k) hdpos ((le_max_left d₀ d₁).trans hk1) (1 - x) hs1 hs2
    have e : (rowZero k : Fin (n - k)) = ⟨0, hdpos⟩ := rfl
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have e2 : D - D * x = D * (1 - x) := by ring
    rw [e2]
    have h3 : M * (D + n / D) ≤ n * (δ / (8 * Λ)) := by
      have hMq : M * q ≤ δ / (16 * Λ) := by
        rw [hq, show δ / (16 * Λ * (M + 1)) = δ / (16 * Λ) / (M + 1) by rw [div_div],
          mul_div_assoc']
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ δ / (16 * Λ) := by positivity
        nlinarith
      have a1 : M * D ≤ n * (M * q) := by
        have := mul_le_mul_of_nonneg_left hk2 hM0
        linarith only [this]
      have a2 : 1 / D ≤ q := by
        rw [div_le_iff₀ hD0]
        have := (div_le_iff₀ hq0).1 hDq
        linarith only [this]
      have a3 : M * (n / D) ≤ n * (M * q) := by
        have : M * (n / D) = n * (M * (1 / D)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a2 hM0) hn0.le
      have a4 : (n : ℝ) * (M * q) ≤ n * (δ / (16 * Λ)) := mul_le_mul_of_nonneg_left hMq hn0.le
      have e3 : (n : ℝ) * (δ / (8 * Λ)) = n * (δ / (16 * Λ)) + n * (δ / (16 * Λ)) := by
        field_simp; ring
      rw [mul_add, e3]
      linarith only [a1, a3, a4]
    have h4 : (n : ℝ) * (treeCost (⟨0, hdpos⟩ : Fin (n - k)) N r m ε (1 - x)
        + tailBound (n - k) m (1 - x)) ≤ n * (c (D * (1 - x)) + δ / (4 * Λ)) :=
      mul_le_mul_of_nonneg_left h2 hn0.le
    have e4 : δ / (2 * Λ) = δ / (4 * Λ) + δ / (4 * Λ) := by field_simp; ring
    have e5 : (n : ℝ) * (δ / (4 * Λ)) = n * (δ / (8 * Λ)) + n * (δ / (8 * Λ)) := by
      field_simp; ring
    rw [e4]
    linarith only [h3, h4, hM1C, e5]

/-- The main statement from `TreeLimit`. -/
theorem mainStatement_of_treeLimit (hT : TreeLimit) : MainStatement :=
  mainStatement_of_pointwiseMiddle (pointwiseMiddle_of_treeLimit hT)

end LatinAsymptotics
