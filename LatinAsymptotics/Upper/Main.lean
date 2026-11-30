import LatinAsymptotics.Upper.Final
import LatinAsymptotics.Intercalates
import LatinAsymptotics.Inter.Bound

/-!
# The main statement, reduced to the cost of the middle rule

`MiddleBound` is the statement of Sections 9 and 10 of the paper (transfer to the tree and the
tree argument): for every `δ > 0` there are `θ`, `Λ` and, for every `n`, guessing rules whose
cost on the time interval `θ/d ≤ s < Λ/d` of a row with `d₀ ≤ d ≤ η n` is at most
`(n/d)(Λ ln Λ - Λ + 1/2 + δ)`. It is **not** proved in this project.

`mainStatement_of_middleBound`: `MiddleBound` implies the main statement. The intercalates are
controlled by `intercalate_log_bound` (`Inter/Bound.lean`); no hypothesis is used.
-/

open Finset Filter

namespace LatinAsymptotics

/-- The cost of the middle rule (Sections 9 and 10 of the paper). Proved through `PointwiseMiddle`, `TreeLimit` and `PoissonLimit` (`Tree/PoFinal.lean`). -/
def MiddleBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ θ Λ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.log 2 * (θ ^ 2 / (1 - θ)) ≤ δ ∧
    4 ≤ Λ ∧ 16 / Λ ≤ δ ∧ ∃ (d₀ : ℕ) (η : ℝ), 0 < η ∧
      ∀ n : ℕ, ∃ mid : ∀ k, Rect k n → Guess (Fin n) (Fin n),
        (∀ k (M : Rect k n) (σ : Ext M.1), ∀ u R, u ∉ R → 0 < (mid k M).ρ u R σ.1 (σ.1 u)) ∧
        ∀ k : Fin n, d₀ ≤ n - (k : ℕ) → ((n - k : ℕ) : ℝ) ≤ η * n →
          midCost mid (fun k ↦ 1 - Λ / ((n - k : ℕ) : ℝ)) (fun k ↦ 1 - θ / ((n - k : ℕ) : ℝ)) k
            ≤ (n : ℝ) / ((n - k : ℕ) : ℝ) * (Λ * Real.log Λ - Λ + 1 / 2 + δ)

theorem upperBound_of_middleBound (hM : MiddleBound) : UpperBound := by
  intro ε hε
  set K : ℝ := 9 with hK
  have hK0 : 0 < K := by rw [hK]; norm_num
  obtain ⟨θ, Λ, hθ0, hθ1, hθδ, hΛ, hΛδ, d₀, η₀, hη₀, hmidAll⟩ := hM (ε / 12) (by positivity)
  set η : ℝ := min η₀ (ε / (4 * K)) with hηdef
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hηK : η * K ≤ ε / 4 := by
    have : η ≤ ε / (4 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set d₁ : ℕ := max d₀ ⌈Λ⌉₊ + 4 with hd₁
  have hd₁4 : 4 ≤ d₁ := by omega
  have hd₁Λ : Λ ≤ d₁ := by
    have h1 : Λ ≤ (⌈Λ⌉₊ : ℝ) := Nat.le_ceil Λ
    have h2 : (⌈Λ⌉₊ : ℝ) ≤ (d₁ : ℝ) := by
      exact_mod_cast (le_max_right d₀ ⌈Λ⌉₊).trans (Nat.le_add_right _ 4)
    exact h1.trans h2
  have hd₁d₀ : d₀ ≤ d₁ := (le_max_left d₀ ⌈Λ⌉₊).trans (Nat.le_add_right _ 4)
  set B : ℝ := 3 / 2 + 137 / η + ε / 4 + d₁ with hB
  have hlog : ∀ᶠ n : ℕ in atTop, 4 * B / ε ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n₀, hn₀⟩ := one_add_log_pow_le 3 (show (0 : ℝ) < ε / (4 * 4960) by positivity)
  filter_upwards [hlog, eventually_ge_atTop 1, eventually_ge_atTop n₀] with n hl hn1 hnn₀
  have hn : 0 < n := hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlog1, hpow⟩ := hn₀ n hnn₀
  set C : ℝ := 496 * (1 + Real.log n) ^ 2 with hCdef
  have hC : 0 ≤ C := by positivity
  have hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n := by
    refine (intercalate_log_bound n).trans (le_of_eq ?_)
    rw [hCdef]; ring
  obtain ⟨mid, hmid, hcost⟩ := hmidAll n
  have hcost' : ∀ k : Fin n, d₁ ≤ n - (k : ℕ) → ((n - k : ℕ) : ℝ) < η * n →
      midCost mid (fun k ↦ 1 - Λ / ((n - k : ℕ) : ℝ)) (fun k ↦ 1 - θ / ((n - k : ℕ) : ℝ)) k
        ≤ (n : ℝ) / ((n - k : ℕ) : ℝ) * (Λ * Real.log Λ - Λ + 1 / 2 + ε / 12) := by
    intro k h1 h2
    refine hcost k (hd₁d₀.trans h1) (h2.le.trans ?_)
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
  have key := log_L_le_final hn hC hI hθ0 hθ1 hθδ hΛ hΛδ hη d₁ hd₁4 hd₁Λ mid hmid hcost'
  refine key.trans ?_
  have hf := log_factorial_le n hn1
  have hf' := mul_le_mul_of_nonneg_left hf hn0.le
  set L : ℝ := Real.log (n : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hn1)
  have hnL : 0 ≤ (n : ℝ) * L := mul_nonneg hn0.le hL0
  have h1 : η * n * (9 * L) ≤ ε / 4 * (n * L) := by
    have := mul_le_mul_of_nonneg_right hηK hnL
    rw [hK] at this
    linarith
  have hCt : 10 * C * (1 + L) ≤ ε / 4 * (n * L) := by
    have e : 10 * C * (1 + L) = 4960 * (1 + L) ^ 3 := by rw [hCdef]; ring
    have h5 : (n : ℝ) ≤ n * L := le_mul_of_one_le_right hn0.le hlog1
    rw [e]
    have h6 : 4960 * (1 + L) ^ 3 ≤ 4960 * (ε / (4 * 4960) * n) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    have e7 : 4960 * (ε / (4 * 4960) * (n : ℝ)) = ε / 4 * n := by ring
    nlinarith
  have h2 : (n : ℝ) * B ≤ ε / 4 * (n * L) := by
    rw [div_le_iff₀ hε] at hl
    have := mul_le_mul_of_nonneg_left hl hn0.le
    linarith
  have h3 : (n : ℝ) * (137 / η) = n * B - n * (3 / 2 + ε / 4 + d₁) := by rw [hB]; ring
  have e1 : (n : ℝ) * (-(n : ℝ) + 1 / 2 * L + 137 / η)
      = -(n : ℝ) ^ 2 + 1 / 2 * (n * L) + n * (137 / η) := by ring
  have e2 : (n : ℝ) * (1 / 2 + 3 * (ε / 12)) * (1 + L)
      = n * (1 / 2 + ε / 4) + (1 / 2 + ε / 4) * (n * L) := by ring
  have e3 : (n : ℝ) * ((n : ℝ) * L - n + 1 / 2 * L + 1)
      = (n : ℝ) ^ 2 * L - (n : ℝ) ^ 2 + 1 / 2 * (n * L) + n := by ring
  have e4 : (n : ℝ) ^ 2 * (L - 2) + (3 / 2 + ε) * n * L
      = (n : ℝ) ^ 2 * L - 2 * (n : ℝ) ^ 2 + 3 / 2 * (n * L) + ε * (n * L) := by ring
  have e5 : (n : ℝ) * (3 / 2 + ε / 4 + d₁) = 3 / 2 * n + ε / 4 * n + d₁ * n := by ring
  rw [e1, e2]
  rw [e3] at hf'
  rw [e4]
  linarith

/-- The main statement from the cost of the middle rule (Sections 9 and 10 of the paper). -/
theorem mainStatement_of_middleBound (hM : MiddleBound) : MainStatement :=
  mainStatement_of_upperBound (upperBound_of_middleBound hM)

end LatinAsymptotics
