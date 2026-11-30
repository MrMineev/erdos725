import LatinAsymptotics.Upper.Main

/-!
# Reduction of `MiddleBound` to a bound for each time

`PointwiseMiddle` asks for a function `c` of `λ = d s` (in the paper: the cost of a local rule
on the Poisson tree, plus a small error) with `∫_θ^Λ c ≤ Λ ln Λ - Λ + 1/2 + δ/2`, and for rules
whose cost at each time `x = 1 - s`, `θ/d ≤ s ≤ Λ/d`, summed over the columns and averaged over
the Latin squares, is at most `n (c(d s) + δ/(2Λ))`. `middleBound_of_pointwise` integrates this
over `s`. `PointwiseMiddle` is **not** proved in this project.
-/

open Finset Filter intervalIntegral MeasureTheory

namespace LatinAsymptotics

/-- The cost of the middle rule at each time (transfer theorem and tree limit). Proved from
`IntercalateBound` and `poissonLimit` (`Tree/PoFinal.lean`). -/
def PointwiseMiddle : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ θ Λ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.log 2 * (θ ^ 2 / (1 - θ)) ≤ δ ∧
    4 ≤ Λ ∧ 16 / Λ ≤ δ ∧ ∃ c : ℝ → ℝ, IntervalIntegrable c volume θ Λ ∧
      (∫ l in θ..Λ, c l) ≤ Λ * Real.log Λ - Λ + 1 / 2 + δ / 2 ∧
      ∃ (d₀ : ℕ) (η : ℝ), 0 < η ∧
      ∀ n : ℕ, ∃ mid : ∀ k, Rect k n → Guess (Fin n) (Fin n),
        (∀ k (M : Rect k n) (σ : Ext M.1), ∀ u R, u ∉ R → 0 < (mid k M).ρ u R σ.1 (σ.1 u)) ∧
        ∀ k : Fin n, d₀ ≤ n - (k : ℕ) → ((n - k : ℕ) : ℝ) ≤ η * n →
          ∀ x : ℝ, 1 - Λ / ((n - k : ℕ) : ℝ) ≤ x → x ≤ 1 - θ / ((n - k : ℕ) : ℝ) →
            ∑ X : Rect n n, ∑ u, (mid k (trunc X k k.2.le)).costAt (X.1 k) u x
              ≤ Erdos725.L n n * (n * (c (((n - k : ℕ) : ℝ) - ((n - k : ℕ) : ℝ) * x)
                + δ / (2 * Λ)))

theorem middleBound_of_pointwise (h : PointwiseMiddle) : MiddleBound := by
  intro δ hδ
  obtain ⟨θ, Λ, hθ0, hθ1, hθδ, hΛ, hΛδ, c, hc, hcint, d₀, η, hη, hall⟩ := h δ hδ
  refine ⟨θ, Λ, hθ0, hθ1, hθδ, hΛ, hΛδ, d₀, η, hη, fun n ↦ ?_⟩
  obtain ⟨mid, hpos, hmid⟩ := hall n
  refine ⟨mid, hpos, fun k hk1 hk2 ↦ ?_⟩
  have hk := hmid k hk1 hk2
  set D : ℝ := ((n - k : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by
    have : 0 < n - (k : ℕ) := Nat.sub_pos_of_lt k.2
    exact Nat.cast_pos.2 this
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) k.2
    exact_mod_cast this
  have hLpos : (0 : ℝ) < Erdos725.L n n :=
    lt_of_lt_of_le (prod_pos fun k hk ↦ rowBound_pos n (n - k)
      (Nat.sub_pos_of_lt (mem_range.1 hk))) (L_ge_prod n)
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hab : 1 - Λ / D ≤ 1 - θ / D := by
    have : θ / D ≤ Λ / D := div_le_div_of_nonneg_right (by linarith) hD0.le
    linarith
  unfold midCost
  rw [div_le_iff₀ hLpos]
  have hci : ∀ X : Rect n n, ∀ u : Fin n, IntervalIntegrable
      (fun x ↦ (mid k (trunc X k k.2.le)).costAt (X.1 k) u x) volume (1 - Λ / D) (1 - θ / D) :=
    fun X u ↦ (Guess.costAt_continuous _ _ _).intervalIntegrable _ _
  have hS : IntervalIntegrable
      (fun x ↦ ∑ X : Rect n n, ∑ u, (mid k (trunc X k k.2.le)).costAt (X.1 k) u x) volume
      (1 - Λ / D) (1 - θ / D) :=
    (continuous_finsetSum _ fun X _ ↦ continuous_finsetSum _ fun u _ ↦
      Guess.costAt_continuous _ _ _).intervalIntegrable _ _
  have e1 : (∑ X : Rect n n, ∑ u,
      ∫ x in (1 - Λ / D)..(1 - θ / D), (mid k (trunc X k k.2.le)).costAt (X.1 k) u x)
      = ∫ x in (1 - Λ / D)..(1 - θ / D),
          ∑ X : Rect n n, ∑ u, (mid k (trunc X k k.2.le)).costAt (X.1 k) u x := by
    rw [integral_finsetSum fun X _ ↦ (continuous_finsetSum _ fun u _ ↦
      Guess.costAt_continuous _ _ _).intervalIntegrable _ _]
    refine sum_congr rfl fun X _ ↦ ?_
    rw [integral_finsetSum fun u _ ↦ hci X u]
  have hg : IntervalIntegrable (fun x : ℝ ↦ c (D - D * x)) volume (1 - Λ / D) (1 - θ / D) := by
    have h1 := hc.comp_sub_left D
    have h2 := (h1.comp_mul_left (c := D)).symm
    have e2 : (D - Λ) / D = 1 - Λ / D := by field_simp
    have e3 : (D - θ) / D = 1 - θ / D := by field_simp
    rwa [e2, e3] at h2
  have hsub : (∫ x in (1 - Λ / D)..(1 - θ / D), c (D - D * x)) = D⁻¹ * ∫ l in θ..Λ, c l := by
    rw [integral_comp_sub_mul _ hD0.ne', smul_eq_mul]
    congr 2 <;> field_simp <;> ring
  rw [e1]
  have hmono := integral_mono_on hab
    hS
    (((hg.add (intervalIntegrable_const (c := δ / (2 * Λ)))).const_mul (n : ℝ)).const_mul
      (Erdos725.L n n : ℝ))
    (fun x hx ↦ hk x hx.1 hx.2)
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_add hg intervalIntegrable_const,
    intervalIntegral.integral_const, hsub, smul_eq_mul]
  have e4 : (1 - θ / D - (1 - Λ / D)) * (δ / (2 * Λ)) ≤ D⁻¹ * (δ / 2) := by
    have : (1 - θ / D - (1 - Λ / D)) = D⁻¹ * (Λ - θ) := by field_simp; ring
    rw [this, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hD0).le
    rw [show (Λ - θ) * (δ / (2 * Λ)) = (δ / 2) * ((Λ - θ) / Λ) by field_simp]
    have : (Λ - θ) / Λ ≤ 1 := (div_le_one hΛ0).2 (by linarith)
    nlinarith
  have e5 : D⁻¹ * (∫ l in θ..Λ, c l) ≤ D⁻¹ * (Λ * Real.log Λ - Λ + 1 / 2 + δ / 2) :=
    mul_le_mul_of_nonneg_left hcint (inv_pos.2 hD0).le
  have e6 : (n : ℝ) / D * (Λ * Real.log Λ - Λ + 1 / 2 + δ) * (Erdos725.L n n : ℝ)
      = (Erdos725.L n n : ℝ) * ((n : ℝ) * (D⁻¹ * (Λ * Real.log Λ - Λ + 1 / 2 + δ / 2)
        + D⁻¹ * (δ / 2))) := by
    field_simp
    ring
  rw [e6]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hn0.le) hLpos.le
  linarith

/-- The main statement from the theorem of Kwan, Sah and Sawhney and `PointwiseMiddle`. -/
theorem mainStatement_of_pointwiseMiddle (hM : PointwiseMiddle) :
    MainStatement :=
  mainStatement_of_middleBound (middleBound_of_pointwise hM)

end LatinAsymptotics
