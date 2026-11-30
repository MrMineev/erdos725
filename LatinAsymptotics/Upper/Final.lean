import LatinAsymptotics.Upper.RowKinds
import LatinAsymptotics.Reduction

/-!
# The summation over the rows

The rows are of three kinds, according to `d = n - k`:

* `d < d₀` (boundedly many): the crude guess, cost `n ln d`;
* `d ≥ η n`: the dense row bound;
* `d₀ ≤ d < η n`: the row rule for `s ≥ Λ/d`, a middle rule for `θ/d ≤ s < Λ/d`, and a uniform
  matching for `s < θ/d`.

The cost of the middle rule, `MiddleBound`, is an input here; it is proved in `Transfer/` and
`Tree/`.
-/

open Finset intervalIntegral Filter

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- The end of the first time interval of the row `k`. -/
noncomputable def rowA1 (n d₀ : ℕ) (η Λ : ℝ) (k : ℕ) : ℝ :=
  if n - k < d₀ then 0 else if η * n ≤ ((n - k : ℕ) : ℝ) then 1 else 1 - Λ / ((n - k : ℕ) : ℝ)

/-- The end of the second time interval of the row `k`. -/
noncomputable def rowA2 (n d₀ : ℕ) (η θ : ℝ) (k : ℕ) : ℝ :=
  if n - k < d₀ then 1 else if η * n ≤ ((n - k : ℕ) : ℝ) then 1 else 1 - θ / ((n - k : ℕ) : ℝ)

/-- The middle rule of the row `k`. -/
noncomputable def rowMid (d₀ : ℕ) (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n)) (k : ℕ) :
    Rect k n → Guess (Fin n) (Fin n) :=
  if n - k < d₀ then fun M ↦ (leftover M.1).nbrGuess else mid k

/-- The bound for the row with `d = n - k`. -/
noncomputable def rowG (n d₀ : ℕ) (C η δ : ℝ) (d : ℕ) : ℝ :=
  n * (Real.log d - 1) + 1 / 2 * Real.log n + 137 / η + (n : ℝ) / d * (1 / 2 + 3 * δ)
    + (if (d : ℝ) ≤ η * n then 9 * Real.log n else 0) + 10 * C / d
    + (if (d : ℝ) ≤ d₀ then (n : ℝ) else 0)

theorem log_L_le_final (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    (hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n)
    {θ Λ δ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθδ : Real.log 2 * (θ ^ 2 / (1 - θ)) ≤ δ)
    (hΛ : 4 ≤ Λ) (hΛδ : 16 / Λ ≤ δ) (hη : 0 < η) (d₀ : ℕ) (hd₀ : 4 ≤ d₀) (hd₀Λ : Λ ≤ d₀)
    (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n))
    (hmid : ∀ k (M : Rect k n) (σ : Ext M.1), ∀ u R, u ∉ R → 0 < (mid k M).ρ u R σ.1 (σ.1 u))
    (hcost : ∀ k : Fin n, d₀ ≤ n - (k : ℕ) → ((n - k : ℕ) : ℝ) < η * n →
      midCost mid (fun k ↦ 1 - Λ / ((n - k : ℕ) : ℝ)) (fun k ↦ 1 - θ / ((n - k : ℕ) : ℝ)) k
        ≤ (n : ℝ) / ((n - k : ℕ) : ℝ) * (Λ * Real.log Λ - Λ + 1 / 2 + δ)) :
    Real.log (Erdos725.L n n)
      ≤ n * Real.log n.factorial + n * (-(n : ℝ) + 1 / 2 * Real.log n + 137 / η)
        + n * (1 / 2 + 3 * δ) * (1 + Real.log n) + η * n * (9 * Real.log n) + 10 * C * (1 + Real.log n)
        + d₀ * n := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hK : (0 : ℝ) ≤ 9 := by norm_num
  have hδ : 0 ≤ δ := le_trans (mul_nonneg (Real.log_nonneg (by norm_num))
    (div_nonneg (sq_nonneg θ) (by linarith))) hθδ
  have hΛ0 : 0 < Λ := by linarith
  set a1 := rowA1 n d₀ η Λ with ha1
  set a2 := rowA2 n d₀ η θ with ha2
  set mid' := rowMid d₀ mid with hmid'
  -- the non-small rows have `Λ ≤ d`
  have hbig : ∀ k : ℕ, ¬ n - k < d₀ → Λ ≤ ((n - k : ℕ) : ℝ) ∧ (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    intro k hk
    have h1 : (d₀ : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast not_lt.1 hk
    exact ⟨hd₀Λ.trans h1, by linarith⟩
  have h0 : ∀ k, 0 ≤ a1 k := by
    intro k
    simp only [ha1, rowA1]
    split_ifs with h h'
    · exact le_rfl
    · exact zero_le_one
    · obtain ⟨h1, h2⟩ := hbig k h
      rw [sub_nonneg, div_le_one h2]
      exact h1
  have h12 : ∀ k, a1 k ≤ a2 k := by
    intro k
    simp only [ha1, ha2, rowA1, rowA2]
    split_ifs with h h'
    · exact zero_le_one
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := hbig k h
      have : θ / ((n - k : ℕ) : ℝ) ≤ Λ / ((n - k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2.le
      linarith
  have h2 : ∀ k, a2 k ≤ 1 := by
    intro k
    simp only [ha2, rowA2]
    split_ifs with h h'
    · exact le_rfl
    · exact le_rfl
    · obtain ⟨h1, h2⟩ := hbig k h
      have : 0 ≤ θ / ((n - k : ℕ) : ℝ) := by positivity
      linarith
  have hmidpos : ∀ k (M : Rect k n) (σ : Ext M.1), ∀ u R, u ∉ R →
      0 < (mid' k M).ρ u R σ.1 (σ.1 u) := by
    intro k M σ u R hu
    simp only [hmid', rowMid]
    split_ifs with h
    · exact nbrGuess_pos M σ u R
    · exact hmid k M σ u R hu
  have hr : ∀ k : Fin n, (1 - a2 k) * ((n - k - 1 : ℕ) : ℝ) < 1 := by
    intro k
    simp only [ha2, rowA2]
    split_ifs with h h'
    · simp
    · simp
    · obtain ⟨h1, h2⟩ := hbig k h
      rw [sub_sub_cancel, div_mul_eq_mul_div, div_lt_one h2]
      have h3 : ((n - (k : ℕ) - 1 : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      nlinarith
  set D : Fin n → Prop := fun k ↦ ¬ n - (k : ℕ) < d₀ ∧ η * n ≤ ((n - k : ℕ) : ℝ) with hDdef
  have hD : ∀ k, D k → a1 k = 1 ∧ 4 ≤ n - (k : ℕ) := by
    intro k hk
    refine ⟨?_, hd₀.trans (not_lt.1 hk.1)⟩
    simp only [ha1, rowA1, if_neg hk.1, if_pos hk.2]
  refine (log_L_le_frame_dense hn hI a1 a2 h0 h12 h2 mid' hmidpos hr D hD).trans ?_
  have hrow : ∀ k : Fin n,
      (if D k then denseRow n (n - k) else frameRow C mid' a1 a2 k)
        ≤ rowG n d₀ C η δ (n - k) := by
    intro k
    have hd1 : 1 ≤ n - (k : ℕ) := by have := k.2; omega
    have hdn : n - (k : ℕ) ≤ n := Nat.sub_le _ _
    have hdpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hd1
    have hx1 : 0 ≤ (n : ℝ) / ((n - k : ℕ) : ℝ) * (1 / 2 + 3 * δ) := by positivity
    have hx2 : 0 ≤ (137 : ℝ) / η := by positivity
    have hx5 : 0 ≤ 10 * C / (((n - k : ℕ) : ℕ) : ℝ) := by positivity
    have hx3 : 0 ≤ (if (((n - k : ℕ) : ℕ) : ℝ) ≤ η * n then 9 * Real.log n else 0) := by
      split_ifs
      · exact mul_nonneg hK hlogn
      · exact le_rfl
    have hx4 : 0 ≤ (if (((n - k : ℕ) : ℕ) : ℝ) ≤ d₀ then (n : ℝ) else 0) := by
      split_ifs
      · exact hn0.le
      · exact le_rfl
    unfold rowG
    by_cases hs : n - (k : ℕ) < d₀
    · -- a small row
      have hDk : ¬ D k := fun h ↦ h.1 hs
      have e1 : a1 k = 0 := by simp only [ha1, rowA1, if_pos hs]
      have e2 : a2 k = 1 := by simp only [ha2, rowA2, if_pos hs]
      have em : mid' k = fun M ↦ (leftover M.1).nbrGuess := by
        simp only [hmid', rowMid, if_pos hs]
      rw [if_neg hDk]
      unfold frameRow
      rw [midCost_nbrGuess hn mid' a1 a2 k em e1 e2, e1, e2]
      simp only [integral_same, sub_self, mul_zero, zero_mul, zero_div, zero_add, add_zero]
      have hle : (((n - k : ℕ) : ℕ) : ℝ) ≤ d₀ := by exact_mod_cast hs.le
      rw [if_pos hle]
      linarith
    · by_cases hde : η * n ≤ ((n - k : ℕ) : ℝ)
      · -- a dense row
        have hDk : D k := ⟨hs, hde⟩
        rw [if_pos hDk]
        have := denseRow_le hη hd1 hdn hde
        linarith
      · -- a sparse row
        have hDk : ¬ D k := fun h ↦ hde h.2
        have e1 : a1 k = 1 - Λ / ((n - k : ℕ) : ℝ) := by
          simp only [ha1, rowA1, if_neg hs, if_neg hde]
        have e2 : a2 k = 1 - θ / ((n - k : ℕ) : ℝ) := by
          simp only [ha2, rowA2, if_neg hs, if_neg hde]
        have em : mid' k = mid k := by simp only [hmid', rowMid, if_neg hs]
        have hc := hcost k (not_lt.1 hs) (not_le.1 hde)
        rw [← midCost_congr (mid := mid') (a1 := a1) (a2 := a2) k em e1 e2] at hc
        rw [if_neg hDk]
        unfold frameRow
        rw [e1, e2, sub_sub_cancel]
        have hsp := sparseRow_le (n := n) (d := n - k) hC (hd₀.trans (not_lt.1 hs)) hdn hθ0 hθ1 hθδ
          hΛ hΛδ (hbig k hs).1 hc
        have hle : (((n - k : ℕ) : ℕ) : ℝ) ≤ η * n := (not_le.1 hde).le
        rw [if_pos hle]
        linarith
  refine (sum_le_sum fun k _ ↦ hrow k).trans ?_
  rw [sum_rows (rowG n d₀ C η δ)]
  have e : ∀ j : ℕ, rowG n d₀ C η δ (j + 1)
      = n * Real.log ((j : ℝ) + 1) + (-(n : ℝ) + 1 / 2 * Real.log n + 137 / η)
        + n * (1 / 2 + 3 * δ) * (1 / ((j + 1 : ℕ) : ℝ))
        + (if ((j + 1 : ℕ) : ℝ) ≤ η * n then 9 * Real.log n else 0)
        + 10 * C * (1 / ((j + 1 : ℕ) : ℝ))
        + (if ((j + 1 : ℕ) : ℝ) ≤ d₀ then (n : ℝ) else 0) := by
    intro j
    unfold rowG
    push_cast
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_log_succ]
  have s1 := sum_inv_succ_le n
  have s1' := mul_le_mul_of_nonneg_left s1 (show 0 ≤ (n : ℝ) * (1 / 2 + 3 * δ) by positivity)
  have s1'' := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 10 * C by positivity)
  have s2 := sum_range_indicator_le (c := η * n) (A := 9 * Real.log n)
    (by positivity) (mul_nonneg hK hlogn) n
  have s3 := sum_range_indicator_le (c := (d₀ : ℝ)) (A := (n : ℝ)) (by positivity) hn0.le n
  linarith

end LatinAsymptotics
