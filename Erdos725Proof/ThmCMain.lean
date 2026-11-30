import Erdos725Proof.ThmCRow
import Erdos725Proof.AssemblyUniform

/-!
# Section 9 of the paper: Theorems `thm:C` and `thm:Crow`

`TheoremC` and `TheoremCUniform` (as defined in `AssemblyInputs.lean`) from the Section 8
inputs `ThmCApriori` (`lem:apriori`) and `ThmCFour` (`cor:four`), by telescoping the row
estimate `thmCrow_at` from `k₁ = ⌈n/2⌉`, where the Lean closed form
`LatinAsymptotics.Switching.log_L_sub_log_closedForm` (via `abs_log_sub_le_denseErr`) gives
the base case.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.ThmC

/-- `1/D² + 1/D³ ≤ 1/(D−1)²` for `D ≥ 2`. -/
theorem inv_cube_step {D : ℝ} (hD : 2 ≤ D) : 1 / D ^ 2 + 1 / D ^ 3 ≤ 1 / (D - 1) ^ 2 := by
  have hD0 : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [pow_pos hD0 3, pow_pos hD0 4, mul_pos hD0 hD1]

/-- One step of the target closed form: `ln Φ(m+1,n) − ln Φ(m,n) = ln R(n,m) − 1/2 + 1/(3n)`. -/
theorem log_closedForm_succ {m n : ℕ} (hm : m < n) :
    Real.log (Erdos725Target.closedForm (m + 1) n) - Real.log (Erdos725Target.closedForm m n)
      = Real.log (rowFactor n m) - 1 / 2 + 1 / (3 * (n : ℝ)) := by
  rw [log_closedForm, log_closedForm, ← prod_rowFactor n (m + 1) hm, ← prod_rowFactor n m hm.le,
    prod_range_succ, Real.log_mul (prod_ne_zero_iff.mpr fun j hj ↦
      (rowFactor_pos (by have := mem_range.mp hj; omega)).ne') (rowFactor_pos hm).ne']
  push_cast
  ring

/-- `(1 + ln n)/(n − 1) ≤ 3 ln n / n` for `n ≥ 3`. -/
theorem base_err {n : ℝ} (hn : 3 ≤ n) : (1 + Real.log n) / (n - 1) ≤ 3 * (Real.log n / n) := by
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  rw [div_le_iff₀ (by linarith)]
  have : 3 * (Real.log n / n) * (n - 1) = 3 * Real.log n - 3 * Real.log n / n := by
    field_simp
  rw [this]
  have : Real.log n / n ≤ Real.log n / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hn
  linarith

/-- **Theorem `thm:C`** (`TheoremC` of `AssemblyInputs.lean`, exactly), from the Section 8
statements `lem:apriori` (`ThmCApriori`) and `cor:four` (`ThmCFour`). The constant is
`C = 102578 + 3·450·3⁶·e²⁴` and the threshold is `max(n_apriori, n_four, 16000)`. -/
theorem theoremC_of (hA : ThmCApriori) (hF : ThmCFour) : TheoremC := by
  obtain ⟨nA, hA⟩ := hA
  obtain ⟨nF, hF⟩ := hF
  set K₂ : ℝ := 3 * (450 * 3 ^ 6 * Real.exp (8 * 3)) with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨102578 + K₂, max (max nA nF) 16000, fun n hn k hk hkn ↦ ?_⟩
  have hnA : nA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnF : nF ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn16 : 16000 ≤ n := le_trans (le_max_right _ _) hn
  have hn' : (16000 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn3 : 3 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by linarith
  have hp100 := hundred_le_rpow (x := (n : ℝ)) (by linarith)
  have hkn' : (k : ℝ) < n := by linarith
  have hkn'' : k < n := by exact_mod_cast hkn'
  set k₁ := (n + 1) / 2 with hk₁
  have hk₁k : k₁ ≤ k := by omega
  have hk₁n : k₁ < n := by omega
  set Dl : ℕ → ℝ := fun j ↦ Real.log (Erdos725.L j n : ℝ)
    - Real.log (Erdos725Target.closedForm j n) with hDl
  -- the row step
  have step : ∀ j : ℕ, k₁ ≤ j → j < k →
      |Dl (j + 1) - Dl j| ≤ 102578 * n / ((n : ℝ) - j) ^ 3 := by
    intro j hj1 hj2
    have hjn : j < n := by omega
    have hjn' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj2
    have hrp : (n : ℝ) ^ (11 / 20 : ℝ) ≤ (n : ℝ) - j := by linarith
    have hm2 : (n : ℝ) ≤ 2 * j := by
      have : n ≤ 2 * j := by omega
      exact_mod_cast this
    have hc := thmCrow_at hn3 hn16 hm2 hjn (by linarith)
      (fun K hK ↦ hA n hnA j hjn hrp hn3 K hK)
      (fun K hK1 hK2 ↦ hF n hnF j (by linarith) hjn hrp hn3 K hK1 hK2)
    have e : Dl (j + 1) - Dl j = Real.log (Erdos725.L (j + 1) n : ℝ)
        - Real.log (Erdos725.L j n : ℝ) - Real.log (rowFactor n j) + 1 / 2
        - 1 / (3 * (n : ℝ)) := by
      simp only [hDl]
      have := log_closedForm_succ hjn
      linarith
    rw [e]
    exact hc
  -- telescoping
  have tele : ∀ j : ℕ, k₁ ≤ j → j ≤ k →
      |Dl j - Dl k₁| ≤ 102578 * n * (1 / ((n : ℝ) - j) ^ 2 - 1 / ((n : ℝ) - k₁) ^ 2) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hjk
      have ih := ih (by omega)
      have hs := step j hj (by omega)
      have hD : (2 : ℝ) ≤ (n : ℝ) - j := by
        have : j + 2 ≤ n := by omega
        have : ((j + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      have hc := inv_cube_step hD
      have e1 : (n : ℝ) - ((j + 1 : ℕ) : ℝ) = (n : ℝ) - j - 1 := by push_cast; ring
      rw [e1]
      have t := abs_add (Dl (j + 1) - Dl j) (Dl j - Dl k₁)
      rw [show Dl (j + 1) - Dl j + (Dl j - Dl k₁) = Dl (j + 1) - Dl k₁ by ring] at t
      have e2 : 102578 * (n : ℝ) / ((n : ℝ) - j) ^ 3 = 102578 * n * (1 / ((n : ℝ) - j) ^ 3) := by
        ring
      have hnn : (0 : ℝ) ≤ 102578 * n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hc hnn]
  -- the base case
  have hbase : |Dl k₁| ≤ K₂ * (Real.log n / n) := by
    have h3 : (n : ℝ) ≤ 3 * ((n : ℝ) - k₁) := by
      have : 2 * k₁ ≤ n + 1 := by omega
      have : (2 * k₁ : ℝ) ≤ n + 1 := by exact_mod_cast this
      linarith
    refine (abs_log_sub_le_denseErr hk₁n h3 hn3).trans ?_
    unfold denseErr
    rw [hK₂, mul_div_assoc]
    rw [mul_assoc 3]
    rw [mul_comm 3 (450 * 3 ^ 6 * Real.exp (8 * 3)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (base_err (by linarith)) (by positivity)
  have ht := tele k hk₁k le_rfl
  have hnk : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hsq : 0 ≤ 1 / ((n : ℝ) - k₁) ^ 2 := by positivity
  have t := abs_add (Dl k - Dl k₁) (Dl k₁)
  rw [sub_add_cancel] at t
  have hlog : 0 ≤ Real.log n / n := div_nonneg (Real.log_nonneg (by linarith)) hn0.le
  have hq : 0 ≤ (n : ℝ) / ((n : ℝ) - k) ^ 2 := by positivity
  have e : 102578 * (n : ℝ) * (1 / ((n : ℝ) - k) ^ 2) = 102578 * ((n : ℝ) / ((n : ℝ) - k) ^ 2) := by
    ring
  show |Dl k| ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 102578 * n),
    mul_nonneg hK₂0 hq, mul_nonneg hK₂0 hlog]

/-- **Theorem `thm:C`, uniform form** (`TheoremCUniform`), from `lem:apriori` and `cor:four`. -/
theorem theoremCUniform_of (hA : ThmCApriori) (hF : ThmCFour) : TheoremCUniform :=
  theoremCUniform_of_theoremC (theoremC_of hA hF)

end Erdos725Proof.ThmC
