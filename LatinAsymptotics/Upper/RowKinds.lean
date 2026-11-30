import LatinAsymptotics.Upper.Crude
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The three kinds of rows, and the sums over the rows
-/

open Finset intervalIntegral

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

theorem midCost_congr {mid mid' : ∀ k, Rect k n → Guess (Fin n) (Fin n)} {a1 a2 a1' a2' : ℕ → ℝ}
    (k : Fin n) (h : mid k = mid' k) (h1 : a1 k = a1' k) (h2 : a2 k = a2' k) :
    midCost mid a1 a2 k = midCost mid' a1' a2' k := by
  unfold midCost
  rw [h, h1, h2]

/-- A dense row. -/
theorem denseRow_le {n d : ℕ} {η : ℝ} (hη : 0 < η) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hηd : η * n ≤ d) :
    denseRow n d ≤ n * (Real.log d - 1) + 1 / 2 * Real.log n + 137 / η := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have h1 : Real.log d ≤ Real.log n := Real.log_le_log hd0 hdn'
  have h2 : (n : ℝ) / d ≤ 1 / η := by
    rw [div_le_div_iff₀ hd0 hη]
    linarith
  unfold denseRow
  have : 137 / η = 137 * (1 / η) := by ring
  linarith

/-- A sparse row: the row rule for `s ≥ Λ/d`, a middle rule of cost `m`, and the cycles. -/
theorem sparseRow_le {n d : ℕ} {C θ Λ δ m : ℝ} (hC : 0 ≤ C) (hd : 4 ≤ d) (hdn : d ≤ n)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθδ : Real.log 2 * (θ ^ 2 / (1 - θ)) ≤ δ)
    (hΛ : 4 ≤ Λ) (hΛδ : 16 / Λ ≤ δ) (hΛd : Λ ≤ d)
    (hm : m ≤ (n : ℝ) / d * (Λ * Real.log Λ - Λ + 1 / 2 + δ)) :
    (∫ x in (0 : ℝ)..(1 - Λ / d), ((n : ℝ) * Phi (1 - x) d + errT C (1 - x) d)) + m
      + Real.log 2 * (n * (θ / d) * (θ / d * ((d - 1 : ℕ) : ℝ))
        / (1 - θ / d * ((d - 1 : ℕ) : ℝ)))
      ≤ n * (Real.log d - 1) + (n : ℝ) / d * (1 / 2 + 3 * δ) + 9 * Real.log n + 10 * C / d := by
  have hd0 : (0 : ℝ) < d := by positivity
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd0 hdn'
  have hΛ0 : 0 < Λ := by linarith
  have hint := integral_comp_sub_left
    (fun s : ℝ ↦ (n : ℝ) * Phi s d + errT C s d) (a := 0) (b := 1 - Λ / d) 1
  simp only [sub_sub_cancel, sub_zero] at hint
  rw [hint]
  have h1 := integral_rowBound_le' (N := n) hn0.le hC hd hΛ hΛd
  have h2 : Real.log (d / Λ) ≤ Real.log n := by
    refine Real.log_le_log (div_pos hd0 hΛ0) ?_
    rw [div_le_iff₀ hΛ0]
    nlinarith
  have h2' : 9 * Real.log (d / Λ) ≤ 9 * Real.log n :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  set r : ℝ := θ / d * ((d - 1 : ℕ) : ℝ) with hr
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrθ : r ≤ θ := by
    rw [hr, hd1, div_mul_eq_mul_div, div_le_iff₀ hd0]
    nlinarith
  have hfrac : r / (1 - r) ≤ θ / (1 - θ) :=
    div_le_div₀ hθ0.le hrθ (by linarith) (by linarith)
  have hnd : 0 ≤ (n : ℝ) / d := by positivity
  have h3 : (n : ℝ) * (θ / d) * r / (1 - r) ≤ (n : ℝ) / d * (θ ^ 2 / (1 - θ)) := by
    have : (n : ℝ) * (θ / d) * r / (1 - r) = (n : ℝ) / d * θ * (r / (1 - r)) := by ring
    rw [this]
    have : (n : ℝ) / d * (θ ^ 2 / (1 - θ)) = (n : ℝ) / d * θ * (θ / (1 - θ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have h3' : Real.log 2 * ((n : ℝ) * (θ / d) * r / (1 - r)) ≤ (n : ℝ) / d * δ := by
    calc Real.log 2 * ((n : ℝ) * (θ / d) * r / (1 - r))
        ≤ Real.log 2 * ((n : ℝ) / d * (θ ^ 2 / (1 - θ))) :=
          mul_le_mul_of_nonneg_left h3 (Real.log_nonneg (by norm_num))
      _ = (n : ℝ) / d * (Real.log 2 * (θ ^ 2 / (1 - θ))) := by ring
      _ ≤ (n : ℝ) / d * δ := mul_le_mul_of_nonneg_left hθδ hnd
  have h4 : (n : ℝ) * (16 / (d * Λ)) ≤ (n : ℝ) / d * δ := by
    have : (n : ℝ) * (16 / (d * Λ)) = (n : ℝ) / d * (16 / Λ) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hΛδ hnd
  have e : (n : ℝ) * (Real.log d - 1 - (Λ * Real.log Λ - Λ) / d + 16 / (d * Λ))
      = n * (Real.log d - 1) - (n : ℝ) / d * (Λ * Real.log Λ - Λ) + n * (16 / (d * Λ)) := by
    ring
  rw [e] at h1
  have hCd : 10 * C / (d : ℝ) = 10 * C / d := rfl
  have e2 : (n : ℝ) / d * (Λ * Real.log Λ - Λ + 1 / 2 + δ)
      = (n : ℝ) / d * (Λ * Real.log Λ - Λ) + (n : ℝ) / d * (1 / 2) + (n : ℝ) / d * δ := by ring
  have e3 : (n : ℝ) / d * (1 / 2 + 3 * δ) = (n : ℝ) / d * (1 / 2) + 3 * ((n : ℝ) / d * δ) := by
    ring
  linarith

/-- Reindexing the rows by `d = n - k`. -/
theorem sum_rows (F : ℕ → ℝ) : ∑ k : Fin n, F (n - k) = ∑ j ∈ range n, F (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (n - i)) n, ← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.1 hj
  congr 1
  omega

theorem sum_range_indicator_le {c A : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (n : ℕ) :
    ∑ j ∈ range n, (if ((j + 1 : ℕ) : ℝ) ≤ c then A else 0) ≤ c * A := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hA
  have hsub : (range n).filter (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ≤ c) ⊆ range ⌊c⌋₊ := by
    intro j hj
    rw [mem_filter] at hj
    exact mem_range.2 (Nat.le_floor hj.2)
  calc (((range n).filter (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ≤ c)).card : ℝ)
      ≤ ((range ⌊c⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = (⌊c⌋₊ : ℝ) := by rw [card_range]
    _ ≤ c := Nat.floor_le hc

theorem sum_inv_succ_le (n : ℕ) :
    ∑ j ∈ range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  unfold harmonic at h
  push_cast at h
  refine le_trans (le_of_eq (sum_congr rfl fun j _ ↦ ?_)) h
  push_cast
  rw [one_div]

end LatinAsymptotics
