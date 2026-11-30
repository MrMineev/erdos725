import LatinAsymptotics.Upper.InvMoments

/-!
# Eq. (kappa) of the paper: the bounds of `κ` and `κ_0` for large `s`
-/

open Finset

namespace LatinAsymptotics

open RowConst

theorem invProd_four (j : ℕ) :
    invProd 4 j = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3) * ((j : ℝ) + 4)) := by
  simp only [invProd, prod_range_succ, prod_range_zero]
  congr 1
  push_cast
  ring

/-- `κ ≤ 1 / ((d-2)(d-1)d(d+1) s^4)`, in product form. -/
theorem RowConst.kappa_mul_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) - 2) * ((d : ℝ) - 1) * d * ((d : ℝ) + 1) * s ^ 4 * kappa s d ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have h := binE_invProd_le hs0 hs1 4 k
  have hk : kappa s (k + 3) ≤ binE s k (invProd 4) := by
    unfold kappa
    simp only [show k + 3 - 2 - 1 = k by omega]
    refine binE_mono hs0 hs1 k fun j ↦ ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (1 : ℝ) / (2 + ((j + 1 : ℕ) : ℝ)) - 1 / (2 + (j : ℝ))
        = -(1 / ((2 + (j : ℝ)) * (3 + (j : ℝ)))) := by
      push_cast; field_simp; ring
    rw [e, neg_sq, div_pow, one_pow, invProd_four,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hj hj, mul_nonneg (mul_nonneg hj hj) hj]
  have hP : (0 : ℝ) ≤ (∏ i ∈ range 4, ((k : ℝ) + i + 1)) * s ^ 4 :=
    mul_nonneg (prod_nonneg fun i _ ↦ by positivity) (pow_nonneg hs0 4)
  have e : ((((k + 3 : ℕ) : ℝ)) - 2) * (((k + 3 : ℕ) : ℝ) - 1) * ((k + 3 : ℕ) : ℝ)
      * (((k + 3 : ℕ) : ℝ) + 1) = ∏ i ∈ range 4, ((k : ℝ) + i + 1) := by
    simp only [prod_range_succ, prod_range_zero]
    push_cast
    ring
  rw [e]
  exact (mul_le_mul_of_nonneg_left hk hP).trans h

/-- `κ_0 ≤ 6 / ((d-1)d(d+1)(d+2) s^4)`, in product form. -/
theorem RowConst.kappa0_mul_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * d * ((d : ℝ) + 1) * ((d : ℝ) + 2) * s ^ 4 * kappa0 s d ≤ 6 := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h := binE_invProd_le hs0 hs1 4 k
  have hk : kappa0 s (k + 2) ≤ 6 * binE s k (invProd 4) := by
    unfold kappa0
    simp only [show k + 2 - 1 - 1 = k by omega]
    have h6 : (6 : ℝ) * binE s k (invProd 4) = binE s k (fun j ↦ 6 * invProd 4 j) := by
      have := binE_add s k (fun j ↦ 2 * invProd 4 j) (fun j ↦ 4 * invProd 4 j)
      have h2 := binE_add s k (invProd 4) (invProd 4)
      have h4 := binE_add s k (fun j ↦ invProd 4 j + invProd 4 j)
        (fun j ↦ invProd 4 j + invProd 4 j)
      have e2 : (fun j ↦ 2 * invProd 4 j) = fun j ↦ invProd 4 j + invProd 4 j := by
        funext j; ring
      have e4 : (fun j ↦ 4 * invProd 4 j)
          = fun j ↦ (invProd 4 j + invProd 4 j) + (invProd 4 j + invProd 4 j) := by
        funext j; ring
      have e6 : (fun j ↦ 6 * invProd 4 j) = fun j ↦ 2 * invProd 4 j + 4 * invProd 4 j := by
        funext j; ring
      rw [e6, this, e2, e4, h4, h2]
      ring
    rw [h6]
    refine binE_mono hs0 hs1 k fun j ↦ ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e : (1 : ℝ) / (1 + ((j + 1 : ℕ) : ℝ)) - 1 / (1 + (j : ℝ))
        = -(1 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))) := by
      push_cast; field_simp; ring
    rw [e, neg_sq, div_pow, one_pow, invProd_four, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hj hj, mul_nonneg (mul_nonneg hj hj) hj,
      mul_nonneg (mul_nonneg hj hj) (mul_nonneg hj hj)]
  have hP : (0 : ℝ) ≤ (∏ i ∈ range 4, ((k : ℝ) + i + 1)) * s ^ 4 :=
    mul_nonneg (prod_nonneg fun i _ ↦ by positivity) (pow_nonneg hs0 4)
  have e : (((k + 2 : ℕ) : ℝ) - 1) * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1)
      * (((k + 2 : ℕ) : ℝ) + 2) = ∏ i ∈ range 4, ((k : ℝ) + i + 1) := by
    simp only [prod_range_succ, prod_range_zero]
    push_cast
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hk hP
  nlinarith

end LatinAsymptotics
