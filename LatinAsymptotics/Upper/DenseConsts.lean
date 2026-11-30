import LatinAsymptotics.Upper.Consts
import LatinAsymptotics.Upper.DensePair
import LatinAsymptotics.Upper.InvMoments

/-!
# Dense row bound: the constants `e₃`, `κ₃`
-/

open Finset

namespace LatinAsymptotics

namespace RowConst

/-- `e_3 = E 1/(3 + B_{d-3})`. -/
noncomputable def e3 (s : ℝ) (d : ℕ) : ℝ := binE s (d - 3) fun j ↦ 1 / (3 + (j : ℝ))

/-- `κ_3 = E (Δf)(B_{d-4})^2` for `f(j) = 1/(3+j)`. -/
noncomputable def kappa3 (s : ℝ) (d : ℕ) : ℝ :=
  binE s (d - 3 - 1) fun j ↦ (1 / (3 + ((j + 1 : ℕ) : ℝ)) - 1 / (3 + (j : ℝ))) ^ 2

end RowConst

open RowConst

theorem binE_shift_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) {g : ℕ → ℝ}
    (hg : ∀ j, g (j + 1) ≤ g j) : binE s k (fun j ↦ g (j + 1)) ≤ binE s (k + 1) g := by
  have h := binE_mono hs0 hs1 k (g := fun j ↦ g (j + 1)) (h := g) hg
  simp only [binE]
  nlinarith

theorem sq_diff_inv_anti {a : ℝ} (ha : 0 < a) :
    (1 / (a + 2) - 1 / (a + 1)) ^ 2 ≤ (1 / (a + 1) - 1 / a) ^ 2 := by
  have e1 : 1 / (a + 2) - 1 / (a + 1) = -(1 / ((a + 1) * (a + 2))) := by field_simp; ring
  have e2 : 1 / (a + 1) - 1 / a = -(1 / (a * (a + 1))) := by field_simp; ring
  rw [e1, e2, neg_sq, neg_sq]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem RowConst.shift_e2 (s : ℝ) (d : ℕ) :
    binE s (d - 1 - 1) (fun j ↦ 1 / (1 + ((j + 1 : ℕ) : ℝ))) = e2 s d := by
  unfold e2
  rw [show d - 1 - 1 = d - 2 by omega]
  congr 1; funext j; push_cast; ring

theorem RowConst.shift_e3 (s : ℝ) (d : ℕ) :
    binE s (d - 2 - 1) (fun j ↦ 1 / (2 + ((j + 1 : ℕ) : ℝ))) = e3 s d := by
  unfold e3
  rw [show d - 2 - 1 = d - 3 by omega]
  congr 1; funext j; push_cast; ring

theorem RowConst.shift_kappa (s : ℝ) (d : ℕ) :
    Dsq s (d - 1 - 1 - 1) (fun j ↦ 1 / (1 + ((j + 1 : ℕ) : ℝ))) = kappa s d := by
  unfold kappa Dsq
  rw [show d - 1 - 1 - 1 = d - 2 - 1 by omega]
  congr 1; funext j; push_cast; ring

theorem RowConst.shift_kappa3 (s : ℝ) (d : ℕ) :
    Dsq s (d - 2 - 1 - 1) (fun j ↦ 1 / (2 + ((j + 1 : ℕ) : ℝ))) = kappa3 s d := by
  unfold kappa3 Dsq
  rw [show d - 2 - 1 - 1 = d - 3 - 1 by omega]
  congr 1; funext j; push_cast; ring

theorem RowConst.kappa_le_kappa0 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 3 ≤ d) :
    kappa s d ≤ kappa0 s d := by
  unfold kappa kappa0
  rw [show d - 1 - 1 = (d - 2 - 1) + 1 by omega]
  refine le_trans (le_of_eq ?_) (binE_shift_le hs0 hs1 _ fun j ↦ ?_)
  · congr 1; funext j; push_cast; ring
  · have h := sq_diff_inv_anti (a := 1 + (j : ℝ)) (by positivity)
    push_cast
    convert h using 3 <;> ring

theorem RowConst.kappa3_le_kappa {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 4 ≤ d) :
    kappa3 s d ≤ kappa s d := by
  unfold kappa kappa3
  rw [show d - 2 - 1 = (d - 3 - 1) + 1 by omega]
  refine le_trans (le_of_eq ?_) (binE_shift_le hs0 hs1 _ fun j ↦ ?_)
  · congr 1; funext j; push_cast; ring
  · have h := sq_diff_inv_anti (a := 2 + (j : ℝ)) (by positivity)
    push_cast
    convert h using 3 <;> ring

/-- `(d-2) s e₃ = 1 - 2 e₂`. -/
theorem RowConst.e3_eq (s : ℝ) {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) - 2) * s * e3 s d = 1 - 2 * e2 s d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have h := binE_mul_self s k (fun j ↦ 1 / (2 + (j : ℝ)))
  have h1 : binE s (k + 1) (fun j ↦ (j : ℝ) * (1 / (2 + (j : ℝ))))
      = binE s (k + 1) (fun _ ↦ 1) - 2 * binE s (k + 1) (fun j ↦ 1 / (2 + (j : ℝ))) := by
    have e : (fun j : ℕ ↦ (j : ℝ) * (1 / (2 + (j : ℝ))))
        = fun j : ℕ ↦ (1 : ℝ) - (1 / (2 + (j : ℝ)) + 1 / (2 + (j : ℝ))) := by
      funext j
      have : (2 : ℝ) + j ≠ 0 := by positivity
      field_simp
      ring
    rw [e, binE_sub, binE_add]; ring
  rw [h1, binE_one] at h
  unfold e2 e3
  simp only [show k + 3 - 2 = k + 1 by omega, Nat.add_sub_cancel]
  have e : (fun j : ℕ ↦ 1 / (2 + ((j + 1 : ℕ) : ℝ))) = fun j : ℕ ↦ 1 / (3 + (j : ℝ)) := by
    funext j; push_cast; ring
  rw [e] at h
  push_cast
  linarith

theorem invProd_two (j : ℕ) : invProd 2 j = 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
  simp only [invProd, prod_range_succ, prod_range_zero]
  congr 1
  push_cast
  ring

/-- `e₁ - e₂ = (1-s) E 1/((1+B)(2+B))`, `B = B_{d-2}`. -/
theorem RowConst.e1_sub_e2 (s : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    e1 s d - e2 s d = (1 - s) * binE s (d - 2) (invProd 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  unfold e1 e2
  simp only [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel, binE]
  have e : (fun j : ℕ ↦ 1 / (1 + ((j + 1 : ℕ) : ℝ))) = fun j : ℕ ↦ 1 / (2 + (j : ℝ)) := by
    funext j; push_cast; ring
  have e' : invProd 2 = fun j : ℕ ↦ 1 / (1 + (j : ℝ)) - 1 / (2 + (j : ℝ)) := by
    funext j
    rw [invProd_two]
    have h1 : (1 : ℝ) + j ≠ 0 := by positivity
    have h2 : (2 : ℝ) + j ≠ 0 := by positivity
    have h3 : (j : ℝ) + 1 ≠ 0 := by positivity
    have h4 : (j : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [e, e', binE_sub]
  ring

theorem RowConst.e2_le_e1 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    e2 s d ≤ e1 s d := by
  have h := e1_sub_e2 s hd
  have := mul_nonneg (sub_nonneg.2 hs1) (binE_nonneg hs0 hs1 (d - 2) _ (invProd_nonneg 2))
  linarith

/-- `(d-1) d s² (e₁ - e₂) ≤ 1 - s`. -/
theorem RowConst.e1_sub_e2_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * d * s ^ 2 * (e1 s d - e2 s d) ≤ 1 - s := by
  rw [e1_sub_e2 s hd]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h := binE_invProd_le hs0 hs1 2 k
  simp only [prod_range_succ, prod_range_zero, Nat.add_sub_cancel] at h ⊢
  push_cast at h ⊢
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs1)
  linarith

/-- `0 ≤ e₂ - e₃ ≤ (1-s) E 1/((1+B)(2+B))`, `B = B_{d-3}`. -/
theorem RowConst.e2_sub_e3 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 3 ≤ d) :
    0 ≤ e2 s d - e3 s d ∧ e2 s d - e3 s d ≤ (1 - s) * binE s (d - 3) (invProd 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  unfold e2 e3
  simp only [show k + 3 - 2 = k + 1 by omega, Nat.add_sub_cancel, binE]
  have e : (fun j : ℕ ↦ 1 / (2 + ((j + 1 : ℕ) : ℝ))) = fun j : ℕ ↦ 1 / (3 + (j : ℝ)) := by
    funext j; push_cast; ring
  rw [e]
  have key : s * binE s k (fun j : ℕ ↦ 1 / (3 + (j : ℝ)))
      + (1 - s) * binE s k (fun j : ℕ ↦ 1 / (2 + (j : ℝ)))
      - binE s k (fun j : ℕ ↦ 1 / (3 + (j : ℝ)))
      = (1 - s) * binE s k (fun j : ℕ ↦ 1 / (2 + (j : ℝ)) - 1 / (3 + (j : ℝ))) := by
    rw [binE_sub]; ring
  rw [key]
  have hs : 0 ≤ 1 - s := sub_nonneg.2 hs1
  refine ⟨mul_nonneg hs (binE_nonneg hs0 hs1 k _ fun j ↦ ?_),
    mul_le_mul_of_nonneg_left (binE_mono hs0 hs1 k fun j ↦ ?_) hs⟩
  · have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by linarith))
  · rw [invProd_two]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e3 : (1 : ℝ) / (2 + (j : ℝ)) - 1 / (3 + (j : ℝ)) = 1 / ((2 + (j : ℝ)) * (3 + (j : ℝ))) := by
      field_simp; ring
    rw [e3]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem RowConst.e3_le_e2 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 3 ≤ d) :
    e3 s d ≤ e2 s d := by
  linarith [(e2_sub_e3 hs0 hs1 hd).1]

/-- `(d-2) (d-1) s² (e₂ - e₃) ≤ 1 - s`. -/
theorem RowConst.e2_sub_e3_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) - 2) * ((d : ℝ) - 1) * s ^ 2 * (e2 s d - e3 s d) ≤ 1 - s := by
  have h2 := (e2_sub_e3 hs0 hs1 hd).2
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have h := binE_invProd_le hs0 hs1 2 k
  simp only [prod_range_succ, prod_range_zero, Nat.add_sub_cancel] at h h2
  push_cast at h ⊢
  have hc : (0 : ℝ) ≤ ((k : ℝ) + 3 - 2) * ((k : ℝ) + 3 - 1) * s ^ 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs1)
  linarith

end LatinAsymptotics
