import Erdos725Proof.FixedSupportSpectral
import Erdos725Proof.FixedSupportW

/-!
# Operator bounds for doubly stochastic matrices (paper, Section 7, proof of Lemma `lem:M`)

General facts used in the "Spectral structure" step of the proof of Lemma `lem:M`.

* `sub_const_pow`: if `Q` has all row and column sums `1` then
  `(Q - J/N) ^ r = Q ^ r - J/N` for `r ≥ 1`.
* `OpBound.comp_perm`: permuting the columns of a matrix does not change its operator norm.
* `OpBound.add_rankOne`: if `‖E‖ ≤ c`, `E φ = 0`, `φᵀ E = 0` and `∑ φ² = 1` then
  `‖E + lam • φ φᵀ‖ ≤ max |lam| c`.
-/

open Finset Matrix

namespace Erdos725Proof.FixedSupport

variable {ι : Type*} [Fintype ι]

/-- The constant matrix. -/
def constMat (ι : Type*) (c : ℝ) : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ c

omit [Fintype ι] in
@[simp] theorem constMat_apply (c : ℝ) (a b : ι) : constMat ι c a b = c := rfl

theorem mul_constMat {Q : Matrix ι ι ℝ} (hrow : ∀ a, ∑ b, Q a b = 1) (c : ℝ) :
    Q * constMat ι c = constMat ι c := by
  ext a b
  simp [Matrix.mul_apply, ← sum_mul, hrow]

theorem constMat_mul {Q : Matrix ι ι ℝ} (hcol : ∀ b, ∑ a, Q a b = 1) (c : ℝ) :
    constMat ι c * Q = constMat ι c := by
  ext a b
  simp [Matrix.mul_apply, ← mul_sum, hcol]

/-- If `Q` has row and column sums `1`, then `(Q - J/N) ^ r = Q ^ r - J/N` for `r ≥ 1`. -/
theorem sub_const_pow [DecidableEq ι] {Q : Matrix ι ι ℝ} (hrow : ∀ a, ∑ b, Q a b = 1)
    (hcol : ∀ b, ∑ a, Q a b = 1) {r : ℕ} (hr : 1 ≤ r) :
    (Q - constMat ι (1 / (Fintype.card ι : ℝ))) ^ r
      = Q ^ r - constMat ι (1 / (Fintype.card ι : ℝ)) := by
  set J := constMat ι (1 / (Fintype.card ι : ℝ)) with hJ
  have hJJ : J * J = J := by
    rcases isEmpty_or_nonempty ι with h | h
    · ext a; exact (h.false a).elim
    · have : (Fintype.card ι : ℝ) ≠ 0 := by positivity
      ext a b
      simp [hJ, Matrix.mul_apply]
  have hQr : ∀ k : ℕ, Q ^ k * J = J := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, mul_constMat hrow, ih]
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r _ ih =>
    rw [pow_succ, ih, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQr, constMat_mul hcol,
      hJJ, ← pow_succ]
    abel

/-- Permuting the columns of a matrix does not change its operator norm. -/
theorem OpBound.comp_perm {M : Matrix ι ι ℝ} {c : ℝ} (h : OpBound M c) (π : Equiv.Perm ι) :
    OpBound (permQ M π) c := by
  intro x
  have h1 : permQ M π *ᵥ x = M *ᵥ (x ∘ π.symm) := by
    ext a
    simp only [mulVec, dotProduct, permQ_apply, Function.comp]
    exact (Equiv.sum_comp π.symm (fun b ↦ M a (π b) * x b)).symm.trans (by simp)
  have h2 : (x ∘ π.symm) ⬝ᵥ (x ∘ π.symm) = x ⬝ᵥ x :=
    Equiv.sum_comp π.symm (fun b ↦ x b * x b)
  rw [h1, ← h2]
  exact h _

/-- If `‖E‖ ≤ c`, `E φ = 0`, `φᵀ E = 0` and `∑ φ² = 1`, then
`‖E + lam • φ φᵀ‖ ≤ max |lam| c` (`c ≥ 0`). -/
theorem OpBound.add_rankOne {E : Matrix ι ι ℝ} {c : ℝ} (h : OpBound E c) (hc : 0 ≤ c) {φ : ι → ℝ}
    (hφ : φ ⬝ᵥ φ = 1) (hE1 : E *ᵥ φ = 0) (hE2 : φ ᵥ* E = 0) (lam : ℝ) :
    OpBound (E + lam • vecMulVec φ φ) (max |lam| c) := by
  intro x
  set t := φ ⬝ᵥ x with ht
  set z : ι → ℝ := x - t • φ with hz
  have hEx : E *ᵥ x = E *ᵥ z := by rw [hz, mulVec_sub, mulVec_smul, hE1]; simp
  have hMx : (E + lam • vecMulVec φ φ) *ᵥ x = E *ᵥ z + (lam * t) • φ := by
    rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, hEx, ← ht]
    ext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  have horth : φ ⬝ᵥ E *ᵥ z = 0 := by rw [dotProduct_mulVec, hE2]; simp
  have hzz : z ⬝ᵥ z = x ⬝ᵥ x - t ^ 2 := by
    simp only [hz, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hφ,
      smul_eq_mul, ← ht, dotProduct_comm x φ]
    ring
  have hnorm : (E *ᵥ z + (lam * t) • φ) ⬝ᵥ (E *ᵥ z + (lam * t) • φ)
      = E *ᵥ z ⬝ᵥ E *ᵥ z + (lam * t) ^ 2 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hφ,
      smul_eq_mul, horth, dotProduct_comm (E *ᵥ z) φ]
    ring
  rw [hMx, hnorm]
  have h1 := h z
  rw [hzz] at h1
  have h0 : 0 ≤ x ⬝ᵥ x - t ^ 2 := hzz ▸ dotProduct_self_nonneg' z
  have hm1 : lam ^ 2 ≤ max |lam| c ^ 2 := by
    rw [← sq_abs lam]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hm2 : c ^ 2 * (x ⬝ᵥ x - t ^ 2) ≤ max |lam| c ^ 2 * (x ⬝ᵥ x - t ^ 2) := by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (le_max_right _ _) 2) h0
  nlinarith [sq_nonneg t, mul_le_mul_of_nonneg_right hm1 (sq_nonneg t)]

end Erdos725Proof.FixedSupport
