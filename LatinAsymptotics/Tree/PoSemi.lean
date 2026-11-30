import LatinAsymptotics.Tree.Poisson

/-!
# The Poisson semigroup on bounded sequences
-/

open Finset

namespace LatinAsymptotics

/-- The Poisson expectation of a sequence. -/
noncomputable def poE (lam : ℝ) (a : ℕ → ℝ) : ℝ := ∑' k, poW lam k * a k

theorem poE_abs_le {lam : ℝ} (h : 0 ≤ lam) {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B) :
    |poE lam a| ≤ B := by
  have hs := poW_mul_summable h ha
  have hB : ∑' k, poW lam k * B = B := by rw [tsum_mul_right, poW_tsum, one_mul]
  have hsB : Summable fun k ↦ poW lam k * B := (poW_summable lam).mul_right B
  have hsB' : Summable fun k ↦ poW lam k * -B := (poW_summable lam).mul_right (-B)
  rw [abs_le]
  constructor
  · rw [show -B = ∑' k, poW lam k * -B by rw [tsum_mul_right, poW_tsum, one_mul]]
    exact hsB'.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (abs_le.1 (ha k)).1
      (poW_nonneg h k)) hs
  · rw [← hB]
    exact hs.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (abs_le.1 (ha k)).2
      (poW_nonneg h k)) hsB

theorem poW_add (x y : ℝ) (k : ℕ) :
    poW (x + y) k = ∑ p ∈ antidiagonal k, poW x p.1 * poW y p.2 := by
  unfold poW
  rw [neg_add, Real.exp_add, (Commute.all x y).add_pow', sum_div, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  have hk : p.1 + p.2 = k := mem_antidiagonal.1 hp
  have hf : ((k.choose p.1 : ℕ) : ℝ) * p.1.factorial * p.2.factorial = k.factorial := by
    rw [← hk, Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  have h1 : (p.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (p.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [nsmul_eq_mul, ← hf]
  have h4 : ((k.choose p.1 : ℕ) : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul, zero_mul] at hf; exact h3 hf.symm
  field_simp

/-- The Poisson semigroup. -/
theorem poE_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {b : ℕ → ℝ} {B : ℝ} (hb : ∀ k, |b k| ≤ B) :
    poE (x + y) b = poE x fun j ↦ poE y fun i ↦ b (j + i) := by
  set F : ℕ × ℕ → ℝ := fun p ↦ poW x p.1 * poW y p.2 * b (p.1 + p.2) with hF
  have hsum : Summable F := by
    refine Summable.of_norm_bounded
      (((poW_summable x).mul_of_nonneg (poW_summable y) (poW_nonneg hx) (poW_nonneg hy)).mul_right
        B) fun p ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (poW_nonneg hx _) (poW_nonneg hy _))]
    exact mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (poW_nonneg hx _) (poW_nonneg hy _))
  have e1 : poE (x + y) b = ∑' p, F p := by
    obtain ⟨eqv, heqv⟩ : ∃ e : (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ,
        e = Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd := ⟨_, rfl⟩
    rw [← eqv.tsum_eq F, Summable.tsum_sigma' (f := fun c ↦ F (eqv c))
        (fun n ↦ (hasSum_fintype _).summable) (eqv.summable_iff.2 hsum)]
    show ∑' k, poW (x + y) k * b k = _
    refine tsum_congr fun k ↦ ?_
    rw [tsum_fintype, poW_add, sum_mul, ← sum_coe_sort (antidiagonal k)]
    refine sum_congr rfl fun p _ ↦ ?_
    have hk : p.1.1 + p.1.2 = k := mem_antidiagonal.1 p.2
    simp [hF, heqv, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd, hk]
  rw [e1, hsum.tsum_prod' fun j ↦ ((poW_mul_summable hy (a := fun i ↦ b (j + i))
    fun i ↦ hb _).mul_left (poW x j)).congr fun i ↦ by simp [hF, mul_assoc]]
  refine tsum_congr fun j ↦ ?_
  show _ = poW x j * ∑' i, poW y i * b (j + i)
  rw [← tsum_mul_left]
  exact tsum_congr fun i ↦ by simp [hF, mul_assoc]

end LatinAsymptotics
