import LatinAsymptotics.Tree.PoSemi
import LatinAsymptotics.Upper.InvMoments
import LatinAsymptotics.Upper.DenseCost

/-!
# Binomial against Poisson
-/

open Finset

namespace LatinAsymptotics

theorem binE_smul (s c : ℝ) : ∀ (k : ℕ) (g : ℕ → ℝ), binE s k (fun j ↦ c * g j) = c * binE s k g
  | 0, _ => rfl
  | k + 1, g => by simp only [binE, binE_smul s c k]; ring

theorem binE_abs_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) {g h : ℕ → ℝ} {δ : ℝ}
    (hgh : ∀ j, |g j - h j| ≤ δ) : |binE s k g - binE s k h| ≤ δ := by
  rw [abs_le]
  constructor
  · have := binE_mono hs0 hs1 k (g := fun j ↦ h j + -δ) (h := g) fun j ↦ by
      have := (abs_le.1 (hgh j)).1; linarith
    rw [binE_add, binE_const] at this
    linarith
  · have := binE_mono hs0 hs1 k (g := g) (h := fun j ↦ h j + δ) fun j ↦ by
      have := (abs_le.1 (hgh j)).2; linarith
    rw [binE_add, binE_const] at this
    linarith

theorem poW_zero' (s : ℝ) : poW s 0 = Real.exp (-s) := by simp [poW]

theorem poW_one' (s : ℝ) : poW s 1 = s * Real.exp (-s) := by simp [poW, mul_comm]

/-- A Poisson variable of small mean `s` is a Bernoulli variable up to `2 s²`. -/
theorem poE_bern {s : ℝ} (hs : 0 ≤ s) {c : ℕ → ℝ} {B : ℝ} (hc : ∀ k, |c k| ≤ B) :
    |poE s c - (s * c 1 + (1 - s) * c 0)| ≤ 2 * s ^ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0)
  have hsum := poW_mul_summable hs hc
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hw := (poW_summable s).sum_add_tsum_nat_add 2
  rw [poW_tsum] at hw
  simp only [sum_range_succ, sum_range_zero, zero_add, poW_zero', poW_one'] at hsplit hw
  set T := ∑' i, poW s (i + 2) * c (i + 2) with hT
  set W := ∑' i, poW s (i + 2) with hW
  have hTW : |T| ≤ W * B := by
    have h1 : Summable fun i ↦ poW s (i + 2) * c (i + 2) := (summable_nat_add_iff 2).2 hsum
    have h2 : Summable fun i ↦ poW s (i + 2) * B :=
      ((summable_nat_add_iff 2).2 (poW_summable s)).mul_right B
    have h3 : Summable fun i ↦ poW s (i + 2) * -B :=
      ((summable_nat_add_iff 2).2 (poW_summable s)).mul_right (-B)
    have e3 : -(W * B) = ∑' i, poW s (i + 2) * -B := by rw [tsum_mul_right]; ring
    rw [abs_le, e3, hW, ← tsum_mul_right]
    exact ⟨h3.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (abs_le.1 (hc _)).1
      (poW_nonneg hs _)) h1, h1.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left
      (abs_le.1 (hc _)).2 (poW_nonneg hs _)) h2⟩
  have he : 1 - s ≤ Real.exp (-s) := by have := Real.add_one_le_exp (-s); linarith
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have e : poE s c - (s * c 1 + (1 - s) * c 0)
      = (Real.exp (-s) - (1 - s)) * c 0 + -(s * (1 - Real.exp (-s))) * c 1 + T := by
    rw [poE, ← hsplit]; ring
  have a0 : |(Real.exp (-s) - (1 - s)) * c 0| ≤ (Real.exp (-s) - (1 - s)) * B := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (hc 0) (by linarith)
  have a1 : |-(s * (1 - Real.exp (-s))) * c 1| ≤ s * (1 - Real.exp (-s)) * B := by
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hs (by linarith))]
    exact mul_le_mul_of_nonneg_left (hc 1) (mul_nonneg hs (by linarith))
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have hWe : W = 1 - Real.exp (-s) - s * Real.exp (-s) := by linarith
  have : (Real.exp (-s) - (1 - s)) * B + s * (1 - Real.exp (-s)) * B + W * B
      = 2 * s * (1 - Real.exp (-s)) * B := by rw [hWe]; ring
  have h2 : 2 * s * (1 - Real.exp (-s)) * B ≤ 2 * s ^ 2 * B := by
    have : s * (1 - Real.exp (-s)) ≤ s * s := mul_le_mul_of_nonneg_left (by linarith) hs
    nlinarith
  linarith

/-- Binomial against Poisson, with the remaining Poisson part `mu`. -/
theorem binE_poE {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B) :
    ∀ (n : ℕ) {mu : ℝ}, 0 ≤ mu →
      |binE s n (fun k ↦ poE mu fun i ↦ a (k + i)) - poE (n * s + mu) a| ≤ n * (2 * s ^ 2 * B)
  | 0, mu, _ => by simp [binE]
  | n + 1, mu, hmu => by
    have ih := binE_poE hs0 hs1 ha n (mu := s + mu) (by linarith)
    have e : binE s (n + 1) (fun k ↦ poE mu fun i ↦ a (k + i))
        = binE s n fun k ↦ s * (poE mu fun i ↦ a (k + 1 + i))
            + (1 - s) * poE mu fun i ↦ a (k + i) := by
      rw [binE_add, binE_smul, binE_smul]; rfl
    have st : ∀ k, |(s * (poE mu fun i ↦ a (k + 1 + i)) + (1 - s) * poE mu fun i ↦ a (k + i))
        - poE (s + mu) fun i ↦ a (k + i)| ≤ 2 * s ^ 2 * B := fun k ↦ by
      have h := poE_bern hs0 (c := fun j ↦ poE mu fun i ↦ a (k + (j + i))) (B := B)
        fun j ↦ poE_abs_le hmu fun i ↦ ha _
      rw [← poE_add hs0 hmu (b := fun i ↦ a (k + i)) (fun i ↦ ha _)] at h
      rw [abs_sub_comm]
      simpa [add_assoc] using h
    have h1 := binE_abs_sub_le hs0 hs1 n st
    rw [← e] at h1
    have e2 : ((n + 1 : ℕ) : ℝ) * s + mu = n * s + (s + mu) := by push_cast; ring
    rw [e2]
    calc |binE s (n + 1) (fun k ↦ poE mu fun i ↦ a (k + i)) - poE (n * s + (s + mu)) a|
        ≤ |binE s (n + 1) (fun k ↦ poE mu fun i ↦ a (k + i))
            - binE s n fun k ↦ poE (s + mu) fun i ↦ a (k + i)|
          + |binE s n (fun k ↦ poE (s + mu) fun i ↦ a (k + i)) - poE (n * s + (s + mu)) a| :=
          abs_sub_le _ _ _
      _ ≤ 2 * s ^ 2 * B + n * (2 * s ^ 2 * B) := add_le_add h1 ih
      _ = ((n + 1 : ℕ) : ℝ) * (2 * s ^ 2 * B) := by push_cast; ring

theorem poE_zero (a : ℕ → ℝ) : poE 0 a = a 0 := by
  rw [poE, tsum_eq_single 0 fun k hk ↦ by simp [poW, hk]]
  simp [poW]

/-- Binomial against Poisson with the same mean. -/
theorem binE_poE' {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B)
    (n : ℕ) : |binE s n a - poE (n * s) a| ≤ n * (2 * s ^ 2 * B) := by
  have := binE_poE hs0 hs1 ha n (mu := 0) le_rfl
  simpa [poE_zero] using this

/-- Changing the mean of a Poisson variable. -/
theorem poE_shift {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B) :
    |poE (t + x) a - poE x a| ≤ 2 * t * B + 2 * t ^ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (ha 0)
  rw [poE_add ht hx ha]
  set c : ℕ → ℝ := fun j ↦ poE x fun i ↦ a (j + i) with hc
  have hcB : ∀ j, |c j| ≤ B := fun j ↦ poE_abs_le hx fun i ↦ ha _
  have hc0 : c 0 = poE x a := by simp [hc]
  have h1 := poE_bern ht hcB
  have h2 : |t * c 1 + (1 - t) * c 0 - c 0| ≤ 2 * t * B := by
    rw [show t * c 1 + (1 - t) * c 0 - c 0 = t * (c 1 - c 0) by ring, abs_mul, abs_of_nonneg ht]
    have := abs_sub (c 1) (c 0)
    have := hcB 0
    have := hcB 1
    nlinarith
  rw [← hc0]
  have := abs_sub_le (poE t c) (t * c 1 + (1 - t) * c 0) (c 0)
  linarith

end LatinAsymptotics
