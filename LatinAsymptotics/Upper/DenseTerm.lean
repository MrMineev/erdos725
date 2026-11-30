import LatinAsymptotics.Upper.DenseConsts

/-!
# Dense row bound: Steps C and D

The two expectations `E[T'_w / (N M_w)]` of the proof of Proposition "dense", in the form of sums
over the columns `x` counted by `T'_w`.
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {ι : Type*} [DecidableEq ι]

theorem sqrt_mul_le_right {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) : √(a * b) ≤ b := by
  calc √(a * b) ≤ √(b * b) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hab hb)
    _ = b := Real.sqrt_mul_self hb

theorem RowConst.kappa0_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (d : ℕ) : 0 ≤ kappa0 s d :=
  binE_nonneg hs0 hs1 _ _ fun _ ↦ sq_nonneg _

theorem RowConst.kappa_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (d : ℕ) : 0 ≤ kappa s d :=
  binE_nonneg hs0 hs1 _ _ fun _ ↦ sq_nonneg _

/-- **Step D.** -/
theorem dense_stepD {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 3 ≤ d) {V I₁ I₂ : Finset ι}
    (h₁ : I₁ ⊆ V) (h₂ : I₂ ⊆ V) (hc₁ : I₁.card = d - 1) (hc₂ : I₂.card = d - 1) {m : ℝ}
    (hV : (V.card : ℝ) = m - 1) :
    ∑ x ∈ V \ I₂, Eb s V (fun U ↦ if x ∈ U then
        1 / (1 + ((U ∩ I₁).card : ℝ)) * (1 / (1 + ((U ∩ I₂).card : ℝ))) else 0)
      ≤ e1 s d * (s * (m - 2 * d + 1) * e1 s d + 1 - e1 s d)
        + (I₁ ∩ I₂).card * (s * (e1 s d * (e1 s d - e2 s d)
          + s * (1 - s) * (m - d) * kappa0 s d)) := by
  have h := Eb_sum_mem_pair_le hs0 hs1 h₁ h₂ (fun j : ℕ ↦ 1 / (1 + (j : ℝ)))
    (fun j : ℕ ↦ 1 / (1 + (j : ℝ)))
  refine h.trans ?_
  rw [hc₁, hc₂]
  have E1 : binE s (d - 1) (fun j : ℕ ↦ 1 / (1 + (j : ℝ))) = e1 s d := rfl
  have E2 : binE s (d - 1 - 1) (fun j : ℕ ↦ 1 / (1 + ((j + 1 : ℕ) : ℝ))) = e2 s d := shift_e2 s d
  have K0 : Dsq s (d - 1 - 1) (fun j : ℕ ↦ 1 / (1 + (j : ℝ))) = kappa0 s d := rfl
  have K : Dsq s (d - 1 - 1 - 1) (fun j : ℕ ↦ 1 / (1 + ((j + 1 : ℕ) : ℝ))) = kappa s d :=
    shift_kappa s d
  rw [E1, E2, K0, K]
  have hk0 := kappa0_nonneg hs0 hs1 d
  have hk := kappa_nonneg hs0 hs1 d
  have hkk := kappa_le_kappa0 hs0 hs1 hd
  rw [Real.sqrt_mul_self hk0]
  have hsq := sqrt_mul_le_right hkk hk0
  have hsub : I₁ \ I₂ ⊆ V \ I₂ := sdiff_subset_sdiff h₁ subset_rfl
  have hAB : ((I₁ \ I₂).card : ℝ) ≤ (V \ I₂).card := by exact_mod_cast card_le_card hsub
  have hA : ((V \ I₂).card : ℝ) = m - d := by
    rw [card_sdiff_of_subset h₂, Nat.cast_sub (card_le_card h₂), hV, hc₂,
      Nat.cast_sub (by omega)]
    push_cast; ring
  have hB : ((I₁ \ I₂).card : ℝ) = (d : ℝ) - 1 - (I₁ ∩ I₂).card := by
    have := card_sdiff_add_card_inter I₁ I₂
    have h' : ((I₁ \ I₂).card : ℝ) + (I₁ ∩ I₂).card = I₁.card := by exact_mod_cast this
    rw [hc₁, Nat.cast_sub (by omega)] at h'
    push_cast at h'; linarith
  set c : ℝ := ((I₁ ∩ I₂).card : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  set B : ℝ := ((I₁ \ I₂).card : ℝ)
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  rw [hA] at hAB ⊢
  have ht : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.2 hs1)
  have he := e2_eq s (show 2 ≤ d by omega)
  have step : B * (e2 s d * e1 s d + c * (s * (1 - s)) * √(kappa s d * kappa0 s d))
      ≤ B * (e2 s d * e1 s d + c * (s * (1 - s)) * kappa0 s d) :=
    mul_le_mul_of_nonneg_left
      (by have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hc ht); linarith) hB0
  have step' := mul_le_mul_of_nonneg_left step hs0
  have key : s * (((m - d) - B) * (e1 s d * e1 s d + c * (s * (1 - s)) * kappa0 s d)
        + B * (e2 s d * e1 s d + c * (s * (1 - s)) * kappa0 s d))
      = e1 s d * (s * (m - 2 * d + 1) * e1 s d + 1 - e1 s d)
        + c * (s * (e1 s d * (e1 s d - e2 s d) + s * (1 - s) * (m - d) * kappa0 s d)) := by
    rw [hB]
    linear_combination (e1 s d) * he
  linarith

/-- **Step C** (after conditioning on `ξ_{π(w)} = 1`). -/
theorem dense_stepC {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 4 ≤ d) {V I₁ I₂ : Finset ι}
    (h₁ : I₁ ⊆ V) (h₂ : I₂ ⊆ V) (hc₁ : I₁.card = d - 2) (hc₂ : I₂.card = d - 2) {m : ℝ}
    (hV : (V.card : ℝ) = m - 2) :
    ∑ x ∈ V \ I₂, Eb s V (fun U ↦ if x ∈ U then
        1 / (2 + ((U ∩ I₁).card : ℝ)) * (1 / (2 + ((U ∩ I₂).card : ℝ))) else 0)
      ≤ e2 s d * (s * (m - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
        + (I₁ ∩ I₂).card * (s * (e2 s d * (e2 s d - e3 s d)
          + s * (1 - s) * (m - d) * kappa s d)) := by
  have h := Eb_sum_mem_pair_le hs0 hs1 h₁ h₂ (fun j : ℕ ↦ 1 / (2 + (j : ℝ)))
    (fun j : ℕ ↦ 1 / (2 + (j : ℝ)))
  refine h.trans ?_
  rw [hc₁, hc₂]
  have E1 : binE s (d - 2) (fun j : ℕ ↦ 1 / (2 + (j : ℝ))) = e2 s d := rfl
  have E2 : binE s (d - 2 - 1) (fun j : ℕ ↦ 1 / (2 + ((j + 1 : ℕ) : ℝ))) = e3 s d := shift_e3 s d
  have K0 : Dsq s (d - 2 - 1) (fun j : ℕ ↦ 1 / (2 + (j : ℝ))) = kappa s d := rfl
  have K : Dsq s (d - 2 - 1 - 1) (fun j : ℕ ↦ 1 / (2 + ((j + 1 : ℕ) : ℝ))) = kappa3 s d :=
    shift_kappa3 s d
  rw [E1, E2, K0, K]
  have hk0 := kappa_nonneg hs0 hs1 d
  have hkk := kappa3_le_kappa hs0 hs1 hd
  rw [Real.sqrt_mul_self hk0]
  have hsq := sqrt_mul_le_right hkk hk0
  have hsub : I₁ \ I₂ ⊆ V \ I₂ := sdiff_subset_sdiff h₁ subset_rfl
  have hAB : ((I₁ \ I₂).card : ℝ) ≤ (V \ I₂).card := by exact_mod_cast card_le_card hsub
  have hA : ((V \ I₂).card : ℝ) = m - d := by
    rw [card_sdiff_of_subset h₂, Nat.cast_sub (card_le_card h₂), hV, hc₂,
      Nat.cast_sub (by omega)]
    push_cast; ring
  have hB : ((I₁ \ I₂).card : ℝ) = (d : ℝ) - 2 - (I₁ ∩ I₂).card := by
    have := card_sdiff_add_card_inter I₁ I₂
    have h' : ((I₁ \ I₂).card : ℝ) + (I₁ ∩ I₂).card = I₁.card := by exact_mod_cast this
    rw [hc₁, Nat.cast_sub (by omega)] at h'
    push_cast at h'; linarith
  set c : ℝ := ((I₁ ∩ I₂).card : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  set B : ℝ := ((I₁ \ I₂).card : ℝ)
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  rw [hA] at hAB ⊢
  have ht : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.2 hs1)
  have he := e3_eq s (show 3 ≤ d by omega)
  have step : B * (e3 s d * e2 s d + c * (s * (1 - s)) * √(kappa3 s d * kappa s d))
      ≤ B * (e3 s d * e2 s d + c * (s * (1 - s)) * kappa s d) :=
    mul_le_mul_of_nonneg_left
      (by have := mul_le_mul_of_nonneg_left hsq (mul_nonneg hc ht); linarith) hB0
  have step' := mul_le_mul_of_nonneg_left step hs0
  have key : s * (((m - d) - B) * (e2 s d * e2 s d + c * (s * (1 - s)) * kappa s d)
        + B * (e3 s d * e2 s d + c * (s * (1 - s)) * kappa s d))
      = e2 s d * (s * (m - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
        + c * (s * (e2 s d * (e2 s d - e3 s d) + s * (1 - s) * (m - d) * kappa s d)) := by
    rw [hB]
    linear_combination (e2 s d) * he
  linarith

end LatinAsymptotics
