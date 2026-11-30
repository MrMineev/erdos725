import LatinAsymptotics.Upper.RowBound

/-!
# The constants of the row bound (Section 6 of the paper), elementary part

`(d-1) s e_2 = 1 - e_1`, the bound `1/𝓔 ≤ 1 + (d-1) s` of eq. (b), and the trivial halves of
eq. (kappa): `κ ≤ 1/36`, `κ_0 ≤ 1/4`.
-/

open Finset

namespace LatinAsymptotics

open RowConst

theorem binE_le_const {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {c : ℝ} :
    ∀ k (g : ℕ → ℝ), (∀ j, g j ≤ c) → binE s k g ≤ c
  | 0, g, hg => hg 0
  | k + 1, g, hg => by
    have h1 := binE_le_const hs0 hs1 k (fun j ↦ g (j + 1)) (fun j ↦ hg _)
    have h2 := binE_le_const hs0 hs1 k g hg
    simp only [binE]
    nlinarith

/-- Step 2 of Proposition "row": `(d-1) s e_2 = 1 - e_1`. -/
theorem RowConst.e2_eq (s : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) - 1) * s * e2 s d = 1 - e1 s d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have h := binE_mul_self s k (fun j ↦ 1 / (1 + (j : ℝ)))
  have h1 : binE s (k + 1) (fun j ↦ (j : ℝ) * (1 / (1 + (j : ℝ))))
      = binE s (k + 1) (fun _ ↦ 1) - binE s (k + 1) (fun j ↦ 1 / (1 + (j : ℝ))) := by
    rw [← binE_sub]
    congr 1
    funext j
    have : (1 : ℝ) + j ≠ 0 := by positivity
    field_simp
    ring
  rw [h1, binE_one] at h
  unfold e1 e2
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega]
  rw [h]
  have : ∀ j : ℕ, (1 : ℝ) / (1 + ((j + 1 : ℕ) : ℝ)) = 1 / (2 + (j : ℝ)) := fun j ↦ by
    push_cast; ring_nf
  simp only [this]
  push_cast
  ring

/-- Eq. (b): `1 ≤ (1 + (d-1) s) 𝓔(s)`. -/
theorem RowConst.one_le_mul_cE {s : ℝ} (hs0 : 0 ≤ s) {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ (1 + ((d : ℝ) - 1) * s) * cE s d := by
  have h := RowConst.e2_eq s hd
  have hd' : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set a := ((d : ℝ) - 1) * s with ha
  have ha0 : 0 ≤ a := mul_nonneg hd' hs0
  unfold cE
  rw [← ha]
  have h1 : e1 s d + a * e2 s d = 1 := by linarith
  nlinarith [mul_nonneg ha0 (sq_nonneg (e1 s d - e2 s d))]

theorem RowConst.kappa_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (d : ℕ) : kappa s d ≤ 1 / 36 := by
  refine binE_le_const hs0 hs1 _ _ fun j ↦ ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e : (1 : ℝ) / (2 + ((j + 1 : ℕ) : ℝ)) - 1 / (2 + (j : ℝ))
      = -(1 / ((2 + (j : ℝ)) * (3 + (j : ℝ)))) := by
    push_cast; field_simp; ring
  rw [e, neg_sq, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hj hj]

theorem RowConst.kappa0_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (d : ℕ) : kappa0 s d ≤ 1 / 4 := by
  refine binE_le_const hs0 hs1 _ _ fun j ↦ ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e : (1 : ℝ) / (1 + ((j + 1 : ℕ) : ℝ)) - 1 / (1 + (j : ℝ))
      = -(1 / ((1 + (j : ℝ)) * (2 + (j : ℝ)))) := by
    push_cast; field_simp; ring
  rw [e, neg_sq, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_nonneg hj hj]

end LatinAsymptotics
