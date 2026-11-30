import LatinAsymptotics.Upper.Consts

/-!
# Binomial inverse moments (Section 6 of the paper)

`E ∏_{i=1}^r 1/(B_k + i) ≤ 1 / ((k+1)⋯(k+r) s^r)`.
-/

open Finset

namespace LatinAsymptotics

theorem binE_mono {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) {g h : ℕ → ℝ} (hgh : ∀ j, g j ≤ h j) :
    binE s k g ≤ binE s k h := by
  have := binE_nonneg hs0 hs1 k (fun j ↦ h j - g j) fun j ↦ sub_nonneg.2 (hgh j)
  rw [binE_sub] at this
  linarith

/-- `g_r(j) = 1 / ((j+1)⋯(j+r))`. -/
noncomputable def invProd (r : ℕ) (j : ℕ) : ℝ := 1 / ∏ i ∈ range r, ((j : ℝ) + i + 1)

theorem invProd_nonneg (r j : ℕ) : 0 ≤ invProd r j :=
  div_nonneg zero_le_one (prod_nonneg fun i _ ↦ by positivity)

theorem binE_invProd_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ r k : ℕ, (∏ i ∈ range r, ((k : ℝ) + i + 1)) * s ^ r * binE s k (invProd r) ≤ 1
  | 0, k => by
    have : invProd 0 = fun _ ↦ (1 : ℝ) := by funext j; simp [invProd]
    simp [this, binE_one]
  | r + 1, k => by
    let h : ℕ → ℝ := fun j ↦ if j = 0 then 0 else invProd (r + 1) (j - 1)
    have hmul := binE_mul_self s k h
    have h1 : (fun j ↦ h (j + 1)) = invProd (r + 1) := by funext j; simp [h]
    rw [h1] at hmul
    have h2 : ∀ j : ℕ, (j : ℝ) * h j ≤ invProd r j := by
      intro j
      cases j with
      | zero => simpa [h] using invProd_nonneg r 0
      | succ m =>
        refine le_of_eq ?_
        simp only [h, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, invProd]
        rw [prod_range_succ']
        have hp : (∏ i ∈ range r, ((m : ℝ) + ((i + 1 : ℕ) : ℝ) + 1)) ≠ 0 :=
          (prod_pos fun i _ ↦ by positivity).ne'
        have hm : ((m : ℝ) + ((0 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have e : ∏ i ∈ range r, (((m + 1 : ℕ) : ℝ) + (i : ℝ) + 1)
            = ∏ i ∈ range r, ((m : ℝ) + ((i + 1 : ℕ) : ℝ) + 1) :=
          prod_congr rfl fun i _ ↦ by push_cast; ring
        rw [e]
        field_simp
        push_cast
        ring
    have h3 : ((k : ℝ) + 1) * s * binE s k (invProd (r + 1)) ≤ binE s (k + 1) (invProd r) := by
      rw [← hmul]; exact binE_mono hs0 hs1 _ h2
    have ih := binE_invProd_le hs0 hs1 r (k + 1)
    have e : ∏ i ∈ range (r + 1), ((k : ℝ) + i + 1)
        = (∏ i ∈ range r, (((k + 1 : ℕ) : ℝ) + i + 1)) * ((k : ℝ) + 1) := by
      rw [prod_range_succ']
      congr 1
      · exact prod_congr rfl fun i _ ↦ by push_cast; ring
      · simp
    have hP : 0 ≤ (∏ i ∈ range r, (((k + 1 : ℕ) : ℝ) + i + 1)) * s ^ r :=
      mul_nonneg (prod_nonneg fun i _ ↦ by positivity) (pow_nonneg hs0 r)
    calc (∏ i ∈ range (r + 1), ((k : ℝ) + i + 1)) * s ^ (r + 1) * binE s k (invProd (r + 1))
        = ((∏ i ∈ range r, (((k + 1 : ℕ) : ℝ) + i + 1)) * s ^ r)
            * (((k : ℝ) + 1) * s * binE s k (invProd (r + 1))) := by rw [e]; ring
      _ ≤ ((∏ i ∈ range r, (((k + 1 : ℕ) : ℝ) + i + 1)) * s ^ r)
            * binE s (k + 1) (invProd r) := mul_le_mul_of_nonneg_left h3 hP
      _ ≤ 1 := ih

end LatinAsymptotics
