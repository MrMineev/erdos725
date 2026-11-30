import Erdos725Proof.SpectralInv

/-!
# Section 8, Lemma `lem:Xp`: exchangeability over all vertices

`Spectral.xp_of_mu` is the form of Lemma `lem:Xp` used for Corollary `cor:four`: if
`(n - 3) μ_K(Π) ≤ c μ_K(Z)` (which in the applications follows from the invariance of `μ_K`
under all relabellings, `Spectral.Wt_act`, and the double counting `Spectral.sum_Wt_le`), then
`P_K(Π) ≤ 3.2 c P_K(Z) / (n - 3) + e^{-n}`.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

variable {m n : ℕ}

/-- A property of rectangles in the columns `C` and the symbols `S`: it is invariant under the
relabellings fixing `C` and `S` pointwise. -/
def InLabels (C S : Finset (Fin n)) (P : PRect m n → Prop) : Prop :=
  ∀ π π' : Equiv.Perm (Fin n), (∀ c ∈ C, π c = c) → (∀ s ∈ S, π' s = s) →
    ∀ R, IsLatin R → (P (act π π' R) ↔ P R)

/-- **Lemma `lem:Xp` (exchangeability over all vertices)**, from a bound under `μ_K`. -/
theorem xp_of_mu : ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ m : ℕ, 1 ≤ m → m < n →
    (n : ℝ) ^ (11 / 20 : ℝ) ≤ ((n - m : ℕ) : ℝ) → ∀ J : ℕ, J ≤ n - 1 →
    ∀ CP SP CZ SZ : Finset (Fin n), CP.card ≤ 4 → SP.card ≤ 4 → CP.card ≤ n - J →
    SP.card ≤ n - J → (∀ c ∈ CP, J ≤ c.val) → (∀ s ∈ SP, J ≤ s.val) →
    CZ.card ≤ 4 → SZ.card ≤ 4 → CZ.card ≤ n - J →
    SZ.card ≤ n - J → (∀ c ∈ CZ, J ≤ c.val) → (∀ s ∈ SZ, J ≤ s.val) →
    ∀ P Z : PRect m n → Prop, InLabels CP SP P → InLabels CZ SZ Z →
    ∀ c : ℝ, 0 ≤ c → c ≤ 4 → ((n : ℝ) - 3) * Wt J P ≤ c * Wt J Z →
      Setting.prob J P ≤ 3.2 * c * Setting.prob J Z / ((n : ℝ) - 3) + Real.exp (-(n : ℝ)) := by
  obtain ⟨n₃, h₃⟩ := transfer_bounds
  refine ⟨max n₃ 8, fun n hn m hm1 hmn hd J hJ CP SP CZ SZ p1 p2 p3 p4 p5 p6 z1 z2 z3 z4 z5 z6
    P Z hP hZ c hc0 hc4 hμ ↦ ?_⟩
  have hn3 : n₃ ≤ n := (le_max_left _ _).trans hn
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  obtain ⟨hw0, hP1, -⟩ := h₃ n hn3 m hm1 hmn hd J hJ CP SP p1 p2 p3 p4 p5 p6 P hP
  obtain ⟨-, -, hZ2⟩ := h₃ n hn3 m hm1 hmn hd J hJ CZ SZ z1 z2 z3 z4 z5 z6 Z hZ
  set w := Wt (m := m) (n := n) J (fun _ ↦ True) with hw
  set e2 := Real.exp (-2 * (n : ℝ)) with he2
  have hn3' : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hx : Wt J P / w ≤ c * (Wt J Z / w) / ((n : ℝ) - 3) := by
    rw [le_div_iff₀ hn3', ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hw0]
    linarith
  have hZ0 : 0 ≤ Setting.prob J Z := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he20 : 0 < e2 := Real.exp_pos _
  have hcn : c / ((n : ℝ) - 3) ≤ 1 := by rw [div_le_one hn3']; linarith
  have hcn0 : 0 ≤ c / ((n : ℝ) - 3) := div_nonneg hc0 hn3'.le
  have hee : 9 * e2 ≤ Real.exp (-(n : ℝ)) := by
    have h1 : e2 = Real.exp (-(n : ℝ)) * Real.exp (-(n : ℝ)) := by
      rw [he2, ← Real.exp_add]; ring_nf
    have h2 : Real.exp (-(n : ℝ)) ≤ 1 / 9 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (n : ℝ)])
    have h3 := Real.exp_pos (-(n : ℝ))
    rw [h1]; nlinarith
  have step : Wt J P / w ≤ c / ((n : ℝ) - 3) * (16 / 9 * Setting.prob J Z + e2) := by
    calc Wt J P / w ≤ c * (Wt J Z / w) / ((n : ℝ) - 3) := hx
      _ = c / ((n : ℝ) - 3) * (Wt J Z / w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 hcn0
  have e : 3.2 * c * Setting.prob J Z / ((n : ℝ) - 3)
      = 3.2 * (c / ((n : ℝ) - 3) * Setting.prob J Z) := by ring
  rw [e]
  have hq : 0 ≤ c / ((n : ℝ) - 3) * Setting.prob J Z := mul_nonneg hcn0 hZ0
  have hq2 : c / ((n : ℝ) - 3) * e2 ≤ e2 := by nlinarith
  calc Setting.prob J P ≤ 16 / 9 * (Wt J P / w) + e2 := hP1
    _ ≤ 16 / 9 * (c / ((n : ℝ) - 3) * (16 / 9 * Setting.prob J Z + e2)) + e2 := by linarith
    _ ≤ 3.2 * (c / ((n : ℝ) - 3) * Setting.prob J Z) + 9 * e2 := by nlinarith
    _ ≤ _ := by linarith

end Erdos725Proof.Spectral
