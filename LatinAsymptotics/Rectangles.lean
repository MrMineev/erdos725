import LatinAsymptotics.LowerBound
import LatinAsymptotics.Upper.Uncond
import LatinAsymptotics.Tree.PoFinal

/-!
# Latin rectangles

For `k ≤ n` the number `Erdos725.L k n` of `k × n` Latin rectangles satisfies
`∏_{d = n-k+1}^{n} P_d ≤ L(k,n) ≤ L(n,n) / ∏_{d = 1}^{n-k} P_d`, where
`P_d = d^n · d!/d^d · ((d-1)/d)^((d-1)(n-d))`. With the asymptotics of `L(n,n)` this gives
`ln L(k,n) = ∑_{d = n-k+1}^{n} ln P_d + o(n ln n)` uniformly in `k ≤ n`.
-/

open Filter Asymptotics Finset

namespace LatinAsymptotics

/-- `P_d = d^n · d!/d^d · ((d-1)/d)^((d-1)(n-d))`: the lower bound for the number of ways to add
a row to a Latin rectangle with `n` columns in which every column has `d` unused symbols. -/
noncomputable def rectP (n d : ℕ) : ℝ :=
  (d : ℝ) ^ n * ((d.factorial : ℝ) / (d : ℝ) ^ d) * (((d : ℝ) - 1) / d) ^ ((d - 1) * (n - d))

theorem rectP_eq_rowBound (n d : ℕ) (h : d ≤ n) : rectP n d = rowBound n d := by
  rw [rowBound_eq n d h]
  unfold rectP gurvitsG
  rw [pow_mul]

theorem rectP_pos (n d : ℕ) (hd : 0 < d) (h : d ≤ n) : 0 < rectP n d := by
  rw [rectP_eq_rowBound n d h]
  exact rowBound_pos n d hd

theorem prod_rectP_eq (n : ℕ) (s : Finset ℕ) :
    ∏ j ∈ s, rectP n (n - j) = ∏ j ∈ s, rowBound n (n - j) :=
  prod_congr rfl fun j _ ↦ rectP_eq_rowBound n (n - j) (Nat.sub_le n j)

/-- Lower bound: `∏_{d = n-k+1}^{n} P_d ≤ L(k,n)`. -/
theorem rect_lower (n k : ℕ) (hk : k ≤ n) :
    ∏ j ∈ range k, rectP n (n - j) ≤ (Erdos725.L k n : ℝ) := by
  rw [prod_rectP_eq]
  exact L_ge_prod_aux n k hk

theorem L_mul_prod_le_aux (n k m : ℕ) (hkm : k ≤ m) (hm : m ≤ n) :
    (Erdos725.L k n : ℝ) * ∏ j ∈ Ico k m, rowBound n (n - j) ≤ (Erdos725.L m n : ℝ) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [prod_Ico_succ_top hkm, ← mul_assoc]
    have h1 := ih (by omega)
    have h2 := L_succ_ge n m (by omega)
    have h3 : 0 < rowBound n (n - m) := rowBound_pos n _ (by omega)
    exact (mul_le_mul_of_nonneg_right h1 h3.le).trans h2

/-- Upper bound: `L(k,n) · ∏_{d = 1}^{n-k} P_d ≤ L(n,n)`. -/
theorem rect_upper (n k : ℕ) (hk : k ≤ n) :
    (Erdos725.L k n : ℝ) * ∏ j ∈ Ico k n, rectP n (n - j) ≤ (Erdos725.L n n : ℝ) := by
  rw [prod_rectP_eq]
  exact L_mul_prod_le_aux n k n hk le_rfl

theorem prod_rectP_pos (n : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, j < n) :
    0 < ∏ j ∈ s, rectP n (n - j) :=
  prod_pos fun j hj ↦ rectP_pos n (n - j) (by have := hs j hj; omega) (Nat.sub_le n j)

theorem rect_L_pos (n k : ℕ) (hk : k ≤ n) : (0 : ℝ) < Erdos725.L k n :=
  lt_of_lt_of_le (prod_rectP_pos n _ fun j hj ↦ by have := mem_range.1 hj; omega)
    (rect_lower n k hk)

theorem log_prod_rectP (n : ℕ) (s : Finset ℕ) (hs : ∀ j ∈ s, j < n) :
    Real.log (∏ j ∈ s, rectP n (n - j)) = ∑ j ∈ s, Real.log (rectP n (n - j)) :=
  Real.log_prod fun j hj ↦
    (rectP_pos n (n - j) (by have := hs j hj; omega) (Nat.sub_le n j)).ne'

/-- The sandwich in logarithmic form: the error for `k × n` rectangles is nonnegative and at most
the error for `n × n` squares. -/
theorem rect_log_sandwich (n k : ℕ) (hk : k ≤ n) :
    0 ≤ Real.log (Erdos725.L k n : ℝ) - ∑ j ∈ range k, Real.log (rectP n (n - j)) ∧
    Real.log (Erdos725.L k n : ℝ) - ∑ j ∈ range k, Real.log (rectP n (n - j))
      ≤ Real.log (Erdos725.L n n : ℝ) - ∑ j ∈ range n, Real.log (rectP n (n - j)) := by
  have hr : ∀ j ∈ range k, j < n := fun j hj ↦ by have := mem_range.1 hj; omega
  have hI : ∀ j ∈ Ico k n, j < n := fun j hj ↦ (mem_Ico.1 hj).2
  have hLk := rect_L_pos n k hk
  constructor
  · rw [sub_nonneg, ← log_prod_rectP n _ hr]
    exact Real.log_le_log (prod_rectP_pos n _ hr) (rect_lower n k hk)
  · have h := Real.log_le_log (mul_pos hLk (prod_rectP_pos n _ hI)) (rect_upper n k hk)
    rw [Real.log_mul hLk.ne' (prod_rectP_pos n _ hI).ne', log_prod_rectP n _ hI] at h
    have hsplit := sum_range_add_sum_Ico (fun j ↦ Real.log (rectP n (n - j))) hk
    linarith

theorem sum_log_rectP_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (Real.log n - 2) + 3 / 2 * (n : ℝ) * Real.log n - n
      ≤ ∑ j ∈ range n, Real.log (rectP n (n - j)) := by
  have h := log_prod_rowBound n hn
  rw [← prod_rectP_eq, log_prod_rectP n _ fun j hj ↦ mem_range.1 hj] at h
  exact h

/-- Explicit version: for all `1 ≤ k ≤ n`,
`0 ≤ ln L(k,n) - ∑_{d = n-k+1}^{n} ln P_d ≤ (303/2) n ln n + 194 n`. -/
theorem rect_log_explicit (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    0 ≤ Real.log (Erdos725.L k n : ℝ) - ∑ j ∈ range k, Real.log (rectP n (n - j)) ∧
    Real.log (Erdos725.L k n : ℝ) - ∑ j ∈ range k, Real.log (rectP n (n - j))
      ≤ 303 / 2 * (n : ℝ) * Real.log n + 194 * n := by
  obtain ⟨h0, h1⟩ := rect_log_sandwich n k hk
  refine ⟨h0, h1.trans ?_⟩
  have h2 := (log_L_two_sided n hn).2
  have h3 := sum_log_rectP_ge n hn
  linarith

/-- For Latin rectangles, uniformly in the number `k ≤ n` of rows,
`ln L(k,n) = ∑_{d = n-k+1}^{n} ln P_d + o(n ln n)`. -/
theorem rect_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |Real.log (Erdos725.L k n : ℝ) - ∑ j ∈ range k, Real.log (rectP n (n - j))|
        ≤ ε * ((n : ℝ) * Real.log n) := by
  have hmain := (isLittleO_iff.1 mainStatement) (half_pos hε)
  have hlog : ∀ᶠ n : ℕ in atTop, 2 / ε ≤ Real.log n :=
    (tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) (2 / ε)
  filter_upwards [hmain, hlog, eventually_ge_atTop 1] with n hm hl hn k hk
  obtain ⟨h0, h1⟩ := rect_log_sandwich n k hk
  rw [abs_of_nonneg h0]
  refine h1.trans ?_
  have h3 := sum_log_rectP_ge n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn'.le hl0)] at hm
  have hm' := (le_abs_self _).trans hm
  have h4 : (n : ℝ) ≤ ε / 2 * ((n : ℝ) * Real.log n) := by
    have : 1 ≤ ε / 2 * Real.log n := by
      rw [div_le_iff₀ hε] at hl
      linarith
    nlinarith
  linarith

end LatinAsymptotics
