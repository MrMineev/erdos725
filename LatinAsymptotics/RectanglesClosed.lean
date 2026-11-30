import LatinAsymptotics.Rectangles
import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Latin rectangles: closed form

Uniformly in `k ≤ n`,
`ln L(k,n) = k ln n! + n ln (n! / ((n-k)! n^k)) + (n (H_n - H_{n-k}) - k) / 2 + o(n ln n)`,
where `H_m` is the `m`-th harmonic number.
-/

open Filter Asymptotics Finset

namespace LatinAsymptotics

/-- `k ln n! + n ln (n! / ((n-k)! n^k)) + (n (H_n - H_{n-k}) - k) / 2`. -/
noncomputable def rectClosed (n k : ℕ) : ℝ :=
  (k : ℝ) * Real.log n.factorial
    + (n : ℝ) * (Real.log n.factorial - Real.log (n - k).factorial - k * Real.log n)
    + 1 / 2 * ((n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) - k)

/-- The contribution of the row with `d` unused symbols per column to `rectClosed`. -/
noncomputable def rectTerm (n d : ℕ) : ℝ :=
  Real.log n.factorial - (n : ℝ) * Real.log n + (n : ℝ) * Real.log d
    + 1 / 2 * ((n : ℝ) / d - 1)

theorem sum_rectTerm (n k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ range k, rectTerm n (n - j) = rectClosed n k := by
  induction k with
  | zero => simp [rectClosed]
  | succ k ih =>
    rw [sum_range_succ, ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    have hm' : n - (k + 1) = m := by omega
    unfold rectClosed rectTerm
    rw [hm, hm', Nat.factorial_succ, harmonic_succ]
    have h1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    push_cast at h1 ⊢
    rw [Real.log_mul h1.ne' h2.ne']
    ring

theorem log_gurvitsG_le (d : ℕ) (hd : 1 ≤ d) :
    Real.log (gurvitsG d) ≤ -1 + 1 / (2 * (d : ℝ) - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  rw [gurvitsG_succ, Real.log_pow]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · norm_num
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [Real.log_div hj'.ne' (by positivity)]
  have h := Real.le_log_one_add_of_nonneg (x := 1 / (j : ℝ)) (by positivity)
  have e1 : 1 + 1 / (j : ℝ) = ((j : ℝ) + 1) / j := by field_simp
  rw [e1, Real.log_div (by positivity) hj'.ne'] at h
  have h3 := mul_le_mul_of_nonneg_left h hj'.le
  have e2 : (j : ℝ) * (2 * (1 / (j : ℝ)) / (1 / (j : ℝ) + 2))
      = 1 - 1 / (2 * ((j : ℝ) + 1) - 1) := by
    have e3 : 2 * ((j : ℝ) + 1) - 1 = 2 * (j : ℝ) + 1 := by ring
    rw [e3]
    field_simp
    ring
  rw [e2] at h3
  push_cast
  linarith

theorem log_rectP_ge (n d : ℕ) (hd : 1 ≤ d) (h : d ≤ n) :
    rectTerm n d - (1 / 2 * Real.log n - 1 / 2 * Real.log d) - 1 ≤ Real.log (rectP n d) := by
  have h1 := log_rowBound_ge n d hd h
  rw [← rectP_eq_rowBound n d h] at h1
  have h2 := log_factorial_le n (hd.trans h)
  have e : (n : ℝ) / (2 * (d : ℝ)) = 1 / 2 * ((n : ℝ) / d) := by ring
  unfold rectTerm
  linarith

theorem log_rectP_le (n d : ℕ) (hd : 1 ≤ d) (h : d ≤ n) :
    Real.log (rectP n d) ≤ rectTerm n d + 3 / 2 + (n : ℝ) / 2 * (1 / (d : ℝ) ^ 2) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdn : (d : ℝ) ≤ n := by exact_mod_cast h
  have hn0 : (0 : ℝ) < n := by linarith
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hg := gurvitsG_pos d
  have hS := log_factorial_le d hd
  have hG := log_gurvitsG_le d hd
  have hN := log_factorial_ge n (hd.trans h)
  have hlog : Real.log d ≤ Real.log n := Real.log_le_log hd0 hdn
  have hx : 1 / (2 * (d : ℝ) - 1) ≤ 1 / (2 * (d : ℝ)) + 1 / 2 * (1 / (d : ℝ) ^ 2) := by
    rw [div_le_iff₀ (by linarith)]
    have e : (1 / (2 * (d : ℝ)) + 1 / 2 * (1 / (d : ℝ) ^ 2)) * (2 * (d : ℝ) - 1)
        = 1 + ((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2) := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (d : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  have h1 : ((n : ℝ) - d) * Real.log (gurvitsG d) ≤ ((n : ℝ) - d) * (-1 + 1 / (2 * (d : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hG (by linarith)
  have h2 : ((n : ℝ) - d) * (1 / (2 * (d : ℝ) - 1))
      ≤ (n : ℝ) * (1 / (2 * (d : ℝ)) + 1 / 2 * (1 / (d : ℝ) ^ 2)) :=
    mul_le_mul (by linarith) hx hx0 hn0.le
  have e : (n : ℝ) * (1 / (2 * (d : ℝ)) + 1 / 2 * (1 / (d : ℝ) ^ 2))
      = 1 / 2 * ((n : ℝ) / d) + (n : ℝ) / 2 * (1 / (d : ℝ) ^ 2) := by ring
  rw [e] at h2
  rw [rectP_eq_rowBound n d h, rowBound_eq n d h, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hfac.ne' (by positivity), Real.log_pow, Nat.cast_sub h]
  unfold rectTerm
  linarith

theorem sum_reflect_le (f : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n)
    (hf : ∀ d, 1 ≤ d → d ≤ n → 0 ≤ f d) :
    ∑ j ∈ range k, f (n - j) ≤ ∑ i ∈ range n, f (i + 1) := by
  have h1 : ∑ j ∈ range k, f (n - j) ≤ ∑ j ∈ range n, f (n - j) :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun j hj _ ↦
      hf _ (by have := mem_range.1 hj; omega) (Nat.sub_le n j)
  refine h1.trans (le_of_eq ?_)
  rw [← sum_range_reflect (fun i ↦ f (i + 1)) n]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.1 hj
  congr 1
  omega

theorem sum_inv_sq_le (m : ℕ) :
    ∑ i ∈ range (m + 1), 1 / (((i + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 - 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h : 1 / (((m + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at h ih ⊢
    linarith

/-- The sum of `ln P_d` and the closed form differ by at most `3n`, for all `k ≤ n`. -/
theorem sum_log_rectP_closed (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    |∑ j ∈ range k, Real.log (rectP n (n - j)) - rectClosed n k| ≤ 3 * (n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmem : ∀ j ∈ range k, 1 ≤ n - j ∧ n - j ≤ n := fun j hj ↦ by
    have := mem_range.1 hj; omega
  have hlo : ∑ j ∈ range k,
      (rectTerm n (n - j) - (1 / 2 * Real.log n - 1 / 2 * Real.log ((n - j : ℕ) : ℝ)) - 1)
        ≤ ∑ j ∈ range k, Real.log (rectP n (n - j)) :=
    sum_le_sum fun j hj ↦ log_rectP_ge n (n - j) (hmem j hj).1 (hmem j hj).2
  have hhi : ∑ j ∈ range k, Real.log (rectP n (n - j))
      ≤ ∑ j ∈ range k,
          (rectTerm n (n - j) + 3 / 2 + (n : ℝ) / 2 * (1 / (((n - j : ℕ) : ℝ)) ^ 2)) :=
    sum_le_sum fun j hj ↦ log_rectP_le n (n - j) (hmem j hj).1 (hmem j hj).2
  have hS1 : ∑ j ∈ range k, (1 / 2 * Real.log n - 1 / 2 * Real.log ((n - j : ℕ) : ℝ))
      ≤ (n : ℝ) / 2 := by
    refine (sum_reflect_le (fun d ↦ 1 / 2 * Real.log n - 1 / 2 * Real.log (d : ℝ)) n k hk
      fun d hd1 hdn ↦ ?_).trans ?_
    · have : Real.log (d : ℝ) ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast hd1) (by exact_mod_cast hdn)
      linarith
    · rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
      have e : ∑ i ∈ range n, Real.log ((i + 1 : ℕ) : ℝ) = Real.log n.factorial := by
        rw [← sum_log_succ]
        exact sum_congr rfl fun i _ ↦ by push_cast; rfl
      rw [e]
      have h1 := log_factorial_ge n hn
      have h2 : 0 ≤ Real.log n := Real.log_nonneg hn'
      linarith
  have hS2 : ∑ j ∈ range k, 1 / (((n - j : ℕ) : ℝ)) ^ 2 ≤ 2 := by
    refine (sum_reflect_le (fun d ↦ 1 / ((d : ℝ)) ^ 2) n k hk
      fun d _ _ ↦ by positivity).trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := sum_inv_sq_le m
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
    sum_rectTerm n k hk] at hlo hhi hS1
  have h3 : (n : ℝ) / 2 * ∑ j ∈ range k, 1 / (((n - j : ℕ) : ℝ)) ^ 2 ≤ (n : ℝ) / 2 * 2 :=
    mul_le_mul_of_nonneg_left hS2 (by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- Explicit version of the closed form: for all `1 ≤ k ≤ n`,
`|ln L(k,n) - rectClosed n k| ≤ (303/2) n ln n + 197 n`. -/
theorem rect_closed_explicit (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    |Real.log (Erdos725.L k n : ℝ) - rectClosed n k|
      ≤ 303 / 2 * (n : ℝ) * Real.log n + 197 * n := by
  obtain ⟨h0, h1⟩ := rect_log_explicit n k hn hk
  have h2 := abs_le.1 (sum_log_rectP_closed n k hn hk)
  have hl : 0 ≤ (n : ℝ) * Real.log n :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn))
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

/-- For Latin rectangles, uniformly in the number `k ≤ n` of rows,
`ln L(k,n) = k ln n! + n ln (n! / ((n-k)! n^k)) + (n (H_n - H_{n-k}) - k) / 2 + o(n ln n)`. -/
theorem rect_closed_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      |Real.log (Erdos725.L k n : ℝ) - rectClosed n k| ≤ ε * ((n : ℝ) * Real.log n) := by
  have hlog : ∀ᶠ n : ℕ in atTop, 6 / ε ≤ Real.log n :=
    (tendsto_atTop.1 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) (6 / ε)
  filter_upwards [rect_asymptotic (ε / 2) (half_pos hε), hlog, eventually_ge_atTop 1]
    with n hm hl hn k hk
  have h1 := hm k hk
  have h2 := sum_log_rectP_closed n k hn hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 3 * (n : ℝ) ≤ ε / 2 * ((n : ℝ) * Real.log n) := by
    have : 6 ≤ ε * Real.log n := by
      rw [div_le_iff₀ hε] at hl
      linarith
    nlinarith
  have e : Real.log (Erdos725.L k n : ℝ) - rectClosed n k
      = (Real.log (Erdos725.L k n : ℝ) - ∑ j ∈ range k, Real.log (rectP n (n - j)))
        + (∑ j ∈ range k, Real.log (rectP n (n - j)) - rectClosed n k) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The same statement along any sequence `k n ≤ n`, as a little-o statement. -/
theorem rect_closed_isLittleO (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (fun n : ℕ ↦ Real.log (Erdos725.L (k n) n : ℝ) - rectClosed n (k n))
      =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [rect_closed_asymptotic c hc] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hn (k n) (hk n)).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc.le)

end LatinAsymptotics
