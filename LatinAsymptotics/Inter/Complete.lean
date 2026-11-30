import LatinAsymptotics.Inter.Bregman
import LatinAsymptotics.LowerBound
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Completion counts of Latin rectangles

Every `k × n` Latin rectangle has the same number of completions to a Latin square, up to a
factor `exp (n (1 + ln n)²)`: the number of one-row extensions of an `i × n` rectangle lies
between the permanent lower bound `rowBound n (n - i)` and Brègman's bound.
-/

open Finset

namespace LatinAsymptotics

variable {k m n : ℕ}

/-- The first `k` rows of a Latin rectangle. -/
def restr (h : k ≤ m) (X : Rect m n) : Rect k n :=
  ⟨fun i ↦ X.1 (Fin.castLE h i), fun _ ↦ X.2.1 _, fun j _ _ hab ↦
    Fin.castLE_injective h (X.2.2 j hab)⟩

/-- The number of `m`-row rectangles with given first `k` rows. -/
noncomputable def cnt (h : k ≤ m) (Q : Rect k n) : ℝ :=
  ((univ.filter fun X : Rect m n ↦ restr h X = Q).card : ℝ)

theorem cnt_nonneg (h : k ≤ m) (Q : Rect k n) : 0 ≤ cnt h Q := Nat.cast_nonneg _

theorem sum_restr (h : k ≤ m) (g : Rect k n → ℝ) :
    ∑ X : Rect m n, g (restr h X) = ∑ Q : Rect k n, g Q * cnt h Q := by
  classical
  rw [← sum_fiberwise (univ : Finset (Rect m n)) (restr h) (fun X ↦ g (restr h X))]
  refine sum_congr rfl fun Q _ ↦ ?_
  rw [sum_congr rfl (fun X hX ↦ by rw [(mem_filter.1 hX).2] : ∀ X ∈ univ.filter
    (fun X : Rect m n ↦ restr h X = Q), g (restr h X) = g Q), sum_const, nsmul_eq_mul, cnt,
    mul_comm]

theorem cnt_self (Q : Rect k n) : cnt (le_refl k) Q = 1 := by
  classical
  have : (univ.filter fun X : Rect k n ↦ restr (le_refl k) X = Q) = {Q} := by
    ext X
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact Iff.rfl
  rw [cnt, this]; simp

theorem cnt_succ (h : k ≤ m) (Q : Rect k n) :
    cnt (Nat.le_succ_of_le h) Q
      = ∑ Y ∈ univ.filter (fun Y : Rect m n ↦ restr h Y = Q), (Nat.card (Ext Y.1) : ℝ) := by
  classical
  have e : ∀ X : Rect (m + 1) n,
      restr (Nat.le_succ_of_le h) X = restr h (rectSuccEquiv X).1 := fun X ↦ rfl
  rw [cnt, card_filter, Nat.cast_sum]
  simp_rw [e]
  rw [← Equiv.sum_comp rectSuccEquiv.symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [Fintype.sum_sigma, sum_filter]
  refine sum_congr rfl fun Y _ ↦ ?_
  by_cases hY : restr h Y = Q <;> simp [hY, Nat.card_eq_fintype_card]

theorem cnt_bounds (lo hi : ℕ → ℝ) (hlo : ∀ i, 0 ≤ lo i) (hhi0 : ∀ i, 0 ≤ hi i)
    (h1 : ∀ i (Y : Rect i n), i < n → lo i ≤ (Nat.card (Ext Y.1) : ℝ))
    (h2 : ∀ i (Y : Rect i n), i < n → (Nat.card (Ext Y.1) : ℝ) ≤ hi i)
    (m : ℕ) (h : k ≤ m) (hm : m ≤ n) (Q : Rect k n) :
    ∏ i ∈ Ico k m, lo i ≤ cnt h Q ∧ cnt h Q ≤ ∏ i ∈ Ico k m, hi i := by
  induction m, h using Nat.le_induction with
  | base => simp [cnt_self]
  | succ m h ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hmn : m < n := by omega
    have hhi : 0 ≤ hi m := hhi0 m
    have hc : cnt h Q = ∑ Y ∈ univ.filter (fun Y : Rect m n ↦ restr h Y = Q), (1 : ℝ) := by
      rw [cnt]; simp
    have hp : 0 ≤ ∏ i ∈ Ico k m, lo i := prod_nonneg fun i _ ↦ hlo i
    rw [prod_Ico_succ_top h, prod_Ico_succ_top h, cnt_succ h Q]
    constructor
    · calc (∏ i ∈ Ico k m, lo i) * lo m ≤ cnt h Q * lo m :=
            mul_le_mul_of_nonneg_right ih1 (hlo m)
        _ = ∑ Y ∈ univ.filter (fun Y : Rect m n ↦ restr h Y = Q), lo m := by
            rw [hc, sum_mul]; simp
        _ ≤ _ := sum_le_sum fun Y _ ↦ h1 m Y hmn
    · calc _ ≤ ∑ Y ∈ univ.filter (fun Y : Rect m n ↦ restr h Y = Q), hi m :=
            sum_le_sum fun Y _ ↦ h2 m Y hmn
        _ = cnt h Q * hi m := by rw [hc, sum_mul]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_right ih2 hhi

/-- Brègman's bound in exponential form. -/
noncomputable def bregU (n d : ℕ) : ℝ := Real.exp (n * Real.log d.factorial / (d : ℝ))

theorem bregU_le (n d : ℕ) (hd : 1 ≤ d) (h : d ≤ n) :
    bregU n d ≤ Real.exp ((n : ℝ) * (1 + Real.log n) / (2 * d) + 1 / 2) * rowBound n d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdn : (d : ℝ) ≤ n := by exact_mod_cast h
  have hn' : (0 : ℝ) < n := hd'.trans_le hdn
  have hr := rowBound_pos n d hd
  rw [bregU, ← Real.exp_log hr, ← Real.exp_add, Real.exp_le_exp]
  have h1 := log_rowBound_ge n d hd h
  have h2 := log_factorial_le d hd
  have hl0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hl : Real.log d ≤ Real.log n := Real.log_le_log hd' hdn
  have h3 : (n : ℝ) * Real.log d.factorial / d
      ≤ n * ((d : ℝ) * Real.log d - d + 1 / 2 * Real.log d + 1) / d :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hn'.le) hd'.le
  have e1 : (n : ℝ) * ((d : ℝ) * Real.log d - d + 1 / 2 * Real.log d + 1) / d
      = n * Real.log d - n + n * Real.log d / (2 * d) + n / d := by
    field_simp
  have e2 : (n : ℝ) * (1 + Real.log n) / (2 * d)
      = n / (2 * d) + n * Real.log n / (2 * d) := by ring
  have h4 : (n : ℝ) * Real.log d / (2 * d) ≤ n * Real.log n / (2 * d) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hn'.le) (by positivity)
  have e3 : (n : ℝ) / d = n / (2 * d) + n / (2 * d) := by field_simp; ring
  have : (0:ℝ) ≤ 1 / 2 * Real.log d := by positivity
  linarith

theorem sum_inv_sub (n : ℕ) :
    ∑ i ∈ range n, (1 : ℝ) / ((n - i : ℕ) : ℝ) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have e : ∑ i ∈ range n, (1 : ℝ) / ((n - i : ℕ) : ℝ) = (harmonic n : ℝ) := by
    rw [harmonic, Rat.cast_sum, ← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have : n - (n - 1 - i) = i + 1 := by have := mem_range.1 hi; omega
    rw [this]; push_cast; rw [one_div]
  rw [e]; exact h

/-- The ratio between the upper and lower bounds for the number of completions. -/
theorem prod_bregU_le (n k : ℕ) :
    ∏ i ∈ Ico k n, bregU n (n - i)
      ≤ Real.exp ((n : ℝ) * (1 + Real.log n) ^ 2) * ∏ i ∈ Ico k n, rowBound n (n - i) := by
  have hln : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set e : ℕ → ℝ := fun i ↦ (n : ℝ) * (1 + Real.log n) / (2 * ((n - i : ℕ) : ℝ)) + 1 / 2
  have he : ∀ i, 0 ≤ e i := fun i ↦ by positivity
  calc ∏ i ∈ Ico k n, bregU n (n - i)
      ≤ ∏ i ∈ Ico k n, (Real.exp (e i) * rowBound n (n - i)) := by
        refine prod_le_prod (fun i _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
        have := mem_Ico.1 hi
        exact bregU_le n (n - i) (by omega) (by omega)
    _ = Real.exp (∑ i ∈ Ico k n, e i) * ∏ i ∈ Ico k n, rowBound n (n - i) := by
        rw [prod_mul_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
          (prod_nonneg fun i hi ↦ (rowBound_pos n _ (by have := mem_Ico.1 hi; omega)).le)
        calc ∑ i ∈ Ico k n, e i ≤ ∑ i ∈ range n, e i :=
              sum_le_sum_of_subset_of_nonneg (fun i hi ↦ mem_range.2 (mem_Ico.1 hi).2)
                fun i _ _ ↦ he i
          _ = (n : ℝ) * (1 + Real.log n) / 2 * ∑ i ∈ range n, (1 : ℝ) / ((n - i : ℕ) : ℝ)
                + n / 2 := by
              rw [sum_add_distrib, mul_sum, sum_const, card_range, nsmul_eq_mul]
              congr 1
              · refine sum_congr rfl fun i _ ↦ ?_
                rw [div_mul_div_comm, mul_one]
              · ring
          _ ≤ (n : ℝ) * (1 + Real.log n) / 2 * (1 + Real.log n) + n / 2 := by
              have := sum_inv_sub n
              have h0 : (0 : ℝ) ≤ (n : ℝ) * (1 + Real.log n) / 2 := by positivity
              nlinarith
          _ ≤ _ := by
              have : (n : ℝ) ≤ n * (1 + Real.log n) ^ 2 := by
                have : (1 : ℝ) ≤ (1 + Real.log n) ^ 2 := by nlinarith
                nlinarith [Nat.cast_nonneg (α := ℝ) n]
              nlinarith

/-- **Comparison of completion counts.** A nonnegative statistic of the first `k` rows of a
uniform Latin square is, on average, at most `exp (n (1 + ln n)²)` times its average over
uniform `k × n` Latin rectangles. -/
theorem sum_restr_le (hk : k ≤ n) (g : Rect k n → ℝ) (hg : ∀ Q, 0 ≤ g Q) :
    (∑ X : Rect n n, g (restr hk X)) * (Erdos725.L k n : ℝ)
      ≤ Real.exp ((n : ℝ) * (1 + Real.log n) ^ 2) * (Erdos725.L n n : ℝ) * ∑ Q, g Q := by
  set lo : ℝ := ∏ i ∈ Ico k n, rowBound n (n - i)
  set hi : ℝ := ∏ i ∈ Ico k n, bregU n (n - i)
  have hlo0 : 0 ≤ lo :=
    prod_nonneg fun i hi ↦ (rowBound_pos n _ (by have := mem_Ico.1 hi; omega)).le
  have hb : ∀ Q : Rect k n, lo ≤ cnt hk Q ∧ cnt hk Q ≤ hi := fun Q ↦ by
    refine cnt_bounds (fun i ↦ if i < n then rowBound n (n - i) else 0) (fun i ↦ bregU n (n - i))
      (fun i ↦ ?_) (fun i ↦ (Real.exp_pos _).le) (fun i Y hi ↦ ?_) (fun i Y hi ↦ card_ext_le Y hi) n hk le_rfl Q
      |> fun h ↦ ⟨?_, h.2⟩
    · split_ifs with h
      · exact (rowBound_pos n _ (by omega)).le
      · exact le_rfl
    · rw [if_pos hi]; exact card_ext_ge Y hi
    · refine le_trans (le_of_eq ?_) h.1
      exact prod_congr rfl fun i hi ↦ (if_pos (mem_Ico.1 hi).2).symm
  have hL : ∀ j, (Erdos725.L j n : ℝ) = ∑ _M : Rect j n, (1 : ℝ) := fun j ↦ by
    unfold Erdos725.L
    rw [Nat.card_eq_fintype_card]
    simp
  have hLn : lo * (Erdos725.L k n : ℝ) ≤ Erdos725.L n n := by
    have := sum_restr hk (fun _ : Rect k n ↦ (1 : ℝ))
    rw [hL n, this, hL k, mul_sum]
    exact sum_le_sum fun Q _ ↦ by rw [one_mul, mul_one]; exact (hb Q).1
  have h1 : ∑ X : Rect n n, g (restr hk X) ≤ hi * ∑ Q, g Q := by
    rw [sum_restr, mul_sum]
    exact sum_le_sum fun Q _ ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hb Q).2 (hg Q)
  have h2 := prod_bregU_le n k
  have hS : 0 ≤ ∑ Q, g Q := sum_nonneg fun Q _ ↦ hg Q
  have hLk : (0 : ℝ) ≤ Erdos725.L k n := Nat.cast_nonneg _
  have hE := (Real.exp_pos ((n : ℝ) * (1 + Real.log n) ^ 2)).le
  calc (∑ X : Rect n n, g (restr hk X)) * (Erdos725.L k n : ℝ)
      ≤ hi * (∑ Q, g Q) * (Erdos725.L k n : ℝ) := mul_le_mul_of_nonneg_right h1 hLk
    _ ≤ Real.exp ((n : ℝ) * (1 + Real.log n) ^ 2) * lo * (∑ Q, g Q) * (Erdos725.L k n : ℝ) := by
        gcongr
    _ = Real.exp ((n : ℝ) * (1 + Real.log n) ^ 2) * (lo * (Erdos725.L k n : ℝ)) * ∑ Q, g Q := by
        ring
    _ ≤ _ := by gcongr

end LatinAsymptotics
