import LatinAsymptotics.Switching.Second2
import LatinAsymptotics.Switching.LogSum4
import LatinAsymptotics.Switching.RowFactor2

/-!
# The row ratio to second order

For `m + 2 ≤ n`, `n ≥ 3` and `λ = n / (n - m)`, the logarithm of `L(m + 1, n) / L(m, n)` equals
`ln (rowFactor n m) - 1 / 2 + 1 / (3 n)` up to `300 λ⁶ exp (8 λ) (1 + ln n) / (n - 1)²`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

set_option maxHeartbeats 1600000 in
/-- **The row ratio to second order.** -/
theorem log_row_ratio2 (hm2 : m + 2 ≤ n) (hn : 3 ≤ n) :
    |Real.log ((Erdos725.L (m + 1) n : ℝ) / Erdos725.L m n)
        - (Real.log (rowFactor n m) - 1 / 2 + 1 / (3 * (n : ℝ)))|
      ≤ 300 * ((n : ℝ) / ((n : ℝ) - m)) ^ 6 * Real.exp (8 * ((n : ℝ) / ((n : ℝ) - m)))
        * (1 + Real.log n) / ((n : ℝ) - 1) ^ 2 := by
  have hm : m < n := by omega
  have h2n : 2 ≤ n := two_le hn
  set d : ℝ := (n : ℝ) - m with hd
  set lam : ℝ := (n : ℝ) / d with hlam
  set E : ℝ := Real.exp (2 * lam) with hE
  have hmr : (m : ℝ) < n := by exact_mod_cast hm
  have hd0 : 0 < d := by rw [hd]; linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlam0 : 0 < lam := div_pos hn0 hd0
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hE2 : E ^ 2 = Real.exp (4 * lam) := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcd : ((n - m : ℕ) : ℝ) = d := by rw [Nat.cast_sub hm.le]
  set N : ℕ → ℝ := fun J ↦ ((Om m n J).card : ℝ) with hN
  have hNpos : ∀ J, J ≤ n → 0 < N J := fun J hJ ↦ by
    simp only [hN]; exact_mod_cast card_Om_pos hm J hJ
  have key := sum_log2 hn (C := 200 * lam ^ 3 * E ^ 2) (d := d) (m := m) (lam := lam) (E := E)
    (r := fun J ↦ N (J + 1) / N J) (t := tau m n h2n) hd0 (Nat.cast_nonneg m)
    (by rw [hd]; ring) hlam hE1 (by positivity)
    (by
      have h := card_Om_one (m := m) hm (by omega)
      have h' : (n : ℝ) * N 1 = d * N 0 := by simp only [← hcd, hN]; exact_mod_cast h
      have := hNpos 0 (Nat.zero_le _)
      show N (0 + 1) / N 0 = d / n
      rw [zero_add, div_eq_div_iff this.ne' hn0.ne']
      linarith)
    (by
      intro J hJ1 hJ
      obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
      have h := card_Om_recursion (m := m) hm h2n K (by omega)
      have h' : (n : ℝ) * N (K + 2) = d * N (K + 1)
          + ((K : ℝ) + 1) * (cnt (m := m) K
            (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) : ℝ) := by
        simp only [← hcd, hN]; exact_mod_cast h
      have p0 := hNpos K (by omega)
      have p1 := hNpos (K + 1) (by omega)
      show N (K + 1 + 1) / N (K + 1) = d / n + ((K + 1 : ℕ) : ℝ) * tau m n h2n (K + 1 - 1)
        / (n * (N (K + 1 - 1 + 1) / N (K + 1 - 1)))
      rw [Nat.add_sub_cancel, tau]
      have e : (N (K + 1 + 1) : ℝ) = (d * N (K + 1)
          + ((K : ℝ) + 1) * (cnt (m := m) K
            (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) : ℝ)) / n := by
        rw [eq_div_iff hn0.ne']; linarith
      rw [e]
      push_cast
      show _ = d / n + ((K : ℝ) + 1) * (_ / N K) / (n * (N (K + 1) / N K))
      field_simp)
    (fun K _ ↦ by unfold tau; positivity)
    (fun K hK ↦ by
      have := tau_le hm h2n K hK
      rw [← hd, ← hlam, ← hE] at this
      calc _ ≤ _ := this
        _ = _ := by ring)
    (by
      intro K hK1 hK
      obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
      have h := tau_approx hm hn J (by omega)
      rw [← hd, ← hlam, ← hE] at h
      have hs1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hs2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hc : 0 < (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by positivity
      have e1 : tau m n h2n (J + 1) - (m : ℝ) * d / (n * ((n : ℝ) - 1) ^ 2)
          = ((n : ℝ) * ((n : ℝ) - 1) ^ 2 * tau m n h2n (J + 1) - (m : ℝ) * d)
            / (n * ((n : ℝ) - 1) ^ 2) := by field_simp
      have e2 : (n : ℝ) * ((n : ℝ) - 1) * (lam * (1 / ((n : ℝ) - 1) * E)
          + ((n : ℝ) - 2) * (lam * (2 * E / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * E)))
          = n * lam * (E + 2 * E ^ 2) := by field_simp
      rw [e2] at h
      rw [e1, abs_div, abs_of_pos hc, div_le_iff₀ hc]
      refine h.trans ?_
      have hE' : E ≤ E ^ 2 := by nlinarith
      have e3 : 3 * lam * E ^ 2 / ((n : ℝ) - 1) ^ 2 * (n * ((n : ℝ) - 1) ^ 2)
          = n * lam * (3 * E ^ 2) := by field_simp
      rw [e3]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    (by
      intro K hK2 hK
      obtain ⟨J, rfl⟩ : ∃ J, K = J + 2 := ⟨K - 2, by omega⟩
      have h := tau2_approx hm hn J (by omega)
      rw [← hd, ← hlam, ← hE2] at h
      have e1 : (((J + 2 : ℕ) : ℝ)) = (J : ℝ) + 1 + 1 := by push_cast; ring
      have e2 : (n : ℝ) - ((J : ℝ) + 1 + 1) - 1 = (n : ℝ) - ((J : ℝ) + 1) - 2 := by ring
      rw [e1, e2]
      exact h)
  -- telescoping
  have tel : ∀ k, k ≤ n → ∑ J ∈ range k, Real.log (N (J + 1) / N J)
      = Real.log (N k / N 0) := by
    intro k
    induction k with
    | zero => intro _; rw [sum_range_zero, div_self (hNpos 0 (Nat.zero_le _)).ne', Real.log_one]
    | succ k ih =>
      intro hk
      have p0 := hNpos 0 (Nat.zero_le _)
      have pk := hNpos k (by omega)
      have pk1 := hNpos (k + 1) hk
      rw [sum_range_succ, ih (by omega), ← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
  rw [tel n le_rfl] at key
  have hL : (Erdos725.L (m + 1) n : ℝ) / Erdos725.L m n = n.factorial * (N n / N 0) := by
    rw [← factorial_mul_card_Om, ← card_Om_zero]
    push_cast
    rw [mul_div_assoc]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have pn := hNpos n le_rfl
  have p0 := hNpos 0 (Nat.zero_le _)
  have hRF := log_rowFactor hn (D := n - m) (by omega) (by omega) (m := (m : ℝ)) (lam := lam)
    (by rw [hcd, hd]; ring) (by rw [hcd])
  rw [Nat.sub_sub_self hm.le, hcd] at hRF
  rw [hL, Real.log_mul hf.ne' (by positivity)]
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ hd0, hd]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hE8 : E ^ 4 = Real.exp (8 * lam) := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← hE8]
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hs0 : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hM : ∀ a b : ℕ, a ≤ 6 → b ≤ 4 → lam ^ a * E ^ b ≤ lam ^ 6 * E ^ 4 := fun a b ha hb ↦
    mul_le_mul (pow_le_pow_right₀ hlam1 ha) (pow_le_pow_right₀ hE1 hb) (by positivity)
      (by positivity)
  have hM0 : 0 < lam ^ 6 * E ^ 4 := by positivity
  have h1 := hM 5 2 (by norm_num) (by norm_num)
  have h2 := hM 3 0 (by norm_num) (by norm_num)
  rw [pow_zero, mul_one] at h2
  have hbound : (87 * lam ^ 6 * E ^ 4 + lam ^ 2 * (200 * lam ^ 3 * E ^ 2) * (1 + Real.log n))
        / ((n : ℝ) - 1) ^ 2 + 13 * lam ^ 3 / ((n : ℝ) - 1) ^ 2
      ≤ 300 * lam ^ 6 * E ^ 4 * (1 + Real.log n) / ((n : ℝ) - 1) ^ 2 := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    have g1 : lam ^ 5 * E ^ 2 * (1 + Real.log n) ≤ lam ^ 6 * E ^ 4 * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have g2 : lam ^ 6 * E ^ 4 * 1 ≤ lam ^ 6 * E ^ 4 * (1 + Real.log n) :=
      mul_le_mul_of_nonneg_left (by linarith) hM0.le
    nlinarith
  rw [abs_le] at key hRF ⊢
  constructor <;> linarith [key.1, key.2, hRF.1, hRF.2]

end LatinAsymptotics.Switching
