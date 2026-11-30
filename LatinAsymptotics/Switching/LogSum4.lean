import LatinAsymptotics.Switching.LogSum3

/-!
# The second-order summation of the logarithms of the level ratios
-/

open Finset

namespace LatinAsymptotics.Switching

set_option maxHeartbeats 3200000 in
/-- The summation of the logarithms to second order. -/
theorem sum_log2 {n : ℕ} (hn : 3 ≤ n) {d m lam E C : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hdm : d + m = n) (hlam : lam = n / d) (hE : 1 ≤ E) (hC : 0 ≤ C) {r t : ℕ → ℝ}
    (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K)
    (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / ((n : ℝ) - 1))
    (ht2 : ∀ K, 1 ≤ K → K ≤ n - 2 →
      |t K - m * d / (n * ((n : ℝ) - 1) ^ 2)| ≤ 3 * lam * E ^ 2 / ((n : ℝ) - 1) ^ 2)
    (ht3 : ∀ K, 2 ≤ K → K ≤ n - 2 →
      |(n : ℝ) * ((n : ℝ) - 1) ^ 2 * t K - m * d
          + 2 * K * m * ((n : ℝ) - 2 * m) / ((n : ℝ) - 1) ^ 2| * ((n : ℝ) - K - 1) ≤ C * n) :
    |∑ J ∈ range n, Real.log (r J) - n * Real.log (d / n)
        - ((n : ℝ) * (m / d) / (2 * ((n : ℝ) - 1))
          - (n : ℝ) * ((n : ℝ) - 2) * (m / d) * (2 - m / d) / (3 * ((n : ℝ) - 1) ^ 3)
          - (m / d) ^ 2 * (n : ℝ) * (2 * (n : ℝ) - 1) / (12 * ((n : ℝ) - 1) ^ 3))|
      ≤ (87 * lam ^ 6 * E ^ 4 + lam ^ 2 * C * (1 + Real.log n)) / ((n : ℝ) - 1) ^ 2 := by
  have F := fun J hJ ↦ ratio_first_order hn hd hm hdm hlam hE h0 hrec ht0 ht1 ht2 J hJ
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hd]; linarith
  have hlam0 : 0 < lam := by linarith
  have hlamdn : lam * (d / n) = 1 := by rw [hlam]; field_simp
  have hdn0 : 0 < d / n := div_pos hd hn0
  have hρ0 : 0 ≤ m / d := div_nonneg hm hd.le
  have h1ρ : 1 + m / d = lam := by rw [hlam, ← hdm]; field_simp
  have hnρ : (n : ℝ) = (1 + m / d) * d := by rw [← hdm]; field_simp
  have hmρ : m = m / d * d := by field_simp
  generalize hs : (n : ℝ) - 1 = s at *
  have hs2 : 2 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hρs : m / (d * s ^ 2) = m / d / s ^ 2 := by field_simp
  rw [hρs] at F
  generalize hρ : m / d = ρ at *
  have hρl : ρ ≤ lam := by linarith
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = lam ^ 6 * E ^ 4 := ⟨_, rfl⟩
  have hM : ∀ a b : ℕ, a ≤ 6 → b ≤ 4 → lam ^ a * E ^ b ≤ M := fun a b ha hb ↦ by
    rw [hMdef]
    exact mul_le_mul (pow_le_pow_right₀ hlam1 ha) (pow_le_pow_right₀ hE hb) (by positivity)
      (by positivity)
  have hM0 : 0 < M := by rw [hMdef]; positivity
  -- the terms
  have T : ∀ J, J < n →
      |Real.log (r J) - Real.log (d / n)
          - ((J : ℝ) * ρ / s ^ 2 - (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4
            - ((J : ℝ) * ρ / s ^ 2) ^ 2 / 2)|
        ≤ (if J < 3 then 13 * M / s ^ 2 else 0)
          + (32 * M / s ^ 3 + lam ^ 2 * C / s ^ 2 * (1 / ((n : ℝ) - J))) := by
    intro J hJ
    have hJn : J ≤ n - 1 := by omega
    obtain ⟨bx0, bx1, bx2⟩ := F J hJn
    have hJs : (J : ℝ) ≤ s := by
      have : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
      push_cast at this; linarith
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have hq : (0 : ℝ) < (n : ℝ) - J := by linarith
    have hrJ : r J = d / n * (1 + (lam * r J - 1)) := by
      rw [add_sub_cancel, ← mul_assoc, mul_comm (d / n), hlamdn, one_mul]
    have hlog : Real.log (r J) = Real.log (d / n) + Real.log (1 + (lam * r J - 1)) := by
      conv_lhs => rw [hrJ]
      rw [Real.log_mul hdn0.ne' (by linarith)]
    rw [hlog, add_sub_cancel_left]
    have hxs : lam * r J - 1 ≤ lam ^ 2 * E / s :=
      bx1.trans (div_le_div_of_nonneg_left (by positivity) hs0 (by linarith))
    have e2 : (J : ℝ) * (ρ / s ^ 2) = (J : ℝ) * ρ / s ^ 2 := by ring
    rw [e2] at bx2
    have hy1 : (J : ℝ) * ρ / s ^ 2 ≤ lam / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      calc (J : ℝ) * ρ * s ≤ s * lam * s := by gcongr
        _ = lam * s ^ 2 := by ring
    have hy10 : 0 ≤ (J : ℝ) * ρ / s ^ 2 := by positivity
    have hCs : 0 ≤ lam ^ 2 * C / s ^ 2 * (1 / ((n : ℝ) - J)) := by positivity
    generalize hx : lam * r J - 1 = x at *
    generalize hy1d : (J : ℝ) * ρ / s ^ 2 = y1 at *
    by_cases hJ3 : J < 3
    · rw [if_pos hJ3]
      have hjj : 0 ≤ (J : ℝ) * ((J : ℝ) - 1) ∧ (J : ℝ) * ((J : ℝ) - 1) ≤ 2 := by
        interval_cases J <;> norm_num
      have hj2 : (J : ℝ) ≤ 2 := by exact_mod_cast (by omega : J ≤ 2)
      have c1 := log_term (y := y1) bx0
      have c2 : |(J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4| ≤ 6 * M / s ^ 2 := by
        refine abs_div_le_of (by positivity) ?_
        have h2ρ : |2 - ρ| ≤ 3 * lam := by rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_of_nonneg (mul_nonneg hjj.1 hρ0)]
        have hm2 := hM 2 0 (by norm_num) (by norm_num)
        rw [pow_zero, mul_one] at hm2
        calc (J : ℝ) * ((J : ℝ) - 1) * ρ * |2 - ρ| ≤ 2 * lam * (3 * lam) := by
              gcongr
              exact hjj.2
          _ = 6 * lam ^ 2 := by ring
          _ ≤ 6 * M := by linarith
          _ ≤ 6 * M * s ^ 2 := by
              have : 1 ≤ s ^ 2 := by nlinarith
              nlinarith
          _ = 6 * M / s ^ 2 * s ^ 4 := by field_simp
      have c3 : y1 ^ 2 / 2 ≤ 2 * M / s ^ 2 := by
        have h1 : y1 ≤ 2 * lam / s ^ 2 := by
          rw [← hy1d, div_le_div_iff_of_pos_right (by positivity)]
          gcongr
        have h2 : y1 ^ 2 ≤ (2 * lam / s ^ 2) ^ 2 := pow_le_pow_left₀ hy10 h1 2
        have hm2 := hM 2 0 (by norm_num) (by norm_num)
        rw [pow_zero, mul_one] at hm2
        have h3 : (2 * lam / s ^ 2) ^ 2 ≤ 4 * M / s ^ 2 := by
          rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (1 : ℝ) ≤ s ^ 2 := by nlinarith
          have h4 : s ^ 2 ≤ (s ^ 2) ^ 2 := by nlinarith
          calc (2 * lam) ^ 2 * s ^ 2 = 4 * lam ^ 2 * s ^ 2 := by ring
            _ ≤ 4 * M * (s ^ 2) ^ 2 := by
                exact mul_le_mul (by linarith) h4 (by positivity) (by positivity)
        have h5 := h2.trans h3
        have e'' : 2 * M / s ^ 2 = 4 * M / s ^ 2 / 2 := by ring
        rw [e'']
        linarith
      have c4 : |x - y1| + x ^ 2 ≤ 5 * M / s ^ 2 := by
        have h1 : x ^ 2 ≤ (lam ^ 2 * E / s) ^ 2 := pow_le_pow_left₀ bx0 hxs 2
        have h2 : (lam ^ 2 * E / s) ^ 2 = lam ^ 4 * E ^ 2 / s ^ 2 := by rw [div_pow]; ring
        have h3 := hM 4 2 (by norm_num) (by norm_num)
        have h4 : lam ^ 4 * E ^ 2 / s ^ 2 ≤ M / s ^ 2 :=
          div_le_div_of_nonneg_right h3 (by positivity)
        have e : 4 * lam ^ 4 * E ^ 2 / s ^ 2 = 4 * (lam ^ 4 * E ^ 2 / s ^ 2) := by ring
        have e' : 5 * M / s ^ 2 = 4 * (M / s ^ 2) + M / s ^ 2 := by ring
        linarith
      have hM3 : 0 ≤ 32 * M / s ^ 3 := by positivity
      have key : |Real.log (1 + x) - (y1 - (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4
          - y1 ^ 2 / 2)| ≤ |Real.log (1 + x) - y1|
            + |(J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4| + y1 ^ 2 / 2 := by
        have e : Real.log (1 + x) - (y1 - (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4
            - y1 ^ 2 / 2) = (Real.log (1 + x) - y1)
              + (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4 + y1 ^ 2 / 2 := by ring
        rw [e]
        have t1 := abs_add_le ((Real.log (1 + x) - y1)
          + (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4) (y1 ^ 2 / 2)
        have t2 := abs_add_le (Real.log (1 + x) - y1)
          ((J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4)
        rw [abs_of_nonneg (by positivity : 0 ≤ y1 ^ 2 / 2)] at t1
        linarith
      have e' : 13 * M / s ^ 2 = 5 * M / s ^ 2 + 6 * M / s ^ 2 + 2 * M / s ^ 2 := by ring
      linarith
    · rw [if_neg hJ3, zero_add]
      have hJ3' : 3 ≤ J := by omega
      have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
      obtain ⟨px0, -, px2⟩ := F (J - 1) (by omega)
      have ec : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [ec] at px2
      have e3 : ((J : ℝ) - 1) * (ρ / s ^ 2) = ((J : ℝ) - 1) * ρ / s ^ 2 := by ring
      rw [e3] at px2
      have h3 := ht3 (J - 1) (by omega) (by omega)
      rw [ec] at h3
      have e4 : (n : ℝ) - ((J : ℝ) - 1) - 1 = (n : ℝ) - J := by ring
      rw [e4] at h3
      have hr' : 0 < r (J - 1) := by
        by_contra hc
        push Not at hc
        have := mul_nonpos_of_nonneg_of_nonpos hlam0.le hc
        linarith
      have hxx : x * (1 + (lam * r (J - 1) - 1))
          = (J : ℝ) * (1 + ρ) / d * t (J - 1) := by
        have hx2 : x = lam * ((J : ℝ) * t (J - 1) / (n * r (J - 1))) := by
          rw [← hx, hrec J (by omega) hJn, mul_add, hlamdn, add_sub_cancel_left]
        rw [hx2, h1ρ, hlam]
        field_simp
        ring
      have key := term2_real hd hρ0 hnρ hmρ (by linarith) hJ1 hJs (by linarith) hq px0 hxx px2 h3
      rw [h1ρ, hy1d] at key
      generalize y1 - (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4 = y at key ⊢
      have c1 := log_one_add_second bx0
      have c2 : 9 * x ^ 3 ≤ 9 * M / s ^ 3 := by
        have h1 : x ^ 3 ≤ (lam ^ 2 * E / s) ^ 3 := pow_le_pow_left₀ bx0 hxs 3
        have h2 : (lam ^ 2 * E / s) ^ 3 = lam ^ 6 * E ^ 3 / s ^ 3 := by rw [div_pow]; ring
        have h4 : lam ^ 6 * E ^ 3 / s ^ 3 ≤ M / s ^ 3 :=
          div_le_div_of_nonneg_right (hM 6 3 (by norm_num) (by norm_num)) (by positivity)
        have e' : 9 * M / s ^ 3 = 9 * (M / s ^ 3) := by ring
        linarith
      have c3 : |x ^ 2 - y1 ^ 2| / 2 ≤ 4 * M / s ^ 3 := by
        have e : x ^ 2 - y1 ^ 2 = (x - y1) * (x + y1) := by ring
        rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + y1)]
        have h1 : x + y1 ≤ 2 * (lam ^ 2 * E) / s := by
          have : lam / s ≤ lam ^ 2 * E / s := by
            refine div_le_div_of_nonneg_right ?_ hs0.le
            have : lam * 1 ≤ lam * lam := mul_le_mul_of_nonneg_left hlam1 hlam0.le
            have : lam * lam * 1 ≤ lam * lam * E :=
              mul_le_mul_of_nonneg_left hE (by positivity)
            nlinarith
          have e' : 2 * (lam ^ 2 * E) / s = lam ^ 2 * E / s + lam ^ 2 * E / s := by ring
          linarith
        have h2 : |x - y1| * (x + y1)
            ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 * (2 * (lam ^ 2 * E) / s) :=
          mul_le_mul bx2 h1 (by linarith) (by positivity)
        have h3 : 4 * lam ^ 4 * E ^ 2 / s ^ 2 * (2 * (lam ^ 2 * E) / s)
            = 8 * (lam ^ 6 * E ^ 3 / s ^ 3) := by field_simp; ring
        have h4 : lam ^ 6 * E ^ 3 / s ^ 3 ≤ M / s ^ 3 :=
          div_le_div_of_nonneg_right (hM 6 3 (by norm_num) (by norm_num)) (by positivity)
        have e' : 4 * M / s ^ 3 = 8 * (M / s ^ 3) / 2 := by ring
        rw [e']
        linarith
      have c4 : 3 * lam ^ 3 / s ^ 3 + 4 * lam ^ 2 / s * (4 * lam ^ 4 * E ^ 2 / s ^ 2)
          ≤ 19 * M / s ^ 3 := by
        have h1 := hM 3 0 (by norm_num) (by norm_num)
        rw [pow_zero, mul_one] at h1
        have h2 := hM 6 2 (by norm_num) (by norm_num)
        have e1 : 3 * lam ^ 3 / s ^ 3 + 4 * lam ^ 2 / s * (4 * lam ^ 4 * E ^ 2 / s ^ 2)
            = (3 * lam ^ 3 + 16 * (lam ^ 6 * E ^ 2)) / s ^ 3 := by field_simp; ring
        rw [e1]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have c5 : lam ^ 2 * C / (s ^ 2 * ((n : ℝ) - J))
          = lam ^ 2 * C / s ^ 2 * (1 / ((n : ℝ) - J)) := by field_simp
      have key2 : |Real.log (1 + x) - (y - y1 ^ 2 / 2)|
          ≤ |Real.log (1 + x) - (x - x ^ 2 / 2)| + |x - y| + |x ^ 2 - y1 ^ 2| / 2 := by
        have e : Real.log (1 + x) - (y - y1 ^ 2 / 2)
            = (Real.log (1 + x) - (x - x ^ 2 / 2)) + (x - y) - (x ^ 2 - y1 ^ 2) / 2 := by ring
        rw [e]
        have t1 := abs_sub ((Real.log (1 + x) - (x - x ^ 2 / 2)) + (x - y)) ((x ^ 2 - y1 ^ 2) / 2)
        have t2 := abs_add_le (Real.log (1 + x) - (x - x ^ 2 / 2)) (x - y)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
        linarith
      have e' : 32 * M / s ^ 3 = 9 * M / s ^ 3 + 19 * M / s ^ 3 + 4 * M / s ^ 3 := by ring
      linarith
  -- summation
  have hsum : ∑ J ∈ range n, ((J : ℝ) * ρ / s ^ 2 - (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4
        - ((J : ℝ) * ρ / s ^ 2) ^ 2 / 2)
      = (n : ℝ) * ρ / (2 * s) - (n : ℝ) * ((n : ℝ) - 2) * ρ * (2 - ρ) / (3 * s ^ 3)
        - ρ ^ 2 * (n : ℝ) * (2 * (n : ℝ) - 1) / (12 * s ^ 3) := by
    have e : ∀ J ∈ range n, ((J : ℝ) * ρ / s ^ 2
          - (J : ℝ) * ((J : ℝ) - 1) * ρ * (2 - ρ) / s ^ 4 - ((J : ℝ) * ρ / s ^ 2) ^ 2 / 2)
        = (J : ℝ) * (ρ / s ^ 2) - (J : ℝ) * ((J : ℝ) - 1) * (ρ * (2 - ρ) / s ^ 4)
          - (J : ℝ) ^ 2 * (ρ ^ 2 / (2 * s ^ 4)) := fun J _ ↦ by field_simp
    rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
      sum_range_cast, sum_range_mul_pred, sum_range_sq, hs]
    have hn' : (n : ℝ) = s + 1 := by linarith
    rw [hn']
    field_simp
    ring
  have hD := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ ↦ T J (mem_range.mp hJ))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hsum] at hD
  refine hD.trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have g1 : ∑ J ∈ range n, (if J < 3 then 13 * M / s ^ 2 else 0) ≤ 39 * M / s ^ 2 := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hc : ((range n).filter (fun J ↦ J < 3)).card ≤ 3 := by
      refine (card_le_card (t := range 3) fun J hJ ↦ ?_).trans (card_range 3).le
      exact mem_range.mpr (mem_filter.mp hJ).2
    have hc' : ((((range n).filter (fun J ↦ J < 3)).card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hc
    have := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 13 * M / s ^ 2)
    have e39 : 39 * M / s ^ 2 = 3 * (13 * M / s ^ 2) := by ring
    rw [e39]
    exact this
  have g2 : (n : ℝ) * (32 * M / s ^ 3) ≤ 48 * M / s ^ 2 := by
    have : (n : ℝ) ≤ 3 / 2 * s := by linarith
    calc (n : ℝ) * (32 * M / s ^ 3) ≤ 3 / 2 * s * (32 * M / s ^ 3) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 48 * M / s ^ 2 := by field_simp; ring
  have g3 : lam ^ 2 * C / s ^ 2 * ∑ J ∈ range n, 1 / ((n : ℝ) - J)
      ≤ lam ^ 2 * C / s ^ 2 * (1 + Real.log n) :=
    mul_le_mul_of_nonneg_left (sum_inv_sub_le n (by omega)) (by positivity)
  have e : (87 * lam ^ 6 * E ^ 4 + lam ^ 2 * C * (1 + Real.log n)) / s ^ 2
      = 39 * M / s ^ 2 + 48 * M / s ^ 2 + lam ^ 2 * C / s ^ 2 * (1 + Real.log n) := by
    rw [hMdef]; ring
  linarith

end LatinAsymptotics.Switching
