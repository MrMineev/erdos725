import Mathlib

/-!
# Summation of the logarithms of the level ratios (pure real analysis)
-/

open Finset

namespace LatinAsymptotics.Switching

theorem log_term {x y : ℝ} (hx : 0 ≤ x) : |Real.log (1 + x) - y| ≤ |x - y| + x ^ 2 := by
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x); linarith
  have h2 : x - x ^ 2 ≤ Real.log (1 + x) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + x)
    have : x - x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_comm₀ (by linarith) (by nlinarith)]
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
      nlinarith [pow_nonneg hx 3]
    linarith
  have h3 : |Real.log (1 + x) - x| ≤ x ^ 2 := by rw [abs_le]; constructor <;> linarith
  calc |Real.log (1 + x) - y| = |(x - y) + (Real.log (1 + x) - x)| := by ring_nf
    _ ≤ |x - y| + |Real.log (1 + x) - x| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem sum_range_cast (k : ℕ) : ∑ J ∈ range k, (J : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

set_option maxHeartbeats 1600000 in
/-- The summation of the logarithms: an abstract recursion for the level ratios `r J` in terms
of link probabilities `t J` gives the sum of `log (r J)` up to an error of order `1 / n`. -/
theorem sum_log_le {n : ℕ} (hn : 3 ≤ n) {d m lam E : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hdm : d + m = n) (hlam : lam = n / d) (hE : 1 ≤ E) {r t : ℕ → ℝ}
    (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K)
    (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / ((n : ℝ) - 1))
    (ht2 : ∀ K, 1 ≤ K → K ≤ n - 2 →
      |t K - m * d / (n * ((n : ℝ) - 1) ^ 2)| ≤ 3 * lam * E ^ 2 / ((n : ℝ) - 1) ^ 2) :
    |∑ J ∈ range n, Real.log (r J) - n * Real.log (d / n) - m / (2 * d)|
      ≤ 8 * lam ^ 4 * E ^ 2 / ((n : ℝ) - 1) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s : ℝ := (n : ℝ) - 1 with hs
  have hs2 : 2 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hdn : d ≤ n := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hd]; linarith
  have hlam0 : 0 < lam := by linarith
  have hlamd : lam * d = n := by rw [hlam]; field_simp
  have hE0 : 0 < E := by linarith
  have hdn0 : 0 < d / n := div_pos hd hn0
  have hlamdn : lam * (d / n) = 1 := by rw [hlam]; field_simp
  -- A: the ratios are at least `d / n`
  have A : ∀ J, J ≤ n - 1 → d / n ≤ r J := by
    intro J
    induction J with
    | zero => intro _; rw [h0]
    | succ J ih =>
      intro hJ
      have hr := ih (by omega)
      rw [hrec (J + 1) (by omega) hJ, Nat.add_sub_cancel]
      have : 0 ≤ ((J + 1 : ℕ) : ℝ) * t J / (n * r J) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ht0 J (by omega)))
          (mul_nonneg hn0.le (hdn0.le.trans hr))
      linarith
  -- B: `lam * r J - 1` is small
  have B : ∀ J, J ≤ n - 1 → 0 ≤ lam * r J - 1 ∧ lam * r J - 1 ≤ lam ^ 2 * E / n := by
    intro J hJ
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (A J hJ) hlam0.le
      linarith
    · rcases Nat.eq_zero_or_pos J with rfl | hJ1
      · rw [h0, hlamdn, sub_self]; positivity
      · have hr := A (J - 1) (by omega)
        have hr0 : 0 < r (J - 1) := hdn0.trans_le hr
        rw [hrec J hJ1 hJ, mul_add, hlamdn, add_sub_cancel_left]
        have hJs : (J : ℝ) ≤ s := by
          have : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
          push_cast at this; rw [hs]; linarith
        have h1 : (J : ℝ) * t (J - 1) ≤ s * (E / s) :=
          mul_le_mul hJs (ht1 _ (by omega)) (ht0 _ (by omega)) hs0.le
        have h1' : s * (E / s) = E := by field_simp
        have h2 : (J : ℝ) * t (J - 1) / (n * r (J - 1)) ≤ E / d := by
          rw [div_le_div_iff₀ (mul_pos hn0 hr0) hd]
          have : d ≤ n * r (J - 1) := by
            have := mul_le_mul_of_nonneg_left hr hn0.le
            rwa [mul_div_cancel₀ _ hn0.ne'] at this
          calc (J : ℝ) * t (J - 1) * d ≤ E * d := by
                exact mul_le_mul_of_nonneg_right (by linarith) hd.le
            _ ≤ E * (n * r (J - 1)) := mul_le_mul_of_nonneg_left this hE0.le
        calc lam * ((J : ℝ) * t (J - 1) / (n * r (J - 1))) ≤ lam * (E / d) :=
              mul_le_mul_of_nonneg_left h2 hlam0.le
          _ = lam ^ 2 * E / n := by rw [hlam]; field_simp
  -- C: the terms
  have C : ∀ J, J < n →
      |Real.log (r J) - Real.log (d / n) - J * (m / (d * s ^ 2))| ≤ 5 * lam ^ 4 * E ^ 2 / s ^ 2 := by
    intro J hJ
    have hpos : 0 ≤ 5 * lam ^ 4 * E ^ 2 / s ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos J with rfl | hJ1
    · simpa [h0] using hpos
    have hJn : J ≤ n - 1 := by omega
    obtain ⟨bx0, bx1⟩ := B J hJn
    obtain ⟨by0, by1⟩ := B (J - 1) (by omega)
    have hr := A (J - 1) (by omega)
    have hr0 : 0 < r (J - 1) := hdn0.trans_le hr
    have hrJ : r J = d / n * (1 + (lam * r J - 1)) := by
      rw [add_sub_cancel, ← mul_assoc, mul_comm (d / n), hlamdn, one_mul]
    have hlog : Real.log (r J) = Real.log (d / n) + Real.log (1 + (lam * r J - 1)) := by
      conv_lhs => rw [hrJ]
      rw [Real.log_mul hdn0.ne' (by linarith)]
    rw [hlog, add_sub_cancel_left]
    refine (log_term bx0).trans ?_
    have hx2 : (lam * r J - 1) ^ 2 ≤ lam ^ 4 * E ^ 2 / s ^ 2 := by
      have h1 : lam ^ 2 * E / n ≤ lam ^ 2 * E / s :=
        div_le_div_of_nonneg_left (by positivity) hs0 (by linarith)
      have h2 : (lam * r J - 1) ^ 2 ≤ (lam ^ 2 * E / s) ^ 2 :=
        pow_le_pow_left₀ bx0 (bx1.trans h1) 2
      calc _ ≤ _ := h2
        _ = _ := by rw [div_pow]; ring
    set x' : ℝ := lam * r (J - 1) - 1 with hx'
    set tt : ℝ := t (J - 1) with htt
    set rho : ℝ := m * d / (n * s ^ 2) with hrho
    have htt0 : 0 ≤ tt := ht0 _ (by omega)
    have hrr : r (J - 1) = (1 + x') / lam := by rw [hx']; field_simp; ring
    have hx1 : 0 < 1 + x' := by linarith
    have ident : lam * r J - 1 - J * (m / (d * s ^ 2))
        = J / d * lam * ((tt - rho) - tt * x' / (1 + x')) := by
      rw [hrec J hJ1 hJn, mul_add, hlamdn, add_sub_cancel_left, ← htt, hrr, hrho, hlam]
      field_simp
      ring
    have hfrac : tt * x' / (1 + x') ≤ tt * x' := by
      rw [div_le_iff₀ hx1]
      nlinarith [mul_nonneg (mul_nonneg htt0 by0) by0]
    have hfrac0 : 0 ≤ tt * x' / (1 + x') := div_nonneg (mul_nonneg htt0 by0) hx1.le
    have habs : |(tt - rho) - tt * x' / (1 + x')| ≤ |tt - rho| + tt * x' := by
      calc _ ≤ |tt - rho| + |tt * x' / (1 + x')| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg hfrac0]; linarith
    have hJd : 0 ≤ (J : ℝ) / d * lam := by positivity
    have hxy : |lam * r J - 1 - J * (m / (d * s ^ 2))| ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
      rw [ident, abs_mul, abs_of_nonneg hJd]
      refine (mul_le_mul_of_nonneg_left habs hJd).trans ?_
      have hrho0 : 0 ≤ rho := by rw [hrho]; positivity
      rcases Nat.eq_or_lt_of_le hJ1 with hJe | hJ2
      · -- `J = 1`
        have hJ0 : J - 1 = 0 := by omega
        have hJc : (J : ℝ) = 1 := by rw [← hJe]; simp
        have hx0 : x' = 0 := by rw [hx', hJ0, h0, hlamdn, sub_self]
        have ht : tt ≤ E / s := ht1 _ (by omega)
        have hrhoE : rho ≤ E / s := by
          rw [hrho, div_le_div_iff₀ (by positivity) hs0]
          have : m * d ≤ n * s := by
            have hm' : m = n - d := by linarith
            rw [hs, hm']; nlinarith [sq_nonneg (2 * d - n)]
          calc m * d * s ≤ n * s * s := mul_le_mul_of_nonneg_right this hs0.le
            _ = 1 * (n * s ^ 2) := by ring
            _ ≤ E * (n * s ^ 2) := mul_le_mul_of_nonneg_right hE (by positivity)
        have h1 : |tt - rho| ≤ E / s := by
          rw [abs_le]; constructor <;> linarith
        rw [hx0, mul_zero, add_zero, hJc]
        calc 1 / d * lam * |tt - rho| ≤ 1 / d * lam * (E / s) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = lam ^ 2 * E / (n * s) := by rw [hlam]; field_simp
          _ ≤ lam ^ 2 * E / (s * s) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right (by linarith) hs0.le)
          _ ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
              rw [← pow_two]
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have : lam ^ 2 ≤ lam ^ 4 := pow_le_pow_right₀ hlam1 (by norm_num)
              have : E ≤ E ^ 2 := by nlinarith
              nlinarith [pow_pos hlam0 4, pow_pos hlam0 2]
      · -- `J ≥ 2`
        have h1 := ht2 (J - 1) (by omega) (by omega)
        rw [← htt] at h1
        have ht : tt ≤ E / s := ht1 _ (by omega)
        have h2 : tt * x' ≤ E / s * (lam ^ 2 * E / s) :=
          mul_le_mul ht (by1.trans
            (div_le_div_of_nonneg_left (by positivity) hs0 (by linarith))) by0
            (by positivity)
        have h3 : |tt - rho| + tt * x' ≤ 4 * lam ^ 2 * E ^ 2 / s ^ 2 := by
          have e : E / s * (lam ^ 2 * E / s) = lam ^ 2 * E ^ 2 / s ^ 2 := by
            field_simp
          have : 3 * lam * E ^ 2 / s ^ 2 ≤ 3 * lam ^ 2 * E ^ 2 / s ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [mul_nonneg (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1)) (pow_pos hE0 2).le]
          rw [e] at h2
          have e2 : 4 * lam ^ 2 * E ^ 2 / s ^ 2
              = 3 * lam ^ 2 * E ^ 2 / s ^ 2 + lam ^ 2 * E ^ 2 / s ^ 2 := by ring
          linarith
        have hJs : (J : ℝ) ≤ s := by
          have : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
          push_cast at this; rw [hs]; linarith
        have h4 : (J : ℝ) / d * lam ≤ lam ^ 2 := by
          have : (J : ℝ) / d ≤ lam := by
            rw [hlam]; exact div_le_div_of_nonneg_right (by linarith) hd.le
          nlinarith
        calc (J : ℝ) / d * lam * (|tt - rho| + tt * x')
            ≤ lam ^ 2 * (4 * lam ^ 2 * E ^ 2 / s ^ 2) :=
              mul_le_mul h4 h3 (by positivity) (by positivity)
          _ = 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by ring
    have e : 5 * lam ^ 4 * E ^ 2 / s ^ 2
        = 4 * lam ^ 4 * E ^ 2 / s ^ 2 + lam ^ 4 * E ^ 2 / s ^ 2 := by ring
    linarith
  -- D: summation
  have hsum : ∑ J ∈ range n, (J : ℝ) * (m / (d * s ^ 2)) = m / (2 * d) + m / (2 * d * s) := by
    rw [← sum_mul, sum_range_cast, ← hs]
    have : (n : ℝ) = s + 1 := by rw [hs]; ring
    rw [this]
    field_simp
  have hD : |∑ J ∈ range n, (Real.log (r J) - Real.log (d / n) - J * (m / (d * s ^ 2)))|
      ≤ n * (5 * lam ^ 4 * E ^ 2 / s ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun J hJ ↦ C J (mem_range.mp hJ)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hsum] at hD
  have hlast : m / (2 * d * s) ≤ lam ^ 4 * E ^ 2 / (2 * s) := by
    have h1 : m / d ≤ lam := by
      rw [hlam]; exact div_le_div_of_nonneg_right (by linarith) hd.le
    have h2 : lam ≤ lam ^ 4 * E ^ 2 := by
      have : lam ≤ lam ^ 4 := by
        calc lam = lam ^ 1 := (pow_one _).symm
          _ ≤ lam ^ 4 := pow_le_pow_right₀ hlam1 (by norm_num)
      have : (1 : ℝ) ≤ E ^ 2 := by nlinarith
      nlinarith [pow_pos hlam0 4]
    calc m / (2 * d * s) = m / d / (2 * s) := by field_simp
      _ ≤ lam ^ 4 * E ^ 2 / (2 * s) :=
          div_le_div_of_nonneg_right (h1.trans h2) (by positivity)
  have hlast0 : 0 ≤ m / (2 * d * s) := by positivity
  have hmain : (n : ℝ) * (5 * lam ^ 4 * E ^ 2 / s ^ 2) ≤ 15 / 2 * lam ^ 4 * E ^ 2 / s := by
    have : (n : ℝ) ≤ 3 / 2 * s := by rw [hs]; linarith
    calc (n : ℝ) * (5 * lam ^ 4 * E ^ 2 / s ^ 2)
        ≤ 3 / 2 * s * (5 * lam ^ 4 * E ^ 2 / s ^ 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 15 / 2 * lam ^ 4 * E ^ 2 / s := by field_simp; ring
  have e : 8 * lam ^ 4 * E ^ 2 / s
      = 15 / 2 * lam ^ 4 * E ^ 2 / s + lam ^ 4 * E ^ 2 / (2 * s) := by field_simp; ring
  rw [abs_le] at hD ⊢
  constructor <;> linarith [hD.1, hD.2]

end LatinAsymptotics.Switching
