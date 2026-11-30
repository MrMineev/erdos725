import LatinAsymptotics.Upper.E1
import LatinAsymptotics.Upper.Moments
import LatinAsymptotics.Upper.RowSum

/-!
# The inequality `Φ_d(s) ≤ ln(ds) + 16/(ds)²` for `ds ≥ 4`
-/

open Finset

namespace LatinAsymptotics

open RowConst

/-- The rational part of the estimate. -/
theorem phi_aux {μ s ε : ℝ} (hμ : 4 ≤ μ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε * μ ^ 2 ≤ 2) :
    (μ + (1 - s)) ^ 2 / μ * (((1 - ε) / μ) ^ 2 + (1 - (1 - ε) / μ) ^ 2 / (μ - s)) - 1
        - (μ - s) * (1 - s) / (μ + (1 - s)) ^ 2
        + 2 * ((μ - s) * (1 - s) * (1 - 2 * s)) / (3 * (μ + (1 - s)) ^ 3)
      ≤ 16 / μ ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  set q : ℝ := 1 - s with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hq1 : q < 1 := by rw [hq]; linarith
  have hm : 0 < μ - s := by linarith
  set y : ℝ := 1 / μ with hy
  have hy0 : 0 < y := by positivity
  have hy4 : y ≤ 1 / 4 := by
    rw [hy, div_le_div_iff₀ hμ0 (by norm_num)]; linarith
  have hyμ : y * μ = 1 := by rw [hy]; field_simp
  have hεy : ε ≤ 2 * y ^ 2 := by
    have : ε = ε * μ ^ 2 * y ^ 2 := by
      have : μ ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, mul_comm, hyμ]; norm_num
      rw [mul_assoc, this, mul_one]
    rw [this]
    nlinarith [sq_nonneg y]
  -- P1
  have P1 : q * y - 3 * y ^ 2 ≤ (μ - s) * q / (μ + q) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have e : (q * y - 3 * y ^ 2) * (μ + q) ^ 2
        = q * μ + 2 * q ^ 2 + q ^ 3 * y - 3 * (1 + q * y) ^ 2 := by
      have h2 : y ^ 2 * (μ + q) ^ 2 = (1 + q * y) ^ 2 := by
        rw [← mul_pow, mul_add, hyμ, mul_comm y q]
      have h1 : q * y * (μ + q) ^ 2 = q * μ * (y * μ) + 2 * q ^ 2 * (y * μ) + q ^ 3 * y := by ring
      rw [sub_mul, mul_assoc 3, h2, h1, hyμ]; ring
    rw [e]
    have : q ^ 3 * y ≤ 1 := by
      have : q ^ 3 ≤ 1 := pow_le_one₀ hq0 hq1.le
      nlinarith
    nlinarith [mul_nonneg hq0 hy0.le, sq_nonneg q, mul_nonneg hq0 hs0.le]
  -- P2
  have P2 : 2 * ((μ - s) * q * (1 - 2 * s)) / (3 * (μ + q) ^ 3) ≤ y ^ 2 := by
    have h3 : (μ - s) * q * (1 - 2 * s) ≤ μ + q := by
      have h1 : q * (1 - 2 * s) ≤ 1 := by nlinarith
      nlinarith
    have h4 : 2 * ((μ - s) * q * (1 - 2 * s)) / (3 * (μ + q) ^ 3) ≤ 2 * (μ + q) / (3 * (μ + q) ^ 3) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine h4.trans ?_
    have h5 : 2 * (μ + q) / (3 * (μ + q) ^ 3) = 2 / (3 * (μ + q) ^ 2) := by
      have : μ + q ≠ 0 := by positivity
      field_simp
    rw [h5, hy, one_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hμ0.le hq0]
  -- T
  have T : (μ + q) ^ 2 / μ * ((1 - ε) / μ) ^ 2 ≤ y + 3 * y ^ 2 := by
    have h1 : ((1 - ε) / μ) ^ 2 ≤ y ^ 2 := by
      rw [hy, div_pow, div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : ε ≤ 1 := by nlinarith [sq_nonneg y]
      nlinarith
    have h2 : (μ + q) ^ 2 / μ = (μ + q) ^ 2 * y := by rw [hy]; ring
    have h3 : (μ + q) ^ 2 * y * y ^ 2 = (1 + q * y) ^ 2 * y := by
      have : (μ + q) ^ 2 * y ^ 2 = (1 + q * y) ^ 2 := by
        rw [← mul_pow, add_mul, mul_comm μ y, hyμ]
      calc (μ + q) ^ 2 * y * y ^ 2 = (μ + q) ^ 2 * y ^ 2 * y := by ring
        _ = _ := by rw [this]
    calc (μ + q) ^ 2 / μ * ((1 - ε) / μ) ^ 2 ≤ (μ + q) ^ 2 / μ * y ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + q * y) ^ 2 * y := by rw [h2, h3]
      _ ≤ y + 3 * y ^ 2 := by
        have : q * y ≤ y := by nlinarith
        nlinarith [mul_nonneg hq0 hy0.le]
  -- R
  have R : (μ + q) ^ 2 / (μ * (μ - s)) ≤ 1 + (1 + q) * y + 5 * y ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e : (1 + (1 + q) * y + 5 * y ^ 2) * (μ * (μ - s))
        = (μ + (1 + q) * (y * μ) + 5 * y * (y * μ)) * (μ - s) := by ring
    rw [e, hyμ]
    have : 5 * y * 1 * s ≤ 5 / 4 := by nlinarith
    nlinarith [mul_nonneg hq0 hs0.le, mul_nonneg hy0.le hm.le, mul_nonneg hq0 hμ0.le]
  -- S
  have S0 : 0 ≤ 1 - (1 - ε) / μ := by
    have : (1 - ε) / μ = (1 - ε) * y := by rw [hy]; ring
    rw [this]; nlinarith
  have S : (1 - (1 - ε) / μ) ^ 2 ≤ 1 - 2 * y + 3 * y ^ 2 := by
    have e : (1 - ε) / μ = (1 - ε) * y := by rw [hy]; ring
    rw [e] at S0 ⊢
    have h1 : 1 - (1 - ε) * y ≤ 1 - y + 2 * y ^ 3 := by nlinarith
    have h2 : (1 - (1 - ε) * y) ^ 2 ≤ (1 - y + 2 * y ^ 3) ^ 2 := pow_le_pow_left₀ S0 h1 2
    refine h2.trans ?_
    have h3 : y ^ 3 ≤ y ^ 2 / 4 := by nlinarith [sq_nonneg y]
    have h4 : 0 ≤ y ^ 4 := by positivity
    have h6 : y ^ 6 ≤ y ^ 2 / 4 := by
      have : y ^ 4 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hy0.le hy4 4
        linarith
      have e : y ^ 6 = y ^ 2 * y ^ 4 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left this (sq_nonneg y)
      linarith only [this]
    have e : (1 - y + 2 * y ^ 3) ^ 2 = 1 - 2 * y + y ^ 2 + 4 * y ^ 3 - 4 * y ^ 4 + 4 * y ^ 6 := by
      ring
    rw [e]
    linarith only [h3, h4, h6]
  have RS : (μ + q) ^ 2 / μ * ((1 - (1 - ε) / μ) ^ 2 / (μ - s)) ≤ 1 - s * y + 9 * y ^ 2 := by
    have e : (μ + q) ^ 2 / μ * ((1 - (1 - ε) / μ) ^ 2 / (μ - s))
        = (μ + q) ^ 2 / (μ * (μ - s)) * (1 - (1 - ε) / μ) ^ 2 := by
      field_simp
    rw [e]
    have hR' : 0 ≤ 1 + (1 + q) * y + 5 * y ^ 2 := by
      have := mul_nonneg (by linarith only [hq0] : (0 : ℝ) ≤ 1 + q) hy0.le
      linarith only [this, sq_nonneg y]
    refine (mul_le_mul R S (sq_nonneg _) hR').trans ?_
    have h3 : y ^ 3 ≤ y ^ 2 / 4 := by
      have := mul_le_mul_of_nonneg_left hy4 (sq_nonneg y)
      have e : y ^ 3 = y ^ 2 * y := by ring
      linarith only [this, e]
    have h4 : y ^ 4 ≤ y ^ 2 / 16 := by
      have h := pow_le_pow_left₀ hy0.le hy4 2
      have := mul_le_mul_of_nonneg_left h (sq_nonneg y)
      have e : y ^ 4 = y ^ 2 * y ^ 2 := by ring
      linarith only [this, e]
    have h5 : 0 ≤ y ^ 3 := by positivity
    have h6 : q * y ^ 2 ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_right hq1.le (sq_nonneg y)
      linarith only [this]
    have h7 : 0 ≤ q * y ^ 2 := by positivity
    have h8 : q * y ^ 3 ≤ y ^ 3 := by
      have := mul_le_mul_of_nonneg_right hq1.le h5
      linarith only [this]
    have e : (1 + (1 + q) * y + 5 * y ^ 2) * (1 - 2 * y + 3 * y ^ 2)
        = 1 - s * y + 6 * y ^ 2 - 2 * (q * y ^ 2) + 3 * (q * y ^ 3) - 7 * y ^ 3 + 15 * y ^ 4 := by
      rw [hq]; ring
    rw [e]
    linarith only [h3, h4, h5, h6, h7, h8, sq_nonneg y]
  have e16 : 16 / μ ^ 2 = 16 * y ^ 2 := by rw [hy]; ring
  rw [mul_add, e16]
  linarith only [P1, P2, T, RS, hq]

/-- `Φ_d(s) ≤ ln(ds) + 16/(ds)²` for `ds ≥ 4`. -/
theorem RowConst.Phi_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {d : ℕ} (hd : 2 ≤ d)
    (hμ : 4 ≤ (d : ℝ) * s) :
    Phi s d ≤ Real.log (d * s) + 16 / ((d : ℝ) * s) ^ 2 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set μ : ℝ := d * s with hμd
  have hμ0 : 0 < μ := by linarith
  have hk : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hm : ((d : ℝ) - 1) * s = μ - s := by rw [hμd]; ring
  have hm0 : 0 < μ - s := by linarith
  have hβ := binE_log_le hs0.le hs1 (d - 1)
  rw [hk, hm] at hβ
  have he1 := RowConst.e1_eq s (d := d) (by omega)
  have he2 := RowConst.e2_eq s hd
  rw [hm] at he2
  rw [← hμd] at he1
  set ε : ℝ := (1 - s) ^ d with hε
  have hε0 : 0 ≤ ε := pow_nonneg (by linarith) _
  have hεμ : ε * μ ^ 2 ≤ 2 := by
    have h1 : ε ≤ Real.exp (-μ) := by
      have : (1 - s) ^ d ≤ Real.exp (-s) ^ d :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg s) d
      rw [← Real.exp_nat_mul] at this
      have e : (d : ℝ) * -s = -μ := by rw [hμd]; ring
      rwa [e] at this
    have h2 : μ ^ 2 / 2 ≤ Real.exp μ := by
      have := Real.quadratic_le_exp_of_nonneg hμ0.le
      linarith
    have h3 : Real.exp (-μ) * Real.exp μ = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (-μ) * (μ ^ 2 / 2) ≤ 1 := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    have h5 : ε * (μ ^ 2 / 2) ≤ Real.exp (-μ) * (μ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have e1v : e1 s d = (1 - ε) / μ := by
    rw [eq_div_iff hμ0.ne']; linarith
  have e2v : e2 s d = (1 - (1 - ε) / μ) / (μ - s) := by
    rw [eq_div_iff hm0.ne', ← e1v]; linarith
  have hcE : cE s d = ((1 - ε) / μ) ^ 2 + (1 - (1 - ε) / μ) ^ 2 / (μ - s) := by
    unfold cE
    rw [hm, e2v, e1v]
    field_simp
  have hcEpos : 0 < cE s d := by
    have h := RowConst.one_le_mul_cE hs0.le hd
    rw [hm] at h
    by_contra hneg
    have : (1 + (μ - s)) * cE s d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hneg)
    linarith
  have h1m : (0 : ℝ) < 1 + (μ - s) := by linarith
  set A : ℝ := (1 + (μ - s)) ^ 2 / μ * cE s d with hA
  have hApos : 0 < A := by positivity
  have hlogA : Real.log A = 2 * Real.log (1 + (μ - s)) - Real.log μ + Real.log (cE s d) := by
    rw [hA, Real.log_mul (by positivity) hcEpos.ne', Real.log_div (by positivity) hμ0.ne',
      Real.log_pow]
    push_cast; ring
  have hAle := Real.log_le_sub_one_of_pos hApos
  have aux := phi_aux hμ hs0 hs1 hε0 hεμ
  rw [← hcE] at aux
  have e : μ + (1 - s) = 1 + (μ - s) := by ring
  rw [e] at aux
  unfold Phi beta
  have e3 : (μ - s) * (1 - s) / (2 * (1 + (μ - s)) ^ 2) * 2
      = (μ - s) * (1 - s) / (1 + (μ - s)) ^ 2 := by field_simp
  have e4 : (μ - s) * (1 - s) * (1 - 2 * s) / (3 * (1 + (μ - s)) ^ 3) * 2
      = 2 * ((μ - s) * (1 - s) * (1 - 2 * s)) / (3 * (1 + (μ - s)) ^ 3) := by ring
  linarith

end LatinAsymptotics
