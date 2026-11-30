import Erdos725Proof.ThmCExact
import Erdos725Proof.ThmCReal
import LatinAsymptotics.Switching.RowFactor2
import LatinAsymptotics.Switching.Closed2

/-!
# Section 9 of the paper: Theorem `thm:Crow`

The real-number estimates that turn `lem:tau`, `lem:79`(iii) and the Section 8 inputs
(`ThmCApriori`, `ThmCFour`) into the hypotheses `RowData` of `prop:omega`, and the resulting
row estimate `thm:Crow`, with explicit constants.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.ThmC

section real


/-- **`lem:tau` rewritten for `w_J`** (exact): the error in the `w`-recursion is
`C_J·(n ϑ − n(n−1)/(n−2)·(−ϑ' − ϑ'' + J(D − D^M)))`. -/
theorem w_step {n m d J tp tp1 up vp vq dp dpm ab r : ℝ}
    (hn0 : n ≠ 0) (hn1 : n - 1 ≠ 0) (hn2 : n - 2 ≠ 0) (hm : m ≠ 0)
    (hd0 : d ≠ 0) (hr : r ≠ 0) (hab : ab = d / n * r)
    (htau : n * (n - 1) ^ 2 * tp1 = m * d + (J + 1) * (-d * tp + n * up - n * (n - 1) * dp) / ab)
    (hdp : (n - J - 2) * dp = tp - vp - vq - J * dpm) :
    n ^ 3 * tp1 / (m * d) - (n / (n - 1)) ^ 2
      - (J + 1) * ((-d + n * (m - 1) / (n - 2) - n * (n - 1) * (1 - 2 * (m - 1) / (n - 2)) / (n - 2)) / d)
        * (n ^ 3 * tp / (m * d)) / (r * (n - 1) ^ 2)
      = (J + 1) * n ^ 3 / (r * m * d ^ 2 * (n - 1) ^ 2)
        * (n * (up - (m - 1) * tp / (n - 2))
          - n * (n - 1) / (n - 2) * (-(vp - (m - 1) * tp / (n - 2)) - (vq - (m - 1) * tp / (n - 2))
            + J * (dp - dpm))) := by
  have hX : J * (dp - dpm) = (n - 2) * dp - tp + vp + vq := by linarith
  rw [hX]
  have e1 : tp1 = (m * d + (J + 1) * (-d * tp + n * up - n * (n - 1) * dp) / ab)
      / (n * (n - 1) ^ 2) := by
    rw [← htau]; field_simp
  rw [e1, hab]
  field_simp
  ring

/-- **The coefficient of `prop:omega`.** The paper writes `β = 2λ − 4` exactly; in fact
`β − (2λ − 4) = −2(2d − n)(2n − 3)/(d(n − 2)²)`, which is only `O(1/d)`. -/
theorem beta_diff {n d : ℝ} (hd0 : d ≠ 0) (hn2 : n - 2 ≠ 0) :
    (-d + n * ((n - d) - 1) / (n - 2) - n * (n - 1) * (1 - 2 * ((n - d) - 1) / (n - 2)) / (n - 2)) / d
      - (2 * (n / d) - 4) = -2 * (2 * d - n) * (2 * n - 3) / (d * (n - 2) ^ 2) := by
  field_simp
  ring


/-- The `cor:four` error terms, with explicit constants, for `n ≥ 16000`. -/
theorem bracket_bound {n d J q tq eu ev ev' ed : ℝ} (hn : 16000 ≤ n) (hd : 1 ≤ d)
    (hJ0 : 0 ≤ J) (hJ : J ≤ n) (hq : 0 ≤ q) (hq6 : 3 * n ^ 6 * q ≤ 1)
    (ht0 : 0 ≤ tq) (ht : tq ≤ 2 * d / (n * (n - 1)) + q)
    (heu : |eu| ≤ n / d * tq / (2 * ((n - 3) / 3.2)) + n ^ 3 * q)
    (hev : |ev| ≤ 4 * (n / d) * tq / ((n - 3) / 3.2) + n ^ 3 * q)
    (hev' : |ev'| ≤ 4 * (n / d) * tq / ((n - 3) / 3.2) + n ^ 3 * q)
    (hed : |ed| ≤ 80 * (n / d) * d / (n ^ 2 * ((n - 3) / 3.2) ^ 2) + n ^ 3 * q) :
    |n * eu - n * (n - 1) / (n - 2) * (-ev - ev' + J * ed)| ≤ 2825 / n := by
  have hn0 : 0 < n := by linarith
  have hd0 : 0 < d := by linarith
  have hS0 : 0 < (n - 3) / 3.2 := by apply div_pos <;> linarith
  set S := (n - 3) / 3.2 with hSdef
  have hS : 1 / S ≤ 4 / n := by
    rw [hSdef, one_div_div, div_le_div_iff₀ (by linarith) hn0]; norm_num; linarith
  have hS1 : 0 ≤ 1 / S := by positivity
  have hA0 : 0 ≤ n / d * tq := by positivity
  have hA : n / d * tq ≤ 4 / n + n * q := by
    calc n / d * tq ≤ n / d * (2 * d / (n * (n - 1)) + q) := by gcongr
      _ = 2 / (n - 1) + n * q / d := by field_simp
      _ ≤ 4 / n + n * q := by
        gcongr ?_ + ?_
        · rw [div_le_div_iff₀ (by linarith) hn0]; linarith
        · exact div_le_self (by positivity) hd
  have hB0 : 0 ≤ 4 / n + n * q := by positivity
  have hu : |eu| ≤ (4 / n + n * q) * (4 / n) / 2 + n ^ 3 * q := by
    refine heu.trans (add_le_add ?_ le_rfl)
    rw [show n / d * tq / (2 * S) = n / d * tq * (1 / S) / 2 by field_simp]
    gcongr
  have hv : ∀ e : ℝ, |e| ≤ 4 * (n / d) * tq / S + n ^ 3 * q →
      |e| ≤ 4 * (4 / n + n * q) * (4 / n) + n ^ 3 * q := fun e he ↦ by
    refine he.trans (add_le_add ?_ le_rfl)
    rw [show 4 * (n / d) * tq / S = 4 * (n / d * tq) * (1 / S) by field_simp]
    gcongr
  have hdd : |ed| ≤ 80 * (4 / n) ^ 2 / n + n ^ 3 * q := by
    refine hed.trans (add_le_add ?_ le_rfl)
    rw [show 80 * (n / d) * d / (n ^ 2 * S ^ 2) = 80 * (1 / S) ^ 2 / n by field_simp]
    gcongr
  have hK0 : 0 ≤ n * (n - 1) / (n - 2) := by
    apply div_nonneg (mul_nonneg hn0.le (by linarith)) (by linarith)
  have hK : n * (n - 1) / (n - 2) ≤ 2 * n := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hv1 := hv ev hev
  have hv2 := hv ev' hev'
  have hJd : |J * ed| ≤ n * (80 * (4 / n) ^ 2 / n + n ^ 3 * q) := by
    rw [abs_mul, abs_of_nonneg hJ0]
    exact mul_le_mul hJ hdd (abs_nonneg _) hn0.le
  have hin : |-ev - ev' + J * ed| ≤ |ev| + |ev'| + |J * ed| := by
    have := abs_add_three (-ev) (-ev') (J * ed)
    rw [abs_neg, abs_neg] at this
    rw [show -ev - ev' + J * ed = -ev + -ev' + J * ed by ring]
    exact this
  have hT : |n * eu - n * (n - 1) / (n - 2) * (-ev - ev' + J * ed)|
      ≤ n * ((4 / n + n * q) * (4 / n) / 2 + n ^ 3 * q)
        + 2 * n * (2 * (4 * (4 / n + n * q) * (4 / n) + n ^ 3 * q)
          + n * (80 * (4 / n) ^ 2 / n + n ^ 3 * q)) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hn0]; exact mul_le_mul_of_nonneg_left hu hn0.le
    · rw [abs_mul, abs_of_nonneg hK0]
      refine mul_le_mul hK ?_ (abs_nonneg _) (by positivity)
      linarith
  refine hT.trans ?_
  have e : n * ((4 / n + n * q) * (4 / n) / 2 + n ^ 3 * q)
        + 2 * n * (2 * (4 * (4 / n + n * q) * (4 / n) + n ^ 3 * q)
          + n * (80 * (4 / n) ^ 2 / n + n ^ 3 * q))
      = 2824 / n + q * (66 * n + 5 * n ^ 4 + 2 * n ^ 5) := by
    field_simp; ring
  rw [e]
  have hp : q * (66 * n + 5 * n ^ 4 + 2 * n ^ 5) ≤ 1 / n := by
    rw [le_div_iff₀ hn0]
    have h1 : 66 * n ^ 2 + 5 * n ^ 5 ≤ n ^ 6 := by
      have n3 : 66 ≤ n ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : 1 ≤ n) (by norm_num))
      have a : 66 * n ^ 2 ≤ n ^ 5 := calc
        66 * n ^ 2 = n ^ 2 * 66 := by ring
        _ ≤ n ^ 2 * n ^ 3 := mul_le_mul_of_nonneg_left n3 (by positivity)
        _ = n ^ 5 := by ring
      have b : 6 * n ^ 5 ≤ n ^ 6 := calc
        6 * n ^ 5 = n ^ 5 * 6 := by ring
        _ ≤ n ^ 5 * n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = n ^ 6 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hq]
  have : 2825 / n = 2824 / n + 1 / n := by ring
  linarith


/-- `C_J ≤ 4n/d²`. -/
theorem coef_bound {n m d J r : ℝ} (hn : 4 ≤ n) (hm : n ≤ 2 * m) (hd : 0 < d)
    (_hJ0 : 0 ≤ J) (hJ : J + 1 ≤ n) (hr : 1 ≤ r) :
    (J + 1) * n ^ 3 / (r * m * d ^ 2 * (n - 1) ^ 2) ≤ 4 * n / d ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hn1 : 0 < (n - 1) ^ 2 := by have : 0 < n - 1 := by linarith
                                   positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (J + 1) * n ^ 3 ≤ n ^ 4 := by
    calc (J + 1) * n ^ 3 ≤ n * n ^ 3 := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = n ^ 4 := by ring
  have h2 : n ^ 4 ≤ 2 * n ^ 2 * (n - 1) ^ 2 := by
    have : n ^ 2 ≤ 2 * (n - 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ n ^ 2)]
  have h3 : 2 * n ^ 2 * (n - 1) ^ 2 ≤ 4 * n * (r * m) * (n - 1) ^ 2 := by
    have : 2 * n ^ 2 ≤ 4 * n * (r * m) := by
      have : m ≤ r * m := le_mul_of_one_le_left hm0.le hr
      nlinarith
    exact mul_le_mul_of_nonneg_right this hn1.le
  have := (h1.trans h2).trans h3
  have hd2 : 0 ≤ d ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this hd2]

/-- The error of the `w`-recursion is at most `11300/d²`. -/
theorem err_bound {n m d J r X : ℝ} (hn : 4 ≤ n) (hm : n ≤ 2 * m) (hd : 0 < d)
    (hJ0 : 0 ≤ J) (hJ : J + 1 ≤ n) (hr : 1 ≤ r) (hX : |X| ≤ 2825 / n) :
    |(J + 1) * n ^ 3 / (r * m * d ^ 2 * (n - 1) ^ 2) * X| ≤ 11300 / d ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hC0 : 0 ≤ (J + 1) * n ^ 3 / (r * m * d ^ 2 * (n - 1) ^ 2) := by
    apply div_nonneg (by positivity)
    have : 0 < r := by linarith
    positivity
  rw [abs_mul, abs_of_nonneg hC0]
  calc (J + 1) * n ^ 3 / (r * m * d ^ 2 * (n - 1) ^ 2) * |X| ≤ 4 * n / d ^ 2 * (2825 / n) :=
        mul_le_mul (coef_bound hn hm hd hJ0 hJ hr) hX (abs_nonneg _) (by positivity)
    _ = 11300 / d ^ 2 := by field_simp; ring


/-- `3x⁶e^{−x} ≤ 1` for `x ≥ 16000`. -/
theorem pow6_exp_le {x : ℝ} (hx : 16000 ≤ x) : 3 * x ^ 6 * Real.exp (-x) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have h := Real.pow_div_factorial_le_exp x hx0.le 7
  have h7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [h7, div_le_iff₀ (by norm_num)] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have : 3 * x ^ 6 * 5040 ≤ x ^ 7 := by
    have : 3 * 5040 ≤ x := by linarith
    nlinarith [pow_pos hx0 6]
  nlinarith [Real.exp_pos x]

/-- `x^{0.55} ≥ 100` for `x ≥ 10⁴`. -/
theorem hundred_le_rpow {x : ℝ} (hx : 10000 ≤ x) : 100 ≤ x ^ (11 / 20 : ℝ) := by
  have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (11 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : (100 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  linarith

/-- `|β − (2λ − 4)| ≤ 8/d` for `0 < 2d ≤ n`, `n ≥ 8`. -/
theorem beta_close {n d : ℝ} (hn : 8 ≤ n) (hd : 0 < d) (hdn : 2 * d ≤ n) :
    |-2 * (2 * d - n) * (2 * n - 3) / (d * (n - 2) ^ 2)| ≤ 8 / d := by
  have hn2 : 0 < (n - 2) ^ 2 := by have : 0 < n - 2 := by linarith
                                   positivity
  have hpos : 0 < d * (n - 2) ^ 2 := mul_pos hd hn2
  have hnn : 0 ≤ 2 * (n - 2 * d) * (2 * n - 3) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  rw [abs_div, abs_of_pos hpos, div_le_div_iff₀ hpos hd,
    show -2 * (2 * d - n) * (2 * n - 3) = 2 * (n - 2 * d) * (2 * n - 3) by ring,
    abs_of_nonneg hnn]
  have h1 : 2 * (n - 2 * d) * (2 * n - 3) ≤ 8 * (n - 2) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hd.le]

/-- `w_J ≤ 5` from `lem:apriori`. -/
theorem w_le_five {n m d t q : ℝ} (hn : 16000 ≤ n) (hm : n ≤ 2 * m) (hd : 1 ≤ d)
    (hq : 0 ≤ q) (hq6 : 3 * n ^ 6 * q ≤ 1) (ht : t ≤ 2 * d / (n * (n - 1)) + q) :
    t / (m * d / n ^ 3) ≤ 5 := by
  have hn0 : 0 < n := by linarith
  have hm0 : 0 < m := by linarith
  have hd0 : 0 < d := by linarith
  rw [div_le_iff₀ (by positivity)]
  have a1 : 2 * d / (n * (n - 1)) ≤ 21 / 10 * d / n ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hd0.le hn0.le) (by linarith : (0 : ℝ) ≤ n / 10 - 21 / 10)]
  have a2 : q ≤ 4 / 10 * d / n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : n ^ 2 ≤ n ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have a3 : 5 / 2 * d / n ^ 2 ≤ 5 * (m * d / n ^ 3) := by
    rw [show 5 * (m * d / n ^ 3) = 5 * m * d / n ^ 3 by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ d * n ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hm this]
  have : 21 / 10 * d / n ^ 2 + 4 / 10 * d / n ^ 2 = 5 / 2 * d / n ^ 2 := by ring
  linarith

end real

/-- The coefficient `β` of the `w`-recursion (paper: `λ(3α − 1) − 1`, replaced there by
`2λ − 4`; see `beta_diff`). -/
noncomputable def betaC (m n : ℕ) : ℝ :=
  (-((n : ℝ) - m) + (n : ℝ) * ((m : ℝ) - 1) / ((n : ℝ) - 2)
    - (n : ℝ) * ((n : ℝ) - 1) * (1 - 2 * ((m : ℝ) - 1) / ((n : ℝ) - 2)) / ((n : ℝ) - 2))
    / ((n : ℝ) - m)

section inst

variable {m n : ℕ} (hn3 : 3 ≤ n)

theorem wJ_eq (hm0 : 0 < m) (hm : m < n) (J : ℕ) :
    wJ m n hn3 J = (n : ℝ) ^ 3 * tp m n hn3 J / ((m : ℝ) * ((n : ℝ) - m)) := by
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  have hd : (0 : ℝ) < (n : ℝ) - m := by linarith
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hn0 : (0 : ℝ) < n := by linarith
  unfold wJ taub
  field_simp

theorem tp_nonneg (J : ℕ) : 0 ≤ tp m n hn3 J := by unfold tp cardOm; positivity

theorem abar_pos (hm : m < n) {J : ℕ} (hJ : J < n) : 0 < Setting.abar m n J := by
  unfold Setting.abar
  exact div_pos (Nat.cast_pos.mpr (card_Om_pos hm (J + 1) (by omega)))
    (Nat.cast_pos.mpr (card_Om_pos hm J (by omega)))

theorem abar_eq_r (hm : m < n) (J : ℕ) :
    Setting.abar m n J = ((n : ℝ) - m) / n * rJ m n J := by
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  have hd : (0 : ℝ) < (n : ℝ) - m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  unfold rJ
  field_simp

include hn3 in
/-- `r_J ≥ 1`, i.e. `ā_J ≥ d/n`. -/
theorem rJ_ge_one (hm : m < n) : ∀ J : ℕ, J < n → 1 ≤ rJ m n J := by
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  have hd : (0 : ℝ) < (n : ℝ) - m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  intro J hJ
  cases J with
  | zero => rw [rJ_zero hm]
  | succ K =>
    have h := abar_rec hn3 (J := K) hJ hm
    have ha := abar_pos hm (J := K) (by omega)
    have ht := tp_nonneg hn3 (m := m) K
    have hge : ((n : ℝ) - m) / n ≤ Setting.abar m n (K + 1) := by
      rw [h]
      have : 0 ≤ ((K : ℝ) + 1) / n * tp m n hn3 K / Setting.abar m n K := by positivity
      linarith
    unfold rJ
    calc 1 = (n : ℝ) / ((n : ℝ) - m) * (((n : ℝ) - m) / n) := by field_simp
      _ ≤ (n : ℝ) / ((n : ℝ) - m) * Setting.abar m n (K + 1) := by gcongr

/-- **`prop:omega` hypotheses from Section 8.** For `n ≥ 16000`, `n/2 ≤ m < n`,
`d = n − m ≥ 100`, the a priori bound (`lem:apriori`) and `cor:four` at `(n, m)` give the
hypotheses `RowData` with `β = betaC m n` and `E = 11300`. -/
theorem rowData_of_bounds (hn : 16000 ≤ n) (hm2 : (n : ℝ) ≤ 2 * m) (hm : m < n)
    (hd100 : 100 ≤ (n : ℝ) - m)
    (hap : ∀ K : ℕ, K ≤ n - 2 →
      tp m n hn3 K ≤ 2 * ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) + Real.exp (-(n : ℝ)))
    (hfour : ∀ K : ℕ, 1 ≤ K → K ≤ n - 3 →
      |up m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        lam m n * tp m n hn3 (K - 1) / (2 * nStar n) + errE n ∧
      |vp m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        4 * lam m n * tp m n hn3 (K - 1) / nStar n + errE n ∧
      |vq m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        4 * lam m n * tp m n hn3 (K - 1) / nStar n + errE n ∧
      ∀ x : Fin n, x.val < K →
        |dp m n hn3 K - dpm m n hn3 K x| ≤
          80 * lam m n * ((n : ℝ) - m) / ((n : ℝ) ^ 2 * nStar n ^ 2) + errE n) :
    RowData n ((n : ℝ) - m) (betaC m n) 11300 (wJ m n hn3) (rJ m n) := by
  have hn' : (16000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  have hd0 : (0 : ℝ) < (n : ℝ) - m := by linarith
  have hm0' : (0 : ℝ) < m := by linarith
  have hm0 : 0 < m := by exact_mod_cast hm0'
  have hn1 : (n : ℝ) - 1 ≠ 0 := by intro h; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by intro h; linarith
  have hq6 := pow6_exp_le hn'
  have hrho : rho m n = (n : ℝ) / ((n : ℝ) - m) - 1 := by unfold rho; field_simp; ring
  refine
    { hn := by omega
      hd := hd100
      hdn := by linarith
      hE := by norm_num
      hβ := ?_
      r0 := rJ_zero hm
      rrec := fun J hJ ↦ by rw [rJ_rec hn3 (by omega) hm0 hm, hrho]
      w0 := ?_
      wnn := fun J _ ↦ by
        rw [wJ_eq hn3 hm0 hm]
        exact div_nonneg (mul_nonneg (by positivity) (tp_nonneg hn3 J))
          (mul_nonneg hm0'.le hd0.le)
      wle := fun J hJ ↦ by
        unfold wJ taub
        exact w_le_five hn' hm2 (by linarith) (Real.exp_pos _).le hq6 (hap J (by omega))
      wrec := ?_ }
  · have hb := beta_diff (n := (n : ℝ)) (d := (n : ℝ) - m) hd0.ne' hn2
    rw [sub_sub_cancel] at hb
    unfold betaC
    rw [hb]
    exact beta_close (by linarith) hd0 (by linarith)
  · rw [wJ_eq hn3 hm0 hm, tp_zero hn3 hm]
    field_simp
  · intro J hJ
    have hr := rJ_ge_one hn3 hm J (by omega)
    have htau := tau_rec hn3 (J := J) (by omega) hm
    obtain ⟨DM, hdp, hX⟩ : ∃ DM : ℝ,
        ((n : ℝ) - J - 2) * dp m n hn3 J
          = tp m n hn3 J - vp m n hn3 J - vq m n hn3 J - (J : ℝ) * DM ∧
        |(n : ℝ) * (up m n hn3 J - ((m : ℝ) - 1) * tp m n hn3 J / ((n : ℝ) - 2))
          - (n : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - 2) *
            (-(vp m n hn3 J - ((m : ℝ) - 1) * tp m n hn3 J / ((n : ℝ) - 2))
              - (vq m n hn3 J - ((m : ℝ) - 1) * tp m n hn3 J / ((n : ℝ) - 2))
              + (J : ℝ) * (dp m n hn3 J - DM))| ≤ 2825 / n := by
      rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
      · subst hJ0
        refine ⟨0, ?_, ?_⟩
        · have := dp_zero hn3 hm
          push_cast
          linarith
        · rw [up_zero hn3 hm, vp_zero hn3 hm, vq_zero hn3 hm]
          simp only [sub_self, Nat.cast_zero, zero_mul, neg_zero, add_zero, mul_zero]
          rw [abs_zero]
          positivity
      · obtain ⟨h1, h2, h3, h4⟩ := hfour J hJ0 (by omega)
        let x : Fin n := ⟨0, by omega⟩
        refine ⟨dpm m n hn3 J x, dp_ident hn3 (by omega) hm (x := x) hJ0, ?_⟩
        unfold lam nStar errE at h1 h2 h3 h4
        have ht := hap (J - 1) (by omega)
        exact bracket_bound hn' (by linarith) (Nat.cast_nonneg J)
          (by have : J ≤ n := by omega
              exact_mod_cast this)
          (Real.exp_pos _).le hq6 (tp_nonneg hn3 _) ht h1 h2 h3 (h4 x hJ0)
    have key := w_step (n := (n : ℝ)) (m := (m : ℝ)) (d := (n : ℝ) - m) (J := (J : ℝ))
      (dpm := DM) hn0.ne' hn1 hn2 hm0'.ne' hd0.ne' (by linarith) (abar_eq_r hm J) htau hdp
    have hJr : (J : ℝ) + 1 ≤ n := by
      have : J + 1 ≤ n := by omega
      exact_mod_cast this
    convert err_bound (by linarith) hm2 hd0 (Nat.cast_nonneg J) hJr hr hX using 2
    rw [wJ_eq hn3 hm0 hm, wJ_eq hn3 hm0 hm]
    unfold betaC
    exact key

/-- **Theorem `thm:Crow`** (one row), at a fixed `(n, m)`, from the Section 8 bounds:
`|ln L(m+1,n) − ln L(m,n) − ln R(n,m) + 1/2 − 1/(3n)| ≤ 102578·n/(n−m)³`, where
`R(n,m) = rowFactor n m = n!(n−m)^{2n}((n−m−1)n)!/((n−m)n)!` is the Lean row factor. -/
theorem thmCrow_at (hn : 16000 ≤ n) (hm2 : (n : ℝ) ≤ 2 * m) (hm : m < n)
    (hd100 : 100 ≤ (n : ℝ) - m)
    (hap : ∀ K : ℕ, K ≤ n - 2 →
      tp m n hn3 K ≤ 2 * ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) + Real.exp (-(n : ℝ)))
    (hfour : ∀ K : ℕ, 1 ≤ K → K ≤ n - 3 →
      |up m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        lam m n * tp m n hn3 (K - 1) / (2 * nStar n) + errE n ∧
      |vp m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        4 * lam m n * tp m n hn3 (K - 1) / nStar n + errE n ∧
      |vq m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        4 * lam m n * tp m n hn3 (K - 1) / nStar n + errE n ∧
      ∀ x : Fin n, x.val < K →
        |dp m n hn3 K - dpm m n hn3 K x| ≤
          80 * lam m n * ((n : ℝ) - m) / ((n : ℝ) ^ 2 * nStar n ^ 2) + errE n) :
    |Real.log (Erdos725.L (m + 1) n : ℝ) - Real.log (Erdos725.L m n : ℝ)
        - Real.log (rowFactor n m) + 1 / 2 - 1 / (3 * (n : ℝ))|
      ≤ 102578 * n / ((n : ℝ) - m) ^ 3 := by
  have h := rowData_of_bounds hn3 hn hm2 hm hd100 hap hfour
  have hrow := h.row_bound
  have hmn : (m : ℝ) < n := by exact_mod_cast hm
  have hd0 : (0 : ℝ) < (n : ℝ) - m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hL0 := LatinAsymptotics.rect_L_pos n m hm.le
  have hL1 := LatinAsymptotics.rect_L_pos n (m + 1) hm
  have hdiv := Setting.L_succ_div m n (by exact_mod_cast hL0.ne')
  have hlog : Real.log (Erdos725.L (m + 1) n : ℝ) - Real.log (Erdos725.L m n : ℝ)
      = Real.log (n.factorial : ℝ) + (n : ℝ) * Real.log (((n : ℝ) - m) / n)
        + ∑ J ∈ range n, Real.log (rJ m n J) := by
    rw [← Real.log_div hL1.ne' hL0.ne', hdiv,
      Real.log_mul (by positivity) (prod_ne_zero_iff.mpr fun J hJ ↦
        (abar_pos hm (mem_range.mp hJ)).ne'),
      Real.log_prod fun J hJ ↦ (abar_pos hm (mem_range.mp hJ)).ne']
    have : ∀ J ∈ range n, Real.log (Setting.abar m n J)
        = Real.log (((n : ℝ) - m) / n) + Real.log (rJ m n J) := fun J hJ ↦ by
      rw [abar_eq_r hm J, Real.log_mul (by positivity)
        (by linarith [rJ_ge_one hn3 hm J (mem_range.mp hJ)])]
    rw [sum_congr rfl this, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  have hrf := log_rowFactor_sum (n := n) (D := n - m) (by omega) (by omega) (by omega)
  rw [show n - (n - m) = m by omega, Nat.cast_sub hm.le, sum_neg_distrib] at hrf
  have e : Real.log (Erdos725.L (m + 1) n : ℝ) - Real.log (Erdos725.L m n : ℝ)
        - Real.log (rowFactor n m) + 1 / 2 - 1 / (3 * (n : ℝ))
      = ∑ J ∈ range n, Real.log (rJ m n J)
        + ∑ i ∈ range n, Real.log (1 - (i : ℝ) / (((n : ℝ) - m) * n))
        + 1 / 2 - 1 / (3 * (n : ℝ)) := by
    rw [hlog]; linarith
  rw [e]
  refine hrow.trans (le_of_eq ?_)
  norm_num

end inst

end Erdos725Proof.ThmC
