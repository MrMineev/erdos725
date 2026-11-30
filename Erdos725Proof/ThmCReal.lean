/-
Copyright (c) 2026 The Erdos725 Project. All rights reserved.
-/
import Mathlib

/-!
# Section 9 (`sec:thmC`): the real analysis of `prop:omega` and `thm:Crow`

This file is pure real analysis. The hypotheses `RowData` record what Section 9 extracts
from the identities of Sections 6–8 for one row (fixed `n`, `d = n − m`):
`r_J = λ ā_J` satisfies `eq:rJ`, `w_J = 1 + ω_J` is bounded by `lem:apriori` and satisfies the
`lem:tau` recursion up to an error `E/d²`. From them we prove, with explicit constants,
* `RowData.w_crude`: `|ω_J| ≤ C₄/d` (first step of the proof of `prop:omega`),
* `RowData.w_fine`: `|ω_J − 2/n − J(2λ−4)/n²| ≤ C₅/d²` (`prop:omega`),
* `RowData.row_bound`: the expansion of `∑_J ln r_J` in the proof of `thm:Crow`.
-/

namespace Erdos725Proof.ThmC

open Finset Real

/-- The data of one row in Section 9, for `λ = n/d`, `ρ = λ − 1`:
`r_0 = 1`, `r_{J+1} = 1 + (J+1)ρ w_J/(n² r_J)` (`eq:rJ`), `w_0 = (n/(n−1))²`,
`0 ≤ w_J ≤ 5` (`lem:apriori`), and the `lem:tau` recursion
`w_{J+1} = (n/(n−1))² + (J+1) β w_J/(r_J (n−1)²) + O(E/d²)` with `β = 2λ − 4 + O(1/d)`. -/
structure RowData (n : ℕ) (d β E : ℝ) (w r : ℕ → ℝ) : Prop where
  hn : 8 ≤ n
  hd : 100 ≤ d
  hdn : 2 * d ≤ n
  hE : 0 ≤ E
  hβ : |β - (2 * ((n : ℝ) / d) - 4)| ≤ 8 / d
  r0 : r 0 = 1
  rrec : ∀ J : ℕ, J + 2 ≤ n →
    r (J + 1) = 1 + ((J : ℝ) + 1) * ((n : ℝ) / d - 1) * w J / ((n : ℝ) ^ 2 * r J)
  w0 : w 0 = ((n : ℝ) / ((n : ℝ) - 1)) ^ 2
  wnn : ∀ J : ℕ, J + 2 ≤ n → 0 ≤ w J
  wle : ∀ J : ℕ, J + 2 ≤ n → w J ≤ 5
  wrec : ∀ J : ℕ, J + 3 ≤ n →
    |w (J + 1) - ((n : ℝ) / ((n : ℝ) - 1)) ^ 2
      - ((J : ℝ) + 1) * β * w J / (r J * ((n : ℝ) - 1) ^ 2)| ≤ E / d ^ 2

/-- `(x/(x−1))² = 1 + 2/x + O(1/x²)`. -/
theorem sq_ratio_bounds (x : ℝ) (hx : 8 ≤ x) :
    0 ≤ (x / (x - 1)) ^ 2 - 1 ∧ (x / (x - 1)) ^ 2 - 1 ≤ 4 / x ∧
      |(x / (x - 1)) ^ 2 - 1 - 2 / x| ≤ 6 / x ^ 2 := by
  have h1 : x - 1 ≠ 0 := by intro h; linarith
  have hx0 : x ≠ 0 := by intro h; linarith
  have e : (x / (x - 1)) ^ 2 - 1 = (2 * x - 1) / (x - 1) ^ 2 := by field_simp; ring
  have e2 : (x / (x - 1)) ^ 2 - 1 - 2 / x = (3 * x - 2) / (x * (x - 1) ^ 2) := by
    field_simp; ring
  have hp : 0 < (x - 1) ^ 2 := by positivity
  have hxp : 0 < x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; apply div_nonneg <;> nlinarith
  · rw [e, div_le_div_iff₀ hp hxp]; nlinarith
  · rw [e2, abs_of_nonneg (by apply div_nonneg <;> nlinarith),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- `1/(x−1)² ≤ 2/x²` and `0 ≤ 1/(x−1)² − 1/x² ≤ 4/x³`. -/
theorem inv_sq_bounds (x : ℝ) (hx : 8 ≤ x) :
    1 / (x - 1) ^ 2 ≤ 2 / x ^ 2 ∧ 0 ≤ 1 / (x - 1) ^ 2 - 1 / x ^ 2 ∧
      1 / (x - 1) ^ 2 - 1 / x ^ 2 ≤ 4 / x ^ 3 := by
  have h1 : x - 1 ≠ 0 := by intro h; linarith
  have hx0 : x ≠ 0 := by intro h; linarith
  have hp : 0 < (x - 1) ^ 2 := by positivity
  have hxp : 0 < x := by linarith
  have e : 1 / (x - 1) ^ 2 - 1 / x ^ 2 = (2 * x - 1) / (x ^ 2 * (x - 1) ^ 2) := by
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ hp (by positivity)]; nlinarith
  · rw [e]; apply div_nonneg <;> nlinarith
  · rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ x ^ 2 := by positivity
    nlinarith [mul_nonneg this (by nlinarith : (0 : ℝ) ≤ 2 * x ^ 2 - 7 * x + 4)]

/-- A product bound used throughout: `|a b c/(r q)| ≤ A B C/q` for `0 ≤ a ≤ A`, `|b| ≤ B`,
`0 ≤ c ≤ C`, `1 ≤ r`, `0 < q`. -/
theorem abs_prod_div_le {a b c r q A B C : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A) (hb : |b| ≤ B)
    (hc : 0 ≤ c) (hc' : c ≤ C) (hr : 1 ≤ r) (hq : 0 < q) :
    |a * b * c / (r * q)| ≤ A * B * C / q := by
  have hrq : 0 < r * q := by nlinarith
  have hB : 0 ≤ B := (abs_nonneg b).trans hb
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc, abs_of_pos hrq,
    div_le_div_iff₀ hrq hq]
  have h1 : a * |b| * c ≤ A * B * C :=
    mul_le_mul (mul_le_mul ha' hb (abs_nonneg _) (by linarith)) hc' hc
      (mul_nonneg (by linarith) hB)
  have h2 : 0 ≤ A * B * C := (mul_nonneg (mul_nonneg ha (abs_nonneg _)) hc).trans h1
  calc a * |b| * c * q ≤ A * B * C * q := mul_le_mul_of_nonneg_right h1 hq.le
    _ ≤ A * B * C * (r * q) := by
      apply mul_le_mul_of_nonneg_left _ h2
      nlinarith

namespace RowData

variable {n : ℕ} {d β E : ℝ} {w r : ℕ → ℝ} (h : RowData n d β E w r)
include h

theorem d_pos : 0 < d := by linarith [h.hd]

theorem n_ge : (200 : ℝ) ≤ n := by linarith [h.hd, h.hdn]

theorem n_pos : (0 : ℝ) < n := by linarith [h.n_ge]

theorem d_le : d ≤ n := by linarith [h.hdn, h.d_pos]

theorem lam_ge : 2 ≤ (n : ℝ) / d := by
  rw [le_div_iff₀ h.d_pos]; linarith [h.hdn]

theorem rho_nn : 0 ≤ (n : ℝ) / d - 1 := by linarith [h.lam_ge]

/-- `λ/n = 1/d`. -/
theorem lam_div : (n : ℝ) / d / n = 1 / d := by
  have := h.n_pos.ne'; have := h.d_pos.ne'; field_simp

/-- `ρ/n ≤ 1/d`. -/
theorem rho_div : ((n : ℝ) / d - 1) / n ≤ 1 / d := by
  rw [sub_div, h.lam_div]
  have : 0 < 1 / (n : ℝ) := by have := h.n_pos; positivity
  linarith

theorem inv_d_le : 1 / (n : ℝ) ≤ 1 / d :=
  one_div_le_one_div_of_le h.d_pos h.d_le

theorem inv_d_small : 1 / d ≤ 1 / 100 :=
  one_div_le_one_div_of_le (by norm_num) h.hd

/-- `|β| ≤ 5λ`. -/
theorem beta_le : |β| ≤ 5 * ((n : ℝ) / d) := by
  have h1 := h.hβ
  have h2 : 8 / d ≤ 1 := by
    rw [div_le_one h.d_pos]; linarith [h.hd]
  have h3 := h.lam_ge
  have : |β| ≤ |β - (2 * ((n : ℝ) / d) - 4)| + |2 * ((n : ℝ) / d) - 4| := by
    have := abs_add_le (β - (2 * ((n : ℝ) / d) - 4)) (2 * ((n : ℝ) / d) - 4)
    simpa using this
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * ((n : ℝ) / d) - 4)] at this
  linarith

/-- `r_J ≥ 1` and `r_J ≤ 1 + 5/d` (consequence of `eq:rJ` and `w_J ≤ 5`). -/
theorem r_bounds : ∀ J : ℕ, J + 1 ≤ n → 1 ≤ r J ∧ r J ≤ 1 + 5 / d := by
  intro J
  induction J with
  | zero =>
    intro _
    rw [h.r0]
    have : 0 ≤ 5 / d := by have := h.d_pos; positivity
    constructor <;> linarith
  | succ J ih =>
    intro hJ
    obtain ⟨h1, -⟩ := ih (by omega)
    rw [h.rrec J (by omega)]
    have hw0 := h.wnn J (by omega)
    have hw5 := h.wle J (by omega)
    have hρ := h.rho_nn
    have hn0 := h.n_pos
    have hJn : (J : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
    have hr0 : 0 < r J := by linarith
    have hy0 : 0 ≤ ((J : ℝ) + 1) * ((n : ℝ) / d - 1) * w J / ((n : ℝ) ^ 2 * r J) := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (mul_nonneg (by positivity) hρ) hw0
    have hy : ((J : ℝ) + 1) * ((n : ℝ) / d - 1) * w J / ((n : ℝ) ^ 2 * r J) ≤ 5 / d := by
      rw [div_le_iff₀ (by positivity)]
      have e1 : ((J : ℝ) + 1) * ((n : ℝ) / d - 1) * w J ≤ n * ((n : ℝ) / d - 1) * 5 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hJn hρ) hw5 hw0 (mul_nonneg hn0.le hρ)
      have e2 : (n : ℝ) * ((n : ℝ) / d - 1) * 5 = 5 * (((n : ℝ) / d - 1) / n) * n ^ 2 := by
        field_simp
      have e3 : 5 * (((n : ℝ) / d - 1) / n) * n ^ 2 ≤ 5 * (1 / d) * n ^ 2 := by
        have := h.rho_div
        have : (0 : ℝ) ≤ n ^ 2 := by positivity
        nlinarith
      have e4 : 5 * (1 / d) * (n : ℝ) ^ 2 ≤ 5 / d * ((n : ℝ) ^ 2 * r J) := by
        have : 0 ≤ 5 / d * (n : ℝ) ^ 2 := by have := h.d_pos; positivity
        rw [mul_one_div]
        nlinarith
      linarith
    constructor <;> linarith

theorem r_pos {J : ℕ} (hJ : J + 1 ≤ n) : 0 < r J := by
  linarith [(h.r_bounds J hJ).1]

/-- `|r_J − 1| ≤ 5/d`. -/
theorem r_sub_one {J : ℕ} (hJ : J + 1 ≤ n) : |r J - 1| ≤ 5 / d := by
  obtain ⟨h1, h2⟩ := h.r_bounds J hJ
  rw [abs_of_nonneg (by linarith)]; linarith

/-- **First step of `prop:omega`:** `|ω_J| = |w_J − 1| ≤ (54 + E)/d` for `J ≤ n − 2`. -/
theorem w_crude : ∀ J : ℕ, J + 2 ≤ n → |w J - 1| ≤ (54 + E) / d := by
  have hd := h.d_pos
  have hn8 : (8 : ℝ) ≤ n := by linarith [h.n_ge]
  obtain ⟨s0, s1, -⟩ := sq_ratio_bounds (n : ℝ) hn8
  have hnd : 4 / (n : ℝ) ≤ 4 / d := div_le_div_of_nonneg_left (by norm_num) hd h.d_le
  have hE1 : E / d ^ 2 ≤ E / d := by
    apply div_le_div_of_nonneg_left h.hE hd
    nlinarith [h.hd]
  intro J hJ
  cases J with
  | zero =>
    rw [h.w0, abs_of_nonneg s0]
    have : 0 ≤ (50 + E) / d := by have := h.hE; positivity
    have e : (54 + E) / d = 4 / d + (50 + E) / d := by ring
    linarith
  | succ J =>
    have hrec := h.wrec J (by omega)
    obtain ⟨hr1, -⟩ := h.r_bounds J (by omega)
    have hJn : (J : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
    have hq : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by
      have : (1 : ℝ) < n := by linarith
      positivity
    have hB := abs_prod_div_le (a := (J : ℝ) + 1) (b := β) (c := w J) (r := r J)
      (q := ((n : ℝ) - 1) ^ 2) (by positivity) hJn h.beta_le (h.wnn J (by omega))
      (h.wle J (by omega)) hr1 hq
    obtain ⟨i1, -, -⟩ := inv_sq_bounds (n : ℝ) hn8
    have hB' : (n : ℝ) * (5 * ((n : ℝ) / d)) * 5 / ((n : ℝ) - 1) ^ 2 ≤ 50 / d := by
      have e : (n : ℝ) * (5 * ((n : ℝ) / d)) * 5 / ((n : ℝ) - 1) ^ 2
          = 25 * ((n : ℝ) / d / n) * (n : ℝ) ^ 2 * (1 / ((n : ℝ) - 1) ^ 2) := by
        have := h.n_pos.ne'; field_simp; norm_num
      rw [e, h.lam_div]
      have : (n : ℝ) ^ 2 * (1 / ((n : ℝ) - 1) ^ 2) ≤ 2 := by
        have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by have := h.n_pos; positivity
        calc (n : ℝ) ^ 2 * (1 / ((n : ℝ) - 1) ^ 2) ≤ (n : ℝ) ^ 2 * (2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left i1 hn2.le
          _ = 2 := by field_simp
      have h1d : 0 ≤ 1 / d := by positivity
      calc 25 * (1 / d) * (n : ℝ) ^ 2 * (1 / ((n : ℝ) - 1) ^ 2)
          = 25 * (1 / d) * ((n : ℝ) ^ 2 * (1 / ((n : ℝ) - 1) ^ 2)) := by ring
        _ ≤ 25 * (1 / d) * 2 := by gcongr
        _ = 50 / d := by ring
    have key : |w (J + 1) - 1| ≤ |w (J + 1) - ((n : ℝ) / ((n : ℝ) - 1)) ^ 2
        - ((J : ℝ) + 1) * β * w J / (r J * ((n : ℝ) - 1) ^ 2)|
        + |((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - 1|
        + |((J : ℝ) + 1) * β * w J / (r J * ((n : ℝ) - 1) ^ 2)| := by
      have e : w (J + 1) - 1 = (w (J + 1) - ((n : ℝ) / ((n : ℝ) - 1)) ^ 2
          - ((J : ℝ) + 1) * β * w J / (r J * ((n : ℝ) - 1) ^ 2))
          + (((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - 1)
          + ((J : ℝ) + 1) * β * w J / (r J * ((n : ℝ) - 1) ^ 2) := by ring
      rw [e]
      exact abs_add_three _ _ _
    rw [abs_of_nonneg s0] at key
    have e : (54 + E) / d = E / d + 4 / d + 50 / d := by ring
    linarith


/-- `|w_J − r_J| ≤ (59 + E)/d`. -/
theorem w_sub_r {J : ℕ} (hJ : J + 2 ≤ n) : |w J - r J| ≤ (59 + E) / d := by
  have h1 := h.w_crude J hJ
  have h2 := h.r_sub_one (J := J) (by omega)
  have e : w J - r J = (w J - 1) - (r J - 1) := by ring
  rw [e]
  have := abs_sub (w J - 1) (r J - 1)
  have e2 : (59 + E) / d = (54 + E) / d + 5 / d := by ring
  linarith

/-- `|w_J/r_J − 1| ≤ (59 + E)/d`. -/
theorem w_div_r {J : ℕ} (hJ : J + 2 ≤ n) : |w J / r J - 1| ≤ (59 + E) / d := by
  have hr := (h.r_bounds J (by omega)).1
  have hr0 : 0 < r J := by linarith
  have e : w J / r J - 1 = (w J - r J) / r J := by field_simp
  rw [e, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
  have := h.w_sub_r hJ
  have h0 : 0 ≤ (59 + E) / d := by have := h.hE; have := h.d_pos; positivity
  nlinarith

end RowData

/-- The main term `W_J = 1 + 2/n + J(2λ − 4)/n²` of `prop:omega`. -/
noncomputable def Wm (n : ℕ) (d : ℝ) (J : ℕ) : ℝ :=
  1 + 2 / (n : ℝ) + (J : ℝ) * (2 * ((n : ℝ) / d) - 4) / (n : ℝ) ^ 2

namespace RowData

variable {n : ℕ} {d β E : ℝ} {w r : ℕ → ℝ} (h : RowData n d β E w r)
include h

theorem W_sub_one {J : ℕ} (hJ : J ≤ n) : |Wm n d J - 1| ≤ 4 / d := by
  unfold Wm
  have hc0 : 0 ≤ 2 * ((n : ℝ) / d) - 4 := by linarith [h.lam_ge]
  have hJn : (J : ℝ) ≤ n := by exact_mod_cast hJ
  have hn := h.n_pos
  have hd := h.d_pos
  have e1 : (J : ℝ) * (2 * ((n : ℝ) / d) - 4) / (n : ℝ) ^ 2 ≤ 2 / d := by
    calc (J : ℝ) * (2 * ((n : ℝ) / d) - 4) / (n : ℝ) ^ 2
        ≤ (n : ℝ) * (2 * ((n : ℝ) / d)) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hJn (by linarith) hc0 hn.le) (by positivity)
      _ = 2 / d := by field_simp
  have e0 : 0 ≤ (J : ℝ) * (2 * ((n : ℝ) / d) - 4) / (n : ℝ) ^ 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0) (by positivity)
  have e2 : 2 / (n : ℝ) ≤ 2 / d := div_le_div_of_nonneg_left (by norm_num) hd h.d_le
  have e3 : 0 ≤ 2 / (n : ℝ) := by positivity
  have e4 : 4 / d = 2 / d + 2 / d := by ring
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **Proposition `prop:omega`:** `|ω_J − 2/n − J(2λ−4)/n²| ≤ (330 + 5E)/d²` for
`0 ≤ J ≤ n − 2`. -/
theorem w_fine : ∀ J : ℕ, J + 2 ≤ n → |w J - Wm n d J| ≤ (330 + 5 * E) / d ^ 2 := by
  have hd := h.d_pos
  have hn := h.n_pos
  have hn8 : (8 : ℝ) ≤ n := by linarith [h.n_ge]
  obtain ⟨-, -, s2⟩ := sq_ratio_bounds (n : ℝ) hn8
  obtain ⟨i1, i2, i3⟩ := inv_sq_bounds (n : ℝ) hn8
  have hnd2 : 6 / (n : ℝ) ^ 2 ≤ 6 / d ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [h.d_le])
  have hE0 := h.hE
  intro J hJ
  cases J with
  | zero =>
    rw [h.w0]
    unfold Wm
    have e : ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - (1 + 2 / (n : ℝ) + ((0 : ℕ) : ℝ) * (2 * ((n : ℝ) / d) - 4)
        / (n : ℝ) ^ 2) = ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - 1 - 2 / (n : ℝ) := by
      push_cast; ring
    rw [e]
    have : 0 ≤ (324 + 5 * E) / d ^ 2 := by positivity
    have e2 : (330 + 5 * E) / d ^ 2 = 6 / d ^ 2 + (324 + 5 * E) / d ^ 2 := by ring
    linarith
  | succ J =>
    have hrec := h.wrec J (by omega)
    obtain ⟨hr1, -⟩ := h.r_bounds J (by omega)
    have hr0 : 0 < r J := by linarith
    have hJn : (J : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
    have hq : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by
      have : (1 : ℝ) < n := by linarith
      positivity
    have hq0 : ((n : ℝ) - 1) ^ 2 ≠ 0 := hq.ne'
    set c := 2 * ((n : ℝ) / d) - 4 with hc
    have hc0 : 0 ≤ c := by linarith [h.lam_ge]
    have hc2 : c ≤ 2 * ((n : ℝ) / d) := by linarith
    set q := ((n : ℝ) - 1) ^ 2 with hqd
    -- the three pieces of `X = β w/(r q) − c/n²`
    have T1 := abs_prod_div_le (a := 1) (b := β - c) (c := w J) (r := r J) (q := q)
      zero_le_one le_rfl h.hβ (h.wnn J (by omega)) (h.wle J (by omega)) hr1 hq
    have T2 := abs_prod_div_le (a := c) (b := w J - r J) (c := 1) (r := r J) (q := q)
      hc0 hc2 (h.w_sub_r (J := J) (by omega)) zero_le_one le_rfl hr1 hq
    have T3 : |c * (1 / q - 1 / (n : ℝ) ^ 2)| ≤ 2 * ((n : ℝ) / d) * (4 / (n : ℝ) ^ 3) := by
      rw [abs_mul, abs_of_nonneg hc0, abs_of_nonneg i2]
      exact mul_le_mul hc2 i3 i2 (by linarith)
    have eX : β * w J / (r J * q) - c / (n : ℝ) ^ 2
        = 1 * (β - c) * w J / (r J * q) + c * (w J - r J) * 1 / (r J * q)
          + c * (1 / q - 1 / (n : ℝ) ^ 2) := by
      field_simp; ring
    -- bounds of the pieces by `K/(n d²)`
    have b1 : 1 * (8 / d) * 5 / q ≤ 80 / ((n : ℝ) * d ^ 2) := by
      have : 1 * (8 / d) * 5 / q = 40 / d * (1 / q) := by ring
      rw [this]
      calc 40 / d * (1 / q) ≤ 40 / d * (2 / (n : ℝ) ^ 2) := by gcongr
        _ = 80 / ((n : ℝ) * d ^ 2) * (d / n) := by field_simp; ring
        _ ≤ 80 / ((n : ℝ) * d ^ 2) * 1 := by
          gcongr; rw [div_le_one hn]; exact h.d_le
        _ = 80 / ((n : ℝ) * d ^ 2) := mul_one _
    have b2 : 2 * ((n : ℝ) / d) * ((59 + E) / d) * 1 / q ≤ 4 * (59 + E) / ((n : ℝ) * d ^ 2) := by
      have : 2 * ((n : ℝ) / d) * ((59 + E) / d) * 1 / q
          = 2 * ((n : ℝ) / d) * ((59 + E) / d) * (1 / q) := by ring
      rw [this]
      calc 2 * ((n : ℝ) / d) * ((59 + E) / d) * (1 / q)
          ≤ 2 * ((n : ℝ) / d) * ((59 + E) / d) * (2 / (n : ℝ) ^ 2) := by gcongr
        _ = 4 * (59 + E) / ((n : ℝ) * d ^ 2) := by field_simp; ring
    have b3 : 2 * ((n : ℝ) / d) * (4 / (n : ℝ) ^ 3) ≤ 8 / ((n : ℝ) * d ^ 2) := by
      calc 2 * ((n : ℝ) / d) * (4 / (n : ℝ) ^ 3) = 8 / ((n : ℝ) * d ^ 2) * (d / n) := by
            field_simp; ring
        _ ≤ 8 / ((n : ℝ) * d ^ 2) * 1 := by
          gcongr; rw [div_le_one hn]; exact h.d_le
        _ = 8 / ((n : ℝ) * d ^ 2) := mul_one _
    have hX : |β * w J / (r J * q) - c / (n : ℝ) ^ 2| ≤ (324 + 4 * E) / ((n : ℝ) * d ^ 2) := by
      rw [eX]
      have := abs_add_three (1 * (β - c) * w J / (r J * q)) (c * (w J - r J) * 1 / (r J * q))
        (c * (1 / q - 1 / (n : ℝ) ^ 2))
      have e : (324 + 4 * E) / ((n : ℝ) * d ^ 2)
          = 80 / ((n : ℝ) * d ^ 2) + 4 * (59 + E) / ((n : ℝ) * d ^ 2)
            + 8 / ((n : ℝ) * d ^ 2) := by ring
      linarith
    have hJX : |((J : ℝ) + 1) * (β * w J / (r J * q) - c / (n : ℝ) ^ 2)|
        ≤ (324 + 4 * E) / d ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((J : ℝ) + 1) * |β * w J / (r J * q) - c / (n : ℝ) ^ 2|
          ≤ (n : ℝ) * ((324 + 4 * E) / ((n : ℝ) * d ^ 2)) :=
            mul_le_mul hJn hX (abs_nonneg _) hn.le
        _ = (324 + 4 * E) / d ^ 2 := by field_simp
    have eW : w (J + 1) - Wm n d (J + 1)
        = (w (J + 1) - ((n : ℝ) / ((n : ℝ) - 1)) ^ 2
            - ((J : ℝ) + 1) * β * w J / (r J * ((n : ℝ) - 1) ^ 2))
          + (((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - 1 - 2 / (n : ℝ))
          + ((J : ℝ) + 1) * (β * w J / (r J * q) - c / (n : ℝ) ^ 2) := by
      unfold Wm
      rw [hqd, hc]
      push_cast
      field_simp
      ring
    rw [eW]
    have := abs_add_three (w (J + 1) - ((n : ℝ) / ((n : ℝ) - 1)) ^ 2
            - ((J : ℝ) + 1) * β * w J / (r J * ((n : ℝ) - 1) ^ 2))
          (((n : ℝ) / ((n : ℝ) - 1)) ^ 2 - 1 - 2 / (n : ℝ))
          (((J : ℝ) + 1) * (β * w J / (r J * q) - c / (n : ℝ) ^ 2))
    have e : (330 + 5 * E) / d ^ 2 = E / d ^ 2 + 6 / d ^ 2 + (324 + 4 * E) / d ^ 2 := by ring
    linarith

end RowData

/-- `ln(1 − x) = −x − x²/2 + O(x³)`. -/
theorem log_one_sub_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |Real.log (1 - x) + x + x ^ 2 / 2| ≤ 2 * x ^ 3 := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; linarith
  have key := Real.abs_log_sub_add_sum_range_le hx 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_nonneg h0] at key
  have e : (0 : ℝ) + x ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + x ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ)
      + Real.log (1 - x) = Real.log (1 - x) + x + x ^ 2 / 2 := by norm_num; ring
  rw [e] at key
  refine key.trans ?_
  rw [div_le_iff₀ (by linarith)]
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  nlinarith [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1)]

/-- `ln(1 + y) = y − y²/2 + O(y³)`. -/
theorem log_one_add_bound {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |Real.log (1 + y) - (y - y ^ 2 / 2)| ≤ 2 * y ^ 3 := by
  have hy : |(-y)| < 1 := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have key := Real.abs_log_sub_add_sum_range_le hy 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg h0] at key
  have e : (0 : ℝ) + (-y) ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + (-y) ^ (1 + 1) / ((1 : ℕ) + 1 : ℝ)
      + Real.log (1 - -y) = Real.log (1 + y) - (y - y ^ 2 / 2) := by
    rw [sub_neg_eq_add]; norm_num; ring
  rw [e] at key
  refine key.trans ?_
  rw [div_le_iff₀ (by linarith)]
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  nlinarith [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1)]

/-- `|∑_{J<N} f J| ≤ N·B` if every `|f J| ≤ B`. -/
theorem abs_sum_range_le {N : ℕ} {f : ℕ → ℝ} {B : ℝ} (hf : ∀ J ∈ range N, |f J| ≤ B) :
    |∑ J ∈ range N, f J| ≤ N * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have := sum_le_card_nsmul (range N) (fun J ↦ |f J|) B hf
  simpa using this

/-- `∑_{J<N} (a(J+1) + b(J+1)J − c(J+1)²)`. -/
theorem sum_poly3 (a b c : ℝ) (N : ℕ) :
    ∑ J ∈ range N, (a * ((J : ℝ) + 1) + b * ((J : ℝ) + 1) * J - c * ((J : ℝ) + 1) ^ 2)
      = a * N * (N + 1) / 2 + b * ((N : ℝ) - 1) * N * (N + 1) / 3
        - c * N * (N + 1) * (2 * N + 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `∑_{i<N} (p i + q i²)`. -/
theorem sum_poly2 (p q : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (p * (i : ℝ) + q * (i : ℝ) ^ 2)
      = p * N * ((N : ℝ) - 1) / 2 + q * ((N : ℝ) - 1) * N * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The exact second-order terms of `thm:Crow` cancel up to `O(1/d²)`. -/
theorem Q_closed (x d : ℝ) (hx : x ≠ 0) (hd : d ≠ 0) :
    (x / d - 1) * (1 + 2 / x) / x ^ 2 * (x - 1) * (x - 1 + 1) / 2
      + (x / d - 1) * (2 * (x / d) - 4 - (x / d - 1)) / x ^ 4 * (x - 1 - 1) * (x - 1)
        * (x - 1 + 1) / 3
      - (x / d - 1) ^ 2 / (2 * x ^ 4) * (x - 1) * (x - 1 + 1) * (2 * (x - 1) + 1) / 6
      - (1 / (d * x) * x * (x - 1) / 2 + 1 / (2 * (d * x) ^ 2) * (x - 1) * x * (2 * x - 1) / 6)
      + 1 / 2 - 1 / (3 * x)
      = -(21 * d ^ 2 * x - 23 * d ^ 2 - 30 * d * x ^ 2 + 30 * d * x + 6 * x ^ 3
          - 6 * x ^ 2) / (12 * d ^ 2 * x ^ 3) := by
  field_simp
  ring

/-- `|Q| ≤ 15x/d³` for `1 ≤ d ≤ x`. -/
theorem Q_bound (x d : ℝ) (hd1 : 1 ≤ d) (hdx : d ≤ x) :
    |-(21 * d ^ 2 * x - 23 * d ^ 2 - 30 * d * x ^ 2 + 30 * d * x + 6 * x ^ 3
          - 6 * x ^ 2) / (12 * d ^ 2 * x ^ 3)| ≤ 15 * x / d ^ 3 := by
  have hd : 0 < d := by linarith
  have hx : 0 < x := by linarith
  have hx1 : d ^ 3 ≤ d ^ 2 * x := by nlinarith [sq_nonneg d]
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 12 * d ^ 2 * x ^ 3),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have a1 : d ^ 2 * x ≤ x ^ 3 := by nlinarith [mul_le_mul hdx hdx hd.le hx.le]
  have a3 : d * x ^ 2 ≤ x ^ 3 := by nlinarith
  have hnum : |21 * d ^ 2 * x - 23 * d ^ 2 - 30 * d * x ^ 2 + 30 * d * x + 6 * x ^ 3
      - 6 * x ^ 2| ≤ 116 * x ^ 3 + 23 * d ^ 2 + 30 * d * x + 6 * x ^ 2 := by
    have b1 : 0 ≤ d ^ 2 * x := by positivity
    have b2 : 0 ≤ d * x ^ 2 := by positivity
    have b3 : 0 ≤ d * x := by positivity
    have b4 : 0 ≤ d ^ 2 := by positivity
    have b5 : 0 ≤ x ^ 2 := by positivity
    rw [abs_le]; constructor <;> nlinarith
  -- for `d ≥ 1` the lower-order terms are small; we only need `x ≥ 1`-free bounds here
  have hd2 : 23 * d ^ 2 + 30 * d * x + 6 * x ^ 2 ≤ 59 * x ^ 2 := by nlinarith
  have hnum' : |21 * d ^ 2 * x - 23 * d ^ 2 - 30 * d * x ^ 2 + 30 * d * x + 6 * x ^ 3
      - 6 * x ^ 2| ≤ 116 * x ^ 3 + 59 * x ^ 2 := by linarith
  have hx2 : x ^ 2 ≤ x ^ 3 := by nlinarith
  have h175 : |21 * d ^ 2 * x - 23 * d ^ 2 - 30 * d * x ^ 2 + 30 * d * x + 6 * x ^ 3
      - 6 * x ^ 2| ≤ 175 * x ^ 3 := by linarith
  have hd3 : (0 : ℝ) ≤ d ^ 3 := by positivity
  have hx3 : (0 : ℝ) ≤ 175 * x ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h175 hd3, mul_le_mul_of_nonneg_left hx1 hx3]

/-- `Z_J = (J+1)ρ/n²`, the main term of `y_{J+1} = r_{J+1} − 1`. -/
noncomputable def Zm (n : ℕ) (d : ℝ) (J : ℕ) : ℝ :=
  ((J : ℝ) + 1) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2

/-- `Y_J = Z_J (W_J − Jρ/n²)`, the second-order expansion of `y_{J+1}`. -/
noncomputable def Ym (n : ℕ) (d : ℝ) (J : ℕ) : ℝ :=
  Zm n d J * (Wm n d J - (J : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2)

namespace RowData

variable {n : ℕ} {d β E : ℝ} {w r : ℕ → ℝ} (h : RowData n d β E w r)
include h

theorem Z_bounds {J : ℕ} (hJ : J + 1 ≤ n) : 0 ≤ Zm n d J ∧ Zm n d J ≤ 1 / d := by
  unfold Zm
  have hn := h.n_pos
  have hρ := h.rho_nn
  have hJn : (J : ℝ) + 1 ≤ n := by exact_mod_cast hJ
  refine ⟨div_nonneg (mul_nonneg (by positivity) hρ) (by positivity), ?_⟩
  calc ((J : ℝ) + 1) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2
      ≤ (n : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJn hρ) (by positivity)
    _ = ((n : ℝ) / d - 1) / n := by field_simp
    _ ≤ 1 / d := h.rho_div

theorem y_eq {J : ℕ} (hJ : J + 2 ≤ n) : r (J + 1) - 1 = Zm n d J * (w J / r J) := by
  have hr := h.r_pos (J := J) (by omega)
  have hn := h.n_pos
  rw [h.rrec J hJ]
  unfold Zm
  field_simp
  ring

/-- `|Jρ/n² − y_J| ≤ (59 + E)/d²`. -/
theorem y_sub_lin {J : ℕ} (hJ : J + 2 ≤ n) :
    |(J : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2 - (r J - 1)| ≤ (59 + E) / d ^ 2 := by
  have h0 : 0 ≤ (59 + E) / d ^ 2 := by have := h.hE; have := h.d_pos; positivity
  cases J with
  | zero => rw [h.r0]; simpa using h0
  | succ K =>
    rw [h.y_eq (J := K) (by omega)]
    have e : ((K + 1 : ℕ) : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2 - Zm n d K * (w K / r K)
        = - (Zm n d K * (w K / r K - 1)) := by unfold Zm; push_cast; ring
    rw [e, abs_neg, abs_mul]
    obtain ⟨z0, z1⟩ := h.Z_bounds (J := K) (by omega)
    rw [abs_of_nonneg z0]
    have := h.w_div_r (J := K) (by omega)
    calc Zm n d K * |w K / r K - 1| ≤ 1 / d * ((59 + E) / d) :=
          mul_le_mul z1 this (abs_nonneg _) (by have := h.d_pos; positivity)
      _ = (59 + E) / d ^ 2 := by ring

/-- `|w_J/r_J − (W_J − Jρ/n²)| ≤ (434 + 6E)/d²`. -/
theorem q_bound {J : ℕ} (hJ : J + 2 ≤ n) :
    |w J / r J - (Wm n d J - (J : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2)|
      ≤ (434 + 6 * E) / d ^ 2 := by
  obtain ⟨hr1, hr5⟩ := h.r_bounds J (by omega)
  have hr0 : 0 < r J := by linarith
  have hd := h.d_pos
  set y := r J - 1 with hy
  have hy0 : 0 ≤ y := by linarith
  have hy5 : y ≤ 5 / d := by linarith
  have e : w J / r J - (Wm n d J - (J : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2)
      = (w J - Wm n d J) / r J - y * (Wm n d J - 1) / r J
        + ((J : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2 - y) + y ^ 2 / r J := by
    rw [hy]; field_simp; ring
  rw [e]
  have hdiv : ∀ a : ℝ, |a / r J| ≤ |a| := fun a ↦ by
    rw [abs_div, abs_of_pos hr0]; exact div_le_self (abs_nonneg _) hr1
  have b1 := (hdiv (w J - Wm n d J)).trans (h.w_fine J hJ)
  have b2 : |y * (Wm n d J - 1) / r J| ≤ 20 / d ^ 2 := by
    refine (hdiv _).trans ?_
    rw [abs_mul, abs_of_nonneg hy0]
    calc y * |Wm n d J - 1| ≤ 5 / d * (4 / d) :=
          mul_le_mul hy5 (h.W_sub_one (by omega)) (abs_nonneg _) (by positivity)
      _ = 20 / d ^ 2 := by ring
  have b3 := h.y_sub_lin hJ
  have b4 : |y ^ 2 / r J| ≤ 25 / d ^ 2 := by
    refine (hdiv _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    calc y ^ 2 ≤ (5 / d) ^ 2 := pow_le_pow_left₀ hy0 hy5 2
      _ = 25 / d ^ 2 := by ring
  have t1 := abs_add_three ((w J - Wm n d J) / r J - y * (Wm n d J - 1) / r J)
    ((J : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2 - y) (y ^ 2 / r J)
  have t2 := abs_sub ((w J - Wm n d J) / r J) (y * (Wm n d J - 1) / r J)
  have e2 : (434 + 6 * E) / d ^ 2
      = (330 + 5 * E) / d ^ 2 + 20 / d ^ 2 + (59 + E) / d ^ 2 + 25 / d ^ 2 := by ring
  linarith

/-- `|y_{J+1} − Y_J| ≤ (434 + 6E)/d³`. -/
theorem y_sub_Y {J : ℕ} (hJ : J + 2 ≤ n) :
    |(r (J + 1) - 1) - Ym n d J| ≤ (434 + 6 * E) / d ^ 3 := by
  rw [h.y_eq hJ]
  unfold Ym
  rw [← mul_sub, abs_mul]
  obtain ⟨z0, z1⟩ := h.Z_bounds (J := J) (by omega)
  rw [abs_of_nonneg z0]
  have hd := h.d_pos
  calc Zm n d J * |w J / r J - (Wm n d J - (J : ℝ) * ((n : ℝ) / d - 1) / (n : ℝ) ^ 2)|
      ≤ 1 / d * ((434 + 6 * E) / d ^ 2) :=
        mul_le_mul z1 (h.q_bound hJ) (abs_nonneg _) (by positivity)
    _ = (434 + 6 * E) / d ^ 3 := by ring

/-- `|ln r_{J+1} − (Y_J − Z_J²/2)| ≤ (861 + 9E)/d³`. -/
theorem log_r_sub {J : ℕ} (hJ : J + 2 ≤ n) :
    |Real.log (r (J + 1)) - (Ym n d J - Zm n d J ^ 2 / 2)| ≤ (861 + 9 * E) / d ^ 3 := by
  obtain ⟨hr1, hr5⟩ := h.r_bounds (J + 1) (by omega)
  have hd := h.d_pos
  have hsmall := h.inv_d_small
  set y := r (J + 1) - 1 with hy
  have hy0 : 0 ≤ y := by linarith
  have hy5 : y ≤ 5 / d := by linarith
  have hy12 : y ≤ 1 / 2 := by
    have : 5 / d = 5 * (1 / d) := by ring
    linarith
  have hr : r (J + 1) = 1 + y := by rw [hy]; ring
  have L1 := log_one_add_bound hy0 hy12
  rw [← hr] at L1
  have L1' : 2 * y ^ 3 ≤ 250 / d ^ 3 := by
    calc 2 * y ^ 3 ≤ 2 * (5 / d) ^ 3 := by gcongr
      _ = 250 / d ^ 3 := by ring
  have L2 := h.y_sub_Y hJ
  rw [← hy] at L2
  obtain ⟨z0, z1⟩ := h.Z_bounds (J := J) (by omega)
  have hyZ : y - Zm n d J = Zm n d J * (w J / r J - 1) := by
    rw [hy, h.y_eq hJ]; ring
  have L3 : |y ^ 2 - Zm n d J ^ 2| ≤ 6 * (59 + E) / d ^ 3 := by
    have e : y ^ 2 - Zm n d J ^ 2 = (y - Zm n d J) * (y + Zm n d J) := by ring
    rw [e, abs_mul, hyZ, abs_mul, abs_of_nonneg z0,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ y + Zm n d J)]
    have hw := h.w_div_r (J := J) (by omega)
    calc Zm n d J * |w J / r J - 1| * (y + Zm n d J)
        ≤ 1 / d * ((59 + E) / d) * (5 / d + 1 / d) := by
          apply mul_le_mul (mul_le_mul z1 hw (abs_nonneg _) (by positivity)) (by linarith)
            (by linarith) (by have := h.hE; positivity)
      _ = 6 * (59 + E) / d ^ 3 := by ring
  have e : Real.log (r (J + 1)) - (Ym n d J - Zm n d J ^ 2 / 2)
      = (Real.log (r (J + 1)) - (y - y ^ 2 / 2)) + (y - Ym n d J)
        - (y ^ 2 - Zm n d J ^ 2) / 2 := by ring
  rw [e]
  have t := abs_add_three (Real.log (r (J + 1)) - (y - y ^ 2 / 2)) (y - Ym n d J)
    (-((y ^ 2 - Zm n d J ^ 2) / 2))
  rw [← sub_eq_add_neg, abs_neg, abs_div, abs_two] at t
  have e2 : (861 + 9 * E) / d ^ 3
      = 250 / d ^ 3 + (434 + 6 * E) / d ^ 3 + 6 * (59 + E) / d ^ 3 / 2 := by ring
  linarith

/-- `|ln(1 − i/(dn)) + i/(dn) + (i/(dn))²/2| ≤ 2/d³` for `i < n`. -/
theorem log_x_sub {i : ℕ} (hi : i < n) :
    |Real.log (1 - (i : ℝ) / (d * n)) + (i : ℝ) / (d * n) + ((i : ℝ) / (d * n)) ^ 2 / 2|
      ≤ 2 / d ^ 3 := by
  have hd := h.d_pos
  have hn := h.n_pos
  have hin : (i : ℝ) ≤ n := by exact_mod_cast hi.le
  have hx0 : 0 ≤ (i : ℝ) / (d * n) := by positivity
  have hx1 : (i : ℝ) / (d * n) ≤ 1 / d := by
    rw [div_le_div_iff₀ (by positivity) hd]; nlinarith
  have hx2 : (i : ℝ) / (d * n) ≤ 1 / 2 := by linarith [h.inv_d_small]
  refine (log_one_sub_bound hx0 hx2).trans ?_
  calc 2 * ((i : ℝ) / (d * n)) ^ 3 ≤ 2 * (1 / d) ^ 3 := by gcongr
    _ = 2 / d ^ 3 := by ring

/-- `Y_J − Z_J²/2` is a quadratic polynomial in `J`. -/
theorem YZ_poly (J : ℕ) :
    Ym n d J - Zm n d J ^ 2 / 2
      = ((n : ℝ) / d - 1) * (1 + 2 / n) / (n : ℝ) ^ 2 * ((J : ℝ) + 1)
        + ((n : ℝ) / d - 1) * (2 * ((n : ℝ) / d) - 4 - ((n : ℝ) / d - 1)) / (n : ℝ) ^ 4
          * ((J : ℝ) + 1) * J
        - ((n : ℝ) / d - 1) ^ 2 / (2 * (n : ℝ) ^ 4) * ((J : ℝ) + 1) ^ 2 := by
  have := h.n_pos.ne'
  unfold Ym Zm Wm
  field_simp
  ring

/-- **The row expansion of Theorem `thm:Crow`:**
`|∑_{J<n} ln r_J + ∑_{i<n} ln(1 − i/(dn)) + 1/2 − 1/(3n)| ≤ (878 + 9E) n/d³`. -/
theorem row_bound :
    |∑ J ∈ range n, Real.log (r J) + ∑ i ∈ range n, Real.log (1 - (i : ℝ) / (d * n))
        + 1 / 2 - 1 / (3 * (n : ℝ))| ≤ (878 + 9 * E) * n / d ^ 3 := by
  have hd := h.d_pos
  have hn := h.n_pos
  obtain ⟨N, hnN⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := h.hn; omega⟩
  have hN : (N : ℝ) = (n : ℝ) - 1 := by rw [hnN]; push_cast; ring
  have hsum : ∑ J ∈ range n, Real.log (r J) = ∑ J ∈ range N, Real.log (r (J + 1)) := by
    rw [hnN, sum_range_succ', h.r0, Real.log_one, add_zero]
  have hS1 : |∑ J ∈ range N, (Real.log (r (J + 1)) - (Ym n d J - Zm n d J ^ 2 / 2))|
      ≤ N * ((861 + 9 * E) / d ^ 3) :=
    abs_sum_range_le fun J hJ ↦ h.log_r_sub (by have := mem_range.mp hJ; omega)
  have hS2 : |∑ i ∈ range n, (Real.log (1 - (i : ℝ) / (d * n)) + (i : ℝ) / (d * n)
      + ((i : ℝ) / (d * n)) ^ 2 / 2)| ≤ n * (2 / d ^ 3) :=
    abs_sum_range_le fun i hi ↦ h.log_x_sub (mem_range.mp hi)
  have hY := (sum_congr rfl fun J (_ : J ∈ range N) ↦ h.YZ_poly J).trans (sum_poly3 _ _ _ N)
  have hX : ∑ i ∈ range n, ((i : ℝ) / (d * n) + ((i : ℝ) / (d * n)) ^ 2 / 2)
      = 1 / (d * n) * n * ((n : ℝ) - 1) / 2
        + 1 / (2 * (d * n) ^ 2) * ((n : ℝ) - 1) * n * (2 * n - 1) / 6 := by
    rw [← sum_poly2]
    exact sum_congr rfl fun i _ ↦ by ring
  have d1 : ∑ J ∈ range N, Real.log (r (J + 1))
      = ∑ J ∈ range N, (Real.log (r (J + 1)) - (Ym n d J - Zm n d J ^ 2 / 2))
        + ∑ J ∈ range N, (Ym n d J - Zm n d J ^ 2 / 2) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have d2 : ∑ i ∈ range n, Real.log (1 - (i : ℝ) / (d * n))
      = ∑ i ∈ range n, (Real.log (1 - (i : ℝ) / (d * n)) + (i : ℝ) / (d * n)
          + ((i : ℝ) / (d * n)) ^ 2 / 2)
        - ∑ i ∈ range n, ((i : ℝ) / (d * n) + ((i : ℝ) / (d * n)) ^ 2 / 2) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hQ := Q_closed (n : ℝ) d hn.ne' hd.ne'
  have hQb := Q_bound (n : ℝ) d (by linarith [h.hd]) h.d_le
  rw [hsum, d1, d2, hY, hX, hN]
  set S1 := ∑ J ∈ range N, (Real.log (r (J + 1)) - (Ym n d J - Zm n d J ^ 2 / 2))
  set S2 := ∑ i ∈ range n, (Real.log (1 - (i : ℝ) / (d * n)) + (i : ℝ) / (d * n)
      + ((i : ℝ) / (d * n)) ^ 2 / 2)
  set Qf := -(21 * d ^ 2 * (n : ℝ) - 23 * d ^ 2 - 30 * d * (n : ℝ) ^ 2 + 30 * d * (n : ℝ)
      + 6 * (n : ℝ) ^ 3 - 6 * (n : ℝ) ^ 2) / (12 * d ^ 2 * (n : ℝ) ^ 3)
  have e : S1 + ((n / d - 1) * (1 + 2 / n) / (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 2
      + (n / d - 1) * (2 * (n / d) - 4 - (n / d - 1)) / (n : ℝ) ^ 4 * ((n : ℝ) - 1 - 1)
        * ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1) / 3
      - (n / d - 1) ^ 2 / (2 * (n : ℝ) ^ 4) * ((n : ℝ) - 1) * ((n : ℝ) - 1 + 1)
        * (2 * ((n : ℝ) - 1) + 1) / 6)
      + (S2 - (1 / (d * n) * n * ((n : ℝ) - 1) / 2
        + 1 / (2 * (d * n) ^ 2) * ((n : ℝ) - 1) * n * (2 * n - 1) / 6))
      + 1 / 2 - 1 / (3 * (n : ℝ)) = S1 + S2 + Qf := by
    rw [← hQ]; ring
  rw [e]
  have hNx : (N : ℝ) ≤ n := by rw [hN]; linarith
  have t := abs_add_three S1 S2 Qf
  have e2 : (878 + 9 * E) * (n : ℝ) / d ^ 3
      = n * ((861 + 9 * E) / d ^ 3) + n * (2 / d ^ 3) + 15 * n / d ^ 3 := by ring
  have h3 : (N : ℝ) * ((861 + 9 * E) / d ^ 3) ≤ n * ((861 + 9 * E) / d ^ 3) :=
    mul_le_mul_of_nonneg_right hNx (by have := h.hE; positivity)
  linarith

end RowData

end Erdos725Proof.ThmC
