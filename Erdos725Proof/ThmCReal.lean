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

end Erdos725Proof.ThmC
