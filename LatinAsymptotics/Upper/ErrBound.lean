import LatinAsymptotics.Upper.KappaBound
import LatinAsymptotics.Upper.RowSum

/-!
# The error term of the row bound: `errT C s d ≤ (9 + 3C)/s` for `ds ≥ 4`
-/

open Finset

namespace LatinAsymptotics

open RowConst

theorem RowConst.errT_le {C s : ℝ} (hC : 0 ≤ C) (hs0 : 0 < s) (hs1 : s ≤ 1) {d : ℕ} (hd : 4 ≤ d)
    (hμ : 4 ≤ (d : ℝ) * s) :
    errT C s d ≤ (9 + 3 * C) / s := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := (d : ℝ) with hD
  set μ : ℝ := D * s with hμd
  have hμ0 : 0 < μ := by linarith
  have hD0 : 0 < D := by linarith
  have hk0 : 0 ≤ kappa0 s d := binE_nonneg hs0.le hs1 _ _ fun j ↦ sq_nonneg _
  have hk : 0 ≤ kappa s d := binE_nonneg hs0.le hs1 _ _ fun j ↦ sq_nonneg _
  have hcE := cE_pos hs0.le hs1 (d := d) (by omega)
  have h1 := one_le_mul_cE hs0.le (d := d) (by omega)
  have hK := kappa_mul_le hs0.le hs1 (d := d) (by omega)
  have hK0 := kappa0_mul_le hs0.le hs1 (d := d) (by omega)
  rw [← hD] at h1 hK hK0
  have hs4 : 0 < s ^ 4 := by positivity
  -- 1/cE ≤ (5/4) μ
  have a1 : 1 / cE s d ≤ 5 / 4 * μ := by
    rw [div_le_iff₀ hcE]
    have : (1 + (D - 1) * s) * cE s d ≤ 5 / 4 * μ * cE s d :=
      mul_le_mul_of_nonneg_right (by rw [hμd]; nlinarith) hcE.le
    linarith
  -- κ₀ ≤ 8/μ⁴, κ ≤ 4/μ⁴
  have a2 : kappa0 s d * μ ^ 4 ≤ 8 := by
    have e : (3 / 4 * D ^ 4) ≤ (D - 1) * D * (D + 1) * (D + 2) := by
      have : 3 / 4 * D ≤ D - 1 := by linarith
      have h3 : 0 ≤ D ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this h3, sq_nonneg D, mul_pos hD0 hD0]
    have h := mul_le_mul_of_nonneg_right e (mul_nonneg hs4.le hk0)
    have e2 : kappa0 s d * μ ^ 4 = 4 / 3 * (3 / 4 * D ^ 4 * (s ^ 4 * kappa0 s d)) := by
      rw [hμd]; ring
    rw [e2]
    nlinarith
  have a3 : kappa s d * μ ^ 4 ≤ 4 := by
    have e : (1 / 4 * D ^ 4) ≤ (D - 2) * (D - 1) * D * (D + 1) := by
      have h3 : D ^ 3 / 4 ≤ (D - 2) * (D - 1) * (D + 1) := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - 4) (sq_nonneg D),
          mul_nonneg (by linarith : (0 : ℝ) ≤ D - 4) hD0.le]
      nlinarith [mul_le_mul_of_nonneg_right h3 hD0.le]
    have h := mul_le_mul_of_nonneg_right e (mul_nonneg hs4.le hk)
    have e2 : kappa s d * μ ^ 4 = 4 * (1 / 4 * D ^ 4 * (s ^ 4 * kappa s d)) := by
      rw [hμd]; ring
    rw [e2]
    nlinarith
  have b2 : kappa0 s d ≤ 8 / μ ^ 4 := by rw [le_div_iff₀ (by positivity)]; exact a2
  have b3 : kappa s d ≤ 4 / μ ^ 4 := by rw [le_div_iff₀ (by positivity)]; exact a3
  have hinner : s * kappa0 s d * (D ^ 2 + 4 * C * D) + s ^ 2 * kappa s d * (D ^ 3 + D ^ 2)
      ≤ s * (8 / μ ^ 4) * (D ^ 2 + 4 * C * D) + s ^ 2 * (4 / μ ^ 4) * (D ^ 3 + D ^ 2) := by
    have p1 : 0 ≤ D ^ 2 + 4 * C * D := by positivity
    have p2 : 0 ≤ D ^ 3 + D ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b2 hs0.le) p1
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b3 (sq_nonneg s)) p2
    linarith
  have hinner0 : 0 ≤ s * kappa0 s d * (D ^ 2 + 4 * C * D) + s ^ 2 * kappa s d * (D ^ 3 + D ^ 2) := by
    positivity
  unfold errT
  rw [← hD]
  have step1 : 1 / cE s d * (1 - s) ≤ 5 / 4 * μ := by
    have : 1 / cE s d * (1 - s) ≤ 1 / cE s d * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 hcE).le
    linarith
  have step1' : 0 ≤ 1 / cE s d * (1 - s) :=
    mul_nonneg (one_div_pos.2 hcE).le (by linarith)
  refine (mul_le_mul step1 hinner hinner0 (by positivity)).trans ?_
  rw [le_div_iff₀ hs0]
  have e : 5 / 4 * μ * (s * (8 / μ ^ 4) * (D ^ 2 + 4 * C * D) + s ^ 2 * (4 / μ ^ 4) * (D ^ 3 + D ^ 2)) * s
      = 5 / 4 * (8 * (μ ^ 2 + 4 * C * (μ * s)) + 4 * (μ ^ 3 + μ ^ 2 * s)) / μ ^ 3 := by
    rw [hμd]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have m1 : μ ^ 2 ≤ μ ^ 3 / 4 := by
    have := mul_le_mul_of_nonneg_left hμ (sq_nonneg μ)
    have e : μ ^ 3 = μ ^ 2 * μ := by ring
    linarith only [this, e]
  have m0 : μ ≤ μ ^ 3 / 16 := by
    have h16 : (4 : ℝ) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by norm_num) hμ 2
    have := mul_le_mul_of_nonneg_left h16 hμ0.le
    have e : μ ^ 3 = μ * μ ^ 2 := by ring
    linarith only [this, e]
  have m2 : μ * s ≤ μ ^ 3 / 16 := by
    have := mul_le_mul_of_nonneg_left hs1 hμ0.le
    linarith only [this, m0]
  have m3 : μ ^ 2 * s ≤ μ ^ 3 / 4 := by
    have := mul_le_mul_of_nonneg_left hs1 (sq_nonneg μ)
    linarith only [this, m1]
  have m4 : 0 ≤ μ ^ 3 := by positivity
  have m5 := mul_le_mul_of_nonneg_left m2 hC
  have m6 := mul_nonneg hC m4
  linarith only [m1, m3, m4, m5, m6]

end LatinAsymptotics
