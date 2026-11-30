import LatinAsymptotics.Upper.DensePos
import LatinAsymptotics.Upper.KappaBound

/-!
# Dense row bound, Step F: estimates of `Φ` and `Ψ`

For `m = d s ≥ 4`, `ρ = n / d`:
`Ψ ≤ ρ (1 - (1 - d/n)/m + 13/m² + 7/d)`, and `Ψ ≤ 30 ρ` for `m ≤ 4`.
(The constants differ from the paper's; only their existence matters.)
-/

open Finset

namespace LatinAsymptotics

open RowConst

/-- The polynomial inequality behind the bound of `Φ`: `u = 1/m`, `t = 1/(d-1)`, `r = 1/d`. -/
theorem phiD_poly {u ε t r ρ s : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 4) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 2 * u ^ 2) (ht0 : 0 < t) (ht : t ≤ 2 * r) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hr : r = s * u) (hρ : 1 ≤ ρ) :
    (1 + (1 - ε) * u - 2 * ((1 - ε) * u) ^ 2 + (1 - ε) * u * ε + s * ((1 - ε) * u) ^ 2
        + (s - 2) * ((1 - (1 - ε) * u) ^ 2 * (u + u * t)))
      + (ρ - 1) * ((1 - ε) ^ 2 * u + (1 - (1 - ε) * u) ^ 2 * (1 + t))
      ≤ ρ * (1 - u + 6 * u ^ 2 + 2 * r) := by
  set e := (1 - ε) * u with he
  have hε1 : ε ≤ 1 / 8 := by nlinarith
  have he0 : 0 ≤ e := mul_nonneg (by linarith) hu0.le
  have heu : e ≤ u := by nlinarith
  have hel : u - 2 * u ^ 3 ≤ e := by
    have : ε * u ≤ 2 * u ^ 2 * u := mul_le_mul_of_nonneg_right hε hu0.le
    rw [he]; nlinarith
  have hu3 : u ^ 3 ≤ u ^ 2 / 4 := by nlinarith [sq_nonneg u]
  have he1 : e ≤ 1 / 4 := by linarith
  -- (1 - e)^2 bounds
  have hsq_lo : 1 - 2 * u ≤ (1 - e) ^ 2 := by nlinarith [sq_nonneg e]
  have hsq_hi : (1 - e) ^ 2 ≤ 1 - 2 * u + u ^ 2 + u ^ 2 := by nlinarith [sq_nonneg e]
  have hsq1 : (1 - e) ^ 2 ≤ 1 := by nlinarith
  have hsq0 : 0 ≤ (1 - e) ^ 2 := sq_nonneg _
  -- m E
  have hmE : (1 - ε) ^ 2 * u + (1 - e) ^ 2 * (1 + t) ≤ 1 - u + 2 * u ^ 2 + t := by
    have h1 : (1 - ε) ^ 2 * u ≤ u := by
      have : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : (1 - e) ^ 2 * t ≤ t := by nlinarith
    nlinarith
  -- R
  have hq : (1 - 2 * u) * u ≤ (1 - e) ^ 2 * (u + u * t) := by
    have h1 : (1 - 2 * u) * u ≤ (1 - e) ^ 2 * u := mul_le_mul_of_nonneg_right hsq_lo hu0.le
    have h2 : 0 ≤ (1 - e) ^ 2 * (u * t) := by positivity
    nlinarith
  have hR : 1 + e - 2 * e ^ 2 + e * ε + s * e ^ 2 + (s - 2) * ((1 - e) ^ 2 * (u + u * t))
      ≤ 1 - u + 6 * u ^ 2 + r := by
    have h1 : (2 - s) * ((1 - 2 * u) * u) ≤ (2 - s) * ((1 - e) ^ 2 * (u + u * t)) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : e * ε ≤ u ^ 2 := by
      have : e * ε ≤ u * (2 * u ^ 2) := mul_le_mul heu hε hε0 hu0.le
      nlinarith
    have h3 : s * e ^ 2 ≤ u ^ 2 := by
      have : e ^ 2 ≤ u ^ 2 := by nlinarith
      nlinarith [sq_nonneg e]
    have h4 : 0 ≤ s * u ^ 2 := by positivity
    have h5 : 0 ≤ e ^ 2 := sq_nonneg e
    linarith only [h1, h2, h3, h4, h5, heu, hr]
  have hρ1 : 0 ≤ ρ - 1 := by linarith
  have h5 := mul_le_mul_of_nonneg_left hmE hρ1
  have h7 : 0 ≤ (ρ - 1) * (u ^ 2) := by positivity
  have h8 : (ρ - 1) * t ≤ (ρ - 1) * (2 * r) := mul_le_mul_of_nonneg_left ht hρ1
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  linarith only [hR, h5, h7, h8, hr0]

/-- `ε m² ≤ 2` for `ε = (1 - s)^d`, `m = d s`. -/
theorem pow_mul_sq_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (d : ℕ) :
    (1 - s) ^ d * ((d : ℝ) * s) ^ 2 ≤ 2 := by
  set μ : ℝ := d * s with hμd
  have hμ0 : 0 ≤ μ := by positivity
  have h1 : (1 - s) ^ d ≤ Real.exp (-μ) := by
    have : (1 - s) ^ d ≤ Real.exp (-s) ^ d :=
      pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg s) d
    rw [← Real.exp_nat_mul] at this
    have e : (d : ℝ) * -s = -μ := by rw [hμd]; ring
    rwa [e] at this
  have h2 : μ ^ 2 / 2 ≤ Real.exp μ := by
    have := Real.quadratic_le_exp_of_nonneg hμ0
    linarith
  have h3 : Real.exp (-μ) * Real.exp μ = 1 := by rw [← Real.exp_add]; simp
  have h4 : Real.exp (-μ) * (μ ^ 2 / 2) ≤ 1 := by
    rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have h5 : (1 - s) ^ d * (μ ^ 2 / 2) ≤ Real.exp (-μ) * (μ ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  linarith

/-- **Step F**, the main term: `Φ ≤ ρ (1 - 1/m + 6/m² + 2/d)` for `m = d s ≥ 4`. -/
theorem RowConst.PhiD_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {d : ℕ} (hd : 4 ≤ d) {N : ℝ}
    (hN : (d : ℝ) ≤ N) (hm : 4 ≤ (d : ℝ) * s) :
    PhiD s d N ≤ N / d * (1 - 1 / ((d : ℝ) * s) + 6 / ((d : ℝ) * s) ^ 2 + 2 / d) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hD1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1 := e1_eq s (show 1 ≤ d by omega)
  have h2 := e2_eq s (show 2 ≤ d by omega)
  set ε : ℝ := (1 - s) ^ d with hε
  have hε0 : 0 ≤ ε := pow_nonneg (by linarith) _
  have hεm := pow_mul_sq_le hs0.le hs1 d
  rw [← hε] at hεm
  set u : ℝ := 1 / ((d : ℝ) * s) with hu
  have hm0 : (0 : ℝ) < (d : ℝ) * s := by linarith
  have hu0 : 0 < u := by positivity
  have hu4 : u ≤ 1 / 4 := by
    rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hm
  have hmu : (d : ℝ) * s * u = 1 := by rw [hu]; field_simp
  have hεu : ε ≤ 2 * u ^ 2 := by
    have : ε = ε * ((d : ℝ) * s) ^ 2 * u ^ 2 := by
      rw [mul_assoc, ← mul_pow, hmu]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hεm (sq_nonneg u)
  set t : ℝ := 1 / ((d : ℝ) - 1) with ht
  have ht0 : 0 < t := by positivity
  set r : ℝ := 1 / (d : ℝ) with hr
  have htr : t ≤ 2 * r := by
    rw [ht, hr, div_le_iff₀ hD1]
    have : 2 * (1 / (d : ℝ)) * ((d : ℝ) - 1) = 2 - 2 / d := by field_simp
    rw [this]
    have : 2 / (d : ℝ) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd'
    linarith
  have hrs : r = s * u := by rw [hr, hu]; field_simp
  have hρ : 1 ≤ N / d := by rw [le_div_iff₀ hD0]; linarith
  have e1v : e1 s d = (1 - ε) * u := by
    rw [hu, mul_one_div, eq_div_iff hm0.ne']; linarith
  have e2v : e2 s d = (1 - (1 - ε) * u) * (u + u * t) := by
    have : u + u * t = 1 / (((d : ℝ) - 1) * s) := by
      rw [hu, ht]; field_simp; ring
    rw [this, mul_one_div, eq_div_iff (by positivity), ← e1v]; linarith
  have key := phiD_poly hu0 hu4 hε0 hεu ht0 htr hs0 hs1 hrs hρ
  refine le_trans (le_of_eq ?_) (le_trans key (le_of_eq ?_))
  · unfold PhiD
    rw [e2v, e1v]
    have hN' : N = N / d * d := by field_simp
    have f1 : (d : ℝ) * s * ((1 - ε) * u) = 1 - ε := by rw [← e1v]; exact h1
    have f2 : s * (u + u * t) = t := by rw [hu, ht]; field_simp; ring
    have f3 : (d : ℝ) * s * (u + u * t) = 1 + t := by rw [hu, ht]; field_simp
    generalize N / (d : ℝ) = ρ at hN' ⊢
    rw [hN']
    linear_combination (ρ - 2) * ((1 - ε) * u) * f1 + (ρ - 2) * (1 - (1 - ε) * u) ^ 2 * f3
      + (1 - (1 - ε) * u) ^ 2 * f2
  · rw [hu, hr]; field_simp

/-- **Step F**, the term `(d-1) a₀`. -/
theorem RowConst.a0D_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {d : ℕ} (hd : 4 ≤ d) {N : ℝ}
    (hN : (d : ℝ) ≤ N) :
    ((d : ℝ) - 1) * a0D s d N ≤ N / d * (7 / ((d : ℝ) * s) ^ 2) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < (d : ℝ) * s := by positivity
  set u : ℝ := 1 / ((d : ℝ) * s) with hu
  have hu0 : 0 < u := by positivity
  have hmu : (d : ℝ) * s * u = 1 := by rw [hu]; field_simp
  have h1 := e1_eq s (show 1 ≤ d by omega)
  have hε0 : 0 ≤ (1 - s) ^ d := pow_nonneg (by linarith) _
  have he1 : 0 ≤ e1 s d := binE_nonneg hs0.le hs1 _ _ fun j ↦ by positivity
  have he1u : e1 s d ≤ u := by
    rw [hu, le_div_iff₀ hm0]; linarith
  have h12 : 0 ≤ e1 s d - e2 s d := sub_nonneg.2 (e2_le_e1 hs0.le hs1 (by omega))
  have g := e1_sub_e2_le hs0.le hs1 (show 2 ≤ d by omega)
  have hk0 := kappa0_nonneg hs0.le hs1 d
  have K := kappa0_mul_le hs0.le hs1 (show 2 ≤ d by omega)
  have hρ : 1 ≤ N / d := by rw [le_div_iff₀ hD0]; linarith
  -- first term
  have hX : ((d : ℝ) - 1) * s * (e1 s d - e2 s d) ≤ u := by
    have : ((d : ℝ) - 1) * s * (e1 s d - e2 s d)
        = ((d : ℝ) - 1) * d * s ^ 2 * (e1 s d - e2 s d) * u := by
      have : ((d : ℝ) - 1) * d * s ^ 2 * (e1 s d - e2 s d) * u
          = ((d : ℝ) - 1) * s * (e1 s d - e2 s d) * ((d : ℝ) * s * u) := by ring
      rw [this, hmu, mul_one]
    rw [this]
    have h := mul_le_mul_of_nonneg_right g hu0.le
    nlinarith
  have hX0 : 0 ≤ ((d : ℝ) - 1) * s * (e1 s d - e2 s d) :=
    mul_nonneg (mul_nonneg (by linarith) hs0.le) h12
  have hA1 : e1 s d * (((d : ℝ) - 1) * s * (e1 s d - e2 s d)) ≤ u * u :=
    mul_le_mul he1u hX hX0 hu0.le
  -- second term
  set Y : ℝ := ((d : ℝ) - 1) * s ^ 2 * kappa0 s d with hY
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg s)) hk0
  have hYle : Y * d ≤ 6 * u ^ 2 := by
    have h2 : Y * ((d : ℝ) * ((d : ℝ) * s) ^ 2) ≤ 6 := by
      refine le_trans ?_ K
      have : ((d : ℝ) - 1) * d * ((d : ℝ) + 1) * ((d : ℝ) + 2) * s ^ 4 * kappa0 s d
          = Y * ((d : ℝ) * (((d : ℝ) + 1) * ((d : ℝ) + 2) * s ^ 2)) := by rw [hY]; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ hY0
      refine mul_le_mul_of_nonneg_left ?_ hD0.le
      have : ((d : ℝ) * s) ^ 2 = (d : ℝ) * d * s ^ 2 := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
      nlinarith
    have : Y * d = Y * ((d : ℝ) * ((d : ℝ) * s) ^ 2) * u ^ 2 := by
      have : Y * ((d : ℝ) * ((d : ℝ) * s) ^ 2) * u ^ 2 = Y * d * ((d : ℝ) * s * u) ^ 2 := by ring
      rw [this, hmu]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg u)
  have hA2 : Y * ((1 - s) * (N - d)) ≤ N / d * (6 * u ^ 2) := by
    have h3 : (1 - s) * (N - d) ≤ N := by nlinarith
    have h4 : Y * ((1 - s) * (N - d)) ≤ Y * N := mul_le_mul_of_nonneg_left h3 hY0
    have h5 : Y * N = N / d * (Y * d) := by field_simp
    have h6 : N / d * (Y * d) ≤ N / d * (6 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hYle (by linarith)
    linarith
  have hfin : ((d : ℝ) - 1) * a0D s d N
      = e1 s d * (((d : ℝ) - 1) * s * (e1 s d - e2 s d)) + Y * ((1 - s) * (N - d)) := by
    unfold a0D; rw [hY]; ring
  rw [hfin]
  have h7 : u * u ≤ N / d * u ^ 2 := by nlinarith [sq_nonneg u]
  have h8 : N / d * (7 / ((d : ℝ) * s) ^ 2) = N / d * (7 * u ^ 2) := by
    rw [hu]; field_simp
  rw [h8]
  linarith

/-- A rational inequality used for the term `(d³+d²)/n · a`. -/
theorem dense_frac {D N s : ℝ} (hD : 4 ≤ D) (hN : D ≤ N) (hs0 : 0 < s) (hm : 4 ≤ D * s) :
    (D ^ 3 + D ^ 2) / N * (1 / ((D - 1) * s) * (1 / ((D - 2) * (D - 1))))
      + (D ^ 3 + D ^ 2) / N * ((N - D) * (1 / (s * (D - 2) * (D - 1) * D * (D + 1))))
      ≤ 1 / (D * s) + 5 / D := by
  have hD0 : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hD2 : 0 < D - 2 := by linarith
  have hN0 : 0 < N := by linarith
  have e : (D ^ 3 + D ^ 2) / N * (1 / ((D - 1) * s) * (1 / ((D - 2) * (D - 1))))
      + (D ^ 3 + D ^ 2) / N * ((N - D) * (1 / (s * (D - 2) * (D - 1) * D * (D + 1))))
      = D / (N * s * (D - 1) * (D - 2)) * (2 * D / (D - 1) + N) := by
    have : D + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  have h1 : 2 * D / (D - 1) ≤ 3 := by rw [div_le_iff₀ hD1]; linarith
  have h2 : (3 : ℝ) ≤ N * (3 / D) := by
    rw [mul_div_assoc', le_div_iff₀ hD0]; linarith
  have h3 : D / (N * s * (D - 1) * (D - 2)) * (2 * D / (D - 1) + N)
      ≤ D / (N * s * (D - 1) * (D - 2)) * (N * (1 + 3 / D)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : D / (N * s * (D - 1) * (D - 2)) * (N * (1 + 3 / D))
      = (D + 3) / (s * ((D - 1) * (D - 2))) := by field_simp
  have h5 : (D + 3) / (s * ((D - 1) * (D - 2))) ≤ (D + 17) / (s * D ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (D + 3) * D ^ 2 ≤ (D + 17) * ((D - 1) * (D - 2)) := by nlinarith
    nlinarith
  have h6 : (D + 17) / (s * D ^ 2) = 1 / (D * s) + 17 / (D * (D * s)) := by field_simp
  have h7 : 17 / (D * (D * s)) ≤ 17 / (D * 4) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hm hD0.le)
  have h8 : 17 / (D * 4) ≤ 5 / D := by
    rw [div_le_div_iff₀ (by positivity) hD0]; nlinarith
  linarith

/-- **Step F**, the term `(d³+d²)/n · a`. -/
theorem RowConst.aD_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {d : ℕ} (hd : 4 ≤ d) {N : ℝ}
    (hN : (d : ℝ) ≤ N) (hm : 4 ≤ (d : ℝ) * s) :
    ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / N * aD s d N ≤ 1 / ((d : ℝ) * s) + 5 / d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hD1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hD2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hN0 : 0 < N := by linarith
  have h2 := e2_eq s (show 2 ≤ d by omega)
  have he1 : 0 ≤ e1 s d := binE_nonneg hs0.le hs1 _ _ fun j ↦ by positivity
  have he2 : 0 ≤ e2 s d := binE_nonneg hs0.le hs1 _ _ fun j ↦ by positivity
  have he2w : e2 s d ≤ 1 / (((d : ℝ) - 1) * s) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h23 : 0 ≤ e2 s d - e3 s d := sub_nonneg.2 (e3_le_e2 hs0.le hs1 (by omega))
  have g := e2_sub_e3_le hs0.le hs1 (show 3 ≤ d by omega)
  have hk := kappa_nonneg hs0.le hs1 d
  have K := kappa_mul_le hs0.le hs1 (show 3 ≤ d by omega)
  have hc : 0 ≤ ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / N := by positivity
  have hB1 : e2 s d * (s ^ 2 * (e2 s d - e3 s d))
      ≤ 1 / (((d : ℝ) - 1) * s) * (1 / (((d : ℝ) - 2) * ((d : ℝ) - 1))) := by
    refine mul_le_mul he2w ?_ (by positivity) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hB2 : (1 - s) * (N - d) * (s ^ 3 * kappa s d)
      ≤ (N - d) * (1 / (s * ((d : ℝ) - 2) * ((d : ℝ) - 1) * d * ((d : ℝ) + 1))) := by
    have h3 : s ^ 3 * kappa s d ≤ 1 / (s * ((d : ℝ) - 2) * ((d : ℝ) - 1) * d * ((d : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) K
      ring
    have h4 : 0 ≤ s ^ 3 * kappa s d := by positivity
    have h5 : (1 - s) * (N - d) ≤ N - d := by nlinarith
    exact mul_le_mul h5 h3 h4 (by linarith)
  have hfin : ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / N * aD s d N
      = ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / N * (e2 s d * (s ^ 2 * (e2 s d - e3 s d)))
        + ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / N * ((1 - s) * (N - d) * (s ^ 3 * kappa s d)) := by
    unfold aD; ring
  rw [hfin]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hB1 hc)
    (mul_le_mul_of_nonneg_left hB2 hc)) ?_
  exact dense_frac hd' hN hs0 hm

/-- **Step F** for `m = d s ≥ 4`. -/
theorem RowConst.PsiD_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {d n : ℕ} (hd : 4 ≤ d)
    (hdn : d ≤ n) (hm : 4 ≤ (d : ℝ) * s) :
    PsiD s d n ≤ (n : ℝ) / d * (1 - (1 - (d : ℝ) / n) / ((d : ℝ) * s)
      + 13 / ((d : ℝ) * s) ^ 2 + 12 / d) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hD0 : (0 : ℝ) < d := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  have h1 := PhiD_le hs0 hs1 hd hN hm
  have h2 := a0D_le hs0 hs1 hd hN
  have h3 := aD_le hs0 hs1 hd hN hm
  have hρ : 1 ≤ (n : ℝ) / d := by rw [le_div_iff₀ hD0]; linarith
  have h4 : (5 : ℝ) / d ≤ (n : ℝ) / d * (5 / d) := by
    have : (0 : ℝ) ≤ 5 / d := by positivity
    nlinarith
  have e : (n : ℝ) / d * (1 - (1 - (d : ℝ) / n) / ((d : ℝ) * s) + 13 / ((d : ℝ) * s) ^ 2 + 12 / d)
      = (n : ℝ) / d * (1 - 1 / ((d : ℝ) * s) + 6 / ((d : ℝ) * s) ^ 2 + 2 / d)
        + (n : ℝ) / d * (7 / ((d : ℝ) * s) ^ 2) + (1 / ((d : ℝ) * s) + (n : ℝ) / d * (5 / d))
        + (n : ℝ) / d * (5 / d) := by
    field_simp
    ring
  have h5 : (0 : ℝ) ≤ (n : ℝ) / d * (5 / d) := by positivity
  unfold PsiD
  rw [e]
  linarith

/-- **Step F** for `m = d s ≤ 4`. -/
theorem RowConst.PsiD_le_small {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d n : ℕ} (hd : 4 ≤ d)
    (hdn : d ≤ n) (hm : (d : ℝ) * s ≤ 4) :
    PsiD s d n ≤ 30 * ((n : ℝ) / d) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hD0 : (0 : ℝ) < d := by linarith
  have hN0 : (0 : ℝ) < n := by linarith
  set ρ : ℝ := (n : ℝ) / d with hρd
  have hρ : 1 ≤ ρ := by rw [hρd, le_div_iff₀ hD0]; linarith
  have hsN : s * n ≤ 4 * ρ := by
    have : s * n = (d : ℝ) * s * ρ := by rw [hρd]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hm (by linarith)
  have hsN0 : 0 ≤ s * (n : ℝ) := by positivity
  have he1 : 0 ≤ e1 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have he1' : e1 s d ≤ 1 := binE_le_const hs0 hs1 _ _ fun j ↦ by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have he2 : 0 ≤ e2 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have he2' : e2 s d ≤ 1 / 2 := binE_le_const hs0 hs1 _ _ fun j ↦ by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he3 : 0 ≤ e3 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have h12 : 0 ≤ e1 s d - e2 s d := sub_nonneg.2 (e2_le_e1 hs0 hs1 (by omega))
  have h23 : 0 ≤ e2 s d - e3 s d := sub_nonneg.2 (e3_le_e2 hs0 hs1 (by omega))
  have hk0 := kappa0_nonneg hs0 hs1 d
  have hk0' := kappa0_le hs0 hs1 d
  have hk := kappa_nonneg hs0 hs1 d
  have hk' := kappa_le hs0 hs1 d
  -- Φ
  have hΦ : PhiD s d n ≤ 3 + 6 * ρ := by
    unfold PhiD
    have t1 : s * ((n : ℝ) - 2 * d + 1) * e1 s d ^ 2 ≤ s * n := by
      have a : s * ((n : ℝ) - 2 * d + 1) ≤ s * n := mul_le_mul_of_nonneg_left (by linarith) hs0
      have b : e1 s d ^ 2 ≤ 1 := by nlinarith
      have c : s * ((n : ℝ) - 2 * d + 1) * e1 s d ^ 2 ≤ s * n * e1 s d ^ 2 :=
        mul_le_mul_of_nonneg_right a (sq_nonneg _)
      nlinarith [sq_nonneg (e1 s d)]
    have t2 : s * ((n : ℝ) - 2 * d + 2) * e2 s d ≤ s * n / 2 := by
      have a : s * ((n : ℝ) - 2 * d + 2) ≤ s * n := mul_le_mul_of_nonneg_left (by linarith) hs0
      have c : s * ((n : ℝ) - 2 * d + 2) * e2 s d ≤ s * n * e2 s d :=
        mul_le_mul_of_nonneg_right a he2
      nlinarith
    have t3 : (1 - e1 s d) * (s * ((n : ℝ) - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
        ≤ s * n / 2 + 1 := by
      have a : (1 - e1 s d) * (s * ((n : ℝ) - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
          ≤ (1 - e1 s d) * (s * n / 2 + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have t4 : e1 s d * (s * ((n : ℝ) - 2 * d + 1) * e1 s d + 1 - e1 s d)
        = s * ((n : ℝ) - 2 * d + 1) * e1 s d ^ 2 + e1 s d * (1 - e1 s d) := by ring
    have t5 : e1 s d * (1 - e1 s d) ≤ 1 := by nlinarith
    rw [t4]
    linarith
  -- a₀
  have ha0 : ((d : ℝ) - 1) * a0D s d n ≤ 4 * (1 + ρ) := by
    have t1 : e1 s d * (e1 s d - e2 s d) ≤ 1 := by nlinarith
    have t2 : s * (1 - s) * ((n : ℝ) - d) * kappa0 s d ≤ ρ := by
      have a : s * (1 - s) * ((n : ℝ) - d) ≤ s * n := by nlinarith
      have b : s * (1 - s) * ((n : ℝ) - d) * kappa0 s d ≤ s * n * (1 / 4) :=
        mul_le_mul a hk0' hk0 hsN0
      linarith
    have t3 : 0 ≤ e1 s d * (e1 s d - e2 s d) + s * (1 - s) * ((n : ℝ) - d) * kappa0 s d := by
      have : 0 ≤ s * (1 - s) * ((n : ℝ) - d) * kappa0 s d :=
        mul_nonneg (mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)) hk0
      have := mul_nonneg he1 h12
      linarith
    have t4 : ((d : ℝ) - 1) * s ≤ 4 := by nlinarith
    have t5 : ((d : ℝ) - 1) * a0D s d n = ((d : ℝ) - 1) * s
        * (e1 s d * (e1 s d - e2 s d) + s * (1 - s) * ((n : ℝ) - d) * kappa0 s d) := by
      unfold a0D; ring
    rw [t5]
    have := mul_le_mul t4 (add_le_add t1 t2) t3 (by norm_num)
    linarith
  -- a
  have ha : ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / n * aD s d n ≤ 12 := by
    have t1 : e2 s d * (e2 s d - e3 s d) ≤ 1 / 4 := by nlinarith
    have t2 : s * (1 - s) * ((n : ℝ) - d) * kappa s d ≤ s * n / 36 := by
      have a : s * (1 - s) * ((n : ℝ) - d) ≤ s * n := by nlinarith
      have b : s * (1 - s) * ((n : ℝ) - d) * kappa s d ≤ s * n * (1 / 36) :=
        mul_le_mul a hk' hk hsN0
      linarith
    have t3 : aD s d n ≤ s ^ 2 * (1 / 4 + s * n / 36) := by
      unfold aD
      exact mul_le_mul_of_nonneg_left (add_le_add t1 t2) (sq_nonneg s)
    have t4 : ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / n ≤ 2 * (d : ℝ) ^ 3 / n := by
      refine div_le_div_of_nonneg_right ?_ hN0.le
      nlinarith [sq_nonneg (d : ℝ)]
    have t5 : 0 ≤ s ^ 2 * (1 / 4 + s * n / 36) := by positivity
    have t6 : 0 ≤ ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / n := by positivity
    have t7 : ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) / n * aD s d n
        ≤ 2 * (d : ℝ) ^ 3 / n * (s ^ 2 * (1 / 4 + s * n / 36)) :=
      (mul_le_mul_of_nonneg_left t3 t6).trans (mul_le_mul_of_nonneg_right t4 t5)
    have t8 : 2 * (d : ℝ) ^ 3 / n * (s ^ 2 * (1 / 4 + s * n / 36))
        = ((d : ℝ) * s) ^ 2 * ((d : ℝ) / n) / 2 + ((d : ℝ) * s) ^ 3 / 18 := by
      field_simp
      ring
    have t9 : (d : ℝ) / n ≤ 1 := by rw [div_le_one hN0]; exact hN
    have hm0 : 0 ≤ (d : ℝ) * s := by positivity
    have t10 : ((d : ℝ) * s) ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ hm0 hm 2
      norm_num at this; exact this
    have t11 : ((d : ℝ) * s) ^ 3 ≤ 64 := by
      have := pow_le_pow_left₀ hm0 hm 3
      norm_num at this; exact this
    have t12 : ((d : ℝ) * s) ^ 2 * ((d : ℝ) / n) ≤ 16 * 1 :=
      mul_le_mul t10 t9 (by positivity) (by norm_num)
    linarith
  unfold PsiD
  linarith

end LatinAsymptotics
