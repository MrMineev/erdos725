import Mathlib

/-!
# The link probability to third order (pure real analysis)
-/

namespace LatinAsymptotics.Switching

set_option maxHeartbeats 1600000 in
/-- Pure algebra behind the refined expansion of the link probability. All quantities are
normalised by the number of rectangles at level `J`. -/
theorem tau2_real {n m d J p s q lam E t u v v' D ξ ξ₁ ξ₂ ζ r Y : ℝ}
    (hp : p = n - 2) (hs : s = n - 1) (hd : d = n - m) (hq : q = n - J - 2)
    (hp1 : 1 ≤ p) (hm0 : 0 ≤ m) (hd0 : 0 < d) (hlam : lam * d = n) (hE : 1 ≤ E)
    (hJ0 : 0 ≤ J) (hq1 : 1 ≤ q)
    (ht0 : 0 ≤ t) (ht : t * s ≤ E) (ht1 : |n * s ^ 2 * t - m * d| ≤ 3 * n * (lam * E))
    (hu : p * u = (m - 1) * t - J * ξ) (hξ : |ξ| * s * q ≤ lam * E)
    (hv : p * v = (m - 1) * t - J * ξ₁) (hξ₁ : |ξ₁| * s * q ≤ 2 * (lam * E))
    (hv' : p * v' = (m - 1) * t - J * ξ₂) (hξ₂ : |ξ₂| * s * q ≤ 2 * (lam * E))
    (hD : p * D = t - v - v' - J * ζ) (hζ : |ζ| * (s * p) * q ≤ 8 * (lam * E))
    (hr1 : 1 ≤ lam * r) (hr2 : (lam * r - 1) * n ≤ lam ^ 2 * E)
    (hY : Y * r = (J + 1) * (-(d * t) + n * u - n * s * D)) :
    |Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2| * q ≤ 200 * lam ^ 3 * E * n := by
  have hn : n = p + 2 := by rw [hp]; ring
  have hs' : s = p + 1 := by rw [hs, hn]; ring
  have hn0 : 0 < n := by linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hn3 : n ≤ 3 * p := by linarith
  have hJn : J ≤ 3 * p := by linarith
  have hqs : q ≤ s := by linarith
  have hqp : q ≤ p := by linarith
  have hmn : m ≤ n := by linarith
  have hlam1 : 1 ≤ lam := by
    by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_right hc hd0
    linarith
  have hlam0 : 0 < lam := by linarith
  set e : ℝ := lam * E with he
  have hEe : E ≤ e := by rw [he]; exact le_mul_of_one_le_left (by linarith) hlam1
  have he0 : 0 < e := by linarith
  have hr0 : 0 < r := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hlam0.le hc
    linarith
  set Q : ℝ := -(d * t) + n * u - n * s * D with hQ
  set Ct : ℝ := -d * p ^ 2 + n * p * (m - 1) - n * s * p + 2 * n * s * (m - 1) with hCt
  set R : ℝ := -(n * p * J * ξ) - n * s * J * (ξ₁ + ξ₂) + n * s * p * J * ζ with hR
  have id1 : p ^ 2 * Q = t * Ct + R := by
    rw [hQ, hCt, hR]
    linear_combination (n * p) * hu - (n * s * p) * hD + (n * s) * hv + (n * s) * hv'
  have id2 : Ct - (4 * m - 2 * n) * p ^ 2 = (2 * m - 2 * n) * p + 2 * (m * (3 * n - 4) - n * s) := by
    rw [hCt, hd, hs', hn]; ring
  have b2 : |Ct - (4 * m - 2 * n) * p ^ 2| ≤ 42 * p ^ 2 := by
    rw [id2, abs_le, hs', hn]
    have hm' : m ≤ p + 2 := by linarith
    constructor <;> nlinarith [mul_nonneg hm0 hp0.le, mul_nonneg (sub_nonneg.mpr hm') hp0.le]
  -- the error term
  have a1 : |ξ| * q * p ≤ e := by
    calc |ξ| * q * p ≤ |ξ| * q * s := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = |ξ| * s * q := by ring
      _ ≤ e := hξ
  have a2 : (|ξ₁| + |ξ₂|) * s * q ≤ 4 * e := by
    have : (|ξ₁| + |ξ₂|) * s * q = |ξ₁| * s * q + |ξ₂| * s * q := by ring
    linarith
  have r1 : |n * p * J * ξ| * q ≤ 9 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc n * p * J * |ξ| * q = n * J * (|ξ| * q * p) := by ring
      _ ≤ (3 * p) * (3 * p) * e := by gcongr
      _ = 9 * p ^ 2 * e := by ring
  have r2 : |n * s * J * (ξ₁ + ξ₂)| * q ≤ 36 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc n * s * J * |ξ₁ + ξ₂| * q ≤ n * s * J * (|ξ₁| + |ξ₂|) * q := by
          gcongr; exact abs_add_le _ _
      _ = n * J * ((|ξ₁| + |ξ₂|) * s * q) := by ring
      _ ≤ (3 * p) * (3 * p) * (4 * e) := by gcongr
      _ = 36 * p ^ 2 * e := by ring
  have r3 : |n * s * p * J * ζ| * q ≤ 72 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc n * s * p * J * |ζ| * q = n * J * (|ζ| * (s * p) * q) := by ring
      _ ≤ (3 * p) * (3 * p) * (8 * e) := by gcongr
      _ = 72 * p ^ 2 * e := by ring
  have bR : |R| * q ≤ 117 * p ^ 2 * e := by
    have : |R| ≤ |n * p * J * ξ| + |n * s * J * (ξ₁ + ξ₂)| + |n * s * p * J * ζ| := by
      rw [hR]
      calc _ ≤ |-(n * p * J * ξ) - n * s * J * (ξ₁ + ξ₂)| + |n * s * p * J * ζ| := abs_add_le _ _
        _ ≤ _ := by
          have := abs_sub (-(n * p * J * ξ)) (n * s * J * (ξ₁ + ξ₂))
          rw [abs_neg] at this
          linarith
    have := mul_le_mul_of_nonneg_right this hq0.le
    simp only [add_mul] at this
    linarith
  have b3 : |t * (Ct - (4 * m - 2 * n) * p ^ 2)| * q ≤ 42 * p ^ 2 * e := by
    rw [abs_mul, abs_of_nonneg ht0]
    have htq : t * q ≤ e := (mul_le_mul_of_nonneg_left hqs ht0).trans (ht.trans hEe)
    calc t * |Ct - (4 * m - 2 * n) * p ^ 2| * q
        = (t * q) * |Ct - (4 * m - 2 * n) * p ^ 2| := by ring
      _ ≤ e * (42 * p ^ 2) := by gcongr
      _ = 42 * p ^ 2 * e := by ring
  have b4 : |Q - t * (4 * m - 2 * n)| * q ≤ 159 * e := by
    have e1 : p ^ 2 * (Q - t * (4 * m - 2 * n)) = R + t * (Ct - (4 * m - 2 * n) * p ^ 2) := by
      rw [mul_sub, id1]; ring
    have e2 : |p ^ 2 * (Q - t * (4 * m - 2 * n))| * q ≤ 159 * p ^ 2 * e := by
      rw [e1]
      have := mul_le_mul_of_nonneg_right (abs_add_le R (t * (Ct - (4 * m - 2 * n) * p ^ 2))) hq0.le
      rw [add_mul] at this
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity)] at e2
    have hp2 : 0 < p ^ 2 := by positivity
    have e3 : p ^ 2 * (|Q - t * (4 * m - 2 * n)| * q) ≤ p ^ 2 * (159 * e) := by linarith
    exact le_of_mul_le_mul_left e3 hp2
  -- replace `t` by its first-order value
  set Q' : ℝ := m * d * (4 * m - 2 * n) / (n * s ^ 2) with hQ'
  have hns : 0 < n * s ^ 2 := by positivity
  have b5 : |t * (4 * m - 2 * n) - Q'| * q ≤ 18 * e := by
    have e1 : t * (4 * m - 2 * n) - Q' = (n * s ^ 2 * t - m * d) * (4 * m - 2 * n) / (n * s ^ 2) := by
      rw [hQ']; field_simp
    have h4 : |4 * m - 2 * n| ≤ 2 * n := by rw [abs_le]; constructor <;> linarith
    rw [e1, abs_div, abs_of_pos hns, abs_mul, div_mul_eq_mul_div, div_le_iff₀ hns]
    calc |n * s ^ 2 * t - m * d| * |4 * m - 2 * n| * q
        ≤ (3 * n * e) * (2 * n) * s := by gcongr
      _ = 6 * e * n * (n * s) := by ring
      _ ≤ 6 * e * (3 * s) * (n * s) := by gcongr; linarith
      _ = 18 * e * (n * s ^ 2) := by ring
  have b6 : |Q'| ≤ 18 := by
    have h4 : |4 * m - 2 * n| ≤ 2 * n := by rw [abs_le]; constructor <;> linarith
    have hmd : m * d ≤ n * n := mul_le_mul hmn (by linarith) hd0.le hn0.le
    have hmd0 : 0 ≤ m * d := mul_nonneg hm0 hd0.le
    rw [hQ', abs_div, abs_of_pos hns, abs_mul, abs_of_nonneg hmd0, div_le_iff₀ hns]
    calc m * d * |4 * m - 2 * n| ≤ (n * n) * (2 * n) := by gcongr
      _ = 2 * n * (n * n) := by ring
      _ ≤ 2 * n * ((3 * s) * (3 * s)) := by gcongr <;> linarith
      _ = 18 * (n * s ^ 2) := by ring
  have b7 : |Q - Q'| * q ≤ 177 * e := by
    have : |Q - Q'| ≤ |Q - t * (4 * m - 2 * n)| + |t * (4 * m - 2 * n) - Q'| := by
      have := abs_add_le (Q - t * (4 * m - 2 * n)) (t * (4 * m - 2 * n) - Q')
      rwa [sub_add_sub_cancel] at this
    have := mul_le_mul_of_nonneg_right this hq0.le
    simp only [add_mul] at this
    linarith
  -- the final step
  have hYs : 2 * (J + 1) * m * (n - 2 * m) / s ^ 2 = -((J + 1) * (lam * Q')) := by
    rw [hQ', ← hlam]; field_simp; ring
  have id3 : (Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2) * r
      = (J + 1) * ((Q - Q') - (lam * r - 1) * Q') := by
    rw [hYs, add_mul, hY]; ring
  have hx0 : 0 ≤ lam * r - 1 := by linarith
  have b8 : |(Q - Q') - (lam * r - 1) * Q'| * q ≤ 195 * lam ^ 2 * E := by
    have h1 : |(lam * r - 1) * Q'| * q ≤ 18 * (lam ^ 2 * E) := by
      rw [abs_mul, abs_of_nonneg hx0]
      have hxq : (lam * r - 1) * q ≤ lam ^ 2 * E :=
        (mul_le_mul_of_nonneg_left (by linarith : q ≤ n) hx0).trans hr2
      calc (lam * r - 1) * |Q'| * q = ((lam * r - 1) * q) * |Q'| := by ring
        _ ≤ (lam ^ 2 * E) * 18 :=
            mul_le_mul hxq b6 (abs_nonneg _) (by positivity)
        _ = 18 * (lam ^ 2 * E) := by ring
    have h2 := mul_le_mul_of_nonneg_right (abs_sub (Q - Q') ((lam * r - 1) * Q')) hq0.le
    rw [add_mul] at h2
    have h3 : e ≤ lam ^ 2 * E := by
      rw [he]
      have h4 : lam * 1 ≤ lam * lam := mul_le_mul_of_nonneg_left hlam1 hlam0.le
      have : lam * E ≤ lam * lam * E := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith [sq lam]
    linarith
  have b9 : |Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2| * r * q ≤ n * (195 * lam ^ 2 * E) := by
    rw [← abs_of_pos hr0, ← abs_mul, id3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ J + 1)]
    have hJ1 : J + 1 ≤ n := by linarith
    calc (J + 1) * |(Q - Q') - (lam * r - 1) * Q'| * q
        = (J + 1) * (|(Q - Q') - (lam * r - 1) * Q'| * q) := by ring
      _ ≤ n * (195 * lam ^ 2 * E) := by gcongr
  set Z : ℝ := |Y + 2 * (J + 1) * m * (n - 2 * m) / s ^ 2| with hZ
  have hZ0 : 0 ≤ Z := abs_nonneg _
  have h10 : Z * q ≤ lam * (Z * r * q) := by
    have h : Z * q * 1 ≤ Z * q * (lam * r) := mul_le_mul_of_nonneg_left hr1 (by positivity)
    rw [mul_one] at h
    calc Z * q ≤ Z * q * (lam * r) := h
      _ = lam * (Z * r * q) := by ring
  calc Z * q ≤ lam * (Z * r * q) := h10
    _ ≤ lam * (n * (195 * lam ^ 2 * E)) := by gcongr
    _ = 195 * lam ^ 3 * E * n := by ring
    _ ≤ 200 * lam ^ 3 * E * n := by
        have : 0 ≤ lam ^ 3 * E * n := by positivity
        linarith

end LatinAsymptotics.Switching
