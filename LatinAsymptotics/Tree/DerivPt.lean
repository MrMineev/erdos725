import LatinAsymptotics.Tree.BetheF

/-!
# Pointwise inequalities for the derivative of the Bethe functional at a fixed law
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

theorem exists_ofReal {x : ℝ≥0∞} (hx : x ≠ ∞) : ∃ a : ℝ, 0 ≤ a ∧ x = ENNReal.ofReal a :=
  ⟨x.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hx).symm⟩

theorem elog_ofReal {x : ℝ} (hx : 0 ≤ x) :
    elog (ENNReal.ofReal x) = ENNReal.ofReal (Real.log (1 + x)) := by
  rw [elog, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

section
variable {lam h a c l z t t' : ℝ}

theorem pt_a (hμ : 0 < lam) (ha : 0 ≤ a) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    elog ((ENNReal.ofReal a + ENNReal.ofReal z) * ENNReal.ofReal t / ENNReal.ofReal lam)
      = elog (ENNReal.ofReal a * ENNReal.ofReal t / ENNReal.ofReal lam)
        + elog (ENNReal.ofReal z * ENNReal.ofReal t
            / (ENNReal.ofReal lam + ENNReal.ofReal a * ENNReal.ofReal t)) := by
  have p1 : 0 < lam + a * t := by positivity
  rw [← ENNReal.ofReal_add ha hz, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_add hμ.le (by positivity),
    ← ENNReal.ofReal_div_of_pos hμ, ← ENNReal.ofReal_div_of_pos hμ,
    ← ENNReal.ofReal_div_of_pos p1, elog_ofReal (by positivity), elog_ofReal (by positivity),
    elog_ofReal (by positivity),
    ← ENNReal.ofReal_add (Real.log_nonneg (by linarith [show 0 ≤ a * t / lam by positivity]))
      (Real.log_nonneg (by linarith [show 0 ≤ z * t / (lam + a * t) by positivity])),
    ← Real.log_mul (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

theorem pt_b (hμ : 0 < lam) (ha : 0 ≤ a) (hl : 0 ≤ l) (ht' : 0 ≤ t') (ht : t' ≤ t) :
    elog (ENNReal.ofReal l * ENNReal.ofReal t'
        / (ENNReal.ofReal lam + ENNReal.ofReal a * ENNReal.ofReal t'))
      ≤ elog (ENNReal.ofReal l * ENNReal.ofReal t
        / (ENNReal.ofReal lam + ENNReal.ofReal a * ENNReal.ofReal t)) := by
  have ht0 : 0 ≤ t := ht'.trans ht
  have p1 : 0 < lam + a * t := by positivity
  have p2 : 0 < lam + a * t' := by positivity
  rw [← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add hμ.le (by positivity),
    ← ENNReal.ofReal_add hμ.le (by positivity), ← ENNReal.ofReal_div_of_pos p1,
    ← ENNReal.ofReal_div_of_pos p2, elog_ofReal (by positivity), elog_ofReal (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
  have : l * t' / (lam + a * t') ≤ l * t / (lam + a * t) := by
    rw [div_le_div_iff₀ p2 p1]
    nlinarith [mul_nonneg hl hμ.le, mul_nonneg (mul_nonneg hl hμ.le) (sub_nonneg.2 ht)]
  linarith

theorem pt_c (hlam : 0 < lam) (hh : 0 ≤ h) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    elog (ENNReal.ofReal a * ENNReal.ofReal c / ENNReal.ofReal lam)
      ≤ elog (ENNReal.ofReal a * ENNReal.ofReal c / ENNReal.ofReal (lam + h))
        + ENNReal.ofReal h * (ENNReal.ofReal a * ENNReal.ofReal c
          / (ENNReal.ofReal lam * (ENNReal.ofReal lam + ENNReal.ofReal a * ENNReal.ofReal c))) := by
  have hμ : 0 < lam + h := by linarith
  have hw : 0 ≤ a * c := by positivity
  have p1 : 0 < lam * (lam + a * c) := by positivity
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add hlam.le hw, ← ENNReal.ofReal_mul hlam.le,
    ← ENNReal.ofReal_div_of_pos hlam, ← ENNReal.ofReal_div_of_pos hμ,
    ← ENNReal.ofReal_div_of_pos p1, ← ENNReal.ofReal_mul hh, elog_ofReal (by positivity),
    elog_ofReal (by positivity),
    ← ENNReal.ofReal_add (Real.log_nonneg (by linarith [show 0 ≤ a * c / (lam + h) by positivity]))
      (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set w := a * c
  have q1 : 0 < 1 + w / lam := by positivity
  have q2 : 0 < 1 + w / (lam + h) := by positivity
  have e : Real.log (1 + w / lam) - Real.log (1 + w / (lam + h))
      = Real.log ((1 + w / lam) / (1 + w / (lam + h))) := (Real.log_div q1.ne' q2.ne').symm
  have l1 := Real.log_le_sub_one_of_pos (div_pos q1 q2)
  have l2 : (1 + w / lam) / (1 + w / (lam + h)) - 1 ≤ h * (w / (lam * (lam + w))) := by
    have : (1 + w / lam) / (1 + w / (lam + h)) - 1 = h * (w / (lam * (lam + h + w))) := by
      field_simp; ring
    rw [this]
    gcongr
    linarith
  linarith

theorem pt_e (hlam : 0 < lam) (hh : 0 ≤ h) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ENNReal.ofReal (lam + h) * elog (ENNReal.ofReal a * ENNReal.ofReal c / ENNReal.ofReal (lam + h))
        + ENNReal.ofReal h * (ENNReal.ofReal a * ENNReal.ofReal c
          / (ENNReal.ofReal lam + ENNReal.ofReal a * ENNReal.ofReal c))
      ≤ ENNReal.ofReal (lam + h)
        * elog (ENNReal.ofReal a * ENNReal.ofReal c / ENNReal.ofReal lam) := by
  have hμ : 0 < lam + h := by linarith
  have hw : 0 ≤ a * c := by positivity
  have p1 : 0 < lam + a * c := by positivity
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add hlam.le hw,
    ← ENNReal.ofReal_div_of_pos hlam, ← ENNReal.ofReal_div_of_pos hμ,
    ← ENNReal.ofReal_div_of_pos p1, ← ENNReal.ofReal_mul hh, elog_ofReal (by positivity),
    elog_ofReal (by positivity), ← ENNReal.ofReal_mul hμ.le, ← ENNReal.ofReal_mul hμ.le,
    ← ENNReal.ofReal_add (mul_nonneg hμ.le
      (Real.log_nonneg (by linarith [show 0 ≤ a * c / (lam + h) by positivity])))
      (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set w := a * c
  have q1 : 0 < 1 + w / lam := by positivity
  have q2 : 0 < 1 + w / (lam + h) := by positivity
  have e : Real.log (1 + w / lam) - Real.log (1 + w / (lam + h))
      = Real.log ((1 + w / lam) / (1 + w / (lam + h))) := (Real.log_div q1.ne' q2.ne').symm
  have l1 := Real.one_sub_inv_le_log_of_pos (div_pos q1 q2)
  have l2 : (lam + h) * (1 - ((1 + w / lam) / (1 + w / (lam + h)))⁻¹) = h * (w / (lam + w)) := by
    field_simp; ring
  nlinarith

theorem log_theta {θ x : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hx : 0 ≤ x) :
    θ * Real.log (1 + x) ≤ Real.log (1 + θ * x) := by
  have := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 + x) ∈ Ioi (0 : ℝ) by simp; linarith)
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) by simp) h0 (sub_nonneg.2 h1) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at this
  have e : 1 + θ * x = θ * (1 + x) + (1 - θ) := by ring
  rw [e]
  exact this

theorem pt_d (hlam : 0 < lam) (hh : 0 ≤ h) (ha : 0 ≤ a) (hc : 0 ≤ c) (hl : 0 ≤ l) :
    ENNReal.ofReal (lam / (lam + h))
        * elog (ENNReal.ofReal l / (iv lam (ENNReal.ofReal c) + ENNReal.ofReal a))
      ≤ elog (ENNReal.ofReal l * ENNReal.ofReal c
        / (ENNReal.ofReal (lam + h) + ENNReal.ofReal a * ENNReal.ofReal c)) := by
  have hμ : 0 < lam + h := by linarith
  rcases hc.eq_or_lt with rfl | hc'
  · simp [iv, ENNReal.div_zero, hlam]
  have p1 : 0 < lam + h + a * c := by positivity
  have p2 : 0 < lam / c + a := by positivity
  rw [iv, ← ENNReal.ofReal_div_of_pos hc', ← ENNReal.ofReal_add (by positivity) ha,
    ← ENNReal.ofReal_div_of_pos p2, ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_add hμ.le (by positivity), ← ENNReal.ofReal_div_of_pos p1,
    elog_ofReal (by positivity), elog_ofReal (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hθ : lam / (lam + h) ≤ 1 := (div_le_one hμ).2 (by linarith)
  refine (log_theta (by positivity) hθ (by positivity)).trans (Real.log_le_log (by positivity) ?_)
  have : lam / (lam + h) * (l / (lam / c + a)) ≤ l * c / (lam + h + a * c) := by
    have e : lam / (lam + h) * (l / (lam / c + a)) = lam * l * c / ((lam + h) * (lam + a * c)) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) p1]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hl hc) (mul_nonneg ha hc)) hh]
  linarith

theorem pt_q (hlam : 0 < lam) (ha : 0 ≤ a) (hc : 0 ≤ c) (hl : 0 ≤ l) :
    ENNReal.ofReal lam * (ENNReal.ofReal l * (ENNReal.ofReal c / (ENNReal.ofReal lam
        * (ENNReal.ofReal lam + (ENNReal.ofReal a + ENNReal.ofReal l) * ENNReal.ofReal c))))
      = ENNReal.ofReal l * iv lam (iv lam (ENNReal.ofReal c) + ENNReal.ofReal a)
        / (ENNReal.ofReal lam
          + ENNReal.ofReal l * iv lam (iv lam (ENNReal.ofReal c) + ENNReal.ofReal a)) := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp [iv, ENNReal.div_zero, hlam]
  have p2 : 0 < lam / c + a := by positivity
  have p3 : 0 < lam * (lam + (a + l) * c) := by positivity
  have p4 : 0 < lam + l * (lam / (lam / c + a)) := by positivity
  rw [iv, iv, ← ENNReal.ofReal_div_of_pos hc', ← ENNReal.ofReal_add (by positivity) ha,
    ← ENNReal.ofReal_div_of_pos p2, ← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_add ha hl,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hlam.le (by positivity),
    ← ENNReal.ofReal_add hlam.le (by positivity), ← ENNReal.ofReal_mul hlam.le,
    ← ENNReal.ofReal_div_of_pos p3, ← ENNReal.ofReal_div_of_pos p4, ← ENNReal.ofReal_mul hl,
    ← ENNReal.ofReal_mul hlam.le]
  congr 1
  field_simp
  ring

end

end LatinAsymptotics
