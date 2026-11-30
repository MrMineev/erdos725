import LatinAsymptotics.Tree.MonoDepth

/-!
# The depth-one Bethe functional: Laplace form and elementary inequalities
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

/-- `φ(x) = 1 - e^{-x}(1 + x)`. -/
noncomputable def phiB (x : ℝ) : ℝ := 1 - Real.exp (-x) * (1 + x)

set_option linter.unusedVariables false in
theorem phiB_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (b - a) * Real.exp (-b) ≤ phiB b - phiB a := by
  have e : Real.exp (-a) = Real.exp (-b) * Real.exp (b - a) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : 1 + (b - a) ≤ Real.exp (b - a) := by
    have := Real.add_one_le_exp (b - a); linarith
  have hb : 0 < Real.exp (-b) := Real.exp_pos _
  have h2 : Real.exp (-b) * ((1 + (b - a)) * (1 + a)) ≤ Real.exp (-b) * (Real.exp (b - a) * (1 + a)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by linarith)) hb.le
  unfold phiB
  rw [e]
  nlinarith

theorem phiB_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phiB a ≤ phiB b := by
  have := phiB_diff ha hab
  have : 0 ≤ a * (b - a) * Real.exp (-b) :=
    mul_nonneg (mul_nonneg ha (by linarith)) (Real.exp_pos _).le
  linarith

theorem phiB_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ phiB a := by
  have := phiB_mono le_rfl ha
  simpa [phiB] using this

theorem exp_aux {τ : ℝ} (hτ : 0 ≤ τ) : τ ^ 2 / 2 ≤ (τ - 1) * Real.exp τ + 1 := by
  have hm : MonotoneOn (fun t : ℝ ↦ (t - 1) * Real.exp t + 1 - t ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := by
      rw [interior_Ici] at hx; exact (mem_Ioi.1 hx).le
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp t)
        (1 * Real.exp x + (x - 1) * Real.exp x) x :=
      ((hasDerivAt_id' x).sub_const 1).mul (Real.hasDerivAt_exp x)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x) x := by
      have := ((hasDerivAt_id' x).pow 2).div_const 2
      simpa using this
    have hd : HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp t + 1 - t ^ 2 / 2)
        (1 * Real.exp x + (x - 1) * Real.exp x - x) x := (h1.add_const 1).sub h2
    rw [hd.deriv]
    have : 1 ≤ Real.exp x := Real.one_le_exp hx0
    nlinarith
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hτ) hτ
  simp at this
  linarith

/-- The key pointwise inequality. -/
theorem phiB_key {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) :
    phiB (lam * (1 - Real.exp (-τ)))
      ≤ phiB (lam * τ) - lam ^ 2 * (τ ^ 3 / 2) * Real.exp (-((lam + 2) * τ)) := by
  have he : 0 < Real.exp (-τ) := Real.exp_pos _
  have hee : Real.exp (-τ) * Real.exp τ = 1 := by rw [← Real.exp_add]; simp
  have s1 : τ * Real.exp (-τ) ≤ 1 - Real.exp (-τ) := by
    have := Real.add_one_le_exp τ
    nlinarith
  have s2 : τ ^ 2 / 2 * Real.exp (-τ) ≤ τ - (1 - Real.exp (-τ)) := by
    have := exp_aux hτ
    nlinarith
  have s0 : 0 ≤ 1 - Real.exp (-τ) := le_trans (by positivity) s1
  have s3 : 1 - Real.exp (-τ) ≤ τ := by
    have : 0 ≤ τ ^ 2 / 2 * Real.exp (-τ) := by positivity
    linarith
  have D := phiB_diff (a := lam * (1 - Real.exp (-τ))) (b := lam * τ) (mul_nonneg hlam s0)
    (mul_le_mul_of_nonneg_left s3 hlam)
  have e3 : Real.exp (-((lam + 2) * τ)) = Real.exp (-τ) * Real.exp (-τ) * Real.exp (-(lam * τ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have m1 : lam * (τ * Real.exp (-τ)) ≤ lam * (1 - Real.exp (-τ)) :=
    mul_le_mul_of_nonneg_left s1 hlam
  have m2 : lam * (τ ^ 2 / 2 * Real.exp (-τ)) ≤ lam * τ - lam * (1 - Real.exp (-τ)) := by
    have := mul_le_mul_of_nonneg_left s2 hlam
    linarith
  have m3 : lam * (τ * Real.exp (-τ)) * (lam * (τ ^ 2 / 2 * Real.exp (-τ)))
      ≤ lam * (1 - Real.exp (-τ)) * (lam * τ - lam * (1 - Real.exp (-τ))) :=
    mul_le_mul m1 m2 (by positivity) (mul_nonneg hlam s0)
  have m4 := mul_le_mul_of_nonneg_right m3 (Real.exp_pos (-(lam * τ))).le
  rw [e3]
  have : lam ^ 2 * (τ ^ 3 / 2) * (Real.exp (-τ) * Real.exp (-τ) * Real.exp (-(lam * τ)))
      = lam * (τ * Real.exp (-τ)) * (lam * (τ ^ 2 / 2 * Real.exp (-τ))) * Real.exp (-(lam * τ)) := by
    ring
  linarith

/-- The transform of the law of depth one is at least `e^{-τ}`. -/
theorem lap_ge_exp (β : Measure ℝ≥0∞) [IsProbabilityMeasure β] (hb : ∫⁻ b, b ∂β ≤ 1) {τ : ℝ}
    (hτ : 0 < τ) : Real.exp (-τ) ≤ lap β τ := by
  set c := Real.exp (-τ) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have pt : ∀ b : ℝ≥0∞, ENNReal.ofReal (c * (1 + τ)) ≤ ee τ b + ENNReal.ofReal (c * τ) * b :=
    fun b ↦ by
    rcases eq_or_ne b ∞ with rfl | hb
    · rw [ENNReal.mul_top (by simpa using mul_pos hc0 hτ)]; simp
    · have e : ENNReal.ofReal (c * τ) * b = ENNReal.ofReal (c * τ * b.toReal) := by
        rw [ENNReal.ofReal_mul (q := b.toReal) (by positivity), ENNReal.ofReal_toReal hb]
      rw [ee_of_ne_top τ hb, e, ← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := Real.add_one_le_exp (-τ * b.toReal + τ)
      have h2 : Real.exp (-τ * b.toReal + τ) * c = Real.exp (-τ * b.toReal) := by
        rw [hc, ← Real.exp_add]; congr 1; ring
      have := mul_le_mul_of_nonneg_right h1 hc0.le
      rw [h2] at this
      nlinarith
  have h1 : ENNReal.ofReal (c * (1 + τ)) ≤ Lap β τ + ENNReal.ofReal (c * τ) * ∫⁻ b, b ∂β := by
    calc ENNReal.ofReal (c * (1 + τ)) = ∫⁻ _, ENNReal.ofReal (c * (1 + τ)) ∂β := by simp
      _ ≤ ∫⁻ b, (ee τ b + ENNReal.ofReal (c * τ) * b) ∂β := lintegral_mono pt
      _ = Lap β τ + ENNReal.ofReal (c * τ) * ∫⁻ b, b ∂β := by
          rw [lintegral_add_left (measurable_ee_right τ),
            lintegral_const_mul (ENNReal.ofReal (c * τ)) (f := fun b ↦ b) measurable_id]; rfl
  have h2 : ENNReal.ofReal (c * (1 + τ)) ≤ ENNReal.ofReal (lap β τ + c * τ) := by
    rw [ENNReal.ofReal_add (lap_nonneg _ _) (by positivity), ← Lap_eq_lap β hτ.le]
    refine h1.trans ?_
    gcongr
    calc ENNReal.ofReal (c * τ) * ∫⁻ b, b ∂β ≤ ENNReal.ofReal (c * τ) * 1 := by gcongr
      _ = _ := mul_one _
  rw [ENNReal.ofReal_le_ofReal_iff (by have := lap_nonneg β τ; positivity)] at h2
  linarith

/-- The transform of `lam / ℓ` at depth two factorises. -/
theorem lap_Jlaw_succ {lam : ℝ} (h : 0 < lam) (j : ℕ) (τ : ℝ) :
    Lap (Jlaw lam (nuD lam (j + 1))) τ = Lap (nuU lam j) τ * Lap (csum lam (nuD lam j)) τ := by
  have hm : Measurable fun y ↦ ee τ (iv lam y) := (measurable_ee_right τ).comp (measurable_iv lam)
  rw [Lap_Jlaw, lintegral_nuD_succ h.le j hm]
  have : ∀ x s : ℝ≥0∞, ee τ (iv lam (ENNReal.ofReal lam / (x + s))) = ee τ x * ee τ s :=
    fun x s ↦ by
      have : ENNReal.ofReal lam / (x + s) = iv lam (x + s) := rfl
      rw [this, iv_iv h, ee_add]
  simp_rw [this]
  have : ∀ x : ℝ≥0∞, ∫⁻ s, ee τ x * ee τ s ∂csum lam (nuD lam j)
      = ee τ x * Lap (csum lam (nuD lam j)) τ := fun x ↦
    lintegral_const_mul _ (measurable_ee_right τ)
  simp_rw [this]
  exact lintegral_mul_const _ (measurable_ee_right τ)

end LatinAsymptotics
