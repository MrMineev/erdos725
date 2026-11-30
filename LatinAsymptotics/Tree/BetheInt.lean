import LatinAsymptotics.Tree.BethePt

/-!
# The Bethe inequality, integrated over the rate
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

/-- The limiting cost `c_*(lam)`. -/
noncomputable def cs (lam : ℝ) : ℝ := (Psi lam (nuDLim lam) (nuDLim lam)).toReal

theorem cs_eq (lam : ℝ) : cs lam = Gs lam + lam * Astar lam := by
  unfold cs Gs Fr Astar; ring

theorem Astar_nonneg (lam : ℝ) : 0 ≤ Astar lam := ENNReal.toReal_nonneg

theorem lam_Astar_le {lam : ℝ} (h : 0 < lam) : lam * Astar lam ≤ 1 := by
  have g := nuDLim_good h
  have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (by simpa using h)) (Bf_le h g g)
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal h.le] at this
  calc lam * Astar lam ≤ lam * lam⁻¹ := mul_le_mul_of_nonneg_left this h.le
    _ = 1 := mul_inv_cancel₀ h.ne'

theorem Gs_ge {lam : ℝ} (h : 0 < lam) : -1 ≤ Gs lam := by
  have := cs_eq lam
  have := lam_Astar_le h
  have : 0 ≤ cs lam := ENNReal.toReal_nonneg
  linarith

theorem Gs_monoOn : MonotoneOn Gs (Ioi 0) := fun x hx y _ hxy ↦ by
  have := Gs_mono (lam := x) (mu := y - x) hx (by linarith)
  rwa [add_sub_cancel] at this

theorem sW_monoOn : MonotoneOn sW (Ioi 0) := fun x hx y _ hxy ↦ by
  have := sW_mono (lam := x) (mu := y - x) hx (by linarith)
  rwa [add_sub_cancel] at this

/-- The potential whose increments dominate the cost. -/
noncomputable def Phi (C : ℝ) (u : ℝ) : ℝ := u * Gs u + C * sW u

theorem Phi_integrable (C : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (Phi C) volume a b := by
  have hs : uIcc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1
  have h1 : IntervalIntegrable Gs volume a b := (Gs_monoOn.mono hs).intervalIntegrable
  have h2 : IntervalIntegrable sW volume a b := (sW_monoOn.mono hs).intervalIntegrable
  exact (h1.continuousOn_mul continuousOn_id).add (h2.const_mul C)

theorem bethe_pt' {θ Λ h ε0 K : ℝ} (hθ : 0 < θ) (hh : 0 < h) (hh1 : h ≤ 1) (hε0 : 0 < ε0)
    (hK : ∀ L ∈ Icc θ (Λ + 1), remK L ≤ K) {lam : ℝ} (hl : lam ∈ Icc θ Λ) :
    h * cs lam ≤ Phi (Λ * K * √ε0 + h / ε0) (lam + h) - Phi (Λ * K * √ε0 + h / ε0) lam
      + 2 * h ^ 2 * (1 + 1 / θ) := by
  obtain ⟨hl1, hl2⟩ := hl
  have hlam : 0 < lam := by linarith
  have hK' : remK (lam + h) ≤ K := hK _ ⟨by linarith, by linarith⟩
  have hK0 : 0 ≤ K := (remK_nonneg (by linarith)).trans hK'
  have hd := dW_nonneg hlam hh.le
  have hA := Astar_nonneg lam
  have hA1 := lam_Astar_le hlam
  have hG := Gs_mono hlam hh.le
  have hs : 0 ≤ √ε0 := Real.sqrt_nonneg _
  set c := 2 * Real.exp (-h) * (lam / (lam + h)) - 1 with hc
  have hc1 : 1 - c ≤ 2 * h * (1 + 1 / θ) := by
    have e1 : 1 - h ≤ Real.exp (-h) := by have := Real.add_one_le_exp (-h); linarith
    have e2 : lam / (lam + h) = 1 - h / (lam + h) := by field_simp; ring
    have e3 : h / (lam + h) ≤ h / θ := div_le_div_of_nonneg_left hh.le hθ (by linarith)
    have e4 : 0 ≤ h / (lam + h) := by positivity
    have e5 : h / (lam + h) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have e6 : (1 - h) * (1 - h / (lam + h)) ≤ Real.exp (-h) * (1 - h / (lam + h)) :=
      mul_le_mul_of_nonneg_right e1 (by linarith)
    have e7 : h / θ = h * (1 / θ) := by ring
    rw [hc, e2]
    nlinarith
  have hc0 : 0 ≤ 1 - c := by
    have e1 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 : lam / (lam + h) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have e3 : 0 ≤ lam / (lam + h) := by positivity
    have : Real.exp (-h) * (lam / (lam + h)) ≤ 1 * 1 :=
      mul_le_mul e1 e2 e3 zero_le_one
    rw [hc]; linarith
  have key : h * (lam * Astar lam) ≤ lam * (Gs (lam + h) - Gs lam)
      + (Λ * K * √ε0 + h / ε0) * dW lam h + 2 * h ^ 2 * (1 + 1 / θ) := by
    have B := bethe_pt hlam hh.le hε0.le hK'
    have t1 : 0 ≤ lam * (Gs (lam + h) - Gs lam) := mul_nonneg hlam.le (by linarith)
    have t2 : 0 ≤ Λ * K * √ε0 * dW lam h := by
      have : 0 ≤ Λ := by linarith
      positivity
    have t3 : 0 ≤ h / ε0 * dW lam h := by positivity
    have t4 : 0 ≤ 2 * h ^ 2 * (1 + 1 / θ) := by positivity
    by_cases hcase : dW lam h ≤ ε0
    · rw [if_pos hcase] at B
      have m1 : lam * (h * Astar lam * c) ≤ lam * (Gs (lam + h) - Gs lam + K * √ε0 * dW lam h) :=
        mul_le_mul_of_nonneg_left B hlam.le
      have m2 : lam * (K * √ε0 * dW lam h) ≤ Λ * (K * √ε0 * dW lam h) :=
        mul_le_mul_of_nonneg_right hl2 (by positivity)
      have m3 : h * (lam * Astar lam) * (1 - c) ≤ h * 1 * (2 * h * (1 + 1 / θ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA1 hh.le) hc1 hc0 (by positivity)
      nlinarith
    · have : 1 ≤ dW lam h / ε0 := (one_le_div hε0).2 (not_le.1 hcase).le
      have m : h * (lam * Astar lam) ≤ h * (dW lam h / ε0) :=
        mul_le_mul_of_nonneg_left (hA1.trans this) hh.le
      have e : h * (dW lam h / ε0) = h / ε0 * dW lam h := by ring
      rw [add_mul]
      linarith
  have hdW : dW lam h = sW (lam + h) - sW lam := rfl
  rw [cs_eq]
  unfold Phi
  rw [hdW] at key
  nlinarith

/-- **Integrated Bethe inequality.** -/
theorem bethe_int {θ Λ h ε0 K : ℝ} (hθ : 0 < θ) (hθΛ : θ ≤ Λ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hε0 : 0 < ε0) (hK : ∀ L ∈ Icc θ (Λ + 1), remK L ≤ K) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume θ Λ) (hfc : ∀ lam ∈ Icc θ Λ, f lam ≤ cs lam) :
    ∫ lam in θ..Λ, f lam ≤ (Λ + h) * Gs (Λ + h) + θ + 2 * h + Λ * K * √ε0 + h / ε0
      + 2 * h * (1 + 1 / θ) * (Λ - θ) := by
  have hΛ : 0 < Λ := by linarith
  have hK0 : 0 ≤ K := (remK_nonneg hθ.le).trans (hK θ ⟨le_rfl, by linarith⟩)
  set C := Λ * K * √ε0 + h / ε0 with hC
  have hC0 : 0 ≤ C := by positivity
  set D := 2 * h ^ 2 * (1 + 1 / θ) with hD
  have I : ∀ {a b : ℝ}, 0 < a → 0 < b → IntervalIntegrable (Phi C) volume a b :=
    fun ha hb ↦ Phi_integrable C ha hb
  have Ish : IntervalIntegrable (fun x ↦ Phi C (x + h)) volume θ Λ := by
    have := (I (a := θ + h) (b := Λ + h) (by linarith) (by linarith)).comp_add_right h
    simpa using this
  have s1 : ∫ lam in θ..Λ, h * f lam
      ≤ ∫ lam in θ..Λ, (Phi C (lam + h) - Phi C lam + D) :=
    intervalIntegral.integral_mono_on hθΛ (hf.const_mul h)
      ((Ish.sub (I hθ hΛ)).add intervalIntegrable_const) fun lam hl ↦
      (mul_le_mul_of_nonneg_left (hfc lam hl) hh.le).trans (bethe_pt' hθ hh hh1 hε0 hK hl)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Ish.sub (I hθ hΛ)) intervalIntegrable_const,
    intervalIntegral.integral_sub Ish (I hθ hΛ), intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_interval_sub_interval_comm' (I (by linarith) (by linarith))
      (I hθ hΛ) (I (by linarith) hθ), intervalIntegral.integral_const] at s1
  have u1 : ∫ x in Λ..Λ + h, Phi C x ≤ ∫ _ in Λ..Λ + h, ((Λ + h) * Gs (Λ + h) + h + C) :=
    intervalIntegral.integral_mono_on (by linarith) (I hΛ (by linarith)) intervalIntegrable_const
      fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        have g1 : Gs u ≤ Gs (Λ + h) := Gs_monoOn hu0 (by simp; linarith) hu.2
        have g2 := Gs_ge (lam := Λ + h) (by linarith)
        have w := sW_le u
        have m1 : u * Gs u ≤ u * Gs (Λ + h) := mul_le_mul_of_nonneg_left g1 hu0.le
        have m2 : C * sW u ≤ C * 1 := mul_le_mul_of_nonneg_left w hC0
        have m3 : (Λ + h - u) * (-1) ≤ (Λ + h - u) * Gs (Λ + h) :=
          mul_le_mul_of_nonneg_left g2 (by linarith [hu.2])
        unfold Phi
        nlinarith [hu.1, hu.2]
  have u2 : ∫ _ in θ..θ + h, (-(θ + h)) ≤ ∫ x in θ..θ + h, Phi C x :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (I hθ (by linarith))
      fun u hu ↦ by
        have hu0 : 0 < u := by linarith [hu.1]
        have g := Gs_ge hu0
        have w := sW_nonneg u
        have m1 : u * (-1) ≤ u * Gs u := mul_le_mul_of_nonneg_left g hu0.le
        have m2 : 0 ≤ C * sW u := mul_nonneg hC0 w
        unfold Phi
        linarith [hu.2]
  rw [intervalIntegral.integral_const] at u1 u2
  simp only [add_sub_cancel_left, smul_eq_mul] at s1 u1 u2
  have fin : h * ∫ lam in θ..Λ, f lam ≤ h * ((Λ + h) * Gs (Λ + h) + θ + 2 * h + C
      + 2 * h * (1 + 1 / θ) * (Λ - θ)) := by
    rw [hD] at s1
    nlinarith
  have := le_of_mul_le_mul_left fin hh
  rw [hC] at this
  linarith

end LatinAsymptotics
