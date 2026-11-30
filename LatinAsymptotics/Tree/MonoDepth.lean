import LatinAsymptotics.Tree.Mono
import LatinAsymptotics.Tree.Pair
import LatinAsymptotics.Tree.BetheInt

/-!
# The Bethe functional decreases with the depth

The scoring inequality, applied to the pair of likelihood ratios of two consecutive depths,
shows that the finite-depth Bethe functional is non-increasing in the depth. Hence the limit is
at most its value at depth one, which is an explicit expression in Poisson variables.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem Consistent.swap {κU κD : Measure (ℝ≥0∞ × ℝ≥0∞)} (h : Consistent κU κD Prod.snd) :
    Consistent (κU.map Prod.swap) (κD.map Prod.swap) Prod.fst := by
  have hs : MeasurableSet {x : ℝ≥0∞ × ℝ≥0∞ | x.1 ≠ ∞} :=
    measurable_fst (measurableSet_singleton (∞ : ℝ≥0∞)).compl
  refine ⟨(ae_map_iff measurable_swap.aemeasurable hs).2 h.fin, ?_⟩
  rw [Measure.restrict_map measurable_swap hs]
  have e : Prod.swap ⁻¹' {x : ℝ≥0∞ × ℝ≥0∞ | x.1 ≠ ∞} = {x | x.2 ≠ ∞} := rfl
  rw [e, h.eq]
  refine Measure.ext fun s hs' ↦ ?_
  rw [Measure.map_apply measurable_swap hs', withDensity_apply _ (measurable_swap hs'),
    withDensity_apply _ hs', setLIntegral_map hs' measurable_fst measurable_swap]
  rfl

/-- The scoring inequality for two consecutive depths. -/
theorem score_depth {lam : ℝ} (h : 0 < lam) (j : ℕ) :
    Kf (nuU lam (j + 1)) (csum lam (nuD lam (j + 1)))
        + ENNReal.ofReal lam * Kf (Jlaw lam (nuD lam (j + 1))) (nuD lam j)
      ≤ Kf (nuU lam j) (csum lam (nuD lam j))
        + ENNReal.ofReal lam * Kf (Jlaw lam (nuD lam (j + 2))) (nuD lam (j + 1)) := by
  obtain ⟨p1, p2⟩ := pi_prob h.le j
  obtain ⟨f1, f2⟩ := pi_fst h.le j
  obtain ⟨s1, s2⟩ := pi_snd h.le j
  obtain ⟨n1, n2⟩ := nu_prob h.le j
  obtain ⟨n1', n2'⟩ := nu_prob h.le (j + 1)
  have := csum_prob h.le (nuD lam j)
  have := csum_prob h.le (nuD lam (j + 1))
  set κU := (piU lam j).map Prod.swap with hκU
  set κD := (piD lam j).map Prod.swap with hκD
  have : IsProbabilityMeasure κU := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have : IsProbabilityMeasure κD := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have a1 : κU.map Prod.fst = nuU lam (j + 1) := by
    rw [hκU, Measure.map_map measurable_fst measurable_swap, ← s1]; rfl
  have a2 : κD.map Prod.fst = nuD lam (j + 1) := by
    rw [hκD, Measure.map_map measurable_fst measurable_swap, ← s2]; rfl
  have b1 : κU.map Prod.snd = nuU lam j := by
    rw [hκU, Measure.map_map measurable_snd measurable_swap, ← f1]; rfl
  have b2 : κD.map Prod.snd = nuD lam j := by
    rw [hκD, Measure.map_map measurable_snd measurable_swap, ← f2]; rfl
  have hU : ∀ᵐ z ∂κU, z.2 ≠ 0 := by
    have h0 : ∀ᵐ x ∂nuU lam j, x ≠ 0 := by
      rw [ae_iff]; simpa using (nu_consistent h j).pos measurable_id
    rw [← b1] at h0
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_singleton (0 : ℝ≥0∞)).compl).1 h0
  have hD : ∀ᵐ x ∂κD, x.2 ≠ ∞ := by
    have h0 : ∀ᵐ x ∂nuD lam j, x ≠ ∞ := (nu_consistent h j).fin
    rw [← b2] at h0
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_singleton (∞ : ℝ≥0∞)).compl).1 h0
  have H := score_marg (pi_consistent h j).swap hU hD h.le le_rfl
  simp only [add_zero] at H
  rw [a2, b2] at H
  rw [pair_map1 _ _ measurable_fst, pair_map1 _ _ measurable_snd,
    pair_map2 _ _ _ measurable_fst, pair_map2 _ _ _ measurable_snd, a1, a2, b1, b2,
    Q_nu h j, Q_nu h (j + 1)] at H
  exact H

/-- The Bethe functional at depth `j`. -/
noncomputable def Gd (lam : ℝ) (j : ℕ) : ℝ :=
  (Psi lam (nuD lam (j + 1)) (nuD lam j)).toReal
    - lam * (Bf lam (nuD lam (j + 1)) (nuD lam (j + 2))).toReal

theorem Gd_anti {lam : ℝ} (h : 0 < lam) : Antitone (Gd lam) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  have g := nuD_good h
  have H := score_depth h (j + 1)
  have e1 : ∀ i : ℕ, Kf (nuU lam (i + 1)) (csum lam (nuD lam (i + 1)))
      = Psi lam (nuD lam (i + 1)) (nuD lam i) := fun i ↦ by rw [Psi, Ulaw_eq, nuU_succ]
  have e2 : ∀ i : ℕ, Kf (Jlaw lam (nuD lam (i + 1 + 1))) (nuD lam (i + 1))
      = Bf lam (nuD lam (i + 1)) (nuD lam (i + 2)) := fun i ↦ rfl
  rw [e1 (j + 1), e1 j, e2 j] at H
  have e3 : Kf (Jlaw lam (nuD lam (j + 1 + 2))) (nuD lam (j + 1 + 1))
      = Bf lam (nuD lam (j + 2)) (nuD lam (j + 3)) := rfl
  rw [e3] at H
  have fP : ∀ i, Psi lam (nuD lam (i + 1)) (nuD lam i) ≠ ∞ := fun i ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Psi_le h (g _) (g _))
  have fB : ∀ i, Bf lam (nuD lam (i + 1)) (nuD lam (i + 2)) ≠ ∞ := fun i ↦
    ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (by simpa using h)) (Bf_le h (g _) (g _))
  have H' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨fP j, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fB (j + 1))⟩) H
  rw [ENNReal.toReal_add (fP (j + 1)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fB j)),
    ENNReal.toReal_add (fP j) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fB (j + 1))),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h.le] at H'
  unfold Gd
  linarith

theorem Gd_tendsto {lam : ℝ} (h : 0 < lam) : Tendsto (Gd lam) atTop (𝓝 (Gs lam)) :=
  (psi_tendsto h).sub ((bf_tendsto h).const_mul lam)

/-- The Bethe functional at the fixed point is at most its value at depth one. -/
theorem Gs_le_Gd {lam : ℝ} (h : 0 < lam) (j : ℕ) : Gs lam ≤ Gd lam j :=
  (Gd_anti h).le_of_tendsto (Gd_tendsto h) j

end LatinAsymptotics
