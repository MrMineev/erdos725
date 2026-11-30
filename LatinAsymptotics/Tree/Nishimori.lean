import LatinAsymptotics.Tree.Poisson
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The consistency of the laws below matched and unmatched vertices

`E` is a space of marks, `κU` and `κD` are the laws of the mark of a vertex matched to its parent
(type U) and of a vertex matched to a child (type D), and `L` is the likelihood ratio. A U-vertex
has a Poisson number of D-children; a D-vertex has one U-child and a Poisson number of
D-children. `nishimori_core` is the identity which shows that `λ / ∑ L` is the likelihood ratio
of the parent. It replaces the trees and σ-fields of the paper.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {E : Type*} [MeasurableSpace E]

/-- The law of `k` independent marks. -/
noncomputable abbrev iid (κ : Measure E) (k : ℕ) : Measure (Fin k → E) := Measure.pi fun _ ↦ κ

/-- The Poisson weights in `ℝ≥0∞`. -/
noncomputable def poWe (lam : ℝ) (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (poW lam k)

theorem poWe_succ {lam : ℝ} (h : 0 ≤ lam) (k : ℕ) :
    poWe lam k * (ENNReal.ofReal lam * ((k : ℝ≥0∞) + 1)⁻¹) = poWe lam (k + 1) := by
  have h1 : ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal ((k + 1 : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  rw [h1, poWe, poWe, ← ENNReal.ofReal_mul h, ← ENNReal.ofReal_mul (poW_nonneg h k)]
  congr 1
  unfold poW
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem lintegral_iid_perm (κ : Measure E) [SigmaFinite κ] {k : ℕ} (σ : Equiv.Perm (Fin k))
    (F : (Fin k → E) → ℝ≥0∞) :
    ∫⁻ y, F (y ∘ σ) ∂iid κ k = ∫⁻ y, F y ∂iid κ k := by
  have mp := measurePreserving_piCongrLeft (α := fun _ : Fin k ↦ E) (fun _ ↦ κ) σ.symm
  unfold iid
  conv_rhs => rw [← mp.map_eq, lintegral_map_equiv]
  refine lintegral_congr fun y ↦ congrArg F (funext fun i ↦ ?_)
  rw [MeasurableEquiv.coe_piCongrLeft]
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin k ↦ E) σ.symm y (σ i)
  simpa using this.symm

theorem lintegral_iid_succ (κ : Measure E) [SigmaFinite κ] {k : ℕ}
    {H : (Fin (k + 1) → E) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂iid κ (k + 1) = ∫⁻ z, ∫⁻ y, H (Fin.cons z y) ∂iid κ k ∂κ := by
  have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (k + 1) ↦ E) (fun _ ↦ κ) 0
  have h1 : ∫⁻ y, H y ∂iid κ (k + 1)
      = ∫⁻ p, H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) 0).symm p)
          ∂(κ.prod (iid κ k)) := by
    unfold iid
    rw [← (MeasurePreserving.symm _ mp).map_eq, lintegral_map_equiv]
  rw [h1, lintegral_prod (fun p ↦ H ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ E) 0).symm p)) (hH.comp (MeasurableEquiv.measurable _)).aemeasurable]
  refine lintegral_congr fun z ↦ lintegral_congr fun y ↦ congrArg H ?_
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- Under a symmetric integrand, every coordinate has the same weight. -/
theorem lintegral_iid_sum (κ : Measure E) [SigmaFinite κ] {k : ℕ} {L : E → ℝ≥0∞}
    (hL : Measurable L) {F : (Fin (k + 1) → E) → ℝ≥0∞} (hF : Measurable F)
    (hs : ∀ (σ : Equiv.Perm (Fin (k + 1))) y, F (y ∘ σ) = F y) :
    ∫⁻ y, (∑ i, L (y i)) * F y ∂iid κ (k + 1)
      = ((k : ℝ≥0∞) + 1) * ∫⁻ y, L (y 0) * F y ∂iid κ (k + 1) := by
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum Finset.univ fun i _ ↦
    (show Measurable fun y : Fin (k + 1) → E ↦ L (y i) * F y from
      (hL.comp (measurable_pi_apply i)).mul hF)]
  have : ∀ i : Fin (k + 1), ∫⁻ y, L (y i) * F y ∂iid κ (k + 1)
      = ∫⁻ y, L (y 0) * F y ∂iid κ (k + 1) := fun i ↦ by
    rw [← lintegral_iid_perm κ (Equiv.swap 0 i) fun y ↦ L (y 0) * F y]
    refine lintegral_congr fun y ↦ ?_
    simp [hs]
  simp [this]

theorem ae_iid_sum_ne_top (κ : Measure E) [IsProbabilityMeasure κ] {L : E → ℝ≥0∞}
    (hfin : ∀ᵐ x ∂κ, L x ≠ ∞) (k : ℕ) :
    ∀ᵐ y ∂iid κ k, ∑ i, L (y i) ≠ ∞ := by
  have h : ∀ i : Fin k, ∀ᵐ y ∂iid κ k, L (y i) ≠ ∞ := fun i ↦ by
    have mp := measurePreserving_eval (fun _ : Fin k ↦ κ) i
    exact mp.quasiMeasurePreserving.ae (p := fun x ↦ L x ≠ ∞) hfin
  filter_upwards [ae_all_iff.2 h] with y hy
  exact ENNReal.sum_ne_top.2 fun i _ ↦ hy i

/-- The core identity: the mark of a D-parent, weighted by `λ / ∑ L`, has the law of the mark
of a U-parent restricted to `∑ L ≠ 0`. -/
theorem nishimori_core (κU κD : Measure E) [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    {L : E → ℝ≥0∞} (hL : Measurable L) (hfin : ∀ᵐ x ∂κD, L x ≠ ∞)
    (hc : κU.restrict {x | L x ≠ ∞} = κD.withDensity L) {lam : ℝ} (hlam : 0 ≤ lam)
    (F : ∀ k, (Fin k → E) → ℝ≥0∞) (hF : ∀ k, Measurable (F k))
    (hs : ∀ k (σ : Equiv.Perm (Fin k)) y, F k (y ∘ σ) = F k y) :
    ∑' k, poWe lam k * ∫⁻ z, ∫⁻ y, F (k + 1) (Fin.cons z y)
        * (ENNReal.ofReal lam / (L z + ∑ i, L (y i))) ∂iid κD k ∂κU
      = ∑' k, poWe lam k * ∫⁻ y, F k y * (if ∑ i, L (y i) = 0 then 0 else 1) ∂iid κD k := by
  set G : ∀ k, (Fin k → E) → ℝ≥0∞ := fun k y ↦ F k y * (ENNReal.ofReal lam / ∑ i, L (y i))
  have hsum : ∀ k, Measurable fun y : Fin k → E ↦ ∑ i, L (y i) := fun k ↦
    Finset.measurable_sum _ fun i _ ↦ hL.comp (measurable_pi_apply i)
  have hG : ∀ k, Measurable (G k) := fun k ↦ (hF k).mul (measurable_const.div (hsum k))
  have hGs : ∀ k (σ : Equiv.Perm (Fin k)) y, G k (y ∘ σ) = G k y := fun k σ y ↦ by
    simp only [G, hs, Function.comp_apply]
    rw [Equiv.sum_comp σ fun i ↦ L (y i)]
  have key : ∀ k, ∫⁻ z, ∫⁻ y, F (k + 1) (Fin.cons z y)
        * (ENNReal.ofReal lam / (L z + ∑ i, L (y i))) ∂iid κD k ∂κU
      = ENNReal.ofReal lam * ((k : ℝ≥0∞) + 1)⁻¹
        * ∫⁻ y, F (k + 1) y * (if ∑ i, L (y i) = 0 then 0 else 1) ∂iid κD (k + 1) := fun k ↦ by
    have e1 : ∀ z (y : Fin k → E), F (k + 1) (Fin.cons z y)
        * (ENNReal.ofReal lam / (L z + ∑ i, L (y i))) = G (k + 1) (Fin.cons z y) := fun z y ↦ by
      simp [G, Fin.sum_univ_succ]
    simp_rw [e1]
    set Φ : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, G (k + 1) (Fin.cons z y) ∂iid κD k
    have hcons : Measurable fun p : E × (Fin k → E) ↦ (Fin.cons p.1 p.2 : Fin (k + 1) → E) :=
      measurable_pi_iff.2 (Fin.cases (by simpa using measurable_fst)
        fun i ↦ by simpa using measurable_snd.eval)
    have hΦ : Measurable Φ := ((hG (k + 1)).comp hcons).lintegral_prod_right'
    have hΦ0 : ∀ z, L z = ∞ → Φ z = 0 := fun z hz ↦ by
      simp [Φ, G, Fin.sum_univ_succ, hz]
    have hset : MeasurableSet {x | L x ≠ ∞} := (hL (measurableSet_singleton ∞)).compl
    have e2 : ∫⁻ z, Φ z ∂κU = ∫⁻ z, L z * Φ z ∂κD := by
      have h := lintegral_withDensity_eq_lintegral_mul κD hL hΦ
      simp only [Pi.mul_apply] at h
      rw [← h, ← hc, ← lintegral_indicator hset]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : L z = ∞
      · simp [hz, hΦ0 z hz]
      · simp [Set.indicator, hz]
    have e3 : ∫⁻ z, L z * Φ z ∂κD = ∫⁻ y, L (y 0) * G (k + 1) y ∂iid κD (k + 1) := by
      rw [lintegral_iid_succ κD (H := fun y ↦ L (y 0) * G (k + 1) y)
        ((hL.comp (measurable_pi_apply 0)).mul (hG (k + 1)))]
      refine lintegral_congr fun z ↦ ?_
      simp only [Fin.cons_zero, Φ]
      exact (lintegral_const_mul _ (show Measurable fun y : Fin k → E ↦
        G (k + 1) (Fin.cons z y) from (hG (k + 1)).comp (hcons.comp measurable_prodMk_left))).symm
    have hk : ((k : ℝ≥0∞) + 1) ≠ 0 := by simp
    have hk' : ((k : ℝ≥0∞) + 1) ≠ ∞ := by simp
    have e4 : ∫⁻ y, L (y 0) * G (k + 1) y ∂iid κD (k + 1)
        = ((k : ℝ≥0∞) + 1)⁻¹ * ∫⁻ y, (∑ i, L (y i)) * G (k + 1) y ∂iid κD (k + 1) := by
      rw [lintegral_iid_sum κD hL (hG (k + 1)) (hGs (k + 1)), ← mul_assoc,
        ENNReal.inv_mul_cancel hk hk', one_mul]
    have hite : Measurable fun y : Fin (k + 1) → E ↦
        F (k + 1) y * (if ∑ i, L (y i) = 0 then 0 else 1 : ℝ≥0∞) :=
      (hF _).mul (Measurable.ite ((hsum _) (measurableSet_singleton 0)) measurable_const
        measurable_const)
    have e5 : ∫⁻ y, (∑ i, L (y i)) * G (k + 1) y ∂iid κD (k + 1)
        = ENNReal.ofReal lam
          * ∫⁻ y, F (k + 1) y * (if ∑ i, L (y i) = 0 then 0 else 1) ∂iid κD (k + 1) := by
      rw [← lintegral_const_mul _ hite]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iid_sum_ne_top κD hfin (k + 1)] with y hy
      simp only [G]
      by_cases h0 : ∑ i, L (y i) = 0
      · simp [h0]
      · rw [if_neg h0, mul_one, mul_left_comm, ENNReal.mul_div_cancel h0 hy, mul_comm]
    rw [e2, e3, e4, e5]
    ring
  simp_rw [key]
  rw [tsum_eq_zero_add' (f := fun k ↦ poWe lam k
    * ∫⁻ y, F k y * (if ∑ i, L (y i) = 0 then 0 else 1) ∂iid κD k) ENNReal.summable]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, if_true, mul_zero, lintegral_zero, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [← mul_assoc, ← mul_assoc, mul_assoc (poWe lam k), poWe_succ hlam]

end LatinAsymptotics
