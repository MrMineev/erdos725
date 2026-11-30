import LatinAsymptotics.Tree.Laws
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Measurability in the rate

The laws `nuU lam j`, `nuD lam j` depend measurably on `lam` (they are kernels). The rate is
written `|a|`, so that all the measures are probability measures.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LatinAsymptotics

universe u

theorem measurable_lintegral_param {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    (κ : α → Measure E) (hκ : Measurable κ) [∀ a, IsProbabilityMeasure (κ a)]
    {F : α × E → ℝ≥0∞} (hF : Measurable F) : Measurable fun a ↦ ∫⁻ x, F (a, x) ∂κ a := by
  let K : Kernel α E := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨fun a ↦ inferInstanceAs (IsProbabilityMeasure (κ a))⟩
  exact Measurable.lintegral_kernel_prod_right' (κ := K) hF

theorem measurable_lintegral_iid {E : Type u} [MeasurableSpace E] : ∀ (k : ℕ) {α : Type u}
    [MeasurableSpace α] (κ : α → Measure E) (_ : Measurable κ) [∀ a, IsProbabilityMeasure (κ a)]
    {F : α × (Fin k → E) → ℝ≥0∞} (_ : Measurable F),
    Measurable fun a ↦ ∫⁻ y, F (a, y) ∂iid (κ a) k
  | 0, α, _, κ, hκ, _, F, hF => by
    have e : ∀ a, ∫⁻ y, F (a, y) ∂iid (κ a) 0 = F (a, fun i ↦ i.elim0) := by
      intro a
      unfold iid
      rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ κ a) (x := fun i ↦ i.elim0)]
      exact lintegral_dirac' _ (hF.comp measurable_prodMk_left)
    simp_rw [e]
    exact hF.comp (measurable_id.prodMk measurable_const)
  | k + 1, α, _, κ, hκ, _, F, hF => by
    have e : ∀ a, ∫⁻ y, F (a, y) ∂iid (κ a) (k + 1)
        = ∫⁻ z, ∫⁻ y, F (a, Fin.cons z y) ∂iid (κ a) k ∂κ a := fun a ↦
      lintegral_iid_succ (κ a) (H := fun y ↦ F (a, y)) (hF.comp measurable_prodMk_left)
    simp_rw [e]
    have hF' : Measurable fun q : (α × E) × (Fin k → E) ↦ F (q.1.1, Fin.cons q.1.2 q.2) :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_finCons k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have ih := measurable_lintegral_iid k (fun p : α × E ↦ κ p.1) (hκ.comp measurable_fst) hF'
    exact measurable_lintegral_param κ hκ ih

theorem measurable_poWe (k : ℕ) : Measurable fun a : ℝ ↦ poWe |a| k := by
  unfold poWe poW
  exact ENNReal.measurable_ofReal.comp (by fun_prop)

theorem measurable_ellMap_param (k : ℕ) :
    Measurable fun p : ℝ × (Fin k → ℝ≥0∞) ↦ ellMap |p.1| k p.2 := by
  unfold ellMap
  have h1 : Measurable fun p : ℝ × (Fin k → ℝ≥0∞) ↦ ENNReal.ofReal |p.1| :=
    ENNReal.measurable_ofReal.comp (measurable_fst.abs)
  have h2 : Measurable fun p : ℝ × (Fin k → ℝ≥0∞) ↦ ∑ i, p.2 i :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
  exact h1.div h2

/-- The laws of the likelihood ratios are measurable in the rate. -/
theorem measurable_nu : ∀ j : ℕ,
    Measurable (fun a : ℝ ↦ nuU |a| j) ∧ Measurable (fun a : ℝ ↦ nuD |a| j)
  | 0 => ⟨measurable_const, measurable_const⟩
  | j + 1 => by
    obtain ⟨mU, mD⟩ := measurable_nu j
    have : ∀ a : ℝ, IsProbabilityMeasure (nuU |a| j) := fun a ↦ (nu_prob (abs_nonneg a) j).1
    have : ∀ a : ℝ, IsProbabilityMeasure (nuD |a| j) := fun a ↦ (nu_prob (abs_nonneg a) j).2
    constructor
    · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hf : Measurable (s.indicator (1 : ℝ≥0∞ → ℝ≥0∞)) := measurable_one.indicator hs
      have e : ∀ a : ℝ, nuU |a| (j + 1) s = ∑' k, poWe |a| k *
          ∫⁻ y, s.indicator 1 (ellMap |a| k y) ∂iid (nuD |a| j) k := fun a ↦ by
        rw [← lintegral_indicator_one hs, nuU_succ,
          lintegral_parentU _ _ (measurable_ellMap _) hf]
      simp_rw [e]
      refine Measurable.tsum fun k ↦ (measurable_poWe k).mul ?_
      exact measurable_lintegral_iid k (fun a : ℝ ↦ nuD |a| j) mD
        (F := fun p ↦ s.indicator 1 (ellMap |p.1| k p.2)) (hf.comp (measurable_ellMap_param k))
    · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have hf : Measurable (s.indicator (1 : ℝ≥0∞ → ℝ≥0∞)) := measurable_one.indicator hs
      have e : ∀ a : ℝ, nuD |a| (j + 1) s = ∑' k, poWe |a| k *
          ∫⁻ z, ∫⁻ y, s.indicator 1 (ellMap |a| (k + 1) (Fin.cons z y))
            ∂iid (nuD |a| j) k ∂nuU |a| j := fun a ↦ by
        rw [← lintegral_indicator_one hs, nuD_succ,
          lintegral_parentD _ _ _ (measurable_ellMap _) hf]
      simp_rw [e]
      refine Measurable.tsum fun k ↦ (measurable_poWe k).mul ?_
      have hF : Measurable fun q : (ℝ × ℝ≥0∞) × (Fin k → ℝ≥0∞) ↦
          s.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (ellMap |q.1.1| (k + 1) (Fin.cons q.1.2 q.2)) :=
        hf.comp ((measurable_ellMap_param (k + 1)).comp
          ((measurable_fst.comp measurable_fst).prodMk ((measurable_finCons k).comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
      have h1 := measurable_lintegral_iid k (fun p : ℝ × ℝ≥0∞ ↦ nuD |p.1| j)
        (mD.comp measurable_fst) hF
      exact measurable_lintegral_param (fun a : ℝ ↦ nuU |a| j) mU h1

/-- Integrals against the laws are measurable in the rate. -/
theorem measurable_lintegral_nuU (j : ℕ) {F : ℝ × ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : ℝ ↦ ∫⁻ x, F (a, x) ∂nuU |a| j := by
  have : ∀ a : ℝ, IsProbabilityMeasure (nuU |a| j) := fun a ↦ (nu_prob (abs_nonneg a) j).1
  exact measurable_lintegral_param _ (measurable_nu j).1 hF

theorem measurable_lintegral_nuD (j : ℕ) {F : ℝ × ℝ≥0∞ → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun a : ℝ ↦ ∫⁻ x, F (a, x) ∂nuD |a| j := by
  have : ∀ a : ℝ, IsProbabilityMeasure (nuD |a| j) := fun a ↦ (nu_prob (abs_nonneg a) j).2
  exact measurable_lintegral_param _ (measurable_nu j).2 hF

end LatinAsymptotics
