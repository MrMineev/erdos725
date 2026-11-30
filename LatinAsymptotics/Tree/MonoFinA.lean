import LatinAsymptotics.Tree.Planted
import LatinAsymptotics.Tree.Bethe

/-!
# The scoring inequality integrated over the planted family

Marks are pairs `(a, b)` of likelihood ratios at two rates.  `T1 … T4` are the four terms of the
scoring inequality, written for the family with partner at index `0`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

section T
variable {k : ℕ}

noncomputable def T1 (m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) (Z : ℝ≥0∞) : ℝ≥0∞ :=
  elog ((∑ l ∈ univ.erase 0, (m l).2 + Z) / (m 0).2)

noncomputable def T2 (m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ univ.erase 0, elog ((m i).1 / ∑ l ∈ univ.erase i, (m l).1)

noncomputable def T3 (m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ :=
  elog ((∑ l ∈ univ.erase 0, (m l).1) / (m 0).1)

noncomputable def T4 (m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) (Z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i ∈ univ.erase 0, elog ((m i).2 / (∑ l ∈ univ.erase i, (m l).2 + Z))
    + elog (Z / ∑ l, (m l).2)

variable (m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) (Z : ℝ≥0∞) (j : Fin (k + 1))

theorem T1_swap : T1 (m ∘ Equiv.swap 0 j) Z
    = elog ((∑ l ∈ univ.erase j, (m l).2 + Z) / (m j).2) := by
  simp only [T1, Function.comp_apply, Equiv.swap_apply_left]
  rw [sum_erase_perm (Equiv.swap 0 j) (fun l ↦ (m l).2) 0, Equiv.swap_apply_left]

theorem T3_swap : T3 (m ∘ Equiv.swap 0 j)
    = elog ((∑ l ∈ univ.erase j, (m l).1) / (m j).1) := by
  simp only [T3, Function.comp_apply, Equiv.swap_apply_left]
  rw [sum_erase_perm (Equiv.swap 0 j) (fun l ↦ (m l).1) 0, Equiv.swap_apply_left]

theorem T2_swap : T2 (m ∘ Equiv.swap 0 j)
    = ∑ i ∈ univ.erase j, elog ((m i).1 / ∑ l ∈ univ.erase i, (m l).1) := by
  simp only [T2, Function.comp_apply]
  simp_rw [sum_erase_perm (Equiv.swap 0 j) (fun l ↦ (m l).1)]
  rw [sum_erase_perm (Equiv.swap 0 j)
    (fun i ↦ elog ((m i).1 / ∑ l ∈ univ.erase i, (m l).1)) 0, Equiv.swap_apply_left]

theorem T4_swap : T4 (m ∘ Equiv.swap 0 j) Z
    = ∑ i ∈ univ.erase j, elog ((m i).2 / (∑ l ∈ univ.erase i, (m l).2 + Z))
      + elog (Z / ∑ l, (m l).2) := by
  simp only [T4, Function.comp_apply]
  simp_rw [sum_erase_perm (Equiv.swap 0 j) (fun l ↦ (m l).2)]
  rw [sum_erase_perm (Equiv.swap 0 j)
    (fun i ↦ elog ((m i).2 / (∑ l ∈ univ.erase i, (m l).2 + Z))) 0, Equiv.swap_apply_left,
    Equiv.sum_comp (Equiv.swap 0 j) fun l ↦ (m l).2]

theorem score_T {m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞} {Z : ℝ≥0∞} (h0 : (m 0).2 ≠ 0)
    (ha : ∀ i, i ≠ 0 → (m i).1 ≠ ∞) (hb : ∀ i, i ≠ 0 → (m i).2 ≠ ∞) (hZ : Z ≠ ∞) :
    ∑ j, wt (fun i ↦ (m i).1) 0 j
        * (T3 (m ∘ Equiv.swap 0 j) + T4 (m ∘ Equiv.swap 0 j) Z)
      ≤ ∑ j, wt (fun i ↦ (m i).1) 0 j
        * (T1 (m ∘ Equiv.swap 0 j) Z + T2 (m ∘ Equiv.swap 0 j)) := by
  simp only [T1_swap, T2_swap, T3_swap, T4_swap, mul_add (wt _ _ _) (elog _), sum_add_distrib]
  exact scoreP (a := fun i ↦ (m i).1) (b := fun i ↦ (m i).2) 0 h0 ha hb hZ

theorem meas_sumP (s : Finset (Fin (k + 1))) {f : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : (Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ ∑ l ∈ s, f (p.1 l) :=
  Finset.measurable_sum s fun l _ ↦ hf.comp ((measurable_pi_apply l).comp measurable_fst)

theorem meas_evP (i : Fin (k + 1)) {f : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : (Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ f (p.1 i) :=
  hf.comp ((measurable_pi_apply i).comp measurable_fst)

theorem measurable_T1 :
    Measurable fun p : (Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ T1 p.1 p.2 :=
  measurable_elog.comp
    (((meas_sumP _ measurable_snd).add measurable_snd).div (meas_evP 0 measurable_snd))

theorem measurable_T2 :
    Measurable fun p : (Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ T2 p.1 :=
  Finset.measurable_sum _ fun i _ ↦ measurable_elog.comp
    ((meas_evP i measurable_fst).div (meas_sumP _ measurable_fst))

theorem measurable_T3 :
    Measurable fun p : (Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ T3 p.1 :=
  measurable_elog.comp ((meas_sumP _ measurable_fst).div (meas_evP 0 measurable_fst))

theorem measurable_T4 :
    Measurable fun p : (Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ T4 p.1 p.2 :=
  (Finset.measurable_sum _ fun i _ ↦ measurable_elog.comp
    ((meas_evP i measurable_snd).div ((meas_sumP _ measurable_snd).add measurable_snd))).add
    (measurable_elog.comp (measurable_snd.div (meas_sumP _ measurable_snd)))

end T

theorem ae_iid_all {E : Type*} [MeasurableSpace E] (κ : Measure E) [IsProbabilityMeasure κ]
    {P : E → Prop} (h : ∀ᵐ x ∂κ, P x) (k : ℕ) : ∀ᵐ y ∂iid κ k, ∀ i, P (y i) :=
  ae_all_iff.2 fun i ↦
    (measurePreserving_eval (fun _ : Fin k ↦ κ) i).quasiMeasurePreserving.ae h

/-- The scoring inequality integrated over the planted family. -/
theorem score_int {κU κD : Measure (ℝ≥0∞ × ℝ≥0∞)} [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] (hc : Consistent κU κD Prod.fst) (hU : ∀ᵐ z ∂κU, z.2 ≠ 0)
    (hD : ∀ᵐ x ∂κD, x.2 ≠ ∞) {ζ : Measure ℝ≥0∞} (hζ : ∀ᵐ Z ∂ζ, Z ≠ ∞) (k : ℕ) :
    ∫⁻ Z, ∫⁻ z, ∫⁻ y, (T3 (Fin.cons z y) + T4 (Fin.cons z y) Z) ∂iid κD k ∂κU ∂ζ
      ≤ ∫⁻ Z, ∫⁻ z, ∫⁻ y, (T1 (Fin.cons z y) Z + T2 (Fin.cons z y)) ∂iid κD k ∂κU ∂ζ := by
  refine lintegral_mono_ae ?_
  filter_upwards [hζ] with Z hZ
  have hr : ∀ {f : (Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ → ℝ≥0∞}, Measurable f →
      Measurable fun m ↦ f (m, Z) := fun hf ↦ hf.comp measurable_prodMk_right
  have m34 : Measurable fun m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞ ↦ T3 m + T4 m Z :=
    (hr measurable_T3).add (hr measurable_T4)
  have m12 : Measurable fun m : Fin (k + 1) → ℝ≥0∞ × ℝ≥0∞ ↦ T1 m Z + T2 m :=
    (hr measurable_T1).add (hr measurable_T2)
  rw [← bayes_k hc measurable_fst m34, ← bayes_k hc measurable_fst m12]
  refine lintegral_mono_ae ?_
  filter_upwards [hU] with z hz
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iid_all κD hc.fin k, ae_iid_all κD hD k] with y hy1 hy2
  refine score_T (m := Fin.cons z y) (by simpa using hz) (fun i hi ↦ ?_) (fun i hi ↦ ?_) hZ
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi
    simpa using hy1 i'
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi
    simpa using hy2 i'

end LatinAsymptotics
