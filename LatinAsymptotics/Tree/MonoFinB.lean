import LatinAsymptotics.Tree.MonoFinA

/-!
# Summing the planted-family inequality over the Poisson number of children
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

section generic
variable {E : Type*} [MeasurableSpace E]

/-- Poisson sum of a function of the partner and the sum over the children. -/
theorem tsum_planted_sum (κU κD : Measure E) [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    (lam : ℝ) {s : E → ℝ≥0∞} (hs : Measurable s) {F : E → ℝ≥0∞ → ℝ≥0∞}
    (hF : Measurable fun p : E × ℝ≥0∞ ↦ F p.1 p.2) :
    ∑' k, poWe lam k * ∫⁻ z, ∫⁻ y, F z (∑ i, s (y i)) ∂iid κD k ∂κU
      = ∫⁻ z, ∫⁻ t, F z t ∂csum lam (κD.map s) ∂κU := by
  have : IsProbabilityMeasure (κD.map s) := Measure.isProbabilityMeasure_map hs.aemeasurable
  have hFz : ∀ z, Measurable (F z) := fun z ↦ hF.comp measurable_prodMk_left
  have e : ∀ k z, ∫⁻ y, F z (∑ i, s (y i)) ∂iid κD k = sumI (κD.map s) k (F z) := fun k z ↦
    (sumI_map κD hs k (hFz z)).symm
  simp_rw [e, lintegral_csum lam _ (hFz _)]
  rw [lintegral_tsum fun k ↦ ((measurable_sumI _ k hF).const_mul _).aemeasurable]
  exact tsum_congr fun k ↦ (lintegral_const_mul _ (measurable_sumI _ k hF)).symm

/-- Poisson sum of a sum over single children. -/
theorem tsum_planted_ind (κU κD : Measure E) [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    {lam : ℝ} (h : 0 ≤ lam) {s : E → ℝ≥0∞} (hs : Measurable s) {ψ : E → E → ℝ≥0∞ → ℝ≥0∞}
    (hψ : Measurable fun q : E × E × ℝ≥0∞ ↦ ψ q.1 q.2.1 q.2.2) :
    ∑' k, poWe lam k * ∫⁻ z, ∫⁻ y, ∑ i : Fin k, ψ z (y i) (∑ l ∈ univ.erase i, s (y l))
        ∂iid κD k ∂κU
      = ENNReal.ofReal lam * ∫⁻ z, ∫⁻ m, ∫⁻ t, ψ z m t ∂csum lam (κD.map s) ∂κD ∂κU := by
  have : IsProbabilityMeasure (κD.map s) := Measure.isProbabilityMeasure_map hs.aemeasurable
  have := csum_prob h (κD.map s)
  have hA : ∀ k : ℕ, Measurable fun z ↦ ∫⁻ y, ∑ i : Fin k,
      ψ z (y i) (∑ l ∈ univ.erase i, s (y l)) ∂iid κD k := fun k ↦ by
    have hsum : ∀ i : Fin k, Measurable fun p : E × (Fin k → E) ↦
        ∑ l ∈ univ.erase i, s (p.2 l) := fun i ↦
      Finset.measurable_sum (univ.erase i) fun l _ ↦
        hs.comp ((measurable_pi_apply l).comp measurable_snd)
    have hterm : ∀ i : Fin k, Measurable fun p : E × (Fin k → E) ↦
        ψ p.1 (p.2 i) (∑ l ∈ univ.erase i, s (p.2 l)) := fun i ↦
      hψ.comp (measurable_fst.prodMk
        (((measurable_pi_apply i).comp measurable_snd).prodMk (hsum i)))
    exact Measurable.lintegral_prod_right' (f := fun p : E × (Fin k → E) ↦
      ∑ i : Fin k, ψ p.1 (p.2 i) (∑ l ∈ univ.erase i, s (p.2 l)))
      (Finset.measurable_sum _ fun i _ ↦ hterm i)
  have h1 : Measurable fun p : (E × E) × ℝ≥0∞ ↦ ψ p.1.1 p.1.2 p.2 :=
    hψ.comp (by fun_prop : Measurable fun p : (E × E) × ℝ≥0∞ ↦ (p.1.1, p.1.2, p.2))
  have h2 : Measurable fun p : E × E ↦ ∫⁻ t, ψ p.1 p.2 t ∂csum lam (κD.map s) :=
    h1.lintegral_prod_right'
  have h3 : Measurable fun z : E ↦ ∫⁻ m, ∫⁻ t, ψ z m t ∂csum lam (κD.map s) ∂κD :=
    h2.lintegral_prod_right'
  simp_rw [← lintegral_const_mul _ (hA _)]
  rw [← lintegral_tsum fun k ↦ ((hA k).const_mul _).aemeasurable, ← lintegral_const_mul _ h3]
  refine lintegral_congr fun z ↦ ?_
  exact mecke_ind h κD hs (ψ := ψ z) (hψ.comp measurable_prodMk_left)

/-- Move the integral over the extra mass inside. -/
theorem lintegral_Z_in (κU κD : Measure E) [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    (ζ : Measure ℝ≥0∞) [SFinite ζ] {k : ℕ} {H : (Fin (k + 1) → E) × ℝ≥0∞ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ Z, ∫⁻ z, ∫⁻ y, H (Fin.cons z y, Z) ∂iid κD k ∂κU ∂ζ
      = ∫⁻ z, ∫⁻ y, ∫⁻ Z, H (Fin.cons z y, Z) ∂ζ ∂iid κD k ∂κU := by
  have hj : Measurable fun q : (ℝ≥0∞ × E) × (Fin k → E) ↦ H (Fin.cons q.1.2 q.2, q.1.1) :=
    hH.comp (((measurable_cons' k).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_fst.comp measurable_fst))
  rw [lintegral_lintegral_swap hj.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_lintegral_swap]
  exact (hH.comp (((measurable_cons' k).comp
    (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)).aemeasurable

theorem lintegral2_add {E₂ : Type*} [MeasurableSpace E₂] (μ : Measure E) (ν : Measure E₂)
    [SFinite ν] {g₁ : E × E₂ → ℝ≥0∞} (h₁ : Measurable g₁) (g₂ : E × E₂ → ℝ≥0∞) :
    ∫⁻ z, ∫⁻ y, (g₁ (z, y) + g₂ (z, y)) ∂ν ∂μ
      = ∫⁻ z, ∫⁻ y, g₁ (z, y) ∂ν ∂μ + ∫⁻ z, ∫⁻ y, g₂ (z, y) ∂ν ∂μ := by
  have e : ∀ z, ∫⁻ y, (g₁ (z, y) + g₂ (z, y)) ∂ν = ∫⁻ y, g₁ (z, y) ∂ν + ∫⁻ y, g₂ (z, y) ∂ν :=
    fun z ↦ lintegral_add_left (h₁.comp measurable_prodMk_left) _
  simp_rw [e]
  exact lintegral_add_left h₁.lintegral_prod_right' _

theorem sum_erase_zero_succ {M : Type*} [AddCommMonoid M] {k : ℕ} (g : Fin (k + 1) → M) :
    ∑ i ∈ univ.erase 0, g i = ∑ i : Fin k, g i.succ := by
  rw [erase_zero_eq, sum_map]
  rfl

omit [MeasurableSpace E] in
theorem sum_erase_succ_cons {M : Type*} [AddCommMonoid M] {k : ℕ} (f : E → M) (z : E)
    (y : Fin k → E) (i : Fin k) :
    ∑ l ∈ univ.erase i.succ, f ((Fin.cons z y : Fin (k + 1) → E) l)
      = f z + ∑ l ∈ univ.erase i, f (y l) := by
  have e : (univ : Finset (Fin (k + 1))).erase i.succ
      = insert 0 ((univ.erase i).map (Fin.succEmb k)) := by
    ext l
    refine Fin.cases ?_ (fun l' ↦ ?_) l
    · simp [Fin.succ_ne_zero, eq_comm]
    · simp [Fin.succ_ne_zero]
  rw [e, sum_insert (by simp [Fin.succ_ne_zero]), sum_map]
  simp

end generic

attribute [fun_prop] measurable_elog

section cons
variable {k : ℕ} (z : ℝ≥0∞ × ℝ≥0∞) (y : Fin k → ℝ≥0∞ × ℝ≥0∞) (Z : ℝ≥0∞)

theorem T1_cons : T1 (Fin.cons z y) Z = elog ((∑ i, (y i).2 + Z) / z.2) := by
  rw [T1, sum_erase_zero_cons (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.2) z y, Fin.cons_zero]

theorem T3_cons : T3 (Fin.cons z y) = elog ((∑ i, (y i).1) / z.1) := by
  rw [T3, sum_erase_zero_cons (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1) z y, Fin.cons_zero]

theorem T2_cons : T2 (Fin.cons z y)
    = ∑ i, elog ((y i).1 / (z.1 + ∑ l ∈ univ.erase i, (y l).1)) := by
  rw [T2, sum_erase_zero_succ]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_erase_succ_cons (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1) z y i, Fin.cons_succ]

theorem T4_cons : T4 (Fin.cons z y) Z
    = ∑ i, elog ((y i).2 / (z.2 + ∑ l ∈ univ.erase i, (y l).2 + Z))
      + elog (Z / (z.2 + ∑ i, (y i).2)) := by
  rw [T4, sum_erase_zero_succ]
  congr 1
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_erase_succ_cons (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.2) z y i, Fin.cons_succ]
  · rw [Fin.sum_univ_succ]
    simp

end cons

set_option maxHeartbeats 1600000 in
/-- The planted-family inequality, summed over the Poisson number of kept children. -/
theorem score_sum {κU κD : Measure (ℝ≥0∞ × ℝ≥0∞)} [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] (hc : Consistent κU κD Prod.fst) (hU : ∀ᵐ z ∂κU, z.2 ≠ 0)
    (hD : ∀ᵐ x ∂κD, x.2 ≠ ∞) {ζ : Measure ℝ≥0∞} [IsProbabilityMeasure ζ]
    (hζ : ∀ᵐ Z ∂ζ, Z ≠ ∞) {lam : ℝ} (h : 0 ≤ lam) :
    ∫⁻ z, ∫⁻ t, elog (t / z.1) ∂csum lam (κD.map Prod.fst) ∂κU
        + (ENNReal.ofReal lam * ∫⁻ z, ∫⁻ m, ∫⁻ t, ∫⁻ Z, elog (m.2 / (z.2 + t + Z)) ∂ζ
            ∂csum lam (κD.map Prod.snd) ∂κD ∂κU
          + ∫⁻ z, ∫⁻ t, ∫⁻ Z, elog (Z / (z.2 + t)) ∂ζ ∂csum lam (κD.map Prod.snd) ∂κU)
      ≤ ∫⁻ z, ∫⁻ t, ∫⁻ Z, elog ((t + Z) / z.2) ∂ζ ∂csum lam (κD.map Prod.snd) ∂κU
        + ENNReal.ofReal lam * ∫⁻ z, ∫⁻ m, ∫⁻ t, elog (m.1 / (z.1 + t))
            ∂csum lam (κD.map Prod.fst) ∂κD ∂κU := by
  set F1 : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun z t ↦ ∫⁻ Z, elog ((t + Z) / z.2) ∂ζ with hF1
  set F3 : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun z t ↦ elog (t / z.1) with hF3
  set F4 : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun z t ↦ ∫⁻ Z, elog (Z / (z.2 + t)) ∂ζ with hF4
  set ψ2 : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun z m t ↦ elog (m.1 / (z.1 + t))
    with hψ2
  set ψ4 : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ := fun z m t ↦
    ∫⁻ Z, elog (m.2 / (z.2 + t + Z)) ∂ζ with hψ4
  have mF1 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ F1 p.1 p.2 :=
    Measurable.lintegral_prod_right' (f := fun q : ((ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞) × ℝ≥0∞ ↦
      elog ((q.1.2 + q.2) / q.1.1.2)) (by fun_prop)
  have mF3 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ F3 p.1 p.2 := by fun_prop
  have mF4 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ F4 p.1 p.2 :=
    Measurable.lintegral_prod_right' (f := fun q : ((ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞) × ℝ≥0∞ ↦
      elog (q.2 / (q.1.1.2 + q.1.2))) (by fun_prop)
  have mψ2 : Measurable fun q : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ ψ2 q.1 q.2.1 q.2.2 := by
    fun_prop
  have mψ4 : Measurable fun q : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ ψ4 q.1 q.2.1 q.2.2 :=
    Measurable.lintegral_prod_right'
      (f := fun q : ((ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞) × ℝ≥0∞ ↦
        elog (q.1.2.1.2 / (q.1.1.2 + q.1.2.2 + q.2))) (by fun_prop)
  have E1 := tsum_planted_sum κU κD lam measurable_snd mF1
  have E3 := tsum_planted_sum κU κD lam measurable_fst mF3
  have E4 := tsum_planted_sum κU κD lam measurable_snd mF4
  have E2 := tsum_planted_ind κU κD h measurable_fst mψ2
  have E5 := tsum_planted_ind κU κD h measurable_snd mψ4
  have key : ∀ k : ℕ,
      ∫⁻ z, ∫⁻ y, F3 z (∑ i, (y i).1) ∂iid κD k ∂κU
        + (∫⁻ z, ∫⁻ y, ∑ i : Fin k, ψ4 z (y i) (∑ l ∈ univ.erase i, (y l).2) ∂iid κD k ∂κU
          + ∫⁻ z, ∫⁻ y, F4 z (∑ i, (y i).2) ∂iid κD k ∂κU)
      ≤ ∫⁻ z, ∫⁻ y, F1 z (∑ i, (y i).2) ∂iid κD k ∂κU
        + ∫⁻ z, ∫⁻ y, ∑ i : Fin k, ψ2 z (y i) (∑ l ∈ univ.erase i, (y l).1) ∂iid κD k ∂κU := by
    intro k
    have hs := score_int hc hU hD hζ k
    have a := lintegral_Z_in κU κD ζ (k := k) (H := fun p ↦ T3 p.1 + T4 p.1 p.2)
      (measurable_T3.add measurable_T4)
    have b := lintegral_Z_in κU κD ζ (k := k) (H := fun p ↦ T1 p.1 p.2 + T2 p.1)
      (measurable_T1.add measurable_T2)
    have hs' := a.symm.le.trans (hs.trans b.le)
    have hsumf : ∀ (t : Finset (Fin k)) (f : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞), Measurable f →
        Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × (Fin k → ℝ≥0∞ × ℝ≥0∞) ↦ ∑ l ∈ t, f (p.2 l) :=
      fun t f hf ↦ Finset.measurable_sum t fun l _ ↦
        hf.comp ((measurable_pi_apply l).comp measurable_snd)
    have g3 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × (Fin k → ℝ≥0∞ × ℝ≥0∞) ↦
        F3 p.1 (∑ i, (p.2 i).1) :=
      mF3.comp (measurable_fst.prodMk (hsumf univ Prod.fst measurable_fst))
    have g1 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × (Fin k → ℝ≥0∞ × ℝ≥0∞) ↦
        F1 p.1 (∑ i, (p.2 i).2) :=
      mF1.comp (measurable_fst.prodMk (hsumf univ Prod.snd measurable_snd))
    have g4 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × (Fin k → ℝ≥0∞ × ℝ≥0∞) ↦
        ∑ i : Fin k, ψ4 p.1 (p.2 i) (∑ l ∈ univ.erase i, (p.2 l).2) :=
      Finset.measurable_sum _ fun i _ ↦ mψ4.comp (measurable_fst.prodMk
        (((measurable_pi_apply i).comp measurable_snd).prodMk
          (hsumf (univ.erase i) Prod.snd measurable_snd)))
    have eL : ∀ z (y : Fin k → ℝ≥0∞ × ℝ≥0∞),
        ∫⁻ Z, (T3 (Fin.cons z y) + T4 (Fin.cons z y) Z) ∂ζ
          = F3 z (∑ i, (y i).1) + (∑ i : Fin k, ψ4 z (y i) (∑ l ∈ univ.erase i, (y l).2)
            + F4 z (∑ i, (y i).2)) := fun z y ↦ by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, T3_cons]
      simp_rw [T4_cons]
      rw [lintegral_add_left (Finset.measurable_sum _ fun i _ ↦ by fun_prop),
        lintegral_finsetSum _ fun i _ ↦ by fun_prop]
    have eR : ∀ z (y : Fin k → ℝ≥0∞ × ℝ≥0∞),
        ∫⁻ Z, (T1 (Fin.cons z y) Z + T2 (Fin.cons z y)) ∂ζ
          = F1 z (∑ i, (y i).2) + ∑ i : Fin k, ψ2 z (y i) (∑ l ∈ univ.erase i, (y l).1) :=
      fun z y ↦ by
      simp_rw [T1_cons, T2_cons]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    simp only [eL, eR] at hs'
    have L := (lintegral2_add κU (iid κD k) g3 (fun p ↦
        ∑ i : Fin k, ψ4 p.1 (p.2 i) (∑ l ∈ univ.erase i, (p.2 l).2)
          + F4 p.1 (∑ i, (p.2 i).2))).trans
      (congrArg _ (lintegral2_add κU (iid κD k) g4 (fun p ↦ F4 p.1 (∑ i, (p.2 i).2))))
    have R := lintegral2_add κU (iid κD k) g1 (fun p ↦
        ∑ i : Fin k, ψ2 p.1 (p.2 i) (∑ l ∈ univ.erase i, (p.2 l).1))
    exact L.ge.trans (hs'.trans R.le)
  rw [← E1, ← E2, ← E3, ← E4, ← E5, ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  rw [← mul_add, ← mul_add, ← mul_add]
  exact mul_le_mul_right (key k) _

end LatinAsymptotics
