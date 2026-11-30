import LatinAsymptotics.Tree.ScoreP
import LatinAsymptotics.Tree.Mecke
import LatinAsymptotics.Tree.SumForm
import LatinAsymptotics.Tree.Consistent

/-!
# The Bayes identity for a planted family, and the Mecke formula for single children
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

variable {E : Type*} [MeasurableSpace E]

theorem erase_zero_eq (k : ℕ) :
    (univ : Finset (Fin (k + 1))).erase 0 = univ.map (Fin.succEmb k) := by
  ext i
  simp only [mem_erase, mem_univ, and_true, mem_map, Fin.coe_succEmb, true_and]
  exact ⟨fun h ↦ ⟨i.pred h, Fin.succ_pred i h⟩, fun ⟨j, hj⟩ ↦ hj ▸ Fin.succ_ne_zero j⟩

omit [MeasurableSpace E] in
theorem sum_erase_zero_cons {M : Type*} [AddCommMonoid M] {k : ℕ} (f : E → M) (z : E)
    (y : Fin k → E) :
    ∑ l ∈ (univ : Finset (Fin (k + 1))).erase 0, f ((Fin.cons z y : Fin (k + 1) → E) l) = ∑ l, f (y l) := by
  rw [erase_zero_eq, sum_map]
  simp

theorem sum_erase_perm {M : Type*} [AddCommMonoid M] {k : ℕ} (σ : Equiv.Perm (Fin k))
    (g : Fin k → M) (i : Fin k) :
    ∑ l ∈ univ.erase i, g (σ l) = ∑ l ∈ univ.erase (σ i), g l :=
  sum_equiv σ (by simp) (fun _ _ ↦ rfl)

/-- Mecke formula for a function of one child and the sum over the other children. -/
theorem mecke_ind {lam : ℝ} (h : 0 ≤ lam) (κ : Measure E) [IsProbabilityMeasure κ]
    {s : E → ℝ≥0∞} (hs : Measurable s) {ψ : E → ℝ≥0∞ → ℝ≥0∞}
    (hψ : Measurable fun p : E × ℝ≥0∞ ↦ ψ p.1 p.2) :
    ∑' k, poWe lam k * ∫⁻ y, ∑ i : Fin k, ψ (y i) (∑ l ∈ univ.erase i, s (y l)) ∂iid κ k
      = ENNReal.ofReal lam * ∫⁻ m, ∫⁻ t, ψ m t ∂csum lam (κ.map s) ∂κ := by
  have : IsProbabilityMeasure (κ.map s) := Measure.isProbabilityMeasure_map hs.aemeasurable
  have hψm : ∀ m, Measurable (ψ m) := fun m ↦ hψ.comp (measurable_const.prodMk measurable_id)
  have hT : ∀ (k : ℕ) (i : Fin k), Measurable fun y : Fin k → E ↦
      ψ (y i) (∑ l ∈ univ.erase i, s (y l)) := fun k i ↦ by
    have : Measurable fun y : Fin k → E ↦ ∑ l ∈ univ.erase i, s (y l) :=
      Finset.measurable_sum (univ.erase i) fun l _ ↦ hs.comp (measurable_pi_apply l)
    exact hψ.comp ((measurable_pi_apply i).prodMk this)
  have step : ∀ k : ℕ, ∫⁻ y, ∑ i : Fin (k + 1), ψ (y i) (∑ l ∈ univ.erase i, s (y l))
        ∂iid κ (k + 1)
      = ((k : ℝ≥0∞) + 1) * ∫⁻ m, sumI (κ.map s) k (ψ m) ∂κ := fun k ↦ by
    rw [lintegral_finsetSum _ fun i _ ↦ hT (k + 1) i]
    have e : ∀ i : Fin (k + 1), ∫⁻ y, ψ (y i) (∑ l ∈ univ.erase i, s (y l)) ∂iid κ (k + 1)
        = ∫⁻ m, sumI (κ.map s) k (ψ m) ∂κ := fun i ↦ by
      have h1 := lintegral_iid_perm κ (Equiv.swap 0 i)
        (fun y : Fin (k + 1) → E ↦ ψ (y 0) (∑ l ∈ univ.erase 0, s (y l)))
      have h2 : ∀ y : Fin (k + 1) → E,
          ψ ((y ∘ Equiv.swap 0 i) 0) (∑ l ∈ univ.erase 0, s ((y ∘ Equiv.swap 0 i) l))
            = ψ (y i) (∑ l ∈ univ.erase i, s (y l)) := fun y ↦ by
        simp only [Function.comp_apply, Equiv.swap_apply_left]
        rw [sum_erase_perm (Equiv.swap 0 i) (fun l ↦ s (y l)) 0, Equiv.swap_apply_left]
      simp_rw [h2] at h1
      rw [h1, lintegral_iid_succ κ (hT (k + 1) 0)]
      refine lintegral_congr fun m ↦ ?_
      rw [sumI_map κ hs k (hψm m)]
      refine lintegral_congr fun y ↦ ?_
      rw [Fin.cons_zero, sum_erase_zero_cons s m y]
    simp_rw [e]
    simp
  have hm : ∀ k, Measurable fun m ↦ sumI (κ.map s) k (ψ m) := fun k ↦
    measurable_sumI (κ.map s) k hψ
  simp_rw [lintegral_csum lam (κ.map s) (hψm _)]
  rw [lintegral_tsum fun k ↦ ((hm k).const_mul _).aemeasurable,
    tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  simp only [univ_eq_empty, sum_empty, lintegral_zero, mul_zero, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [step k, ← poWe_succ h k, lintegral_const_mul _ (hm k)]
  have hk : ((k : ℝ≥0∞) + 1)⁻¹ * ((k : ℝ≥0∞) + 1) = 1 :=
    ENNReal.inv_mul_cancel (by simp) (by simp)
  calc poWe lam k * (ENNReal.ofReal lam * ((k : ℝ≥0∞) + 1)⁻¹)
        * (((k : ℝ≥0∞) + 1) * ∫⁻ m, sumI (κ.map s) k (ψ m) ∂κ)
      = ENNReal.ofReal lam * (poWe lam k * ∫⁻ m, sumI (κ.map s) k (ψ m) ∂κ)
        * (((k : ℝ≥0∞) + 1)⁻¹ * ((k : ℝ≥0∞) + 1)) := by ring
    _ = _ := by rw [hk, mul_one]

theorem measurable_cons' (k : ℕ) :
    Measurable fun p : E × (Fin k → E) ↦ (Fin.cons p.1 p.2 : Fin (k + 1) → E) :=
  measurable_pi_iff.2 (Fin.cases (by simpa using measurable_fst)
    fun i ↦ by simpa using measurable_snd.eval)

/-- A U-partner with `k` D-children: split off the part where the partner has `L = ∞`. -/
theorem lintegral_planted {κU κD : Measure E} [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    {L : E → ℝ≥0∞} (hc : Consistent κU κD L) (hL : Measurable L) {k : ℕ}
    {H : (Fin (k + 1) → E) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, ∫⁻ y, H (Fin.cons z y) ∂iid κD k ∂κU
      = ∫⁻ z in {x | L x = ∞}, ∫⁻ y, H (Fin.cons z y) ∂iid κD k ∂κU
        + ∫⁻ m, L (m 0) * H m ∂iid κD (k + 1) := by
  set Φ : E → ℝ≥0∞ := fun z ↦ ∫⁻ y, H (Fin.cons z y) ∂iid κD k
  have hΦ : Measurable Φ := (hH.comp (measurable_cons' k)).lintegral_prod_right'
  have hset : MeasurableSet {x | L x = ∞} := hL (measurableSet_singleton ∞)
  have e0 : {x | L x = ∞}ᶜ = {x | L x ≠ ∞} := rfl
  rw [← lintegral_add_compl Φ hset, e0, hc.eq]
  congr 1
  have h := lintegral_withDensity_eq_lintegral_mul κD hL hΦ
  simp only [Pi.mul_apply] at h
  rw [h, lintegral_iid_succ κD (H := fun y ↦ L (y 0) * H y)
    ((hL.comp (measurable_pi_apply 0)).mul hH)]
  refine lintegral_congr fun z ↦ ?_
  simp only [Fin.cons_zero, Φ]
  exact (lintegral_const_mul _ (show Measurable fun y : Fin k → E ↦
    H (Fin.cons z y) from hH.comp ((measurable_cons' k).comp measurable_prodMk_left))).symm

/-- Bayes identity for the planted family: resampling the partner among the family according to
the posterior weights does not change the law of the family. -/
theorem bayes_k {κU κD : Measure E} [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    {L : E → ℝ≥0∞} (hc : Consistent κU κD L) (hL : Measurable L) {k : ℕ}
    {G : (Fin (k + 1) → E) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, ∫⁻ y, ∑ j, wt (fun i ↦ L ((Fin.cons z y : Fin (k + 1) → E) i)) 0 j
        * G ((Fin.cons z y : Fin (k + 1) → E) ∘ Equiv.swap 0 j) ∂iid κD k ∂κU
      = ∫⁻ z, ∫⁻ y, G (Fin.cons z y) ∂iid κD k ∂κU := by
  set S : (Fin (k + 1) → E) → ℝ≥0∞ := fun m ↦ ∑ i, L (m i) with hS
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ ↦ hL.comp (measurable_pi_apply i)
  have hGj : ∀ j : Fin (k + 1), Measurable fun m : Fin (k + 1) → E ↦ G (m ∘ Equiv.swap 0 j) :=
    fun j ↦ hG.comp (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _)
  have hwt : ∀ j : Fin (k + 1), Measurable fun m : Fin (k + 1) → E ↦ wt (fun i ↦ L (m i)) 0 j :=
    fun j ↦ by
    unfold wt
    refine Measurable.ite ?_ ((hL.comp (measurable_pi_apply j)).div hSm) measurable_const
    exact (measurableSet_lt measurable_const hSm).inter (measurableSet_lt hSm measurable_const)
  set Φ : (Fin (k + 1) → E) → ℝ≥0∞ := fun m ↦
    ∑ j, wt (fun i ↦ L (m i)) 0 j * G (m ∘ Equiv.swap 0 j) with hΦ
  have hΦm : Measurable Φ := Finset.measurable_sum _ fun j _ ↦ (hwt j).mul (hGj j)
  change ∫⁻ z, ∫⁻ y, Φ (Fin.cons z y) ∂iid κD k ∂κU = _
  rw [lintegral_planted hc hL hΦm, lintegral_planted hc hL hG]
  have hset : MeasurableSet {x | L x = ∞} := hL (measurableSet_singleton ∞)
  congr 1
  · refine setLIntegral_congr_fun hset fun z hz ↦ lintegral_congr fun y ↦ ?_
    have hz' : L z = ∞ := hz
    have hSt : ∑ i, L ((Fin.cons z y : Fin (k + 1) → E) i) = ∞ := by
      rw [Fin.sum_univ_succ]; simp [hz']
    have hw : ∀ j, wt (fun i ↦ L ((Fin.cons z y : Fin (k + 1) → E) i)) 0 j
        = if j = 0 then 1 else 0 := fun j ↦ by
      unfold wt; rw [if_neg (by rw [hSt]; simp)]
    simp only [hΦ, hw]
    simp [ite_mul]
  · set H : Fin (k + 1) → (Fin (k + 1) → E) → ℝ≥0∞ := fun j m ↦
      L (m 0) * L (m j) / S m * G (m ∘ Equiv.swap 0 j) with hH
    have hHm : ∀ j, Measurable (H j) := fun j ↦
      (((hL.comp (measurable_pi_apply 0)).mul (hL.comp (measurable_pi_apply j))).div hSm).mul
        (hGj j)
    have hfin := ae_iid_sum_ne_top κD hc.fin (k + 1)
    have hzero : ∀ m : Fin (k + 1) → E, S m = 0 → L (m 0) = 0 := fun m h0 ↦
      (sum_eq_zero_iff.1 h0) 0 (mem_univ 0)
    have a : ∫⁻ m, L (m 0) * Φ m ∂iid κD (k + 1) = ∫⁻ m, ∑ j, H j m ∂iid κD (k + 1) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hfin] with m hm
      simp only [hΦ, hH, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      by_cases h0 : S m = 0
      · simp [hzero m h0]
      · have : wt (fun i ↦ L (m i)) 0 j = L (m j) / S m := by
          unfold wt
          rw [if_pos ⟨pos_iff_ne_zero.2 h0, lt_top_iff_ne_top.2 hm⟩]
        rw [this, mul_div_assoc, mul_assoc]
    have hHs : ∀ j (m : Fin (k + 1) → E), H j (m ∘ Equiv.swap 0 j)
        = L (m j) * L (m 0) / S m * G m := fun j m ↦ by
      have h1 : S (m ∘ Equiv.swap 0 j) = S m := by
        simp only [hS, Function.comp_apply]
        exact Equiv.sum_comp (Equiv.swap 0 j) fun i ↦ L (m i)
      have h2 : (m ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 j = m := by
        funext i; simp
      simp only [hH]
      rw [h1, h2]
      simp
    have b : ∫⁻ m, ∑ j, H j m ∂iid κD (k + 1)
        = ∫⁻ m, ∑ j, L (m j) * L (m 0) / S m * G m ∂iid κD (k + 1) := by
      have hm2 : ∀ j : Fin (k + 1), Measurable fun m : Fin (k + 1) → E ↦
          L (m j) * L (m 0) / S m * G m := fun j ↦
        (((hL.comp (measurable_pi_apply j)).mul (hL.comp (measurable_pi_apply 0))).div hSm).mul hG
      rw [lintegral_finsetSum _ fun j _ ↦ hHm j, lintegral_finsetSum _ fun j _ ↦ hm2 j]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← lintegral_iid_perm κD (Equiv.swap 0 j) (H j)]
      simp_rw [hHs]
    rw [a, b]
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with m hm
    have : ∀ j, L (m j) * L (m 0) / S m * G m = L (m j) * (L (m 0) / S m * G m) := fun j ↦ by
      rw [mul_div_assoc, mul_assoc]
    simp_rw [this]
    rw [← sum_mul]
    by_cases h0 : S m = 0
    · simp [hzero m h0]
    · change S m * (L (m 0) / S m * G m) = _
      rw [← mul_assoc, ENNReal.mul_div_cancel h0 hm]

end LatinAsymptotics
