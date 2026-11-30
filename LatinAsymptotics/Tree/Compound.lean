import LatinAsymptotics.Tree.Laws
import LatinAsymptotics.Tree.PoSemi

/-!
# Compound Poisson sums

`csum ν κ` is the law of the sum of a Poisson(`ν`) number of independent variables of law `κ`.
The sum of independent `csum lam κ` and `csum mu κ` variables has law `csum (lam + mu) κ`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

/-- The Poisson weights are a convolution semigroup. -/
theorem poWe_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    poWe (x + y) k = ∑ p ∈ antidiagonal k, poWe x p.1 * poWe y p.2 := by
  unfold poWe
  rw [poW_add, ENNReal.ofReal_sum_of_nonneg fun p _ ↦
    mul_nonneg (poW_nonneg hx _) (poW_nonneg hy _)]
  exact sum_congr rfl fun p _ ↦ ENNReal.ofReal_mul (poW_nonneg hx _)

theorem tsum_poWe_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (c : ℕ → ℝ≥0∞) :
    ∑' i, poWe x i * ∑' j, poWe y j * c (i + j) = ∑' k, poWe (x + y) k * c k := by
  set F : ℕ × ℕ → ℝ≥0∞ := fun p ↦ poWe x p.1 * poWe y p.2 * c (p.1 + p.2) with hF
  have e1 : ∑' i, poWe x i * ∑' j, poWe y j * c (i + j) = ∑' p, F p := by
    rw [ENNReal.tsum_prod' (f := F)]
    refine tsum_congr fun i ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j ↦ by simp [hF, mul_assoc]
  obtain ⟨eqv, heqv⟩ : ∃ e : (Σ n : ℕ, antidiagonal n) ≃ ℕ × ℕ,
      e = Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd := ⟨_, rfl⟩
  rw [e1, ← eqv.tsum_eq F, ENNReal.tsum_sigma' (f := fun c ↦ F (eqv c))]
  refine tsum_congr fun k ↦ ?_
  rw [tsum_fintype, poWe_add hx hy, sum_mul, ← sum_coe_sort (antidiagonal k)]
  refine sum_congr rfl fun p _ ↦ ?_
  have hk : p.1.1 + p.1.2 = k := mem_antidiagonal.1 p.2
  simp [hF, heqv, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd, hk]

/-- The integral of a function of the sum of `k` independent variables. -/
noncomputable def sumI (κ : Measure ℝ≥0∞) (k : ℕ) (f : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, f (∑ i, y i) ∂iid κ k

theorem measurable_finSum (k : ℕ) : Measurable fun y : Fin k → ℝ≥0∞ ↦ ∑ i, y i :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

theorem measurable_sumI (κ : Measure ℝ≥0∞) [SigmaFinite κ] (k : ℕ) {α : Type*}
    [MeasurableSpace α] {f : α → ℝ≥0∞ → ℝ≥0∞} (hf : Measurable fun p : α × ℝ≥0∞ ↦ f p.1 p.2) :
    Measurable fun a ↦ sumI κ k (f a) := by
  have : Measurable fun p : α × (Fin k → ℝ≥0∞) ↦ f p.1 (∑ i, p.2 i) :=
    hf.comp (measurable_fst.prodMk ((measurable_finSum k).comp measurable_snd))
  exact this.lintegral_prod_right'

theorem sumI_zero (κ : Measure ℝ≥0∞) (f : ℝ≥0∞ → ℝ≥0∞) : sumI κ 0 f = f 0 := by
  unfold sumI iid
  rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ κ) (x := fun i ↦ i.elim0)]
  simp

theorem sumI_succ (κ : Measure ℝ≥0∞) [SigmaFinite κ] (k : ℕ) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : Measurable f) : sumI κ (k + 1) f = ∫⁻ x, sumI κ k (fun t ↦ f (x + t)) ∂κ := by
  unfold sumI
  have hH : Measurable fun y : Fin (k + 1) → ℝ≥0∞ ↦ f (∑ i, y i) :=
    hf.comp (measurable_finSum (k + 1))
  rw [lintegral_iid_succ κ hH]
  simp [Fin.sum_univ_succ]

theorem sumI_add (κ : Measure ℝ≥0∞) [SigmaFinite κ] (k2 : ℕ) : ∀ (k1 : ℕ) {f : ℝ≥0∞ → ℝ≥0∞},
    Measurable f →
    ∫⁻ y, sumI κ k2 (fun t ↦ f (∑ i, y i + t)) ∂iid κ k1 = sumI κ (k1 + k2) f
  | 0, f, _ => by
    unfold iid
    rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ κ) (x := fun i ↦ i.elim0)]
    simp
  | k1 + 1, f, hf => by
    have hadd : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (p.1 + p.2) :=
      hf.comp (measurable_fst.add measurable_snd)
    have hm : Measurable fun y : Fin (k1 + 1) → ℝ≥0∞ ↦
        sumI κ k2 (fun t ↦ f (∑ i, y i + t)) :=
      (measurable_sumI κ k2 (f := fun a t ↦ f (a + t)) hadd).comp (measurable_finSum (k1 + 1))
    rw [lintegral_iid_succ κ hm, Nat.succ_add, sumI_succ κ (k1 + k2) hf]
    refine lintegral_congr fun x ↦ ?_
    have hfx : Measurable fun t ↦ f (x + t) := hf.comp (measurable_const.add measurable_id)
    rw [← sumI_add κ k2 k1 hfx]
    refine lintegral_congr fun y ↦ ?_
    simp [Fin.sum_univ_succ, add_assoc]

/-- The law of a compound Poisson sum. -/
noncomputable def csum (nu : ℝ) (κ : Measure ℝ≥0∞) : Measure ℝ≥0∞ :=
  parentU nu κ fun _ y ↦ ∑ i, y i

theorem lintegral_csum (nu : ℝ) (κ : Measure ℝ≥0∞) {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂csum nu κ = ∑' k, poWe nu k * sumI κ k f :=
  lintegral_parentU nu κ (fun _ ↦ measurable_finSum _) hf

theorem csum_prob {nu : ℝ} (h : 0 ≤ nu) (κ : Measure ℝ≥0∞) [IsProbabilityMeasure κ] :
    IsProbabilityMeasure (csum nu κ) := by
  have : Fact (0 ≤ nu) := ⟨h⟩
  have : Fact (∀ k, Measurable fun y : Fin k → ℝ≥0∞ ↦ ∑ i, y i) := ⟨measurable_finSum⟩
  unfold csum
  infer_instance

/-- Superposition of compound Poisson sums. -/
theorem lintegral_csum_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (κ : Measure ℝ≥0∞)
    [SigmaFinite κ] {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, ∫⁻ z, f (s + z) ∂csum y κ ∂csum x κ = ∫⁻ s, f s ∂csum (x + y) κ := by
  have hadd : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (p.1 + p.2) :=
    hf.comp (measurable_fst.add measurable_snd)
  have e : ∀ s, ∫⁻ z, f (s + z) ∂csum y κ = ∑' j, poWe y j * sumI κ j fun t ↦ f (s + t) :=
    fun s ↦ lintegral_csum y κ (hf.comp (measurable_const.add measurable_id))
  have hm : ∀ j, Measurable fun s ↦ poWe y j * sumI κ j fun t ↦ f (s + t) := fun j ↦
    (measurable_sumI κ j (f := fun a t ↦ f (a + t)) hadd).const_mul _
  simp_rw [e]
  rw [lintegral_csum x κ (Measurable.tsum hm), lintegral_csum (x + y) κ hf,
    ← tsum_poWe_add hx hy]
  refine tsum_congr fun i ↦ ?_
  congr 1
  have hmj : ∀ j, Measurable fun yy : Fin i → ℝ≥0∞ ↦
      poWe y j * sumI κ j fun t ↦ f (∑ l, yy l + t) := fun j ↦
    (hm j).comp (measurable_finSum i)
  have hmj' : ∀ j, Measurable fun yy : Fin i → ℝ≥0∞ ↦
      sumI κ j fun t ↦ f (∑ l, yy l + t) := fun j ↦
    (measurable_sumI κ j (f := fun a t ↦ f (a + t)) hadd).comp (measurable_finSum i)
  calc sumI κ i (fun s ↦ ∑' j, poWe y j * sumI κ j fun t ↦ f (s + t))
      = ∫⁻ yy, ∑' j, poWe y j * sumI κ j (fun t ↦ f (∑ l, yy l + t)) ∂iid κ i := rfl
    _ = ∑' j, ∫⁻ yy, poWe y j * sumI κ j (fun t ↦ f (∑ l, yy l + t)) ∂iid κ i :=
        lintegral_tsum fun j ↦ (hmj j).aemeasurable
    _ = ∑' j, poWe y j * sumI κ (i + j) f := tsum_congr fun j ↦ by
        rw [lintegral_const_mul _ (hmj' j), sumI_add κ j i hf]

end LatinAsymptotics
