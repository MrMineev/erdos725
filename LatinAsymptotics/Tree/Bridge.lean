import LatinAsymptotics.Tree.Laws
import LatinAsymptotics.Tree.LawProp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The message functionals are integrals against the laws `nuU`, `nuD`

`Law.Rep L κ c` says that the expectation functional `L` is the law of `c * x` for `x ∼ κ`,
on bounded measurable functions.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {E : Type*} [MeasurableSpace E]

theorem Bdd.integrable {f : E → ℝ} (hb : Bdd f) (hf : Measurable f) (κ : Measure E)
    [IsFiniteMeasure κ] : Integrable f κ := by
  obtain ⟨B, hB⟩ := hb
  exact Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem integral_iid_succ (κ : Measure E) [IsProbabilityMeasure κ] {k : ℕ}
    {H : (Fin (k + 1) → E) → ℝ} (hH : Measurable H) (hb : Bdd H) :
    ∫ y, H y ∂iid κ (k + 1) = ∫ z, ∫ y, H (Fin.cons z y) ∂iid κ k ∂κ := by
  have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (k + 1) ↦ E) (fun _ ↦ κ) 0
  have h1 : ∫ y, H y ∂iid κ (k + 1)
      = ∫ p, H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ E) 0).symm p)
          ∂(κ.prod (iid κ k)) := by
    unfold iid
    rw [← (MeasurePreserving.symm _ mp).map_eq, integral_map_equiv]
  have hm : Measurable fun p ↦ H ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ E) 0).symm p) := hH.comp (MeasurableEquiv.measurable _)
  have hb' : Bdd fun p ↦ H ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ E) 0).symm p) := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun p ↦ hB _⟩
  rw [h1, integral_prod _ (hb'.integrable hm _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ congrArg H ?_))
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- `L` is the law of `c * x`, `x ∼ κ`. -/
def Law.Rep (L : Law) (κ : Measure ℝ≥0∞) (c : ℝ≥0∞) : Prop :=
  ∀ f : ℝ≥0∞ → ℝ, Measurable f → Bdd f → L f = ∫ x, f (c * x) ∂κ

theorem Law.Rep.sumN {L : Law} {κ : Measure ℝ≥0∞} [IsProbabilityMeasure κ] {c : ℝ≥0∞}
    (h : L.Rep κ c) : ∀ (k : ℕ) (f : ℝ≥0∞ → ℝ), Measurable f → Bdd f →
      L.sumN k f = ∫ y, f (c * ∑ i, y i) ∂iid κ k
  | 0, f, _, _ => by simp [Law.sumN]
  | k + 1, f, hf, hb => by
    obtain ⟨B, hB⟩ := hb
    have hsum : ∀ k, Measurable fun y : Fin k → ℝ≥0∞ ↦ ∑ i, y i := fun k ↦
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have e1 : ∀ x, L.sumN k (fun y ↦ f (x + y))
        = ∫ y, f (x + c * ∑ i, y i) ∂iid κ k := fun x ↦
      h.sumN k _ (hf.comp (measurable_const.add measurable_id)) ⟨B, fun y ↦ hB _⟩
    have hm2 : Measurable fun p : ℝ≥0∞ × (Fin k → ℝ≥0∞) ↦ f (p.1 + c * ∑ i, p.2 i) :=
      hf.comp (measurable_fst.add (measurable_const.mul ((hsum k).comp measurable_snd)))
    have hm : Measurable fun x ↦ ∫ y, f (x + c * ∑ i, y i) ∂iid κ k :=
      hm2.stronglyMeasurable.integral_prod_right'.measurable
    have hbd : Bdd fun x ↦ ∫ y, f (x + c * ∑ i, y i) ∂iid κ k := by
      refine ⟨B, fun x ↦ ?_⟩
      have := norm_integral_le_of_norm_le_const (μ := iid κ k)
        (f := fun y ↦ f (x + c * ∑ i, y i)) (C := B)
        (Filter.Eventually.of_forall fun y ↦ hB _)
      simpa using this
    show L (fun x ↦ L.sumN k fun y ↦ f (x + y)) = _
    simp_rw [e1]
    rw [h _ hm hbd, integral_iid_succ κ (H := fun y ↦ f (c * ∑ i, y i))
      (hf.comp (measurable_const.mul (hsum _))) ⟨B, fun y ↦ hB _⟩]
    simp [Fin.sum_univ_succ, mul_add]

theorem integral_parentU {lam : ℝ} (hlam : 0 ≤ lam) (κD : Measure E) [IsProbabilityMeasure κD]
    {E' : Type*} [MeasurableSpace E'] {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Measurable (g k))
    {f : E' → ℝ} (hf : Measurable f) (hb : Bdd f) :
    ∫ x, f x ∂parentU lam κD g = ∑' k, poW lam k * ∫ y, f (g k y) ∂iid κD k := by
  have : Fact (0 ≤ lam) := ⟨hlam⟩
  have : Fact (∀ k, Measurable (g k)) := ⟨hg⟩
  have hi := hb.integrable hf (parentU lam κD g)
  rw [parentU] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun k ↦ ?_
  rw [integral_smul_measure, integral_map (hg k).aemeasurable hf.aestronglyMeasurable,
    poWe, ENNReal.toReal_ofReal (poW_nonneg hlam k), smul_eq_mul]

theorem integral_parentD {lam : ℝ} (hlam : 0 ≤ lam) (κU κD : Measure E)
    [IsProbabilityMeasure κU] [IsProbabilityMeasure κD]
    {E' : Type*} [MeasurableSpace E'] {g : ∀ k, (Fin k → E) → E'} (hg : ∀ k, Measurable (g k))
    {f : E' → ℝ} (hf : Measurable f) (hb : Bdd f) :
    ∫ x, f x ∂parentD lam κU κD g
      = ∑' k, poW lam k * ∫ z, ∫ y, f (g (k + 1) (Fin.cons z y)) ∂iid κD k ∂κU := by
  have : Fact (0 ≤ lam) := ⟨hlam⟩
  have : Fact (∀ k, Measurable (g k)) := ⟨hg⟩
  have hi := hb.integrable hf (parentD lam κU κD g)
  rw [parentD] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun k ↦ ?_
  have hm : Measurable fun p : E × (Fin k → E) ↦ g (k + 1) (Fin.cons p.1 p.2) :=
    (hg _).comp (measurable_finCons k)
  have hb' : Bdd fun p : E × (Fin k → E) ↦ f (g (k + 1) (Fin.cons p.1 p.2)) := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun p ↦ hB _⟩
  rw [integral_smul_measure, integral_map hm.aemeasurable hf.aestronglyMeasurable,
    poWe, ENNReal.toReal_ofReal (poW_nonneg hlam k), smul_eq_mul,
    integral_prod (fun p : E × (Fin k → E) ↦ f (g (k + 1) (Fin.cons p.1 p.2)))
      (hb'.integrable (hf.comp hm) _)]

/-- The scale between messages and likelihood ratios: `1` at even and `1/λ` at odd heights. -/
noncomputable def scl (lam : ℝ) : ℕ → ℝ≥0∞
  | 0 => 1
  | j + 1 => (ENNReal.ofReal lam * scl lam j)⁻¹

theorem scl_ne {lam : ℝ} (h : 0 < lam) : ∀ j, scl lam j ≠ 0 ∧ scl lam j ≠ ∞
  | 0 => by simp [scl]
  | j + 1 => by
    obtain ⟨h0, h1⟩ := scl_ne h j
    have hl : ENNReal.ofReal lam ≠ 0 := by simpa using h
    exact ⟨ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1),
      ENNReal.inv_ne_top.2 (mul_ne_zero hl h0)⟩

theorem scl_step {lam : ℝ} (h : 0 < lam) (j : ℕ) (t : ℝ≥0∞) :
    (scl lam j * t)⁻¹ = scl lam (j + 1) * (ENNReal.ofReal lam / t) := by
  obtain ⟨h0, h1⟩ := scl_ne h j
  have hl : ENNReal.ofReal lam ≠ 0 := by simpa using h
  rw [scl, ENNReal.mul_inv (Or.inl h0) (Or.inl h1),
    ENNReal.mul_inv (Or.inl hl) (Or.inl ENNReal.ofReal_ne_top), div_eq_mul_inv,
    mul_comm (ENNReal.ofReal lam)⁻¹, mul_assoc, ← mul_assoc (ENNReal.ofReal lam)⁻¹,
    ENNReal.inv_mul_cancel hl ENNReal.ofReal_ne_top, one_mul]

/-- The four message laws of the Poisson recursion are the laws of the rescaled likelihood
ratios. -/
theorem msgLawP_rep {lam : ℝ} (h : 0 < lam) : ∀ j,
    (msgLawP lam j).cp.Rep (nuU lam j) (scl lam j) ∧
    (msgLawP lam j).cc.Rep (nuD lam j) (scl lam j) ∧
    (msgLawP lam j).sp.Rep (nuU lam j) (scl lam j) ∧
    (msgLawP lam j).sn.Rep (nuD lam j) (scl lam j)
  | 0 => by
    have : ∀ f : ℝ≥0∞ → ℝ, f 1 = ∫ x, f (scl lam 0 * x) ∂Measure.dirac (1 : ℝ≥0∞) := fun f ↦ by
      simp [scl]
    exact ⟨fun f _ _ ↦ this f, fun f _ _ ↦ this f, fun f _ _ ↦ this f, fun f _ _ ↦ this f⟩
  | j + 1 => by
    obtain ⟨hcp, hcc, hsp, hsn⟩ := msgLawP_rep h j
    obtain ⟨pU, pD⟩ := nu_prob h.le j
    have hsum : ∀ k, Measurable fun y : Fin k → ℝ≥0∞ ↦ ∑ i, y i := fun k ↦
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    -- the U-type laws
    have hU : ∀ {LD : Law}, LD.Rep (nuD lam j) (scl lam j) →
        Law.Rep (fun f ↦ LD.poSum lam fun y ↦ f y⁻¹) (nuU lam (j + 1)) (scl lam (j + 1)) := by
      intro LD hLD f hf hb
      obtain ⟨B, hB⟩ := hb
      rw [nuU_succ, integral_parentU h.le _ (measurable_ellMap lam)
        (f := fun x ↦ f (scl lam (j + 1) * x))
        (hf.comp (measurable_const.mul measurable_id)) ⟨B, fun x ↦ hB _⟩]
      show ∑' k, poW lam k * LD.sumN k (fun y ↦ f y⁻¹) = _
      refine tsum_congr fun k ↦ ?_
      rw [hLD.sumN k (fun y ↦ f y⁻¹) (hf.comp measurable_inv) ⟨B, fun x ↦ hB _⟩]
      simp only [ellMap, scl_step h]
    -- the D-type laws
    have hD : ∀ {LU LD : Law}, LU.Rep (nuU lam j) (scl lam j) → LD.Rep (nuD lam j) (scl lam j) →
        Law.Rep (fun f ↦ LU fun x ↦ LD.poSum lam fun y ↦ f (x + y)⁻¹)
          (nuD lam (j + 1)) (scl lam (j + 1)) := by
      intro LU LD hLU hLD f hf hb
      obtain ⟨B, hB⟩ := hb
      rw [nuD_succ, integral_parentD h.le _ _ (measurable_ellMap lam)
        (f := fun x ↦ f (scl lam (j + 1) * x))
        (hf.comp (measurable_const.mul measurable_id)) ⟨B, fun x ↦ hB _⟩]
      have e1 : ∀ x, LD.poSum lam (fun y ↦ f (x + y)⁻¹)
          = ∑' k, poW lam k * ∫ y, f (x + scl lam j * ∑ i, y i)⁻¹ ∂iid (nuD lam j) k :=
        fun x ↦ tsum_congr fun k ↦ by
          rw [hLD.sumN k (fun y ↦ f (x + y)⁻¹)
            (hf.comp (measurable_const.add measurable_id).inv) ⟨B, fun x ↦ hB _⟩]
      show LU (fun x ↦ LD.poSum lam fun y ↦ f (x + y)⁻¹) = _
      simp_rw [e1]
      set a : ℕ → ℝ≥0∞ → ℝ := fun k x ↦
        poW lam k * ∫ y, f (x + scl lam j * ∑ i, y i)⁻¹ ∂iid (nuD lam j) k
      have ha : ∀ k, Measurable (a k) := fun k ↦ by
        have hm2 : Measurable fun p : ℝ≥0∞ × (Fin k → ℝ≥0∞) ↦
            f (p.1 + scl lam j * ∑ i, p.2 i)⁻¹ :=
          hf.comp (measurable_fst.add
            (measurable_const.mul ((hsum k).comp measurable_snd))).inv
        exact measurable_const.mul hm2.stronglyMeasurable.integral_prod_right'.measurable
      have hab : ∀ k x, |a k x| ≤ poW lam k * B := fun k x ↦ by
        have := norm_integral_le_of_norm_le_const (μ := iid (nuD lam j) k)
          (f := fun y ↦ f (x + scl lam j * ∑ i, y i)⁻¹) (C := B)
          (Filter.Eventually.of_forall fun y ↦ hB _)
        simp only [a, abs_mul, abs_of_nonneg (poW_nonneg h.le k)]
        exact mul_le_mul_of_nonneg_left (by simpa using this) (poW_nonneg h.le k)
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      have hsm : ∀ x, Summable fun k ↦ a k x := fun x ↦
        Summable.of_norm_bounded ((poW_summable lam).mul_right B) fun k ↦ hab k x
      have hΦm : Measurable fun x ↦ ∑' k, a k x := by
        refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) x ↦ ∑ k ∈ Finset.range n, a k x)
          (fun n ↦ Finset.measurable_sum _ fun k _ ↦ ha k) ?_
        exact tendsto_pi_nhds.2 fun x ↦ (hsm x).hasSum.tendsto_sum_nat
      have hΦb : Bdd fun x ↦ ∑' k, a k x := by
        refine ⟨B, fun x ↦ ?_⟩
        have h1 := norm_tsum_le_tsum_norm (f := fun k ↦ a k x) (hsm x).norm
        have h2 : ∑' k, ‖a k x‖ ≤ ∑' k, poW lam k * B :=
          (hsm x).norm.tsum_le_tsum (fun k ↦ hab k x) ((poW_summable lam).mul_right B)
        rw [tsum_mul_right, poW_tsum, one_mul] at h2
        exact h1.trans h2
      rw [hLU _ hΦm hΦb, integral_tsum (f := fun k x ↦ a k (scl lam j * x)) (fun k ↦ ((ha k).comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable)]
      · refine tsum_congr fun k ↦ ?_
        simp only [a]
        rw [integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
        simp only [ellMap, ← scl_step h, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          mul_add]
      · refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k ↦
          lintegral_mono fun x ↦ (?_ : _ ≤ ENNReal.ofReal (poW lam k * B))) ?_)
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hab k _)
        · simp only [lintegral_const, measure_univ, mul_one]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (poW_nonneg h.le k) hB0)
            ((poW_summable lam).mul_right B)]
          exact ENNReal.ofReal_lt_top
    exact ⟨hU hsn, hD hsp hsn, hU hcc, hD hcp hcc⟩

end LatinAsymptotics
