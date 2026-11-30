import LatinAsymptotics.Tree.Mart

/-!
# The posterior martingale for a general pair of marks

If `(ρU, ρD)` is consistent for the mark `L`, and the laws of a second mark `K` are consistent,
then the posterior of `K` is the conditional expectation of the posterior of `L` given `K`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_mart_gen {ρU ρD : Measure Ω} {L K : Ω → ℝ≥0∞} (hL : Measurable L)
    (hK : Measurable K) (hc : Consistent ρU ρD L) (hk : Consistent (ρU.map K) (ρD.map K) id)
    {g : ℝ≥0∞ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, Mfun (L p) * g (K p) ∂(ρU + ρD) = ∫⁻ p, Mfun (K p) * g (K p) ∂(ρU + ρD) := by
  have hgf : Measurable fun p ↦ g (K p) := hg.comp hK
  have h1 := hc.bayes hL hgf
  have h2 := hk.bayes measurable_id hg
  have hMg : Measurable fun x ↦ Mfun x * g x := measurable_Mfun.mul hg
  simp only [id] at h2
  rw [lintegral_map hMg hK, lintegral_map hMg hK, lintegral_map hg hK] at h2
  rw [lintegral_add_measure, lintegral_add_measure, h1, h2]

theorem integral_mart_gen {ρU ρD : Measure Ω} {L K : Ω → ℝ≥0∞} (hL : Measurable L)
    (hK : Measurable K) (hc : Consistent ρU ρD L) (hk : Consistent (ρU.map K) (ρD.map K) id)
    {g : ℝ≥0∞ → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) :
    ∫ p, Mr (L p) * g (K p) ∂(ρU + ρD) = ∫ p, Mr (K p) * g (K p) ∂(ρU + ρD) := by
  have e : ∀ q : Ω → ℝ≥0∞, Measurable q →
      ∫ p, Mr (q p) * g (K p) ∂(ρU + ρD)
        = (∫⁻ p, Mfun (q p) * ENNReal.ofReal (g (K p)) ∂(ρU + ρD)).toReal := by
    intro q hq
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg (Mr_nonneg _) (h0 _))
      ((measurable_Mr.comp hq).mul (hg.comp hK)).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun p ↦ ?_
    rw [ENNReal.ofReal_mul (Mr_nonneg _), Mr, ENNReal.ofReal_toReal (Mfun_ne_top _)]
  rw [e _ hL, e _ hK, lintegral_mart_gen hL hK hc hk hg.ennreal_ofReal]

/-- The posteriors of `K` and of `L` form a martingale pair. -/
theorem martPair_gen {ρU ρD : Measure Ω} [IsFiniteMeasure ρU] [IsFiniteMeasure ρD]
    {L K : Ω → ℝ≥0∞} (hL : Measurable L)
    (hK : Measurable K) (hc : Consistent ρU ρD L) (hk : Consistent (ρU.map K) (ρD.map K) id) :
    MartPair (ρU + ρD) (fun p ↦ Mr (K p)) (fun p ↦ Mr (L p)) := by
  refine ⟨measurable_Mr.comp hK, measurable_Mr.comp hL,
    fun _ ↦ Mr_nonneg _, fun _ ↦ Mr_le_one _, fun _ ↦ Mr_nonneg _, fun _ ↦ Mr_le_one _,
    fun g hg ⟨B, hB⟩ ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have key : ∀ q : ℝ≥0∞ → ℝ, Measurable q → (∀ x, 0 ≤ q x) → (∀ x, q x ≤ 2 * B) →
      ∫ p, q (K p) * (Mr (L p) - Mr (K p)) ∂(ρU + ρD) = 0 := by
    intro q hq q0 q1
    have ib : ∀ r : Ω → ℝ≥0∞, Measurable r →
        Integrable (fun p ↦ Mr (r p) * q (K p)) (ρU + ρD) := by
      intro r hr
      have hm : Measurable fun p : Ω ↦ Mr (r p) * q (K p) :=
        (measurable_Mr.comp hr).mul (hq.comp hK)
      refine Bdd.integrable ⟨2 * B, fun p ↦ ?_⟩ hm _
      rw [abs_of_nonneg (mul_nonneg (Mr_nonneg _) (q0 _))]
      calc Mr (r p) * q (K p) ≤ 1 * (2 * B) :=
            mul_le_mul (Mr_le_one _) (q1 _) (q0 _) zero_le_one
        _ = 2 * B := one_mul _
    have e := integral_mart_gen hL hK hc hk hq q0
    have : (fun p : Ω ↦ q (K p) * (Mr (L p) - Mr (K p)))
        = fun p ↦ Mr (L p) * q (K p) - Mr (K p) * q (K p) := by funext p; ring
    rw [this, integral_sub (ib _ hL) (ib _ hK), e, sub_self]
  have k1 := key (fun x ↦ g (Mr x) + B) ((hg.comp measurable_Mr).add_const B)
    (fun x ↦ by linarith [neg_abs_le (g (Mr x)), hB (Mr x)])
    (fun x ↦ by linarith [le_abs_self (g (Mr x)), hB (Mr x)])
  have k2 := key (fun _ ↦ B) measurable_const (fun _ ↦ hB0) (fun _ ↦ by linarith)
  have a2 : ∀ p, |Mr (L p) - Mr (K p)| ≤ 1 := fun p ↦ by
    rw [abs_le]; constructor <;>
      linarith [Mr_nonneg (K p), Mr_le_one (K p), Mr_nonneg (L p), Mr_le_one (L p)]
  have i1 : Integrable (fun p : Ω ↦ (g (Mr (K p)) + B) * (Mr (L p) - Mr (K p)))
      (ρU + ρD) := by
    have hm : Measurable fun p : Ω ↦ (g (Mr (K p)) + B) * (Mr (L p) - Mr (K p)) :=
      ((hg.comp (measurable_Mr.comp hK)).add_const B).mul
        ((measurable_Mr.comp hL).sub (measurable_Mr.comp hK))
    refine Bdd.integrable ⟨2 * B, fun p ↦ ?_⟩ hm _
    rw [abs_mul]
    have a1 : |g (Mr (K p)) + B| ≤ 2 * B := by
      rw [abs_le]; constructor <;>
        linarith [neg_abs_le (g (Mr (K p))), le_abs_self (g (Mr (K p))), hB (Mr (K p))]
    calc |g (Mr (K p)) + B| * |Mr (L p) - Mr (K p)| ≤ 2 * B * 1 :=
          mul_le_mul a1 (a2 p) (abs_nonneg _) (by linarith)
      _ = 2 * B := mul_one _
  have i2 : Integrable (fun p : Ω ↦ B * (Mr (L p) - Mr (K p))) (ρU + ρD) := by
    have hm : Measurable fun p : Ω ↦ B * (Mr (L p) - Mr (K p)) :=
      ((measurable_Mr.comp hL).sub (measurable_Mr.comp hK)).const_mul B
    refine Bdd.integrable ⟨B, fun p ↦ ?_⟩ hm _
    rw [abs_mul, abs_of_nonneg hB0]
    calc B * |Mr (L p) - Mr (K p)| ≤ B * 1 := mul_le_mul_of_nonneg_left (a2 p) hB0
      _ = B := mul_one _
  have : (fun p : Ω ↦ g (Mr (K p)) * (Mr (L p) - Mr (K p)))
      = fun p ↦ (g (Mr (K p)) + B) * (Mr (L p) - Mr (K p)) - B * (Mr (L p) - Mr (K p)) := by
    funext p; ring
  rw [this, integral_sub i1 i2, k1, k2, sub_zero]

/-- Convex order between the two posteriors. -/
theorem convex_gen {ρU ρD : Measure Ω} [IsFiniteMeasure ρU] [IsFiniteMeasure ρD]
    {L K : Ω → ℝ≥0∞} (hL : Measurable L)
    (hK : Measurable K) (hc : Consistent ρU ρD L) (hk : Consistent (ρU.map K) (ρD.map K) id)
    {φ φ' : ℝ → ℝ} (hφ : Measurable φ) (hφ' : Measurable φ') (hb : Bdd φ) (hb' : Bdd φ')
    (hsub : ∀ a b, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → φ a + φ' a * (b - a) ≤ φ b) :
    ∫ x, φ (Mr x) ∂(ρU.map K + ρD.map K) ≤ ∫ x, φ (Mr x) ∂(ρU.map L + ρD.map L) := by
  have key := (martPair_gen hL hK hc hk).convex_le hφ hφ' hb hb' hsub
  have hm : Measurable fun x ↦ φ (Mr x) := hφ.comp measurable_Mr
  rw [← Measure.map_add _ _ hK, ← Measure.map_add _ _ hL,
    integral_map hK.aemeasurable hm.aestronglyMeasurable,
    integral_map hL.aemeasurable hm.aestronglyMeasurable]
  exact key

theorem consistent_dirac {c : Ω} {L : Ω → ℝ≥0∞} (hL : Measurable L) (h1 : L c = 1) :
    Consistent (Measure.dirac c) (Measure.dirac c) L := by
  have hms : MeasurableSet {x | L x ≠ ∞} := hL (measurableSet_singleton ∞).compl
  refine ⟨?_, ?_⟩
  · rw [ae_dirac_iff hms]
    simp [h1]
  · refine Measure.ext fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_dirac' _ (hL.indicator hs), Measure.dirac_apply' _ (hs.inter hms)]
    by_cases h2 : c ∈ s <;> simp [Set.indicator, h1, h2]

end LatinAsymptotics
