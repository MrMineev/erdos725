import LatinAsymptotics.Tree.Bayes
import LatinAsymptotics.Tree.Bridge

/-!
# The posterior is a martingale in the height

Under the mixture `piU + piD`, the posterior `M(ℓ^{(j+1)})` has conditional expectation
`M(ℓ^{(j)})` given `ℓ^{(j)}`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

/-- The mixture (of total mass two) of the laws of the pair `(ℓ^{(j)}, ℓ^{(j+1)})`. -/
noncomputable def piMix (lam : ℝ) (j : ℕ) : Measure (ℝ≥0∞ × ℝ≥0∞) := piU lam j + piD lam j

/-- The mixture (of total mass two) of the laws of `ℓ^{(j)}`. -/
noncomputable def nuMix (lam : ℝ) (j : ℕ) : Measure ℝ≥0∞ := nuU lam j + nuD lam j

theorem piMix_fst {lam : ℝ} (h : 0 ≤ lam) (j : ℕ) :
    (piMix lam j).map Prod.fst = nuMix lam j := by
  rw [piMix, nuMix, Measure.map_add _ _ measurable_fst, (pi_fst h j).1, (pi_fst h j).2]

theorem piMix_snd {lam : ℝ} (h : 0 ≤ lam) (j : ℕ) :
    (piMix lam j).map Prod.snd = nuMix lam (j + 1) := by
  rw [piMix, nuMix, Measure.map_add _ _ measurable_snd, (pi_snd h j).1, (pi_snd h j).2]

/-- The martingale property of the posterior. -/
theorem lintegral_piMix_mart {lam : ℝ} (h : 0 < lam) (j : ℕ) {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ p, Mfun p.2 * g p.1 ∂piMix lam j = ∫⁻ p, Mfun p.1 * g p.1 ∂piMix lam j := by
  have hgf : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ g p.1 := hg.comp measurable_fst
  have h1 := (pi_consistent h j).bayes measurable_snd hgf
  have h2 := (nu_consistent h j).bayes measurable_id hg
  have hMg : Measurable fun x ↦ Mfun x * g x := measurable_Mfun.mul hg
  have e1 : ∫⁻ p, g p.1 ∂piU lam j = ∫⁻ x, g x ∂nuU lam j := by
    rw [← (pi_fst h.le j).1, lintegral_map hg measurable_fst]
  have e2 : ∫⁻ p, Mfun p.1 * g p.1 ∂piMix lam j = ∫⁻ x, Mfun x * g x ∂nuMix lam j := by
    rw [← piMix_fst h.le j, lintegral_map hMg measurable_fst]
  rw [e2, piMix, nuMix, lintegral_add_measure, lintegral_add_measure, h1, e1]
  exact h2.symm

end LatinAsymptotics

namespace LatinAsymptotics

/-- The posterior as a real number in `[0, 1]`. -/
noncomputable def Mr (x : ℝ≥0∞) : ℝ := (Mfun x).toReal

theorem measurable_Mr : Measurable Mr := measurable_Mfun.ennreal_toReal

theorem Mr_nonneg (x : ℝ≥0∞) : 0 ≤ Mr x := ENNReal.toReal_nonneg

theorem Mr_le_one (x : ℝ≥0∞) : Mr x ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using Mfun_le_one x)

theorem Mfun_ne_top (x : ℝ≥0∞) : Mfun x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (Mfun_le_one x)

/-- An abstract martingale pair `(X, Y)` with values in `[0, 1]` under a finite measure: the
increment `Y - X` is orthogonal to bounded functions of `X`. -/
structure MartPair {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (X Y : Ω → ℝ) : Prop where
  mX : Measurable X
  mY : Measurable Y
  X0 : ∀ ω, 0 ≤ X ω
  X1 : ∀ ω, X ω ≤ 1
  Y0 : ∀ ω, 0 ≤ Y ω
  Y1 : ∀ ω, Y ω ≤ 1
  orth : ∀ g : ℝ → ℝ, Measurable g → Bdd g → ∫ ω, g (X ω) * (Y ω - X ω) ∂ρ = 0

/-- Convex order: a convex function with a bounded measurable subgradient has a larger
integral at the later term of a martingale pair. -/
theorem MartPair.convex_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {X Y : Ω → ℝ} (h : MartPair ρ X Y) {φ φ' : ℝ → ℝ} (hφ : Measurable φ) (hφ' : Measurable φ')
    (hb : Bdd φ) (hb' : Bdd φ')
    (hsub : ∀ a b, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → φ a + φ' a * (b - a) ≤ φ b) :
    ∫ ω, φ (X ω) ∂ρ ≤ ∫ ω, φ (Y ω) ∂ρ := by
  have i1 : Integrable (fun ω ↦ φ (X ω)) ρ := by
    obtain ⟨B, hB⟩ := hb
    exact Bdd.integrable ⟨B, fun ω ↦ hB _⟩ (hφ.comp h.mX) ρ
  have i2 : Integrable (fun ω ↦ φ (Y ω)) ρ := by
    obtain ⟨B, hB⟩ := hb
    exact Bdd.integrable ⟨B, fun ω ↦ hB _⟩ (hφ.comp h.mY) ρ
  have i3 : Integrable (fun ω ↦ φ' (X ω) * (Y ω - X ω)) ρ := by
    obtain ⟨B, hB⟩ := hb'
    have hm : Measurable fun ω ↦ φ' (X ω) * (Y ω - X ω) :=
      (hφ'.comp h.mX).mul (h.mY.sub h.mX)
    refine Bdd.integrable ⟨|B|, fun ω ↦ ?_⟩ hm ρ
    rw [abs_mul]
    have h1 : |Y ω - X ω| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h.X0 ω, h.X1 ω, h.Y0 ω, h.Y1 ω]
    calc |φ' (X ω)| * |Y ω - X ω| ≤ |B| * 1 :=
          mul_le_mul ((hB _).trans (le_abs_self B)) h1 (abs_nonneg _) (abs_nonneg _)
      _ = |B| := mul_one _
  have key : ∫ ω, φ (X ω) + φ' (X ω) * (Y ω - X ω) ∂ρ ≤ ∫ ω, φ (Y ω) ∂ρ :=
    integral_mono (i1.add i3) i2 fun ω ↦
      hsub _ _ (h.X0 ω) (h.X1 ω) (h.Y0 ω) (h.Y1 ω)
  rw [integral_add i1 i3, h.orth φ' hφ' hb', add_zero] at key
  exact key

theorem integral_piMix_mart_nonneg {lam : ℝ} (h : 0 < lam) (j : ℕ) {g : ℝ≥0∞ → ℝ}
    (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) :
    ∫ p, Mr p.2 * g p.1 ∂piMix lam j = ∫ p, Mr p.1 * g p.1 ∂piMix lam j := by
  have e : ∀ q : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable q →
      ∫ p, Mr (q p) * g p.1 ∂piMix lam j
        = (∫⁻ p, Mfun (q p) * ENNReal.ofReal (g p.1) ∂piMix lam j).toReal := by
    intro q hq
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg (Mr_nonneg _) (h0 _))
      ((measurable_Mr.comp hq).mul (hg.comp measurable_fst)).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun p ↦ ?_
    rw [ENNReal.ofReal_mul (Mr_nonneg _), Mr, ENNReal.ofReal_toReal (Mfun_ne_top _)]
  rw [e _ measurable_snd, e _ measurable_fst, lintegral_piMix_mart h j hg.ennreal_ofReal]

theorem piMix_finite {lam : ℝ} (h : 0 ≤ lam) (j : ℕ) : IsFiniteMeasure (piMix lam j) := by
  obtain ⟨h1, h2⟩ := pi_prob h j
  unfold piMix
  infer_instance

theorem nuMix_finite {lam : ℝ} (h : 0 ≤ lam) (j : ℕ) : IsFiniteMeasure (nuMix lam j) := by
  obtain ⟨h1, h2⟩ := nu_prob h j
  unfold nuMix
  infer_instance

/-- The posteriors at heights `j` and `j + 1` form a martingale pair. -/
theorem piMix_martPair {lam : ℝ} (h : 0 < lam) (j : ℕ) :
    MartPair (piMix lam j) (fun p ↦ Mr p.1) (fun p ↦ Mr p.2) := by
  have hfin := piMix_finite h.le j
  refine ⟨measurable_Mr.comp measurable_fst, measurable_Mr.comp measurable_snd,
    fun _ ↦ Mr_nonneg _, fun _ ↦ Mr_le_one _, fun _ ↦ Mr_nonneg _, fun _ ↦ Mr_le_one _,
    fun g hg ⟨B, hB⟩ ↦ ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have key : ∀ q : ℝ≥0∞ → ℝ, Measurable q → (∀ x, 0 ≤ q x) → (∀ x, q x ≤ 2 * B) →
      ∫ p, q p.1 * (Mr p.2 - Mr p.1) ∂piMix lam j = 0 := by
    intro q hq q0 q1
    have ib : ∀ r : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable r →
        Integrable (fun p ↦ Mr (r p) * q p.1) (piMix lam j) := by
      intro r hr
      have hm : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ Mr (r p) * q p.1 :=
        (measurable_Mr.comp hr).mul (hq.comp measurable_fst)
      refine Bdd.integrable ⟨2 * B, fun p ↦ ?_⟩ hm _
      rw [abs_of_nonneg (mul_nonneg (Mr_nonneg _) (q0 _))]
      calc Mr (r p) * q p.1 ≤ 1 * (2 * B) :=
            mul_le_mul (Mr_le_one _) (q1 _) (q0 _) zero_le_one
        _ = 2 * B := one_mul _
    have e := integral_piMix_mart_nonneg h j hq q0
    have : (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ q p.1 * (Mr p.2 - Mr p.1))
        = fun p ↦ Mr p.2 * q p.1 - Mr p.1 * q p.1 := by funext p; ring
    rw [this, integral_sub (ib _ measurable_snd) (ib _ measurable_fst), e, sub_self]
  have k1 := key (fun x ↦ g (Mr x) + B) ((hg.comp measurable_Mr).add_const B)
    (fun x ↦ by linarith [neg_abs_le (g (Mr x)), hB (Mr x)])
    (fun x ↦ by linarith [le_abs_self (g (Mr x)), hB (Mr x)])
  have k2 := key (fun _ ↦ B) measurable_const (fun _ ↦ hB0) (fun _ ↦ by linarith)
  have i1 : Integrable (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ (g (Mr p.1) + B) * (Mr p.2 - Mr p.1))
      (piMix lam j) := by
    have hm : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ (g (Mr p.1) + B) * (Mr p.2 - Mr p.1) :=
      ((hg.comp (measurable_Mr.comp measurable_fst)).add_const B).mul
        ((measurable_Mr.comp measurable_snd).sub (measurable_Mr.comp measurable_fst))
    refine Bdd.integrable ⟨2 * B, fun p ↦ ?_⟩ hm _
    rw [abs_mul]
    have a1 : |g (Mr p.1) + B| ≤ 2 * B := by
      rw [abs_le]; constructor <;>
        linarith [neg_abs_le (g (Mr p.1)), le_abs_self (g (Mr p.1)), hB (Mr p.1)]
    have a2 : |Mr p.2 - Mr p.1| ≤ 1 := by
      rw [abs_le]; constructor <;>
        linarith [Mr_nonneg p.1, Mr_le_one p.1, Mr_nonneg p.2, Mr_le_one p.2]
    calc |g (Mr p.1) + B| * |Mr p.2 - Mr p.1| ≤ 2 * B * 1 :=
          mul_le_mul a1 a2 (abs_nonneg _) (by linarith)
      _ = 2 * B := mul_one _
  have i2 : Integrable (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ B * (Mr p.2 - Mr p.1)) (piMix lam j) := by
    have hm : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ B * (Mr p.2 - Mr p.1) :=
      ((measurable_Mr.comp measurable_snd).sub (measurable_Mr.comp measurable_fst)).const_mul B
    refine Bdd.integrable ⟨B, fun p ↦ ?_⟩ hm _
    rw [abs_mul, abs_of_nonneg hB0]
    have a2 : |Mr p.2 - Mr p.1| ≤ 1 := by
      rw [abs_le]; constructor <;>
        linarith [Mr_nonneg p.1, Mr_le_one p.1, Mr_nonneg p.2, Mr_le_one p.2]
    calc B * |Mr p.2 - Mr p.1| ≤ B * 1 := mul_le_mul_of_nonneg_left a2 hB0
      _ = B := mul_one _
  have : (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ g (Mr p.1) * (Mr p.2 - Mr p.1))
      = fun p ↦ (g (Mr p.1) + B) * (Mr p.2 - Mr p.1) - B * (Mr p.2 - Mr p.1) := by
    funext p; ring
  rw [this, integral_sub i1 i2, k1, k2, sub_zero]

/-- `V_φ(j) = ∫ φ(M) dρ_j` for the mixture of the laws of height `j`. -/
noncomputable def Vphi (φ : ℝ → ℝ) (lam : ℝ) (j : ℕ) : ℝ := ∫ x, φ (Mr x) ∂nuMix lam j

/-- Convex order in the height: `V_φ` is non-decreasing in `j` for convex `φ`. -/
theorem Vphi_mono {lam : ℝ} (h : 0 < lam) {φ φ' : ℝ → ℝ} (hφ : Measurable φ)
    (hφ' : Measurable φ') (hb : Bdd φ) (hb' : Bdd φ')
    (hsub : ∀ a b, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → φ a + φ' a * (b - a) ≤ φ b) (j : ℕ) :
    Vphi φ lam j ≤ Vphi φ lam (j + 1) := by
  have hfin := piMix_finite h.le j
  have key := (piMix_martPair h j).convex_le hφ hφ' hb hb' hsub
  have hm : Measurable fun x ↦ φ (Mr x) := hφ.comp measurable_Mr
  rw [Vphi, Vphi, ← piMix_fst h.le j, ← piMix_snd h.le j,
    integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  exact key

end LatinAsymptotics
