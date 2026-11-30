import LatinAsymptotics.Tree.Remainder
import LatinAsymptotics.Tree.ConvBound
import LatinAsymptotics.Tree.TestFun

/-!
# Closeness of the Laplace transforms of the limit laws at two rates

All four transforms (`ℓ`, `λ/ℓ`, `λ/σ`, `σ`) of `nuDLim lam` and `nuDLim (lam + mu)` differ by at
most a constant times `dW lam mu = sW (lam + mu) - sW lam`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace LatinAsymptotics

/-- The increment of the monotone quantity `sW`. -/
noncomputable def dW (lam mu : ℝ) : ℝ := sW (lam + mu) - sW lam

theorem dW_nonneg {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) : 0 ≤ dW lam mu :=
  sub_nonneg.2 (sW_mono h hm)

theorem co_D {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {F F' F'' : ℝ → ℝ} {C Bd : ℝ}
    (hFc : ContinuousOn F (Ici 0)) (hb : ∀ y, 0 ≤ y → |F y| ≤ Bd)
    (h1 : ∀ y, 0 < y → HasDerivAt F (F' y) y) (h2 : ∀ y, 0 < y → HasDerivAt F' (F'' y) y)
    (h3 : ∀ y, 0 < y → |F'' y| * (y * √y) ≤ C) :
    |∫ x, F x.toReal ∂nuDLim (lam + mu) - ∫ x, F x.toReal ∂nuDLim lam| ≤ 8 * C * dW lam mu := by
  rw [integral_nuDLim_persp, integral_nuDLim_persp, ← mul_sub, abs_mul, abs_of_pos two_pos]
  have := co_bound h hm hFc hb h1 h2 h3
  unfold dW; linarith

theorem lintegral_eq_ofReal (ν : Measure ℝ≥0∞) [IsProbabilityMeasure ν] (hν : ν {∞} = 0)
    {f : ℝ≥0∞ → ℝ≥0∞} {F : ℝ → ℝ} (hF : Measurable F) (h0 : ∀ y, 0 ≤ F y)
    (h1 : ∀ y, 0 ≤ y → F y ≤ 1) (hf : ∀ x, x ≠ ∞ → f x = ENNReal.ofReal (F x.toReal)) :
    ∫⁻ x, f x ∂ν = ENNReal.ofReal (∫ x, F x.toReal ∂ν) := by
  have hae : ∀ᵐ x ∂ν, f x = ENNReal.ofReal (F x.toReal) := by
    have : ∀ᵐ x ∂ν, x ≠ ∞ := by rw [ae_iff]; simpa using hν
    filter_upwards [this] with x hx using hf x hx
  have hint : Integrable (fun x : ℝ≥0∞ ↦ F x.toReal) ν :=
    Integrable.of_bound (hF.comp ENNReal.measurable_toReal).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact h1 _ ENNReal.toReal_nonneg)
  rw [lintegral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ h0 _)]

section
variable {lam mu : ℝ} {f : ℝ≥0∞ → ℝ≥0∞} {F F' F'' : ℝ → ℝ} {C : ℝ}

theorem lint_close_real (h : 0 < lam) (hm : 0 ≤ mu)
    (hFc : Continuous F) (h0 : ∀ y, 0 ≤ F y) (hle : ∀ y, 0 ≤ y → F y ≤ 1)
    (h1 : ∀ y, 0 < y → HasDerivAt F (F' y) y) (h2 : ∀ y, 0 < y → HasDerivAt F' (F'' y) y)
    (h3 : ∀ y, 0 < y → |F'' y| * (y * √y) ≤ C)
    (hf : ∀ x, x ≠ ∞ → f x = ENNReal.ofReal (F x.toReal)) :
    (∫⁻ x, f x ∂nuDLim (lam + mu) = ENNReal.ofReal (∫ x, F x.toReal ∂nuDLim (lam + mu)) ∧
      ∫⁻ x, f x ∂nuDLim lam = ENNReal.ofReal (∫ x, F x.toReal ∂nuDLim lam)) ∧
    (0 ≤ ∫ x, F x.toReal ∂nuDLim (lam + mu) ∧ 0 ≤ ∫ x, F x.toReal ∂nuDLim lam) ∧
    |∫ x, F x.toReal ∂nuDLim (lam + mu) - ∫ x, F x.toReal ∂nuDLim lam| ≤ 8 * C * dW lam mu := by
  have h' : 0 < lam + mu := by linarith
  have := nuDLim_prob h
  have := nuDLim_prob h'
  exact ⟨⟨lintegral_eq_ofReal _ (nuDLim_good h').top hFc.measurable h0 hle hf,
    lintegral_eq_ofReal _ (nuDLim_good h).top hFc.measurable h0 hle hf⟩,
    ⟨integral_nonneg fun x ↦ h0 _, integral_nonneg fun x ↦ h0 _⟩,
    co_D h hm hFc.continuousOn (Bd := 1)
      (fun y hy ↦ by rw [abs_of_nonneg (h0 y)]; exact hle y hy) h1 h2 h3⟩

theorem lint_close (h : 0 < lam) (hm : 0 ≤ mu)
    (hFc : Continuous F) (h0 : ∀ y, 0 ≤ F y) (hle : ∀ y, 0 ≤ y → F y ≤ 1)
    (h1 : ∀ y, 0 < y → HasDerivAt F (F' y) y) (h2 : ∀ y, 0 < y → HasDerivAt F' (F'' y) y)
    (h3 : ∀ y, 0 < y → |F'' y| * (y * √y) ≤ C)
    (hf : ∀ x, x ≠ ∞ → f x = ENNReal.ofReal (F x.toReal)) :
    |(∫⁻ x, f x ∂nuDLim (lam + mu)).toReal - (∫⁻ x, f x ∂nuDLim lam).toReal|
      ≤ 8 * C * dW lam mu := by
  obtain ⟨⟨e1, e2⟩, ⟨p1, p2⟩, hb⟩ := lint_close_real h hm hFc h0 hle h1 h2 h3 hf
  rw [e1, e2, ENNReal.toReal_ofReal p1, ENNReal.toReal_ofReal p2]
  exact hb

theorem lint_close_enn (h : 0 < lam) (hm : 0 ≤ mu)
    (hFc : Continuous F) (h0 : ∀ y, 0 ≤ F y) (hle : ∀ y, 0 ≤ y → F y ≤ 1)
    (h1 : ∀ y, 0 < y → HasDerivAt F (F' y) y) (h2 : ∀ y, 0 < y → HasDerivAt F' (F'' y) y)
    (h3 : ∀ y, 0 < y → |F'' y| * (y * √y) ≤ C)
    (hf : ∀ x, x ≠ ∞ → f x = ENNReal.ofReal (F x.toReal)) :
    ∫⁻ x, f x ∂nuDLim (lam + mu) ≤ ∫⁻ x, f x ∂nuDLim lam + ENNReal.ofReal (8 * C * dW lam mu) ∧
      ∫⁻ x, f x ∂nuDLim lam
        ≤ ∫⁻ x, f x ∂nuDLim (lam + mu) + ENNReal.ofReal (8 * C * dW lam mu) := by
  obtain ⟨⟨e1, e2⟩, -, hb⟩ := lint_close_real h hm hFc h0 hle h1 h2 h3 hf
  rw [e1, e2]
  rw [abs_le] at hb
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le,
    (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le⟩

end

/-- The transform of `ℓ`. -/
theorem lap_close {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {τ : ℝ} (hτ : 0 < τ) :
    |lap (nuDLim (lam + mu)) τ - lap (nuDLim lam) τ| ≤ 8 * √τ * dW lam mu := by
  have d1 : ∀ y : ℝ, HasDerivAt (fun y ↦ Real.exp (-τ * y)) (-τ * Real.exp (-τ * y)) y :=
    fun y ↦ (((hasDerivAt_id' y).const_mul (-τ)).exp).congr_deriv (by ring)
  refine lint_close h hm (F := fun y ↦ Real.exp (-τ * y)) (F' := fun y ↦ -τ * Real.exp (-τ * y))
    (F'' := fun y ↦ τ ^ 2 * Real.exp (-τ * y)) (by fun_prop) (fun y ↦ (Real.exp_pos _).le)
    (fun y hy ↦ Real.exp_le_one_iff.2 (by nlinarith)) (fun y _ ↦ d1 y)
    (fun y _ ↦ ((d1 y).const_mul (-τ)).congr_deriv (by ring)) (fun y hy ↦ expF_bound hτ hy)
    (fun x hx ↦ ee_of_ne_top τ hx)

theorem ee_iv {L : ℝ} (hL : 0 < L) (τ : ℝ) {s x : ℝ≥0∞} (hs : s ≠ ∞) (hx : x ≠ ∞) :
    ee τ (iv L (s + x)) = ENNReal.ofReal (Ec (τ * L) (s.toReal + x.toReal)) := by
  have hz : s + x ≠ ∞ := ENNReal.add_ne_top.2 ⟨hs, hx⟩
  rw [← ENNReal.toReal_add hs hx]
  generalize s + x = z at hz
  have hL0 : ENNReal.ofReal L ≠ 0 := by simpa using hL
  rcases eq_or_ne z 0 with rfl | h0
  · rw [iv, ENNReal.div_zero hL0, ee_top, ENNReal.toReal_zero, Ec_of_nonpos _ le_rfl,
      ENNReal.ofReal_zero]
  · have hp : 0 < z.toReal := ENNReal.toReal_pos h0 hz
    rw [iv, ee_of_ne_top τ (ENNReal.div_ne_top ENNReal.ofReal_ne_top h0), ENNReal.toReal_div,
      ENNReal.toReal_ofReal hL.le, Ec_of_pos _ hp]
    congr 2; ring

theorem Ec_fam {c : ℝ} (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun y ↦ Ec c (s + y)) ∧ (∀ y, 0 ≤ Ec c (s + y)) ∧
    (∀ y, 0 ≤ y → Ec c (s + y) ≤ 1) ∧
    (∀ y, 0 < y → HasDerivAt (fun y ↦ Ec c (s + y)) (G1 c s y) y) ∧
    (∀ y, 0 < y → HasDerivAt (G1 c s) (G2 c s y) y) ∧
    (∀ y, 0 < y → |G2 c s y| * (y * √y) ≤ 3 / √c) :=
  ⟨(continuous_Ec hc).comp (by fun_prop), fun y ↦ Ec_nonneg _ _, fun y _ ↦ Ec_le_one hc.le _,
    fun y hy ↦ hasDerivAt_Ec c hs hy, fun y hy ↦ hasDerivAt_G1 c (by linarith),
    fun y hy ↦ G2_bound hc hs hy⟩

theorem Lap_Jlaw (L τ : ℝ) (ν : Measure ℝ≥0∞) :
    Lap (Jlaw L ν) τ = ∫⁻ x, ee τ (iv L x) ∂ν := by
  rw [Lap, Jlaw, lintegral_map (measurable_ee_right τ) (measurable_iv L)]

/-- The transform of `L/ℓ`. -/
theorem lapJ_close {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) :
    |lap (Jlaw L (nuDLim (lam + mu))) τ - lap (Jlaw L (nuDLim lam)) τ|
      ≤ 8 * (3 / √(τ * L)) * dW lam mu := by
  obtain ⟨a, b, c, d, e, g⟩ := Ec_fam (c := τ * L) (by positivity) (le_refl (0 : ℝ))
  simp only [lap, Lap_Jlaw]
  refine lint_close h hm a b c d e g fun x hx ↦ ?_
  have := ee_iv hL τ ENNReal.zero_ne_top hx
  simpa using this

theorem sumI_close (ν ν' : Measure ℝ≥0∞) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) {δ : ℝ≥0∞}
    (H : ∀ s, ∫⁻ l, f (s + l) ∂ν ≤ ∫⁻ l, f (s + l) ∂ν' + δ) :
    ∀ (k : ℕ) (s : ℝ≥0∞),
      sumI ν k (fun t ↦ f (s + t)) ≤ sumI ν' k (fun t ↦ f (s + t)) + k * δ
  | 0, s => by simp [sumI_zero]
  | k + 1, s => by
    have hfs : ∀ s, Measurable fun t ↦ f (s + t) := fun s ↦
      hf.comp (measurable_const.add measurable_id)
    rw [sumI_succ ν k (hfs s), sumI_succ ν' k (hfs s)]
    have s1 : ∫⁻ x, sumI ν k (fun t ↦ f (s + (x + t))) ∂ν
        ≤ ∫⁻ x, sumI ν' k (fun t ↦ f (s + (x + t))) ∂ν + k * δ := by
      calc ∫⁻ x, sumI ν k (fun t ↦ f (s + (x + t))) ∂ν
          ≤ ∫⁻ x, (sumI ν' k (fun t ↦ f (s + (x + t))) + k * δ) ∂ν :=
            lintegral_mono fun x ↦ by
              have := sumI_close ν ν' hf H k (s + x)
              simpa [add_assoc] using this
        _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
    have hmeas : Measurable fun p : ℝ≥0∞ × (Fin k → ℝ≥0∞) ↦ f (s + (p.1 + ∑ i, p.2 i)) :=
      hf.comp (measurable_const.add (measurable_fst.add
        ((measurable_finSum k).comp measurable_snd)))
    have s2 : ∫⁻ x, sumI ν' k (fun t ↦ f (s + (x + t))) ∂ν
        ≤ ∫⁻ x, sumI ν' k (fun t ↦ f (s + (x + t))) ∂ν' + δ := by
      unfold sumI
      rw [lintegral_lintegral_swap hmeas.aemeasurable,
        lintegral_lintegral_swap (μ := ν') hmeas.aemeasurable]
      calc ∫⁻ y, ∫⁻ x, f (s + (x + ∑ i, y i)) ∂ν ∂iid ν' k
          ≤ ∫⁻ y, (∫⁻ x, f (s + (x + ∑ i, y i)) ∂ν' + δ) ∂iid ν' k :=
            lintegral_mono fun y ↦ by
              have e : ∀ x, s + (x + ∑ i, y i) = (s + ∑ i, y i) + x := fun x ↦ by ring
              simp_rw [e]
              exact H _
        _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
    calc ∫⁻ x, sumI ν k (fun t ↦ f (s + (x + t))) ∂ν
        ≤ ∫⁻ x, sumI ν' k (fun t ↦ f (s + (x + t))) ∂ν' + δ + k * δ :=
          s1.trans (add_le_add s2 le_rfl)
      _ = _ := by push_cast; ring

theorem Lap_Ulaw (L τ : ℝ) (ν : Measure ℝ≥0∞) :
    Lap (Ulaw L ν) τ = ∑' k, poWe L k * sumI ν k (fun t ↦ ee τ (iv L t)) := by
  rw [Lap, Ulaw, lintegral_map (measurable_ee_right τ) (measurable_iv L),
    lintegral_csum L ν (f := fun t ↦ ee τ (iv L t))
      ((measurable_ee_right τ).comp (measurable_iv L))]

theorem sumI_dirac : ∀ (k : ℕ) (c : ℝ≥0∞),
    sumI (Measure.dirac 1) k (fun t ↦ c + t) = c + k
  | 0, c => by simp [sumI_zero]
  | k + 1, c => by
    rw [sumI_succ _ k (f := fun t ↦ c + t) (measurable_const.add measurable_id), lintegral_dirac]
    have := sumI_dirac k (c + 1)
    simp only [add_assoc] at this
    rw [this]; push_cast; ring

theorem tsum_poWe_mul {L : ℝ} (hL : 0 ≤ L) : ∑' k, poWe L k * (k : ℝ≥0∞) = ENNReal.ofReal L := by
  have h1 := lintegral_csum_id hL (Measure.dirac 1)
  rw [lintegral_csum L _ (f := fun s ↦ s) measurable_id] at h1
  have h2 : ∀ k, sumI (Measure.dirac 1) k (fun s ↦ s) = k := fun k ↦ by
    simpa using sumI_dirac k 0
  simp_rw [h2] at h1
  simpa using h1

theorem Ulaw_close {L : ℝ} (hL : 0 ≤ L) (τ : ℝ) (ν ν' : Measure ℝ≥0∞) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {δ : ℝ≥0∞}
    (H : ∀ s, ∫⁻ l, ee τ (iv L (s + l)) ∂ν ≤ ∫⁻ l, ee τ (iv L (s + l)) ∂ν' + δ) :
    Lap (Ulaw L ν) τ ≤ Lap (Ulaw L ν') τ + ENNReal.ofReal L * δ := by
  rw [Lap_Ulaw, Lap_Ulaw, ← tsum_poWe_mul hL, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  have := sumI_close ν ν' (f := fun t ↦ ee τ (iv L t))
    ((measurable_ee_right τ).comp (measurable_iv L)) H k 0
  simp only [zero_add] at this
  calc poWe L k * sumI ν k (fun t ↦ ee τ (iv L t))
      ≤ poWe L k * (sumI ν' k (fun t ↦ ee τ (iv L t)) + k * δ) := by gcongr
    _ = _ := by ring

theorem toReal_close {a b : ℝ≥0∞} {δ : ℝ} (hδ : 0 ≤ δ) (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h1 : a ≤ b + ENNReal.ofReal δ) (h2 : b ≤ a + ENNReal.ofReal δ) :
    |a.toReal - b.toReal| ≤ δ := by
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at e1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ] at e2
  rw [abs_le]; constructor <;> linarith

/-- The transform of `L/σ`. -/
theorem lapU_close {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) :
    |lap (Ulaw L (nuDLim (lam + mu))) τ - lap (Ulaw L (nuDLim lam)) τ|
      ≤ L * (8 * (3 / √(τ * L)) * dW lam mu) := by
  have h' : 0 < lam + mu := by linarith
  have := nuDLim_prob h
  have := nuDLim_prob h'
  have := Ulaw_prob hL.le (nuDLim lam)
  have := Ulaw_prob hL.le (nuDLim (lam + mu))
  have hδ : 0 ≤ 8 * (3 / √(τ * L)) * dW lam mu :=
    mul_nonneg (by positivity) (dW_nonneg h hm)
  have H : ∀ s : ℝ≥0∞,
      ∫⁻ l, ee τ (iv L (s + l)) ∂nuDLim (lam + mu) ≤ ∫⁻ l, ee τ (iv L (s + l)) ∂nuDLim lam
          + ENNReal.ofReal (8 * (3 / √(τ * L)) * dW lam mu) ∧
      ∫⁻ l, ee τ (iv L (s + l)) ∂nuDLim lam ≤ ∫⁻ l, ee τ (iv L (s + l)) ∂nuDLim (lam + mu)
          + ENNReal.ofReal (8 * (3 / √(τ * L)) * dW lam mu) := fun s ↦ by
    rcases eq_or_ne s ∞ with rfl | hs
    · simp
    · obtain ⟨a, b, c, d, e, g⟩ := Ec_fam (c := τ * L) (by positivity)
        (ENNReal.toReal_nonneg (a := s))
      exact lint_close_enn h hm a b c d e g fun x hx ↦ ee_iv hL τ hs hx
  have u1 := Ulaw_close hL.le τ _ _ fun s ↦ (H s).1
  have u2 := Ulaw_close hL.le τ _ _ fun s ↦ (H s).2
  rw [← ENNReal.ofReal_mul hL.le] at u1 u2
  exact toReal_close (mul_nonneg hL.le hδ)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Lap_le_one _ hτ.le))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (Lap_le_one _ hτ.le)) u1 u2

theorem exp_lip {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) : |Real.exp x - Real.exp y| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  have h1 := Real.add_one_le_exp (x - y)
  have h2 : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp y ≤ 1 := Real.exp_le_one_iff.2 hy
  have h4 := Real.exp_pos y
  have h5 := Real.exp_le_exp.2 hxy
  rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), h2]
  nlinarith [Real.exp_pos (x - y)]

/-- The transform of `σ`. -/
theorem lapS_close {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) :
    |lap (csum L (nuDLim (lam + mu))) τ - lap (csum L (nuDLim lam)) τ|
      ≤ L * (8 * √τ * dW lam mu) := by
  have h' : 0 < lam + mu := by linarith
  have := nuDLim_prob h
  have := nuDLim_prob h'
  rw [lap_csum hL.le _ hτ.le, lap_csum hL.le _ hτ.le]
  have a1 := lap_le_one (nuDLim lam) hτ.le
  have a2 := lap_le_one (nuDLim (lam + mu)) hτ.le
  refine (exp_lip (by nlinarith) (by nlinarith)).trans ?_
  have : -L * (1 - lap (nuDLim (lam + mu)) τ) - -L * (1 - lap (nuDLim lam) τ)
      = L * (lap (nuDLim (lam + mu)) τ - lap (nuDLim lam) τ) := by ring
  rw [this, abs_mul, abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left (lap_close h hm hτ) hL.le

end LatinAsymptotics
