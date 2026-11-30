import LatinAsymptotics.Tree.Bridge
import LatinAsymptotics.Tree.PoCompare

/-!
# The cost of the cavity rule is at most the truncated posterior entropy

`costP r m ε lam ≤ -log (1 - ε) + cB lam r (log (m / ε))`, where `cB` is the truncated
conditional entropy `E min(B, log (1 + σ / u))` of the paper, written with two independent
likelihood ratios of heights `r` and `r + 1`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

theorem frac_toReal {c t : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) (ht : t ≠ ∞) :
    ((1 + t * c⁻¹)⁻¹).toReal = c.toReal / (c.toReal + t.toReal) := by
  have hc' : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
  have h1 : t * c⁻¹ ≠ ∞ := ENNReal.mul_ne_top ht (ENNReal.inv_ne_top.2 hc0)
  rw [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top h1, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_one]
  have := ENNReal.toReal_nonneg (a := t)
  field_simp

theorem wsum_le : ∀ (zs : List ℝ≥0∞) (c : ℝ≥0∞), c ≠ 0 → zs.sum ≠ ∞ →
    ((1 + zs.sum * c⁻¹)⁻¹).toReal + wsum c zs ≤ 1
  | [], c, _, _ => by simp [wsum]
  | z :: zs, c, hc0, hs => by
    rw [List.sum_cons] at hs
    obtain ⟨hz, hs'⟩ := ENNReal.add_ne_top.1 hs
    have ih := wsum_le zs (c + z) (by simp [hc0]) hs'
    have key : ((1 + (z + zs.sum) * c⁻¹)⁻¹).toReal + ((1 + (c + zs.sum) * z⁻¹)⁻¹).toReal
        ≤ ((1 + zs.sum * (c + z)⁻¹)⁻¹).toReal := by
      by_cases hc : c = ∞
      · subst hc
        have : (∞ + zs.sum) * z⁻¹ = ∞ := by
          rw [top_add]
          exact ENNReal.top_mul (ENNReal.inv_ne_zero.2 hz)
        rw [this]
        simp
      · by_cases hz0 : z = 0
        · subst hz0
          have : (c + zs.sum) * (0 : ℝ≥0∞)⁻¹ = ∞ := by
            rw [ENNReal.inv_zero]
            exact ENNReal.mul_top (by simp [hc0])
          rw [this]
          simp
        · have hc' : 0 < c.toReal := ENNReal.toReal_pos hc0 hc
          have hz' : 0 < z.toReal := ENNReal.toReal_pos hz0 hz
          have hS := ENNReal.toReal_nonneg (a := zs.sum)
          rw [frac_toReal hc0 hc (ENNReal.add_ne_top.2 ⟨hz, hs'⟩),
            frac_toReal hz0 hz (ENNReal.add_ne_top.2 ⟨hc, hs'⟩),
            frac_toReal (by simp [hc0]) (ENNReal.add_ne_top.2 ⟨hc, hz⟩) hs',
            ENNReal.toReal_add hz hs', ENNReal.toReal_add hc hs', ENNReal.toReal_add hc hz]
          apply le_of_eq
          field_simp
          ring
    simp only [List.sum_cons, wsum]
    linarith

/-- `-log` of the posterior probability of the partner, in terms of the message `x` of the
partner and the sum `t` of the other messages. -/
noncomputable def psi (x t : ℝ≥0∞) : ℝ := -Real.log ((1 + t * x⁻¹)⁻¹).toReal

theorem psi_nonneg (x t : ℝ≥0∞) : 0 ≤ psi x t := by
  have : (1 + t * x⁻¹)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
  have h := ENNReal.toReal_mono ENNReal.one_ne_top this
  rw [ENNReal.toReal_one] at h
  exact neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg h)

theorem measurable_psi : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ psi p.1 p.2 :=
by
  have h0 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.2 * p.1⁻¹ :=
    Measurable.mul measurable_snd (Measurable.inv measurable_fst)
  have h1 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ (1 + p.2 * p.1⁻¹)⁻¹ :=
    Measurable.inv (Measurable.add measurable_const h0)
  have h2 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ ((1 + p.2 * p.1⁻¹)⁻¹).toReal :=
    ENNReal.measurable_toReal.comp h1
  have h3 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ Real.log ((1 + p.2 * p.1⁻¹)⁻¹).toReal :=
    Real.measurable_log.comp h2
  exact h3.neg

theorem measurable_psi_div (c : ℝ≥0∞) :
    Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ psi p.1 (c / p.2) := by
  have hd : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ c / p.2 :=
    Measurable.div measurable_const measurable_snd
  have h0 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ c / p.2 * p.1⁻¹ :=
    Measurable.mul hd (Measurable.inv measurable_fst)
  have h1 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ (1 + c / p.2 * p.1⁻¹)⁻¹ :=
    Measurable.inv (Measurable.add measurable_const h0)
  have h2 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ ((1 + c / p.2 * p.1⁻¹)⁻¹).toReal :=
    ENNReal.measurable_toReal.comp h1
  have h3 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦
      Real.log ((1 + c / p.2 * p.1⁻¹)⁻¹).toReal := Real.measurable_log.comp h2
  exact h3.neg

theorem rootCost_le_psi {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {x : ℝ≥0∞}
    {zs : List ℝ≥0∞} (hx : x ≠ 0) (hs : zs.sum ≠ ∞) :
    rootCost m ε x zs ≤ -Real.log (1 - ε) + psi x zs.sum := by
  have h1 : 0 < 1 - ε := by linarith
  have hc0 : 0 ≤ -Real.log (1 - ε) := neg_nonneg.2 (Real.log_nonpos h1.le (by linarith))
  unfold rootCost
  split_ifs with hm
  · set p := ((1 + zs.sum * x⁻¹)⁻¹).toReal with hp
    have hp0 : 0 < p := by
      refine ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 ?_) (ENNReal.inv_ne_top.2 (by simp))
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top hs (ENNReal.inv_ne_top.2 hx)⟩
    have hw := wsum_le zs x hx hs
    have hmax : max 1 (p + wsum x zs) = 1 := max_eq_left hw
    rw [hmax, div_one]
    have hn : 0 ≤ ε / ((zs.length + 1 : ℕ) : ℝ) := by positivity
    have : psi x zs.sum = -Real.log p := rfl
    rw [this, ← neg_add, ← Real.log_mul h1.ne' hp0.ne', neg_le_neg_iff]
    exact Real.log_le_log (mul_pos h1 hp0) (by linarith)
  · exact add_nonneg hc0 (psi_nonneg _ _)

attribute [irreducible] psi

theorem Law.IsProb.listK_mono {L : Law} (hL : L.IsProb) {B : ℝ} : ∀ (k : ℕ)
    (F G : List ℝ≥0∞ → ℝ), (∀ zs, |F zs| ≤ B) → (∀ zs, |G zs| ≤ B) → (∀ zs, F zs ≤ G zs) →
      L.listK k F ≤ L.listK k G
  | 0, _, _, _, _, h => h []
  | k + 1, _, _, hF, hG, h =>
    hL.mono _ _ (hL.listK_bdd k hF) (hL.listK_bdd k hG) fun _ ↦
      hL.listK_mono k _ _ (fun _ ↦ hF _) (fun _ ↦ hG _) fun _ ↦ h _

/-- The truncated conditional entropy of the partner of the root given the tree up to
depth `r + 1`. -/
noncomputable def cB (lam : ℝ) (r : ℕ) (B : ℝ) : ℝ :=
  ∫ x, ∫ u, min B (psi x (ENNReal.ofReal lam / u)) ∂nuU lam (r + 1) ∂nuU lam r

theorem scl_inv {lam : ℝ} (h : 0 < lam) (j : ℕ) (u : ℝ≥0∞) :
    (scl lam (j + 1) * u)⁻¹ = scl lam j * (ENNReal.ofReal lam / u) := by
  obtain ⟨h0, h1⟩ := scl_ne h j
  obtain ⟨h0', h1'⟩ := scl_ne h (j + 1)
  rw [ENNReal.mul_inv (Or.inl h0') (Or.inl h1'), scl, inv_inv, div_eq_mul_inv]
  ring

theorem psi_scale {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ∞) (x t : ℝ≥0∞) :
    psi (c * x) (c * t) = psi x t := by
  unfold psi
  rw [ENNReal.mul_inv (Or.inl h0) (Or.inl h1), mul_mul_mul_comm,
    ENNReal.mul_inv_cancel h0 h1, one_mul]

/-- The cost of the cavity rule is at most the truncated posterior entropy. -/
theorem costP_le {lam : ℝ} (hlam : 0 < lam) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (r m : ℕ) :
    costP r m ε lam ≤ -Real.log (1 - ε) + cB lam r (Real.log (m / ε)) := by
  set B := Real.log (m / ε) with hB
  set c0 := -Real.log (1 - ε) with hc0
  have h1ε : 0 < 1 - ε := by linarith
  have hc0' : 0 ≤ c0 := neg_nonneg.2 (Real.log_nonpos h1ε.le (by linarith))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (rootCost_abs_le (m := m) hε0 hε1.le 0 [])
  -- the dominating function
  set h : ℝ≥0∞ → ℝ≥0∞ → ℝ := fun x t ↦
    if x ≠ 0 ∧ t ≠ ∞ then c0 + min B (psi x t) else B with hh
  have hhb : ∀ x t, |h x t| ≤ c0 + B := fun x t ↦ by
    simp only [hh]
    split_ifs
    · rw [abs_of_nonneg (add_nonneg hc0' (le_min hB0 (psi_nonneg _ _)))]
      linarith [min_le_left B (psi x t)]
    · rw [abs_of_nonneg hB0]
      linarith
  have hle : ∀ x zs, rootCost m ε x zs ≤ h x zs.sum := fun x zs ↦ by
    have hb := (abs_le.1 (rootCost_abs_le (m := m) hε0 hε1.le x zs)).2
    simp only [hh]
    split_ifs with hg
    · have := rootCost_le_psi (m := m) hε0 hε1 hg.1 hg.2
      rcases le_total B (psi x zs.sum) with hc | hc
      · rw [min_eq_left hc]; linarith
      · rw [min_eq_right hc]; exact this
    · exact hb
  have hhm : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ h p.1 p.2 := by
    refine Measurable.ite ?_ (measurable_const.add (measurable_const.min measurable_psi))
      measurable_const
    exact ((measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage measurable_fst).inter
      ((measurableSet_singleton (∞ : ℝ≥0∞)).compl.preimage measurable_snd)
  obtain ⟨hcp, hcc, hsp, hsn⟩ := msgLawP_isProb hlam.le r
  obtain ⟨_, _, rsp, _⟩ := msgLawP_rep hlam r
  obtain ⟨rcp, _, _, _⟩ := msgLawP_rep hlam (r + 1)
  obtain ⟨pU, _⟩ := nu_prob hlam.le r
  obtain ⟨pU', _⟩ := nu_prob hlam.le (r + 1)
  have hBm : ∀ x zs, |rootCost m ε x zs| ≤ c0 + B := fun x zs ↦
    (rootCost_abs_le hε0 hε1.le x zs).trans (by linarith)
  -- step 1: monotonicity
  have s1 : costP r m ε lam
      ≤ (msgLawP lam r).sp fun x ↦ (msgLawP lam r).sn.poList lam fun zs ↦ h x zs.sum := by
    have e : ∀ (F : ℝ≥0∞ → List ℝ≥0∞ → ℝ), (∀ x zs, |F x zs| ≤ c0 + B) →
        ∀ x, |(msgLawP lam r).sn.poList lam (F x)| ≤ c0 + B := fun F hF x ↦ by
      have hk : ∀ k, |(msgLawP lam r).sn.listK k (F x)| ≤ c0 + B := fun k ↦
        hsn.listK_abs_le k _ (hF x)
      have hsm := poW_mul_summable hlam.le hk
      have h1 := norm_tsum_le_tsum_norm hsm.norm
      have h2 : ∑' k, ‖poW lam k * (msgLawP lam r).sn.listK k (F x)‖
          ≤ ∑' k, poW lam k * (c0 + B) :=
        hsm.norm.tsum_le_tsum (fun k ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poW_nonneg hlam.le k)]
          exact mul_le_mul_of_nonneg_left (hk k) (poW_nonneg hlam.le k))
          ((poW_summable lam).mul_right _)
      rw [tsum_mul_right, poW_tsum, one_mul] at h2
      exact h1.trans h2
    refine hsp.mono _ _ ⟨_, e _ hBm⟩ ⟨_, e _ fun x zs ↦ hhb x _⟩ fun x ↦ ?_
    refine (poW_mul_summable hlam.le fun k ↦ hsn.listK_abs_le k _ (hBm x)).tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_left (hsn.listK_mono k _ _ (hBm x) (fun zs ↦ hhb x _)
        (hle x)) (poW_nonneg hlam.le k))
      (poW_mul_summable hlam.le fun k ↦ hsn.listK_abs_le k _ fun zs ↦ hhb x _)
  -- step 2: the functional is an integral
  have s2 : ((msgLawP lam r).sp fun x ↦ (msgLawP lam r).sn.poList lam fun zs ↦ h x zs.sum)
      = ∫ x, ∫ u, h (scl lam r * x) (scl lam (r + 1) * u)⁻¹ ∂nuU lam (r + 1) ∂nuU lam r := by
    have e1 : ∀ x, ((msgLawP lam r).sn.poList lam fun zs ↦ h x zs.sum)
        = ∫ u, h x (scl lam (r + 1) * u)⁻¹ ∂nuU lam (r + 1) := fun x ↦ by
      have hm : Measurable fun u ↦ h x u⁻¹ :=
        (hhm.comp measurable_prodMk_left).comp measurable_inv
      rw [← rcp _ hm ⟨_, fun u ↦ hhb x _⟩]
      show _ = (msgLawP lam r).sn.poSum lam fun y ↦ h x y⁻¹⁻¹
      simp only [inv_inv, Law.poSum, Law.poList, Law.sumN_eq_listK]
    simp_rw [e1]
    have hm2 : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ h p.1 (scl lam (r + 1) * p.2)⁻¹ :=
      hhm.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd).inv)
    have hm : Measurable fun x ↦ ∫ u, h x (scl lam (r + 1) * u)⁻¹ ∂nuU lam (r + 1) :=
      hm2.stronglyMeasurable.integral_prod_right'.measurable
    have hbd : Bdd fun x ↦ ∫ u, h x (scl lam (r + 1) * u)⁻¹ ∂nuU lam (r + 1) := by
      refine ⟨c0 + B, fun x ↦ ?_⟩
      have := norm_integral_le_of_norm_le_const (μ := nuU lam (r + 1))
        (f := fun u ↦ h x (scl lam (r + 1) * u)⁻¹) (C := c0 + B)
        (Filter.Eventually.of_forall fun u ↦ hhb x _)
      simpa using this
    exact rsp _ hm hbd
  -- step 3: almost surely the messages are good
  have hU0 : ∀ j, ∀ᵐ x ∂nuU lam j, x ≠ 0 := fun j ↦ by
    rw [ae_iff]
    simpa using (nu_consistent hlam j).pos measurable_id
  obtain ⟨hs0, hs1⟩ := scl_ne hlam r
  obtain ⟨hs0', hs1'⟩ := scl_ne hlam (r + 1)
  have s3 : ∫ x, ∫ u, h (scl lam r * x) (scl lam (r + 1) * u)⁻¹ ∂nuU lam (r + 1) ∂nuU lam r
      = ∫ x, ∫ u, (c0 + min B (psi x (ENNReal.ofReal lam / u))) ∂nuU lam (r + 1)
          ∂nuU lam r := by
    refine integral_congr_ae ?_
    filter_upwards [hU0 r] with x hx
    refine integral_congr_ae ?_
    filter_upwards [hU0 (r + 1)] with u hu
    have hg : scl lam r * x ≠ 0 ∧ (scl lam (r + 1) * u)⁻¹ ≠ ∞ :=
      ⟨mul_ne_zero hs0 hx, ENNReal.inv_ne_top.2 (mul_ne_zero hs0' hu)⟩
    simp only [hh, if_pos hg]
    rw [scl_inv hlam, psi_scale hs0 hs1]
  rw [s2, s3] at s1
  refine s1.trans (le_of_eq ?_)
  have hmin : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ min B (psi p.1 (ENNReal.ofReal lam / p.2)) := by
    exact Measurable.min measurable_const (measurable_psi_div _)
  have hbm : ∀ x u, |min B (psi x (ENNReal.ofReal lam / u))| ≤ B := fun x u ↦ by
    rw [abs_of_nonneg (le_min hB0 (psi_nonneg _ _))]
    exact min_le_left _ _
  have e2 : ∀ x, ∫ u, (c0 + min B (psi x (ENNReal.ofReal lam / u))) ∂nuU lam (r + 1)
      = c0 + ∫ u, min B (psi x (ENNReal.ofReal lam / u)) ∂nuU lam (r + 1) := fun x ↦ by
    rw [integral_add (integrable_const _) (Bdd.integrable ⟨B, hbm x⟩
      (hmin.comp measurable_prodMk_left) _)]
    simp
  simp_rw [e2]
  have hint : Integrable (fun x ↦ ∫ u, min B (psi x (ENNReal.ofReal lam / u))
      ∂nuU lam (r + 1)) (nuU lam r) := by
    refine Bdd.integrable ⟨B, fun x ↦ ?_⟩
      hmin.stronglyMeasurable.integral_prod_right'.measurable _
    have := norm_integral_le_of_norm_le_const (μ := nuU lam (r + 1))
      (f := fun u ↦ min B (psi x (ENNReal.ofReal lam / u))) (C := B)
      (Filter.Eventually.of_forall fun u ↦ hbm x u)
    simpa using this
  rw [integral_add (integrable_const _) hint]
  simp [cB]

end LatinAsymptotics
