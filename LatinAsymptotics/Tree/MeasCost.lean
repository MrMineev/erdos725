import LatinAsymptotics.Tree.Cost

/-!
# The cost of the cavity rule on the Poisson tree is measurable in the rate
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

/-- A family of laws indexed by the rate that depends measurably on the rate. -/
structure MF (L : ℝ → Law) : Prop where
  prob : ∀ a, (L a).IsProb
  meas : ∀ (α : Type) [MeasurableSpace α] (g : α → ℝ) (F : α × ℝ≥0∞ → ℝ), Measurable g →
    Measurable F → Bdd F → Measurable fun a ↦ L (g a) fun x ↦ F (a, x)

theorem measurable_tsum_real {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ}
    (hf : ∀ k, Measurable (f k)) (hs : ∀ a, Summable fun k ↦ f k a) :
    Measurable fun a ↦ ∑' k, f k a :=
  measurable_of_tendsto_metrizable (f := fun n a ↦ ∑ k ∈ Finset.range n, f k a)
    (fun n ↦ Finset.measurable_sum _ fun k _ ↦ hf k)
    (tendsto_pi_nhds.2 fun a ↦ (hs a).hasSum.tendsto_sum_nat)

theorem measurable_poW_abs (k : ℕ) : Measurable fun l : ℝ ↦ poW |l| k :=
  (by unfold poW; fun_prop : Continuous fun l : ℝ ↦ poW |l| k).measurable

theorem poW_tsum_abs_le {lam : ℝ} (h : 0 ≤ lam) {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B) :
    |∑' k, poW lam k * a k| ≤ B := by
  have hsm := poW_mul_summable h ha
  have h1 := norm_tsum_le_tsum_norm hsm.norm
  have h2 : ∑' k, ‖poW lam k * a k‖ ≤ ∑' k, poW lam k * B :=
    hsm.norm.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poW_nonneg h k)]
      exact mul_le_mul_of_nonneg_left (ha k) (poW_nonneg h k))
      ((poW_summable lam).mul_right _)
  rw [tsum_mul_right, poW_tsum, one_mul] at h2
  exact h1.trans h2

namespace MF
variable {L K : ℝ → Law}

theorem sumN (h : MF L) : ∀ k, MF fun a ↦ (L a).sumN k
  | 0 => ⟨fun a ↦ (h.prob a).sumN 0, fun α _ g F hg hF hb ↦ by
      show Measurable fun a ↦ F (a, 0)
      exact hF.comp (measurable_id.prodMk measurable_const)⟩
  | k + 1 => ⟨fun a ↦ (h.prob a).sumN _, fun α _ g F hg hF hb ↦ by
      obtain ⟨B, hB⟩ := hb
      have ih := (MF.sumN h k).meas (α × ℝ≥0∞) (fun p ↦ g p.1)
        (fun q ↦ F (q.1.1, q.1.2 + q.2)) (hg.comp measurable_fst)
        (hF.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).add measurable_snd))) ⟨B, fun q ↦ hB _⟩
      exact h.meas α g (fun p ↦ (L (g p.1)).sumN k fun y ↦ F (p.1, p.2 + y)) hg ih
        ⟨B, fun p ↦ ((h.prob _).sumN k).abs_le fun y ↦ hB _⟩⟩

theorem poSum (h : MF L) : MF fun a ↦ (L a).poSum |a| :=
  ⟨fun a ↦ (h.prob a).poSum (abs_nonneg a), fun α _ g F hg hF hb ↦ by
    obtain ⟨B, hB⟩ := hb
    show Measurable fun a ↦ ∑' k, poW |g a| k * (L (g a)).sumN k fun x ↦ F (a, x)
    exact measurable_tsum_real
      (fun k ↦ ((measurable_poW_abs k).comp hg).mul ((h.sumN k).meas α g F hg hF ⟨B, hB⟩))
      fun a ↦ poW_mul_summable (abs_nonneg _) fun k ↦ ((h.prob _).sumN k).abs_le fun x ↦ hB _⟩

theorem map (h : MF L) {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Measurable φ) :
    MF fun a f ↦ L a fun x ↦ f (φ x) :=
  ⟨fun a ↦ (h.prob a).map φ, fun α _ g F hg hF hb ↦ by
    obtain ⟨B, hB⟩ := hb
    exact h.meas α g (fun p ↦ F (p.1, φ p.2)) hg
      (hF.comp (measurable_fst.prodMk (hφ.comp measurable_snd))) ⟨B, fun p ↦ hB _⟩⟩

theorem bind (hL : MF L) (hK : MF K) {φ : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (hφ : Measurable φ) :
    MF fun a f ↦ L a fun x ↦ K a fun y ↦ f (φ (x, y)) :=
  ⟨fun a ↦ (hL.prob a).bind (K := fun x f ↦ K a fun y ↦ f (φ (x, y)))
      fun x ↦ (hK.prob a).map _, fun α _ g F hg hF hb ↦ by
    obtain ⟨B, hB⟩ := hb
    have ih := hK.meas (α × ℝ≥0∞) (fun p ↦ g p.1) (fun q ↦ F (q.1.1, φ (q.1.2, q.2)))
      (hg.comp measurable_fst)
      (hF.comp ((measurable_fst.comp measurable_fst).prodMk
        (hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
      ⟨B, fun q ↦ hB _⟩
    exact hL.meas α g (fun p ↦ K (g p.1) fun y ↦ F (p.1, φ (p.2, y))) hg ih
      ⟨B, fun p ↦ (hK.prob _).abs_le fun y ↦ hB _⟩⟩

end MF

/-- Measurability of a function of a parameter and of a list of length `k`. -/
def ML : (k : ℕ) → (α : Type) → [MeasurableSpace α] → (α → List ℝ≥0∞ → ℝ) → Prop
  | 0, _, _, H => Measurable fun a ↦ H a []
  | k + 1, α, _, H => ML k (α × ℝ≥0∞) fun p ys ↦ H p.1 (p.2 :: ys)

theorem MF.listK {L : ℝ → Law} (h : MF L) : ∀ (k : ℕ) (α : Type) [MeasurableSpace α]
    (g : α → ℝ) (H : α → List ℝ≥0∞ → ℝ), Measurable g → ML k α H →
    (∃ B, ∀ a zs, |H a zs| ≤ B) → Measurable fun a ↦ (L (g a)).listK k (H a)
  | 0, α, _, g, H, _, hH, _ => hH
  | k + 1, α, _, g, H, hg, hH, ⟨B, hB⟩ => by
    have ih := MF.listK h k (α × ℝ≥0∞) (fun p ↦ g p.1) (fun p ys ↦ H p.1 (p.2 :: ys))
      (hg.comp measurable_fst) hH ⟨B, fun p ys ↦ hB _ _⟩
    exact h.meas α g (fun p ↦ (L (g p.1)).listK k fun ys ↦ H p.1 (p.2 :: ys)) hg ih
      ⟨B, fun p ↦ (h.prob _).listK_abs_le k _ fun ys ↦ hB _ _⟩

theorem ML_of : ∀ (k : ℕ) (α : Type) [MeasurableSpace α] (Φ : α × ℕ × ℝ≥0∞ × ℝ → ℝ)
    (c : α → ℝ≥0∞), Measurable Φ → Measurable c →
    ML k α fun a ys ↦ Φ (a, ys.length, ys.sum, wsum (c a) ys)
  | 0, α, _, Φ, c, hΦ, _ => by
    show Measurable fun a ↦ Φ (a, ([] : List ℝ≥0∞).length, ([] : List ℝ≥0∞).sum, wsum (c a) [])
    simp only [List.length_nil, List.sum_nil, wsum]
    exact hΦ.comp (measurable_id.prodMk measurable_const)
  | k + 1, α, _, Φ, c, hΦ, hc => by
    show ML k (α × ℝ≥0∞) fun p ys ↦
      Φ (p.1, (p.2 :: ys).length, (p.2 :: ys).sum, wsum (c p.1) (p.2 :: ys))
    set Φ' : (α × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ → ℝ := fun q ↦ Φ (q.1.1, q.2.1 + 1, q.1.2 + q.2.2.1,
      ((1 + (c q.1.1 + q.2.2.1) * q.1.2⁻¹)⁻¹).toReal + q.2.2.2) with hΦ'
    have e : (fun (p : α × ℝ≥0∞) (ys : List ℝ≥0∞) ↦
        Φ (p.1, (p.2 :: ys).length, (p.2 :: ys).sum, wsum (c p.1) (p.2 :: ys)))
        = fun p ys ↦ Φ' (p, ys.length, ys.sum, wsum (c p.1 + p.2) ys) := by
      funext p ys
      simp [hΦ', wsum]
    rw [e]
    refine ML_of k (α × ℝ≥0∞) Φ' (fun p ↦ c p.1 + p.2) ?_
      ((hc.comp measurable_fst).add measurable_snd)
    have m1 : Measurable fun q : (α × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.2.1 + 1 :=
      (Measurable.of_discrete (f := fun n : ℕ ↦ n + 1)).comp (measurable_fst.comp measurable_snd)
    have ms : Measurable fun q : (α × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have mx : Measurable fun q : (α × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.1.2 :=
      measurable_snd.comp measurable_fst
    have mc : Measurable fun q : (α × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ c q.1.1 :=
      hc.comp (measurable_fst.comp measurable_fst)
    have mw : Measurable fun q : (α × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact hΦ.comp ((measurable_fst.comp measurable_fst).prodMk (m1.prodMk ((mx.add ms).prodMk
      ((((measurable_const.add ((mc.add ms).mul mx.inv)).inv).ennreal_toReal).add mw))))

/-- The four families of Poisson message laws are measurable in the rate. -/
theorem msgLawP_MF : ∀ j : ℕ,
    MF (fun a ↦ (msgLawP |a| j).cp) ∧ MF (fun a ↦ (msgLawP |a| j).cc) ∧
      MF (fun a ↦ (msgLawP |a| j).sp) ∧ MF (fun a ↦ (msgLawP |a| j).sn)
  | 0 => by
    have : MF fun (_ : ℝ) (f : ℝ≥0∞ → ℝ) ↦ f 1 :=
      ⟨fun _ ↦ .dirac 1, fun α _ g F hg hF hb ↦ hF.comp (measurable_id.prodMk measurable_const)⟩
    exact ⟨this, this, this, this⟩
  | j + 1 => by
    obtain ⟨hcp, hcc, hsp, hsn⟩ := msgLawP_MF j
    have hi : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ (p.1 + p.2)⁻¹ :=
      (measurable_fst.add measurable_snd).inv
    exact ⟨hsn.poSum.map measurable_inv, hsp.bind hsn.poSum hi, hcc.poSum.map measurable_inv,
      hcp.bind hcc.poSum hi⟩

theorem measurable_costP (r m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Measurable fun a : ℝ ↦ costP r m ε |a| := by
  obtain ⟨-, -, hsp, hsn⟩ := msgLawP_MF r
  have hB := rootCost_abs_le (m := m) hε0 hε1
  set Φ : (ℝ × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ → ℝ := fun q ↦
    if q.2.1 + 1 ≤ m then
      -Real.log ((1 - ε) * (((1 + q.2.2.1 * q.1.2⁻¹)⁻¹).toReal
          / max 1 (((1 + q.2.2.1 * q.1.2⁻¹)⁻¹).toReal + q.2.2.2))
        + ε / ((q.2.1 + 1 : ℕ) : ℝ))
    else 0 with hΦd
  have hΦ : Measurable Φ := by
    have ms : Measurable fun q : (ℝ × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have mx : Measurable fun q : (ℝ × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.1.2 :=
      measurable_snd.comp measurable_fst
    have mw : Measurable fun q : (ℝ × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    have mn : Measurable fun q : (ℝ × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ q.2.1 :=
      measurable_fst.comp measurable_snd
    have mP : Measurable fun q : (ℝ × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦
        ((1 + q.2.2.1 * q.1.2⁻¹)⁻¹).toReal :=
      ((measurable_const.add (ms.mul mx.inv)).inv).ennreal_toReal
    have me : Measurable fun q : (ℝ × ℝ≥0∞) × ℕ × ℝ≥0∞ × ℝ ↦ ε / ((q.2.1 + 1 : ℕ) : ℝ) :=
      (Measurable.of_discrete (f := fun n : ℕ ↦ ε / ((n + 1 : ℕ) : ℝ))).comp mn
    refine Measurable.ite (mn (MeasurableSet.of_discrete (s := {n : ℕ | n + 1 ≤ m}))) ?_
      measurable_const
    exact (Real.measurable_log.comp (((measurable_const.mul
      (mP.div (measurable_const.max (mP.add mw)))).add me))).neg
  have hML : ∀ k, ML k (ℝ × ℝ≥0∞) fun p zs ↦ rootCost m ε p.2 zs := fun k ↦
    ML_of k (ℝ × ℝ≥0∞) Φ (fun p ↦ p.2) hΦ measurable_snd
  have inner : Measurable fun p : ℝ × ℝ≥0∞ ↦
      (msgLawP |p.1| r).sn.poList |p.1| (rootCost m ε p.2) :=
    measurable_tsum_real
      (fun k ↦ ((measurable_poW_abs k).comp measurable_fst).mul
        (hsn.listK k (ℝ × ℝ≥0∞) Prod.fst _ measurable_fst (hML k) ⟨_, fun p zs ↦ hB p.2 zs⟩))
      fun p ↦ poW_mul_summable (abs_nonneg _) fun k ↦
        (hsn.prob _).listK_abs_le k _ (hB p.2)
  exact hsp.meas ℝ id _ measurable_id inner
    ⟨_, fun p ↦ poW_tsum_abs_le (abs_nonneg _) fun k ↦ (hsn.prob _).listK_abs_le k _ (hB p.2)⟩

theorem costP_abs_le (r m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {lam : ℝ} (h : 0 ≤ lam) :
    |costP r m ε lam| ≤ Real.log (m / ε) := by
  obtain ⟨-, -, hsp, hsn⟩ := msgLawP_isProb h r
  exact hsp.abs_le fun x ↦ poW_tsum_abs_le h fun k ↦
    hsn.listK_abs_le k _ (rootCost_abs_le hε0 hε1 x)

theorem costP_intervalIntegrable (r m : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {θ Λ : ℝ}
    (hθ : 0 < θ) (hθΛ : θ ≤ Λ) : IntervalIntegrable (costP r m ε) volume θ Λ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθΛ]
  have hsub : Ioc θ Λ ⊆ Ioi 0 := fun x hx ↦ lt_trans hθ hx.1
  have hm : AEStronglyMeasurable (costP r m ε) (volume.restrict (Ioc θ Λ)) := by
    refine (measurable_costP r m hε0 hε1).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [abs_of_pos (hsub hx)]
  refine (integrable_const (Real.log (m / ε))).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact costP_abs_le r m hε0 hε1 (le_of_lt (hsub hx))

end LatinAsymptotics
