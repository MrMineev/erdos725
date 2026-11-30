import LatinAsymptotics.Tree.MartGen
import LatinAsymptotics.Tree.SumForm

/-!
# Coupling of the likelihood ratios at two rates

For rates `lam` and `lam + mu` the tree of rate `lam + mu` is the tree of rate `lam` with
independent extra children of rate `mu` at every vertex. `qU`, `qD` are the joint laws of the
two likelihood ratios; the posterior at rate `lam + mu` is the conditional expectation of the
posterior at rate `lam`.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace LatinAsymptotics

/-- The pair of marks of a parent: `z` is the sum over the extra children. -/
noncomputable def gL (lam mu : ℝ) (k : ℕ) (y : Fin k → ℝ≥0∞ × ℝ≥0∞) (z : ℝ≥0∞) :
    ℝ≥0∞ × ℝ≥0∞ :=
  (ENNReal.ofReal lam / ∑ i, (y i).1, ENNReal.ofReal (lam + mu) / (∑ i, (y i).2 + z))

theorem measZ_gL (lam mu : ℝ) : MeasZ (gL lam mu) := by
  intro k
  have h1 : Measurable fun p : (Fin k → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ ∑ i, (p.1 i).1 :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable fun p : (Fin k → ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ ↦ ∑ i, (p.1 i).2 :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  exact (measurable_const.div h1).prodMk (measurable_const.div (h2.add measurable_snd))

/-- The joint laws (U, D) of the likelihood ratios at rates `lam` and `lam + mu`. -/
noncomputable def qPair (lam mu : ℝ) : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞) × Measure (ℝ≥0∞ × ℝ≥0∞)
  | 0 => (Measure.dirac (1, 1), Measure.dirac (1, 1))
  | j + 1 => (parentUZ lam (qPair lam mu j).2 (csum mu (nuD (lam + mu) j)) (gL lam mu),
      parentDZ lam (qPair lam mu j).1 (qPair lam mu j).2 (csum mu (nuD (lam + mu) j))
        (gL lam mu))

noncomputable def qU (lam mu : ℝ) (j : ℕ) : Measure (ℝ≥0∞ × ℝ≥0∞) := (qPair lam mu j).1

noncomputable def qD (lam mu : ℝ) (j : ℕ) : Measure (ℝ≥0∞ × ℝ≥0∞) := (qPair lam mu j).2

theorem qU_succ (lam mu : ℝ) (j : ℕ) : qU lam mu (j + 1)
    = parentUZ lam (qD lam mu j) (csum mu (nuD (lam + mu) j)) (gL lam mu) := rfl

theorem qD_succ (lam mu : ℝ) (j : ℕ) : qD lam mu (j + 1)
    = parentDZ lam (qU lam mu j) (qD lam mu j) (csum mu (nuD (lam + mu) j)) (gL lam mu) := rfl

theorem q_prob {lam mu : ℝ} (h : 0 ≤ lam) (hm : 0 ≤ mu) :
    ∀ j, IsProbabilityMeasure (qU lam mu j) ∧ IsProbabilityMeasure (qD lam mu j)
  | 0 => ⟨by unfold qU qPair; infer_instance, by unfold qD qPair; infer_instance⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := q_prob h hm j
    have := (nu_prob (add_nonneg h hm) j).2
    have := csum_prob hm (nuD (lam + mu) j)
    rw [qU_succ, qD_succ]
    exact ⟨parentUZ_prob h _ _ (measZ_gL lam mu), parentDZ_prob h _ _ _ (measZ_gL lam mu)⟩

/-- The joint laws are consistent for the mark of rate `lam`. -/
theorem q_consistent {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) :
    ∀ j, Consistent (qU lam mu j) (qD lam mu j) Prod.fst
  | 0 => consistent_dirac measurable_fst rfl
  | j + 1 => by
    obtain ⟨h1, h2⟩ := q_prob h.le hm j
    have := (nu_prob (add_nonneg h.le hm) j).2
    have := csum_prob hm (nuD (lam + mu) j)
    refine (q_consistent h hm j).parentZ measurable_fst h _ (measZ_gL lam mu)
      (fun k σ y z ↦ ?_) measurable_fst fun k y z ↦ rfl
    have e1 := Equiv.sum_comp σ fun i ↦ (y i).1
    have e2 := Equiv.sum_comp σ fun i ↦ (y i).2
    simp only [gL, Function.comp_apply]
    rw [e1, e2]

theorem q_fst {lam mu : ℝ} (h : 0 ≤ lam) (hm : 0 ≤ mu) : ∀ j,
    (qU lam mu j).map Prod.fst = nuU lam j ∧ (qD lam mu j).map Prod.fst = nuD lam j
  | 0 => ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_fst _⟩
  | j + 1 => by
    obtain ⟨e1, e2⟩ := q_fst h hm j
    obtain ⟨h1, h2⟩ := q_prob h hm j
    have := (nu_prob (add_nonneg h hm) j).2
    have := csum_prob hm (nuD (lam + mu) j)
    have := (nu_prob h j).2
    have := csum_prob h (nuD lam j)
    have := csum_prob (add_nonneg h hm) (nuD (lam + mu) j)
    constructor
    · refine measure_ext_lintegral fun f hf ↦ ?_
      rw [lintegral_map hf measurable_fst, qU_succ,
        lintegral_parentUZ_sum lam _ _ (measZ_gL lam mu) (f := fun p ↦ f p.1)
          (hf.comp measurable_fst)
          measurable_fst (F := fun p ↦ f (ENNReal.ofReal lam / p.1))
          (hf.comp (measurable_const.div measurable_fst)) (fun k y z ↦ rfl),
        e2, lintegral_nuU_succ lam j hf]
      simp
    · refine measure_ext_lintegral fun f hf ↦ ?_
      have hH : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ × ℝ≥0∞ ↦
          f (ENNReal.ofReal lam / (p.1.1 + p.2.1)) :=
        hf.comp (measurable_const.div
          ((measurable_fst.comp measurable_fst).add (measurable_fst.comp measurable_snd)))
      have hF : Measurable fun x : ℝ≥0∞ ↦
          ∫⁻ s, f (ENNReal.ofReal lam / (x + s)) ∂csum lam (nuD lam j) := by
        have : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (ENNReal.ofReal lam / (p.1 + p.2)) :=
          hf.comp (measurable_const.div (measurable_fst.add measurable_snd))
        exact this.lintegral_prod_right'
      rw [lintegral_map hf measurable_fst, qD_succ,
        lintegral_parentDZ_sum lam _ _ _ (measZ_gL lam mu) (f := fun p ↦ f p.1)
          (hf.comp measurable_fst)
          measurable_fst hH (fun k x y z ↦ by simp [gL, Fin.sum_univ_succ]),
        e2, lintegral_nuD_succ h j hf, ← e1, lintegral_map hF measurable_fst]
      simp

theorem q_snd {lam mu : ℝ} (h : 0 ≤ lam) (hm : 0 ≤ mu) : ∀ j,
    (qU lam mu j).map Prod.snd = nuU (lam + mu) j
      ∧ (qD lam mu j).map Prod.snd = nuD (lam + mu) j
  | 0 => ⟨Measure.map_dirac' measurable_snd _, Measure.map_dirac' measurable_snd _⟩
  | j + 1 => by
    obtain ⟨e1, e2⟩ := q_snd h hm j
    obtain ⟨h1, h2⟩ := q_prob h hm j
    have := (nu_prob (add_nonneg h hm) j).2
    have := csum_prob hm (nuD (lam + mu) j)
    have := (nu_prob h j).2
    have := csum_prob h (nuD lam j)
    have := csum_prob (add_nonneg h hm) (nuD (lam + mu) j)
    constructor
    · refine measure_ext_lintegral fun f hf ↦ ?_
      have hf' : Measurable fun s : ℝ≥0∞ ↦ f (ENNReal.ofReal (lam + mu) / s) :=
        hf.comp (measurable_const.div measurable_id)
      rw [lintegral_map hf measurable_snd, qU_succ,
        lintegral_parentUZ_sum lam _ _ (measZ_gL lam mu) (f := fun p ↦ f p.2)
          (hf.comp measurable_snd)
          measurable_snd (F := fun p ↦ f (ENNReal.ofReal (lam + mu) / (p.1 + p.2)))
          (hf.comp (measurable_const.div (measurable_fst.add measurable_snd)))
          (fun k y z ↦ rfl),
        e2, lintegral_nuU_succ (lam + mu) j hf]
      exact lintegral_csum_add h hm _ hf'
    · refine measure_ext_lintegral fun f hf ↦ ?_
      have hH : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ × ℝ≥0∞ ↦
          f (ENNReal.ofReal (lam + mu) / (p.1.2 + (p.2.1 + p.2.2))) :=
        hf.comp (measurable_const.div ((measurable_snd.comp measurable_fst).add
          ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd))))
      have hF : Measurable fun x : ℝ≥0∞ ↦
          ∫⁻ s, f (ENNReal.ofReal (lam + mu) / (x + s)) ∂csum (lam + mu) (nuD (lam + mu) j) := by
        have : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (ENNReal.ofReal (lam + mu) / (p.1 + p.2)) :=
          hf.comp (measurable_const.div (measurable_fst.add measurable_snd))
        exact this.lintegral_prod_right'
      rw [lintegral_map hf measurable_snd, qD_succ,
        lintegral_parentDZ_sum lam _ _ _ (measZ_gL lam mu) (f := fun p ↦ f p.2)
          (hf.comp measurable_snd)
          measurable_snd hH
          (fun k x y z ↦ by simp [gL, Fin.sum_univ_succ, add_assoc]),
        e2, lintegral_nuD_succ (add_nonneg h hm) j hf, ← e1, lintegral_map hF measurable_snd]
      refine lintegral_congr fun x ↦ ?_
      have hx : Measurable fun t : ℝ≥0∞ ↦ f (ENNReal.ofReal (lam + mu) / (x.2 + t)) :=
        hf.comp (measurable_const.div (measurable_const.add measurable_id))
      exact lintegral_csum_add h hm _ hx

/-- Monotonicity in the rate: `V_φ` is non-increasing in `λ` for convex `φ`. -/
theorem Vphi_anti {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) {φ φ' : ℝ → ℝ} (hφ : Measurable φ)
    (hφ' : Measurable φ') (hb : Bdd φ) (hb' : Bdd φ')
    (hsub : ∀ a b, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → φ a + φ' a * (b - a) ≤ φ b) (j : ℕ) :
    Vphi φ (lam + mu) j ≤ Vphi φ lam j := by
  obtain ⟨h1, h2⟩ := q_prob h.le hm j
  have hk : Consistent ((qU lam mu j).map Prod.snd) ((qD lam mu j).map Prod.snd) id := by
    rw [(q_snd h.le hm j).1, (q_snd h.le hm j).2]
    exact nu_consistent (by linarith) j
  have key := convex_gen measurable_fst measurable_snd (q_consistent h hm j) hk hφ hφ' hb hb' hsub
  rw [(q_snd h.le hm j).1, (q_snd h.le hm j).2, (q_fst h.le hm j).1, (q_fst h.le hm j).2] at key
  exact key

end LatinAsymptotics
