import LatinAsymptotics.Tree.Scoring
import LatinAsymptotics.Tree.DerivPt

/-!
# The scoring inequality in `ℝ≥0∞`

`scoreE` is the inequality of `Scoring.lean` for a vector of weights `w` and a vector `b / B`,
written with `elog` and the conventions of `ℝ≥0∞`, so that it holds for degenerate families.
-/

open Finset
open scoped ENNReal

namespace LatinAsymptotics

theorem mul_elog {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : q = 0 → c = 0) :
    ENNReal.ofReal c * elog (ENNReal.ofReal p / ENNReal.ofReal q)
      = ENNReal.ofReal (c * (Real.log (p + q) - Real.log q)) := by
  by_cases hq0 : q = 0
  · simp [h hq0]
  · have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    rw [← ENNReal.ofReal_div_of_pos hq', elog_ofReal (div_nonneg hp hq),
      ← ENNReal.ofReal_mul hc]
    congr 2
    rw [← Real.log_div (by positivity) hq0]
    congr 1
    field_simp
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scoreE {w b R : ι → ℝ≥0∞} {B : ℝ≥0∞} (hw : ∑ i, w i = 1) (hR : ∀ i, R i + b i = B)
    (hb : ∑ i, b i = B) (i0 : ι) (h0 : b i0 ≠ 0) (hfin : ∀ i, i ≠ i0 → b i ≠ ∞) :
    ∑ i, w i * elog ((1 - w i) / w i) + ∑ i, (1 - w i) * elog (b i / R i)
      ≤ ∑ i, w i * elog (R i / b i) + ∑ i, (1 - w i) * elog (w i / (1 - w i)) := by
  have hw1 : ∀ i, w i ≤ 1 := fun i ↦ by
    rw [← hw]; exact single_le_sum (fun j _ ↦ zero_le) (mem_univ i)
  have hsplit : ∀ i, w i + ∑ j ∈ univ.erase i, w j = 1 := fun i ↦ by
    rw [add_sum_erase univ w (mem_univ i), hw]
  by_cases hB : B = ∞
  · -- exactly one infinite `b`
    have hRi : ∀ i, i ≠ i0 → R i = ∞ := fun i hi ↦ by
      have := hR i
      rw [hB] at this
      rcases ENNReal.add_eq_top.1 this with h | h
      · exact h
      · exact absurd h (hfin i hi)
    by_cases h1 : w i0 = 1
    · have hz : ∀ i, i ≠ i0 → w i = 0 := fun i hi ↦ by
        have := hsplit i0
        rw [h1] at this
        have h2 : ∑ j ∈ univ.erase i0, w j = 0 := by
          have h3 : (1 : ℝ≥0∞) + ∑ j ∈ univ.erase i0, w j = 1 + 0 := by rw [this, add_zero]
          exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h3
        exact (sum_eq_zero_iff.1 h2) i (mem_erase.2 ⟨hi, mem_univ i⟩)
      have e1 : ∑ i, w i * elog ((1 - w i) / w i) = 0 := sum_eq_zero fun i _ ↦ by
        by_cases hi : i = i0
        · subst hi; simp [h1]
        · simp [hz i hi]
      have e2 : ∑ i, (1 - w i) * elog (b i / R i) = 0 := sum_eq_zero fun i _ ↦ by
        by_cases hi : i = i0
        · subst hi; simp [h1]
        · simp [hRi i hi]
      rw [e1, e2]
      simp
    · have : ∃ i, i ≠ i0 ∧ w i ≠ 0 := by
        by_contra hc
        push Not at hc
        have h2 : ∑ j ∈ univ.erase i0, w j = 0 :=
          sum_eq_zero fun j hj ↦ hc j (mem_erase.1 hj).1
        have := hsplit i0
        rw [h2, add_zero] at this
        exact h1 this
      obtain ⟨i, hi, hwi⟩ := this
      have : w i * elog (R i / b i) = ∞ := by
        rw [hRi i hi, ENNReal.top_div_of_ne_top (hfin i hi), elog_top,
          ENNReal.mul_top hwi]
      have h2 : ∑ i, w i * elog (R i / b i) = ∞ := by
        refine top_le_iff.1 ?_
        rw [← this]
        exact single_le_sum (f := fun i ↦ w i * elog (R i / b i)) (fun j _ ↦ zero_le)
          (mem_univ i)
      rw [h2]
      simp
  have hB0 : B ≠ 0 := fun h ↦ h0 (by
    have := single_le_sum (f := b) (fun j _ ↦ zero_le) (mem_univ i0)
    rw [hb, h] at this
    exact le_antisymm this (zero_le))
  have hbf : ∀ i, b i ≠ ∞ := fun i ↦ ne_top_of_le_ne_top hB (by rw [← hR i]; exact le_add_self)
  have hRf : ∀ i, R i ≠ ∞ := fun i ↦ ne_top_of_le_ne_top hB (by rw [← hR i]; exact le_self_add)
  by_cases hex : ∃ i, w i ≠ 0 ∧ b i = 0
  · obtain ⟨i, hwi, hbi⟩ := hex
    have hRi : R i ≠ 0 := by
      have := hR i
      rw [hbi, add_zero] at this
      rw [this]; exact hB0
    have : w i * elog (R i / b i) = ∞ := by
      rw [hbi, ENNReal.div_zero hRi, elog_top, ENNReal.mul_top hwi]
    have h2 : ∑ i, w i * elog (R i / b i) = ∞ := by
      refine top_le_iff.1 ?_
      rw [← this]
      exact single_le_sum (f := fun i ↦ w i * elog (R i / b i)) (fun j _ ↦ zero_le)
        (mem_univ i)
    rw [h2]
    simp
  push Not at hex
  -- real variables
  set y : ι → ℝ := fun i ↦ (w i).toReal with hy
  set β : ι → ℝ := fun i ↦ (b i).toReal with hβ
  set ρ : ι → ℝ := fun i ↦ (R i).toReal with hρ
  set Bt : ℝ := B.toReal with hBt
  have hBt0 : 0 < Bt := ENNReal.toReal_pos hB0 hB
  have hwf : ∀ i, w i ≠ ∞ := fun i ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hw1 i)
  have ew : ∀ i, w i = ENNReal.ofReal (y i) := fun i ↦ (ENNReal.ofReal_toReal (hwf i)).symm
  have eb : ∀ i, b i = ENNReal.ofReal (β i) := fun i ↦ (ENNReal.ofReal_toReal (hbf i)).symm
  have eR : ∀ i, R i = ENNReal.ofReal (ρ i) := fun i ↦ (ENNReal.ofReal_toReal (hRf i)).symm
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ ENNReal.toReal_nonneg
  have hβ0 : ∀ i, 0 ≤ β i := fun i ↦ ENNReal.toReal_nonneg
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i ↦ ENNReal.toReal_nonneg
  have hy1 : ∀ i, y i ≤ 1 := fun i ↦ by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hw1 i)
    simpa using this
  have hys : ∑ i, y i = 1 := by
    rw [hy, ← ENNReal.toReal_sum fun i _ ↦ hwf i, hw]; simp
  have hβs : ∑ i, β i = Bt := by
    rw [hβ, ← ENNReal.toReal_sum fun i _ ↦ hbf i, hb]
  have hρβ : ∀ i, ρ i + β i = Bt := fun i ↦ by
    rw [hρ, hβ, ← ENNReal.toReal_add (hRf i) (hbf i), hR i]
  have ew' : ∀ i, 1 - w i = ENNReal.ofReal (1 - y i) := fun i ↦ by
    rw [ENNReal.ofReal_sub 1 (hy0 i), ← ew i, ENNReal.ofReal_one]
  have hβy : ∀ i, β i = 0 → y i = 0 := fun i hi ↦ by
    have : b i = 0 := by rw [eb i, hi]; simp
    have := hex i
    by_contra hc
    exact this (fun h ↦ hc (by simp [hy, h])) ‹b i = 0›
  have hρy : ∀ i, ρ i = 0 → 1 - y i = 0 := fun i hi ↦ by
    have hbi : β i = Bt := by have := hρβ i; linarith
    have h2 : ∑ j ∈ univ.erase i, β j = 0 := by
      have := add_sum_erase univ β (mem_univ i)
      linarith
    have h3 : ∀ j ∈ univ.erase i, y j = 0 := fun j hj ↦
      hβy j ((sum_eq_zero_iff_of_nonneg fun k _ ↦ hβ0 k).1 h2 j hj)
    have := add_sum_erase univ y (mem_univ i)
    rw [sum_eq_zero h3] at this
    linarith
  set z : ι → ℝ := fun i ↦ β i / Bt with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ div_nonneg (hβ0 i) hBt0.le
  have hzs : ∑ i, z i = 1 := by
    rw [hz, ← sum_div, hβs, div_self hBt0.ne']
  have key := scoring_nonneg hz0 hzs hy0 hys fun i hi ↦ hβy i (by
    have := (div_eq_zero_iff.1 hi); rcases this with h | h
    · exact h
    · exact absurd h hBt0.ne')
  -- the four families of terms
  have t1 : ∀ i, w i * elog (R i / b i) = ENNReal.ofReal (-(y i * Real.log (z i))) := fun i ↦ by
    rw [ew i, eR i, eb i, mul_elog (hy0 i) (hρ0 i) (hβ0 i) (hβy i), hρβ i]
    congr 1
    by_cases hi : β i = 0
    · simp [hβy i hi]
    · rw [hz, Real.log_div hi hBt0.ne']; ring
  have t2 : ∀ i, (1 - w i) * elog (w i / (1 - w i))
      = ENNReal.ofReal (-((1 - y i) * Real.log (1 - y i))) := fun i ↦ by
    rw [ew' i, ew i, mul_elog (sub_nonneg.2 (hy1 i)) (hy0 i) (sub_nonneg.2 (hy1 i)) id]
    congr 1
    have : y i + (1 - y i) = 1 := by ring
    rw [this, Real.log_one]; ring
  have t3 : ∀ i, w i * elog ((1 - w i) / w i) = ENNReal.ofReal (-(y i * Real.log (y i))) :=
    fun i ↦ by
    rw [ew' i, ew i, mul_elog (hy0 i) (sub_nonneg.2 (hy1 i)) (hy0 i) id]
    congr 1
    have : 1 - y i + y i = 1 := by ring
    rw [this, Real.log_one]; ring
  have t4 : ∀ i, (1 - w i) * elog (b i / R i)
      = ENNReal.ofReal (-((1 - y i) * Real.log (1 - z i))) := fun i ↦ by
    rw [ew' i, eR i, eb i, mul_elog (sub_nonneg.2 (hy1 i)) (hβ0 i) (hρ0 i) (hρy i),
      add_comm, hρβ i]
    congr 1
    by_cases hi : ρ i = 0
    · simp [hρy i hi]
    · have : 1 - z i = ρ i / Bt := by
        rw [hz]; field_simp; linarith [hρβ i]
      rw [this, Real.log_div hi hBt0.ne']; ring
  have hzle : ∀ i, z i ≤ 1 := fun i ↦ by
    rw [hz]; exact (div_le_one hBt0).2 (by linarith [hρβ i, hρ0 i])
  have n1 : ∀ i, 0 ≤ -(y i * Real.log (z i)) := fun i ↦ by
    have := Real.log_nonpos (hz0 i) (hzle i)
    nlinarith [hy0 i]
  have n2 : ∀ i, 0 ≤ -((1 - y i) * Real.log (1 - y i)) := fun i ↦ by
    have := Real.log_nonpos (sub_nonneg.2 (hy1 i)) (by linarith [hy0 i])
    nlinarith [hy1 i]
  have n3 : ∀ i, 0 ≤ -(y i * Real.log (y i)) := fun i ↦ by
    have := Real.log_nonpos (hy0 i) (hy1 i)
    nlinarith [hy0 i]
  have n4 : ∀ i, 0 ≤ -((1 - y i) * Real.log (1 - z i)) := fun i ↦ by
    have := Real.log_nonpos (sub_nonneg.2 (hzle i)) (by linarith [hz0 i])
    nlinarith [hy1 i]
  simp_rw [t1, t2, t3, t4]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ n1 i, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ n2 i,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ n3 i, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ n4 i,
    ← ENNReal.ofReal_add (sum_nonneg fun i _ ↦ n3 i) (sum_nonneg fun i _ ↦ n4 i),
    ← ENNReal.ofReal_add (sum_nonneg fun i _ ↦ n1 i) (sum_nonneg fun i _ ↦ n2 i)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [sum_add_distrib, sum_neg_distrib] at key ⊢
  linarith

end LatinAsymptotics
