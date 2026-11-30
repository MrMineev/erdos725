import LatinAsymptotics.Tree.ScoreE

/-!
# The scoring inequality for a planted family

A family of pairs `(a i, b i)` with a distinguished member `i0`; `wt a i0` are the posterior
weights of the first coordinates, the second coordinates are completed by a merged extra mass `Z`.
-/

open Finset
open scoped ENNReal

namespace LatinAsymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Posterior weights; the distinguished member takes all the weight in the degenerate cases. -/
noncomputable def wt (a : ι → ℝ≥0∞) (i0 j : ι) : ℝ≥0∞ :=
  if 0 < ∑ i, a i ∧ ∑ i, a i < ∞ then a j / ∑ i, a i else if j = i0 then 1 else 0

theorem wt_sum (a : ι → ℝ≥0∞) (i0 : ι) : ∑ j, wt a i0 j = 1 := by
  unfold wt
  split_ifs with h
  · simp_rw [div_eq_mul_inv]
    rw [← sum_mul]
    exact ENNReal.mul_inv_cancel h.1.ne' h.2.ne
  · simp

theorem sum_erase_swap (w g : ι → ℝ≥0∞) (hw : ∑ i, w i = 1) :
    ∑ j, w j * ∑ i ∈ univ.erase j, g i = ∑ i, (1 - w i) * g i := by
  simp_rw [mul_sum]
  rw [sum_comm' (s' := fun i ↦ univ.erase i) (t' := univ)
    (h := by intro j i; simp [eq_comm])]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_mul]
  congr 1
  have h1 : w i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (by rw [← hw]; exact single_le_sum (fun j _ ↦ zero_le) (mem_univ i))
  refine ENNReal.eq_sub_of_add_eq h1 ?_
  rw [sum_erase_add univ w (mem_univ i), hw]

theorem div_div_cancel' {x y A : ℝ≥0∞} (h0 : A ≠ 0) (ht : A ≠ ∞) : x / A / (y / A) = x / y := by
  rw [div_eq_mul_inv x A, div_eq_mul_inv y A]
  exact ENNReal.mul_div_mul_right x y (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0)

theorem wt_rel {a : ι → ℝ≥0∞} {i0 : ι} (hfin : ∀ i, i ≠ i0 → a i ≠ ∞) (i : ι) :
    wt a i0 i * elog ((∑ l ∈ univ.erase i, a l) / a i)
        = wt a i0 i * elog ((1 - wt a i0 i) / wt a i0 i) ∧
      (1 - wt a i0 i) * elog (a i / ∑ l ∈ univ.erase i, a l)
        = (1 - wt a i0 i) * elog (wt a i0 i / (1 - wt a i0 i)) := by
  have hs : ∑ l ∈ univ.erase i, a l + a i = ∑ l, a l := sum_erase_add univ a (mem_univ i)
  by_cases h : 0 < ∑ l, a l ∧ ∑ l, a l < ∞
  · have e1 : wt a i0 i = a i / ∑ l, a l := by unfold wt; rw [if_pos h]
    have e2 : 1 - wt a i0 i = (∑ l ∈ univ.erase i, a l) / ∑ l, a l := by
      symm
      refine ENNReal.eq_sub_of_add_eq ?_ ?_
      · rw [e1]
        exact (ENNReal.div_lt_top (ne_top_of_le_ne_top h.2.ne (by rw [← hs]; exact le_add_self))
          h.1.ne').ne
      · rw [e1, ENNReal.div_add_div_same, hs, ENNReal.div_self h.1.ne' h.2.ne]
    rw [e2, e1, div_div_cancel' h.1.ne' h.2.ne, div_div_cancel' h.1.ne' h.2.ne]
    exact ⟨rfl, rfl⟩
  · have e1 : wt a i0 i = if i = i0 then 1 else 0 := by unfold wt; rw [if_neg h]
    have hA : ∑ l, a l = 0 ∨ ∑ l, a l = ∞ := by
      by_contra hc
      push Not at hc
      exact h ⟨pos_iff_ne_zero.2 hc.1, lt_top_iff_ne_top.2 hc.2⟩
    by_cases hi : i = i0
    · rw [e1, if_pos hi]
      rcases hA with hA | hA
      · have h1 : a i = 0 := (sum_eq_zero_iff.1 hA) i (mem_univ i)
        have h2 : ∑ l ∈ univ.erase i, a l = 0 := by
          rw [← hs, h1, add_zero] at hA; exact hA
        simp [h1, h2]
      · have h1 : a i = ∞ := by
          obtain ⟨l, _, hl⟩ := ENNReal.sum_eq_top.1 hA
          by_contra hc
          exact hfin l (fun e ↦ hc (by rw [hi, ← e]; exact hl)) hl
        simp [h1]
    · rw [e1, if_neg hi]
      rcases hA with hA | hA
      · have h1 : a i = 0 := (sum_eq_zero_iff.1 hA) i (mem_univ i)
        simp [h1]
      · have h2 : ∑ l ∈ univ.erase i, a l = ∞ := by
          rw [← hs] at hA
          rcases ENNReal.add_eq_top.1 hA with h' | h'
          · exact h'
          · exact absurd h' (hfin i hi)
        simp [h2]

/-- The scoring inequality for the planted family. -/
theorem scoreP {a b : ι → ℝ≥0∞} {Z : ℝ≥0∞} (i0 : ι) (hb0 : b i0 ≠ 0)
    (hfa : ∀ i, i ≠ i0 → a i ≠ ∞) (hfb : ∀ i, i ≠ i0 → b i ≠ ∞) (hZ : Z ≠ ∞) :
    ∑ j, wt a i0 j * elog ((∑ l ∈ univ.erase j, a l) / a j)
        + ∑ j, wt a i0 j * (∑ i ∈ univ.erase j, elog (b i / (∑ l ∈ univ.erase i, b l + Z))
            + elog (Z / ∑ l, b l))
      ≤ ∑ j, wt a i0 j * elog ((∑ l ∈ univ.erase j, b l + Z) / b j)
        + ∑ j, wt a i0 j * ∑ i ∈ univ.erase j, elog (a i / ∑ l ∈ univ.erase i, a l) := by
  set w := wt a i0 with hw
  have hws : ∑ j, w j = 1 := wt_sum a i0
  have key := scoreE (ι := Option ι) (w := fun o ↦ o.elim 0 w) (b := fun o ↦ o.elim Z b)
    (R := fun o ↦ o.elim (∑ l, b l) fun j ↦ ∑ l ∈ univ.erase j, b l + Z) (B := ∑ l, b l + Z)
    (by simp [Fintype.sum_option, hws])
    (fun o ↦ by
      cases o with
      | none => rfl
      | some j =>
        simp only [Option.elim_some]
        rw [add_right_comm, sum_erase_add univ b (mem_univ j)])
    (by simp [Fintype.sum_option, add_comm])
    (some i0) (by simpa using hb0)
    (fun o ho ↦ by
      cases o with
      | none => simpa using hZ
      | some j => simpa using hfb j (fun e ↦ ho (by rw [e])))
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, zero_add,
    tsub_zero, one_mul, ENNReal.zero_div, elog_zero] at key
  simp_rw [mul_add]
  rw [sum_add_distrib, ← sum_mul, hws, one_mul, sum_erase_swap w _ hws, sum_erase_swap w _ hws]
  have r3 : ∑ j, w j * elog ((∑ l ∈ univ.erase j, a l) / a j)
      = ∑ j, w j * elog ((1 - w j) / w j) := sum_congr rfl fun j _ ↦ (wt_rel hfa j).1
  have r2 : ∑ i, (1 - w i) * elog (a i / ∑ l ∈ univ.erase i, a l)
      = ∑ i, (1 - w i) * elog (w i / (1 - w i)) := sum_congr rfl fun j _ ↦ (wt_rel hfa j).2
  rw [r3, r2]
  calc _ = ∑ j, w j * elog ((1 - w j) / w j) + (elog (Z / ∑ l, b l)
        + ∑ i, (1 - w i) * elog (b i / (∑ l ∈ univ.erase i, b l + Z))) := by ring
    _ ≤ _ := key

end LatinAsymptotics
