import Mathlib

/-!
# Concavity of the Bethe entropy of a star (scoring inequality)

Lemma `concave` of the paper, in the tangent form used for the monotonicity of `c_* - λ A`.
-/

open Finset

namespace LatinAsymptotics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form of the Hessian of `Σ x ln x - (1-x) ln (1-x)` is nonnegative on the tangent
space of the simplex. -/
theorem quad_nonneg {x v : ι → ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∑ i, x i = 1)
    (hN : ∀ i, x i < 1) (hv : ∑ i, v i = 0) :
    0 ≤ ∑ i, v i ^ 2 * (1 / x i - 1 / (1 - x i)) := by
  by_cases h : ∀ i, x i ≤ 1 / 2
  · refine sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
    exact one_div_le_one_div_of_le (hx0 i) (by linarith [h i])
  push Not at h
  obtain ⟨i0, hi0⟩ := h
  have hs : ∑ j ∈ univ.erase i0, x j = 1 - x i0 := by
    rw [← hx1, ← add_sum_erase univ x (mem_univ i0)]; ring
  have hv' : ∑ j ∈ univ.erase i0, v j = -v i0 := by
    have := add_sum_erase univ v (mem_univ i0)
    linarith
  set s := 1 - x i0 with hsdef
  have hs0 : 0 < s := by linarith [hN i0]
  have hs2 : s < 1 / 2 := by linarith
  have hxs : ∀ j ∈ univ.erase i0, x j ≤ s := fun j hj ↦ by
    rw [← hs]; exact single_le_sum (fun i _ ↦ (hx0 i).le) hj
  have hne : (univ.erase i0).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    rw [hc, sum_empty] at hs
    linarith
  set φ : ι → ℝ := fun j ↦ x j * (1 - x j) / (1 - 2 * x j) with hφ
  have hφpos : ∀ j ∈ univ.erase i0, 0 < φ j := fun j hj ↦ by
    have := hxs j hj
    have := hx0 j
    exact div_pos (mul_pos (hx0 j) (by linarith)) (by linarith)
  have titu := sq_sum_div_le_sum_sq_div (univ.erase i0) v hφpos
  have hΦ : ∑ j ∈ univ.erase i0, φ j ≤ s * (1 - s) / (1 - 2 * s) := by
    have : ∀ j ∈ univ.erase i0, φ j ≤ x j * (1 / 2 + 1 / (2 * (1 - 2 * s))) := fun j hj ↦ by
      have h1 := hxs j hj
      have h2 := hx0 j
      have h3 : (1 - 2 * x j) ≠ 0 := by linarith
      have h3' : (1 - x j * 2) ≠ 0 := by linarith
      have e : φ j = x j * (1 / 2 + 1 / (2 * (1 - 2 * x j))) := by
        simp only [hφ]; field_simp; ring
      rw [e]
      gcongr
      · linarith
    refine (sum_le_sum this).trans_eq ?_
    rw [← sum_mul, hs]
    have h4 : (1 - 2 * s) ≠ 0 := by linarith
    have h4' : (1 - s * 2) ≠ 0 := by linarith
    field_simp
    ring
  have hΦpos : 0 < ∑ j ∈ univ.erase i0, φ j := sum_pos hφpos hne
  have e0 : ∑ i, v i ^ 2 * (1 / x i - 1 / (1 - x i))
      = v i0 ^ 2 * (1 / x i0 - 1 / (1 - x i0))
        + ∑ j ∈ univ.erase i0, v j ^ 2 / φ j := by
    rw [← add_sum_erase univ _ (mem_univ i0)]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have h1 := hxs j hj
    have h2 := hx0 j
    have h3 : (1 - 2 * x j) ≠ 0 := by linarith
    have h5 : (1 - x j) ≠ 0 := by linarith
    simp only [hφ]
    field_simp
    ring
  rw [e0, hv'] at *
  have e1 : v i0 ^ 2 * (1 / x i0 - 1 / (1 - x i0)) = -(v i0 ^ 2 / (s * (1 - s) / (1 - 2 * s))) := by
    have : x i0 = 1 - s := by simp [hsdef]
    have h4 : (1 - 2 * s) ≠ 0 := by linarith
    have h6 : (1 - s) ≠ 0 := by linarith
    have h7 : (1 - (1 - s)) = s := by ring
    rw [this, h7]
    field_simp
    ring
  have e2 : v i0 ^ 2 / (s * (1 - s) / (1 - 2 * s)) ≤ (-v i0) ^ 2 / ∑ j ∈ univ.erase i0, φ j := by
    rw [neg_sq]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hΦpos hΦ
  linarith

/-- Tangent inequality for the concave function `Σ -x ln x + (1-x) ln (1-x)` on the simplex. -/
theorem scoring_pos {y z : ι → ℝ} (hz : ∀ i, 0 < z i) (hz1 : ∑ i, z i = 1)
    (hy : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) :
    ∑ i, (-(y i * Real.log (y i)) + (1 - y i) * Real.log (1 - y i))
      ≤ ∑ i, (-(y i * Real.log (z i)) + (1 - y i) * Real.log (1 - z i)) := by
  have hy_le : ∀ i, y i ≤ 1 := fun i ↦ by
    rw [← hy1]; exact single_le_sum (fun j _ ↦ hy j) (mem_univ i)
  by_cases h : ∀ i, z i < 1
  swap
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hzi : z i = 1 := le_antisymm
      (by rw [← hz1]; exact single_le_sum (fun j _ ↦ (hz j).le) (mem_univ i)) hi
    have huniv : (univ : Finset ι) = {i} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_univ i, fun j _ ↦ ?_⟩
      by_contra hj
      have := add_sum_erase univ z (mem_univ i)
      have h2 : 0 < ∑ k ∈ univ.erase i, z k :=
        sum_pos (fun k _ ↦ hz k) ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩
      linarith
    have hyi : y i = 1 := by rw [huniv, sum_singleton] at hy1; exact hy1
    rw [huniv, sum_singleton, sum_singleton, hyi, hzi]
  set v : ι → ℝ := fun i ↦ y i - z i with hv
  have hv0 : ∑ i, v i = 0 := by simp [hv, sum_sub_distrib, hy1, hz1]
  set x : ℝ → ι → ℝ := fun t i ↦ z i + t * v i with hx
  have hx0 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ i, 0 < x t i := fun t ht i ↦ by
    have : x t i = (1 - t) * z i + t * y i := by simp only [hx, hv]; ring
    rw [this]
    have := mul_pos (sub_pos.2 ht.2) (hz i)
    have := mul_nonneg ht.1 (hy i)
    linarith
  have hx1 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ i, x t i < 1 := fun t ht i ↦ by
    have : x t i = (1 - t) * z i + t * y i := by simp only [hx, hv]; ring
    rw [this]
    have := mul_lt_mul_of_pos_left (h i) (sub_pos.2 ht.2)
    have := mul_le_mul_of_nonneg_left (hy_le i) ht.1
    linarith
  have hxs : ∀ t, ∑ i, x t i = 1 := fun t ↦ by
    simp only [hx, sum_add_distrib, ← mul_sum, hv0, hz1]; ring
  set f : ℝ → ℝ := fun t ↦
    ∑ i, (-(x t i * Real.log (x t i)) + (1 - x t i) * Real.log (1 - x t i)) with hf
  set ψ : ℝ → ℝ := fun t ↦ ∑ i, v i * (Real.log (x t i) + Real.log (1 - x t i)) with hψ
  have dx : ∀ t i, HasDerivAt (fun t ↦ x t i) (v i) t := fun t i ↦ by
    have := ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    simpa [hx] using this
  have dψ : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt ψ (∑ i, v i ^ 2 * (1 / x t i - 1 / (1 - x t i))) t := fun t ht ↦ by
    simp only [hψ]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have a := (dx t i).log (hx0 t ht i).ne'
    have b := ((dx t i).const_sub 1).log (sub_pos.2 (hx1 t ht i)).ne'
    have c := (a.fun_add b).const_mul (v i)
    have h1 := (hx0 t ht i).ne'
    have h2 := (sub_pos.2 (hx1 t ht i)).ne'
    have e : v i ^ 2 * (1 / x t i - 1 / (1 - x t i)) = v i * (v i / x t i + -v i / (1 - x t i)) := by
      field_simp
      ring
    rw [e]
    exact c
  have df : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (-ψ t) t := fun t ht ↦ by
    have e : -ψ t = ∑ i, (-(v i * Real.log (x t i) + x t i * (v i / x t i))
        + (-v i * Real.log (1 - x t i) + (1 - x t i) * (-v i / (1 - x t i)))) := by
      simp only [hψ, ← sum_neg_distrib]
      have : ∑ i, -(v i * (Real.log (x t i) + Real.log (1 - x t i)))
          = ∑ i, (-(v i * (Real.log (x t i) + Real.log (1 - x t i))) - 2 * v i) := by
        rw [sum_sub_distrib (f := fun i ↦ -(v i * (Real.log (x t i) + Real.log (1 - x t i)))),
          ← mul_sum, hv0]; ring
      rw [this]
      refine sum_congr rfl fun i _ ↦ ?_
      have h1 := (hx0 t ht i).ne'
      have h2 := (sub_pos.2 (hx1 t ht i)).ne'
      field_simp
      ring
    rw [e]
    simp only [hf]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have a := (dx t i).log (hx0 t ht i).ne'
    have b := ((dx t i).const_sub 1).log (sub_pos.2 (hx1 t ht i)).ne'
    exact (((dx t i).mul a).neg).add (((dx t i).const_sub 1).mul b)
  have hmono : MonotoneOn ψ (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (fun t ht ↦ (dψ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (dψ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(dψ t (interior_subset ht)).deriv]
    exact quad_nonneg (hx0 t (interior_subset ht)) (hxs t) (hx1 t (interior_subset ht)) hv0
  have hcont : Continuous f := by
    simp only [hf]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have cx : Continuous fun t ↦ x t i := by simp only [hx]; fun_prop
    exact (Real.continuous_mul_log.comp cx).neg.add
      (Real.continuous_mul_log.comp (continuous_const.sub cx))
  have key := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le (f := f) (C := -ψ 0)
    hcont.continuousOn
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (df t ⟨ht.1.le, ht.2⟩).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(df t ⟨ht.1.le, ht.2⟩).deriv]
      exact neg_le_neg (hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1.le))
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  have e1 : f 1 = ∑ i, (-(y i * Real.log (y i)) + (1 - y i) * Real.log (1 - y i)) := by
    simp only [hf, hx, hv]
    refine sum_congr rfl fun i _ ↦ ?_
    have : z i + 1 * (y i - z i) = y i := by ring
    rw [this]
  have e0 : f 0 - ψ 0 = ∑ i, (-(y i * Real.log (z i)) + (1 - y i) * Real.log (1 - z i)) := by
    simp only [hf, hψ, hx, hv, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have : z i + 0 * (y i - z i) = z i := by ring
    rw [this]
    ring
  rw [← e1, ← e0]
  linarith

/-- The scoring inequality when some `z i` may vanish (then `y i = 0`). -/
theorem scoring_nonneg {y z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (hz1 : ∑ i, z i = 1)
    (hy : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1) (hyz : ∀ i, z i = 0 → y i = 0) :
    ∑ i, (-(y i * Real.log (y i)) + (1 - y i) * Real.log (1 - y i))
      ≤ ∑ i, (-(y i * Real.log (z i)) + (1 - y i) * Real.log (1 - z i)) := by
  classical
  set s : Finset ι := univ.filter fun i ↦ z i ≠ 0 with hs
  have red : ∀ f : ι → ℝ, (∀ i, z i = 0 → f i = 0) → ∑ i, f i = ∑ i : s, f i := fun f hf ↦ by
    rw [sum_coe_sort s f, hs, sum_filter_of_ne]
    intro i _ hi h0
    exact hi (hf i h0)
  rw [red _ fun i hi ↦ by simp [hyz i hi], red _ fun i hi ↦ by simp [hyz i hi, hi]]
  refine scoring_pos (y := fun i : s ↦ y i) (z := fun i : s ↦ z i) (fun i ↦ ?_) ?_
    (fun i ↦ hy i) ?_
  · have := (mem_filter.1 i.2).2
    exact lt_of_le_of_ne (hz i) (Ne.symm this)
  · rw [← red z fun i hi ↦ hi, hz1]
  · rw [← red y hyz, hy1]

end LatinAsymptotics
