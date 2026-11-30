import Erdos725Proof.AssemblyInputs
import MajorityDynamics.Literature.LWFormal.Bip.Final

/-!
# The dense regular-graph count (input `in:lw`)

`RegCountDense` is the regular case of Theorem 1.1 of Liebenau and Wormald (bipartite graphs).
That theorem is formalised, for general degree sequences, in the Lean development accompanying
G. Goel and A. Sah, *Majority dynamics on sparse random graphs* (arXiv:2609.14957),
<https://github.com/gopalkgoel/sparse-majority-dynamics-lean>, as `LW.Bip.theorem_1_1`.
This file only specialises it: both sides have `n` vertices, all degrees are `d`, `m = n d`.
-/

open Finset Filter Topology

namespace Erdos725Proof

namespace RegDense

/-- Diagonal choice: if every `P K` holds eventually, then `P (κ n) n` holds eventually for some
`κ → ∞`. -/
theorem exists_diag (P : ℕ → ℕ → Prop) (h : ∀ K, ∀ᶠ n in atTop, P K n) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ᶠ n in atTop, P (κ n) n := by
  classical
  have h' : ∀ K, ∃ N, ∀ n, N ≤ n → P K n := fun K ↦ eventually_atTop.1 (h K)
  choose N hN using h'
  let M : ℕ → ℕ := fun K ↦ ∑ j ∈ range (K + 1), N j
  have hNM : ∀ K, N K ≤ M K := fun K ↦
    single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) (self_mem_range_succ K)
  refine ⟨fun n ↦ Nat.findGreatest (fun K ↦ M K ≤ n) n, ?_, ?_⟩
  · refine tendsto_atTop.2 fun K ↦ ?_
    filter_upwards [eventually_ge_atTop (max (M K) K)] with n hn
    exact Nat.le_findGreatest (le_trans (le_max_right _ _) hn) (le_trans (le_max_left _ _) hn)
  · filter_upwards [eventually_ge_atTop (M 0)] with n hn
    have hs : M (Nat.findGreatest (fun K ↦ M K ≤ n) n) ≤ n :=
      Nat.findGreatest_spec (P := fun K ↦ M K ≤ n) (Nat.zero_le n) hn
    exact hN _ n (le_trans (hNM _) hs)

theorem tendsto_log_sq_div_sqrt :
    Tendsto (fun n : ℕ ↦ Real.log n ^ 2 / Real.sqrt n) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).const_mul 4
  rw [mul_zero] at h3
  refine h3.congr fun n ↦ ?_
  simp only [Function.comp_apply, one_mul, add_zero]
  rw [Real.log_sqrt (Nat.cast_nonneg n)]
  ring

/-- `|log (1 + θ)| ≤ 2 |θ|` for `|θ| ≤ 1/2`. -/
theorem abs_log_one_add_le {θ : ℝ} (h : |θ| ≤ 1 / 2) : |Real.log (1 + θ)| ≤ 2 * |θ| := by
  have h1 := (abs_le.1 h).1
  have hpos : 0 < 1 + θ := by linarith
  have hu : Real.log (1 + θ) ≤ θ := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hl : -(2 * |θ|) ≤ Real.log (1 + θ) := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at this
    have h3 : (1 + θ)⁻¹ - 1 = -θ / (1 + θ) := by field_simp; ring
    have h4 : -θ / (1 + θ) ≤ 2 * |θ| := by
      rw [div_le_iff₀ hpos]
      nlinarith [neg_le_abs θ, abs_nonneg θ]
    linarith
  exact abs_le.2 ⟨hl, hu.trans (by linarith [le_abs_self θ, abs_nonneg θ])⟩

/-- The Liebenau–Wormald probability of the constant degree sequence is the proportion of regular
graphs among the graphs with `n d` edges. -/
theorem probG_const (n d : ℕ) :
    LW.Bip.probG n n (n * d) (fun _ ↦ d) (fun _ ↦ d) =
      ((regGraphs n d).card : ℝ) / ((n * n).choose (n * d) : ℝ) := by
  classical
  unfold LW.Bip.probG LW.prob
  have hc : (LW.Bip.Gm n n (n * d)).card = (n * n).choose (n * d) := by
    simp [LW.Bip.Gm, card_powersetCard]
  rw [hc]
  congr 2
  refine congrArg card ?_
  ext G
  simp only [mem_filter, LW.Bip.Gm, mem_powersetCard, subset_univ, true_and, mem_regGraphs,
    IsRegular, colCells, symCells, funext_iff, LW.Bip.ldeg, LW.Bip.rdeg]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact IsRegular.card_eq (d := d) h

theorem probB_const (n d : ℕ) :
    LW.Bip.probB n n (n * d) (fun _ ↦ d) (fun _ ↦ d) =
      (((n * n).choose (n * d) : ℝ))⁻¹ ^ 2 * (n.choose d : ℝ) ^ (2 * n) := by
  unfold LW.Bip.probB
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [two_mul, pow_add, mul_assoc]

theorem Htilde_const {n : ℕ} (hn : n ≠ 0) (d : ℕ) :
    LW.Bip.Htilde (fun _ : Fin n ↦ d) (fun _ : Fin n ↦ d) = Real.exp (-1 / 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : LW.Bip.mean (fun _ : Fin n ↦ d) = d := by
    simp [LW.Bip.mean, hn']
  have hv : LW.Bip.var (fun _ : Fin n ↦ d) = 0 := by
    simp [LW.Bip.var, hm]
  unfold LW.Bip.Htilde
  rw [hv]
  congr 1
  simp
  ring

end RegDense

open RegDense in
/-- **Input `in:lw`**: the Liebenau–Wormald count of dense regular bipartite graphs. -/
theorem regCountDense : RegCountDense := by
  obtain ⟨μ₀, hμ₀, H⟩ := LW.Bip.theorem_1_1
  intro φ hφ1 hφ2
  refine ⟨μ₀, hμ₀, fun d hdμ hdK ↦ ?_⟩
  have hd_top : Tendsto (fun n ↦ (d n : ℝ)) atTop atTop := by
    simpa using hdK 0
  have hexp : 0 < 3 - 5 * φ := by linarith
  -- the diagonal sequence
  have hP : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
      2 * Real.log n ^ K ≤ d n ∧ (K : ℝ) * 8 ≤ (d n : ℝ) ^ (3 - 5 * φ) := by
    intro K
    have h1 := (hdK K).eventually_ge_atTop 2
    have h2 := ((tendsto_rpow_atTop hexp).comp hd_top).eventually_ge_atTop ((K : ℝ) * 8)
    have h3 : ∀ᶠ n : ℕ in atTop, 0 < Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0
    filter_upwards [h1, h2, h3] with n h1 h2 h3
    exact ⟨(le_div_iff₀ (pow_pos h3 K)).1 h1, h2⟩
  obtain ⟨κ, hκ, hκP⟩ := exists_diag _ hP
  obtain ⟨C, N, HC⟩ := H φ hφ1 hφ2 (fun n ↦ (κ n : ℝ))
    (tendsto_natCast_atTop_atTop.comp hκ)
  -- the error tends to zero
  have hE : Tendsto (fun n : ℕ ↦ |C| * 2 *
      (Real.log n ^ 2 / Real.sqrt n + (d n : ℝ) ^ (5 * φ - 3))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (d n : ℝ) ^ (5 * φ - 3)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hexp).comp hd_top
      refine this.congr fun n ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      ring
    simpa using (tendsto_log_sq_div_sqrt.add h1).const_mul (|C| * 2)
  refine ⟨|C| * 4, ?_⟩
  filter_upwards [hdμ, hκP, eventually_ge_atTop N, eventually_ge_atTop 1,
    hd_top.eventually_gt_atTop 0, hE.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hμn hPn hN hn1 hdpos hEn
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set D : ℝ := (d n : ℝ) with hD
  have hcast : ((n * d n : ℕ) : ℝ) = n * D := by push_cast; rfl
  obtain ⟨θ, hθ, hEq⟩ := HC n hN n (n * d n)
    (by
      rw [hcast]
      have : (n : ℝ) * D / (n * n) = D / n := by field_simp
      rwa [this])
    (by
      rw [hcast, Real.mul_rpow hnpos.le hdpos.le]
      have h2 : ((n : ℝ) + n) ^ (5 - 5 * φ) = (2 : ℝ) ^ (5 - 5 * φ) * (n : ℝ) ^ (5 - 5 * φ) := by
        rw [← two_mul, Real.mul_rpow (by norm_num) hnpos.le]
      have h3 : (n : ℝ) * n * ((n : ℝ) ^ (3 - 5 * φ) * D ^ (3 - 5 * φ)) =
          (n : ℝ) ^ (5 - 5 * φ) * D ^ (3 - 5 * φ) := by
        have : (n : ℝ) ^ (5 - 5 * φ) = (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (3 - 5 * φ) := by
          rw [← Real.rpow_add hnpos]; congr 1; ring
        rw [this, Real.rpow_two]; ring
      have h4 : (2 : ℝ) ^ (5 - 5 * φ) ≤ 8 := by
        calc (2 : ℝ) ^ (5 - 5 * φ) ≤ (2 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 8 := by norm_num
      rw [h2, h3]
      have hn5 : 0 ≤ (n : ℝ) ^ (5 - 5 * φ) := Real.rpow_nonneg hnpos.le _
      have hκ0 : (0 : ℝ) ≤ κ n := Nat.cast_nonneg _
      calc (κ n : ℝ) * ((2 : ℝ) ^ (5 - 5 * φ) * (n : ℝ) ^ (5 - 5 * φ))
          ≤ (κ n : ℝ) * (8 * (n : ℝ) ^ (5 - 5 * φ)) := by gcongr
        _ = (n : ℝ) ^ (5 - 5 * φ) * ((κ n : ℝ) * 8) := by ring
        _ ≤ (n : ℝ) ^ (5 - 5 * φ) * D ^ (3 - 5 * φ) := by gcongr; exact hPn.2)
    (by
      rw [hcast, Real.rpow_natCast]
      nlinarith [hPn.1])
    (fun _ ↦ d n) (fun _ ↦ d n)
    (by
      refine ⟨by simp, by simp, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      · rw [hcast, mul_div_cancel_left₀ _ hnpos.ne', sub_self, abs_zero]
        exact Real.rpow_nonneg hdpos.le _)
  -- the error term
  have herr : LW.Bip.err11 φ n n (n * d n) =
      2 * (Real.log n ^ 2 / Real.sqrt n) + D ^ (5 * φ - 3) := by
    unfold LW.Bip.err11
    rw [hcast, mul_div_cancel_left₀ _ hnpos.ne', min_self]
    have : D ^ (5 * φ - 5) * ((n : ℝ) * D) ^ 2 / (n * n) = D ^ (5 * φ - 3) := by
      have h5 : D ^ (5 * φ - 3) = D ^ (5 * φ - 5) * D ^ (2 : ℝ) := by
        rw [← Real.rpow_add hdpos]; congr 1; ring
      rw [h5, Real.rpow_two]
      field_simp
    rw [this]; ring
  have hL : 0 ≤ Real.log n ^ 2 / Real.sqrt n := by positivity
  have hDr : 0 ≤ D ^ (5 * φ - 3) := Real.rpow_nonneg hdpos.le _
  have hθ' : |θ| ≤ |C| * 2 * (Real.log n ^ 2 / Real.sqrt n + D ^ (5 * φ - 3)) := by
    refine hθ.trans ?_
    rw [herr]
    calc C * (2 * (Real.log n ^ 2 / Real.sqrt n) + D ^ (5 * φ - 3))
        ≤ |C| * (2 * (Real.log n ^ 2 / Real.sqrt n) + D ^ (5 * φ - 3)) := by
          gcongr; exact le_abs_self C
      _ ≤ |C| * 2 * (Real.log n ^ 2 / Real.sqrt n + D ^ (5 * φ - 3)) := by
          nlinarith [abs_nonneg C]
  have hθhalf : |θ| ≤ 1 / 2 := hθ'.trans hEn
  have hpos : 0 < 1 + θ := by linarith [(abs_le.1 hθhalf).1]
  refine ⟨Real.log (1 + θ), ?_, ?_⟩
  · refine (abs_log_one_add_le hθhalf).trans ?_
    nlinarith [hθ']
  · rw [Real.exp_add, Real.exp_log hpos, regMain]
    by_cases hdn : d n ≤ n
    · rw [probG_const, probB_const, Htilde_const hn0] at hEq
      have hch : (0 : ℝ) < ((n * n).choose (n * d n) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.mul_le_mul_left _ hdn)
      rw [div_eq_iff hch.ne'] at hEq
      rw [hEq]
      field_simp
    · have hempty : regGraphs n (d n) = ∅ := by
        refine eq_empty_of_forall_notMem fun G hG ↦ hdn ?_
        have hc := (mem_regGraphs.1 hG).1 ⟨0, by omega⟩
        have hu := card_colCells_univ (⟨0, by omega⟩ : Fin n)
        calc d n = _ := hc.symm
          _ ≤ (colCells (univ : Graph n) ⟨0, by omega⟩).card :=
            card_le_card (filter_subset_filter _ (subset_univ G))
          _ = n := hu
      rw [hempty, Nat.choose_eq_zero_of_lt (not_le.1 hdn)]
      simp [hn0]

end Erdos725Proof
