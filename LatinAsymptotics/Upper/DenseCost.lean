import LatinAsymptotics.Upper.DenseRow

/-!
# Dense row bound: Step A for a fixed column and a fixed `s`

`ln Z = ln N - ln T + ln (Z T / N)` and `ln y ≤ ln c - 1 + y / c`.
-/

open Finset

namespace LatinAsymptotics

open RowConst

theorem binE_const (s c : ℝ) : ∀ k, binE s k (fun _ ↦ c) = c
  | 0 => rfl
  | k + 1 => by simp only [binE, binE_const s c k]; ring

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- **Steps A–E of Proposition "dense"** for a fixed column `u`, a fixed `s` and any `c > 0`. -/
theorem BGraph.dense_cost_le (G : BGraph C S) (σ : C ≃ S) (u : C) (hadj : ∀ c, G.Adj c (σ c))
    {d : ℕ} (hd : 4 ≤ d) (hregC : ∀ c, (G.nbrC c).card = d) (hregS : ∀ w, (G.nbrS w).card = d)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {c : ℝ} (hc : 0 < c) :
    Eb (1 - s) (univ.erase u) (fun B ↦ Real.log (G.unrev B (σ u)) + Real.log (G.Z u B σ))
      ≤ 2 * beta s d - beta s (Fintype.card C) + Real.log c - 1
        + 1 / c * (PhiD s d (Fintype.card C) + G.c0 σ u * a0D s d (Fintype.card C)
          + (∑ w ∈ (G.nbrC u).erase (σ u), (G.cw σ u w : ℝ)) * aD s d (Fintype.card C)) := by
  set V := (univ : Finset C).erase u with hV
  set W := (G.nbrC u).erase (σ u) with hW
  set IN := W.image σ.symm with hIN
  set I0 := (G.nbrS (σ u)).erase u with hI0
  have hw0 : σ u ∈ G.nbrC u := by simp [BGraph.nbrC, hadj u]
  have hINV : IN ⊆ V := by
    intro c hc
    obtain ⟨w', hw', rfl⟩ := mem_image.1 hc
    refine mem_erase.2 ⟨fun h ↦ (mem_erase.1 hw').1 ?_, mem_univ _⟩
    rw [← Equiv.apply_symm_apply σ w', h]
  have hI0V : I0 ⊆ V := erase_subset_erase _ (subset_univ _)
  have hcW : W.card = d - 1 := by rw [hW, card_erase_of_mem hw0, hregC]
  have hcIN : IN.card = d - 1 := by rw [hIN, card_image_of_injective _ σ.symm.injective, hcW]
  have hcI0 : I0.card = d - 1 := by
    rw [hI0, card_erase_of_mem (by simp [BGraph.nbrS, hadj u]), hregS]
  have hcV : V.card = Fintype.card C - 1 := by
    rw [hV, card_erase_of_mem (mem_univ u), card_univ]
  rw [Eb_compl, sub_sub_cancel]
  set F : Finset C → ℝ := fun U ↦
    (Real.log (1 + ((U ∩ I0).card : ℝ)) + Real.log (1 + ((U ∩ IN).card : ℝ)))
      + ((Real.log c - 1 - Real.log (1 + ((U ∩ V).card : ℝ))) + 1 / c *
        (G.Z u (V \ U) σ * (1 + (U.card : ℝ)) / (1 + ((U ∩ IN).card : ℝ)))) with hF
  have hpt : ∀ U ⊆ V, Real.log (G.unrev (V \ U) (σ u)) + Real.log (G.Z u (V \ U) σ) ≤ F U := by
    intro U hU
    have hM0 : (G.unrev (V \ U) (σ u) : ℝ) = 1 + ((U ∩ I0).card : ℝ) := by
      rw [G.unrev_sdiff u hU (hadj u)]; push_cast; rfl
    have hZ := G.Z_sdiff σ u hadj U
    have hUV : U ∩ V = U := inter_eq_left.2 hU
    set N : ℝ := 1 + ((U ∩ IN).card : ℝ) with hNdef
    set T : ℝ := 1 + (U.card : ℝ) with hTdef
    have hNpos : 0 < N := by positivity
    have hTpos : 0 < T := by positivity
    have hZpos : 0 < G.Z u (V \ U) σ := by
      rw [hZ, hM0]
      have h1 : (0 : ℝ) < (1 + ((U ∩ I0).card : ℝ))⁻¹ := by positivity
      have h2 : (0 : ℝ) ≤ ∑ w ∈ W, if σ.symm w ∈ U then (G.unrev (V \ U) w : ℝ)⁻¹ else 0 :=
        sum_nonneg fun w _ ↦ by split_ifs <;> positivity
      linarith
    have hy : 0 < G.Z u (V \ U) σ * T / N := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hy hc)
    rw [Real.log_div hy.ne' hc.ne', Real.log_div (mul_pos hZpos hTpos).ne' hNpos.ne',
      Real.log_mul hZpos.ne' hTpos.ne'] at hlog
    rw [hM0]
    simp only [hF]
    rw [hUV, ← hNdef, ← hTdef]
    have e : 1 / c * (G.Z u (V \ U) σ * T / N) = G.Z u (V \ U) σ * T / N / c := by ring
    rw [e]
    linarith
  refine (Eb_mono hs0 hs1 V hpt).trans ?_
  simp only [hF]
  rw [Eb_add, Eb_add, Eb_add, Eb_const_mul,
    Eb_card hs0 hs1 hI0V (fun j ↦ Real.log (1 + (j : ℝ))),
    Eb_card hs0 hs1 hINV (fun j ↦ Real.log (1 + (j : ℝ))), hcI0, hcIN]
  have hsub : Eb s V (fun U ↦ Real.log c - 1 - Real.log (1 + ((U ∩ V).card : ℝ)))
      = Real.log c - 1 - beta s (Fintype.card C) := by
    have := Eb_card hs0 hs1 (subset_refl V) (fun j ↦ Real.log c - 1 - Real.log (1 + (j : ℝ)))
    rw [this, hcV, binE_sub, binE_const]
    rfl
  rw [hsub]
  have hterm := G.dense_term_le σ u hadj hd hregC hregS hs0 hs1
  have hinv : 0 ≤ 1 / c := by positivity
  have hmul := mul_le_mul_of_nonneg_left hterm hinv
  unfold beta
  linarith

end LatinAsymptotics
