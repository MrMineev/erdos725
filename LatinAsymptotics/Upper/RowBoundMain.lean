import LatinAsymptotics.Upper.RowBound

/-!
# The row bound for a fixed column and a fixed `s`: main estimate
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- The term of `w ∈ W` in `E[Z / N]`. -/
theorem BGraph.term_le (G : BGraph C S) (σ : C ≃ S) (u : C) (hadj : ∀ c, G.Adj c (σ c)) {d : ℕ}
    (hregC : ∀ c, (G.nbrC c).card = d) (hregS : ∀ w, (G.nbrS w).card = d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {w : S} (hw : w ∈ (G.nbrC u).erase (σ u)) :
    Eb s (univ.erase u) (fun U ↦ if σ.symm w ∈ U then
        1 / (1 + ((U ∩ ((G.nbrC u).erase (σ u)).image σ.symm).card : ℝ))
          * (1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ))) else 0)
      ≤ s * (e2 s d ^ 2 + G.cw σ u w * (s * (1 - s)) * kappa s d) := by
  set V := (univ : Finset C).erase u
  set IN := ((G.nbrC u).erase (σ u)).image σ.symm with hIN
  set Iw := (G.nbrS w).erase u with hIw
  set x := σ.symm w with hx
  obtain ⟨hwne, hwN⟩ := mem_erase.1 hw
  have hxu : x ≠ u := fun h ↦ hwne (by rw [← Equiv.apply_symm_apply σ w, ← hx, h])
  have hxV : x ∈ V := mem_erase.2 ⟨hxu, mem_univ _⟩
  have hxIN : x ∈ IN := mem_image.2 ⟨w, hw, rfl⟩
  have hxadj : G.Adj x w := by have := hadj x; rwa [hx, Equiv.apply_symm_apply] at this
  have hxIw : x ∈ Iw := mem_erase.2 ⟨hxu, by simp [BGraph.nbrS, hxadj]⟩
  have hINV : IN ⊆ V := by
    intro c hc
    obtain ⟨w', hw', rfl⟩ := mem_image.1 hc
    refine mem_erase.2 ⟨fun h ↦ (mem_erase.1 hw').1 ?_, mem_univ _⟩
    rw [← Equiv.apply_symm_apply σ w', h]
  have hIwV : Iw ⊆ V := erase_subset_erase _ (subset_univ _)
  have hcIN : IN.card = d - 1 := by
    rw [hIN, card_image_of_injective _ σ.symm.injective,
      card_erase_of_mem (by simp [BGraph.nbrC, hadj u]), hregC]
  have hcIw : Iw.card = d - 1 := by
    have huw : G.Adj u w := by simpa [BGraph.nbrC] using hwN
    rw [hIw, card_erase_of_mem (by simp [BGraph.nbrS, huw]), hregS]
  rw [Eb_erase s hxV]
  have h0 : Eb s (V.erase x) (fun U ↦ if x ∈ U then
      1 / (1 + ((U ∩ IN).card : ℝ)) * (1 / (1 + ((U ∩ Iw).card : ℝ))) else 0) = 0 := by
    rw [Eb_congr s _ (g := fun _ ↦ (0 : ℝ)) (fun U hU ↦ if_neg fun h ↦ (mem_erase.1 (hU h)).1 rfl),
      Eb_const]
  have hins : ∀ (I : Finset C), x ∈ I → ∀ U ⊆ V.erase x,
      (1 : ℝ) + ((insert x U ∩ I).card : ℝ) = 2 + ((U ∩ I.erase x).card : ℝ) := by
    intro I hxI U hU
    have hxU : x ∉ U := fun h ↦ (mem_erase.1 (hU h)).1 rfl
    have e : insert x U ∩ I = insert x (U ∩ I.erase x) := by
      ext c
      simp only [mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | hc, hcI⟩
        · exact Or.inl rfl
        · by_cases hcx : c = x
          · exact Or.inl hcx
          · exact Or.inr ⟨hc, hcx, hcI⟩
      · rintro (rfl | ⟨hc, -, hcI⟩)
        · exact ⟨Or.inl rfl, hxI⟩
        · exact ⟨Or.inr hc, hcI⟩
    rw [e, card_insert_of_notMem (fun h ↦ hxU (mem_inter.1 h).1)]
    push_cast
    ring
  have h1 : Eb s (V.erase x) (fun U ↦ if x ∈ insert x U then
      1 / (1 + ((insert x U ∩ IN).card : ℝ)) * (1 / (1 + ((insert x U ∩ Iw).card : ℝ))) else 0)
      = Eb s (V.erase x) (fun U ↦ 1 / (2 + ((U ∩ IN.erase x).card : ℝ))
          * (1 / (2 + ((U ∩ Iw.erase x).card : ℝ)))) :=
    Eb_congr s _ fun U hU ↦ by
      rw [if_pos (mem_insert_self x U), hins IN hxIN U hU, hins Iw hxIw U hU]
  rw [h0, h1, mul_zero, add_zero]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  have hb := Eb_inv_two_add_mul_le hs0 hs1 (d := d) (V := V.erase x) (I₁ := IN.erase x)
    (I₂ := Iw.erase x) (erase_subset_erase _ hINV) (erase_subset_erase _ hIwV)
    (by rw [card_erase_of_mem hxIN, hcIN]; rfl) (by rw [card_erase_of_mem hxIw, hcIw]; rfl)
  exact hb

/-- **Steps 2–5 of Proposition "row"** for a fixed column `u` and a fixed `s`. -/
theorem BGraph.row_cost_le (G : BGraph C S) (σ : C ≃ S) (u : C) (hadj : ∀ c, G.Adj c (σ c))
    {d : ℕ} (hregC : ∀ c, (G.nbrC c).card = d) (hregS : ∀ w, (G.nbrS w).card = d) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Eb (1 - s) (univ.erase u) (fun B ↦ Real.log (G.unrev B (σ u)) + Real.log (G.Z u B σ))
      ≤ 2 * beta s d + Real.log (cE s d)
        + 1 / cE s d * (1 - s) * (G.c0 σ u * s * kappa0 s d
          + (∑ w ∈ (G.nbrC u).erase (σ u), (G.cw σ u w : ℝ)) * s ^ 2 * kappa s d) := by
  set V := (univ : Finset C).erase u with hV
  set W := (G.nbrC u).erase (σ u) with hW
  set IN := W.image σ.symm with hIN
  set I0 := (G.nbrS (σ u)).erase u with hI0
  have hw0 : σ u ∈ G.nbrC u := by simp [BGraph.nbrC, hadj u]
  have hd : 1 ≤ d := by rw [← hregC u]; exact card_pos.2 ⟨_, hw0⟩
  have hd' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
  have hE := cE_pos hs0 hs1 hd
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
  rw [Eb_compl, sub_sub_cancel]
  -- pointwise bound
  set F : Finset C → ℝ := fun U ↦
    (Real.log (1 + ((U ∩ I0).card : ℝ)) + Real.log (1 + ((U ∩ IN).card : ℝ)))
      + ((Real.log (cE s d) - 1) + 1 / cE s d *
        (1 / (1 + ((U ∩ IN).card : ℝ)) * (1 / (1 + ((U ∩ I0).card : ℝ)))
          + ∑ w ∈ W, if σ.symm w ∈ U then 1 / (1 + ((U ∩ IN).card : ℝ))
              * (1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ))) else 0)) with hF
  have hpt : ∀ U ⊆ V, Real.log (G.unrev (V \ U) (σ u)) + Real.log (G.Z u (V \ U) σ) ≤ F U := by
    intro U hU
    have hM0 : (G.unrev (V \ U) (σ u) : ℝ) = 1 + ((U ∩ I0).card : ℝ) := by
      rw [G.unrev_sdiff u hU (hadj u)]; push_cast; rfl
    have hZ := G.Z_sdiff σ u hadj U
    have hMw : ∀ w ∈ W, (G.unrev (V \ U) w : ℝ) = 1 + ((U ∩ (G.nbrS w).erase u).card : ℝ) := by
      intro w hw
      have : G.Adj u w := by simpa [BGraph.nbrC] using (mem_erase.1 hw).2
      rw [G.unrev_sdiff u hU this]; push_cast; rfl
    set M0 : ℝ := 1 + ((U ∩ I0).card : ℝ) with hM0def
    set N : ℝ := 1 + ((U ∩ IN).card : ℝ) with hNdef
    have hM0pos : 0 < M0 := by positivity
    have hNpos : 0 < N := by positivity
    have hZeq : G.Z u (V \ U) σ = 1 / M0
        + ∑ w ∈ W, if σ.symm w ∈ U then 1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ)) else 0 := by
      rw [hZ, hM0, one_div]
      congr 1
      refine sum_congr rfl fun w hw ↦ ?_
      rw [hMw w hw, one_div]
    have hsum0 : 0 ≤ ∑ w ∈ W, if σ.symm w ∈ U
        then 1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ)) else 0 :=
      sum_nonneg fun w _ ↦ by split_ifs <;> positivity
    have hZpos : 0 < G.Z u (V \ U) σ := by
      rw [hZeq]; have : 0 < 1 / M0 := by positivity
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hZpos (mul_pos hNpos hE))
    rw [Real.log_div hZpos.ne' (mul_pos hNpos hE).ne', Real.log_mul hNpos.ne' hE.ne'] at hlog
    have hdiv : G.Z u (V \ U) σ / (N * cE s d) = 1 / cE s d * (1 / N * (1 / M0)
        + ∑ w ∈ W, if σ.symm w ∈ U then 1 / N
              * (1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ))) else 0) := by
      rw [hZeq, div_eq_mul_inv, mul_inv, add_mul, sum_mul, mul_add, mul_sum]
      congr 1
      · field_simp
      · refine sum_congr rfl fun w _ ↦ ?_
        split_ifs
        · field_simp
        · simp
    rw [hM0]
    simp only [hF]
    rw [← hdiv]
    linarith
  refine (Eb_mono hs0 hs1 V hpt).trans ?_
  -- expectation of the bound
  simp only [hF]
  rw [Eb_add, Eb_add, Eb_add, Eb_const, Eb_const_mul, Eb_add, Eb_sum,
    Eb_card hs0 hs1 hI0V (fun j ↦ Real.log (1 + (j : ℝ))),
    Eb_card hs0 hs1 hINV (fun j ↦ Real.log (1 + (j : ℝ))), hcI0, hcIN]
  have h3 := Eb_inv_one_add_mul_le hs0 hs1 (d := d) hINV hI0V hcIN hcI0
  have h4 : ∑ w ∈ W, Eb s V (fun U ↦ if σ.symm w ∈ U then 1 / (1 + ((U ∩ IN).card : ℝ))
        * (1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ))) else 0)
      ≤ ∑ w ∈ W, s * (e2 s d ^ 2 + G.cw σ u w * (s * (1 - s)) * kappa s d) :=
    sum_le_sum fun w hw ↦ G.term_le σ u hadj hregC hregS hs0 hs1 hw
  have h5 : ∑ w ∈ W, s * (e2 s d ^ 2 + G.cw σ u w * (s * (1 - s)) * kappa s d)
      = ((d : ℝ) - 1) * s * e2 s d ^ 2
        + (1 - s) * ((∑ w ∈ W, (G.cw σ u w : ℝ)) * s ^ 2 * kappa s d) := by
    simp only [mul_add, sum_add_distrib, sum_const, hcW, nsmul_eq_mul, hd']
    rw [sum_mul, sum_mul, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun w _ ↦ by ring
  have hc0 : ((IN ∩ I0).card : ℝ) = G.c0 σ u := rfl
  rw [hc0] at h3
  have hinv : 0 ≤ 1 / cE s d := by positivity
  have hmul := mul_le_mul_of_nonneg_left (add_le_add h3 (h4.trans_eq h5)) hinv
  have hcE : 1 / cE s d * (e1 s d ^ 2 + ((d : ℝ) - 1) * s * e2 s d ^ 2) = 1 := by
    unfold cE at hE ⊢
    field_simp
  unfold beta
  nlinarith [hmul, hcE]

end LatinAsymptotics
