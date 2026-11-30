import LatinAsymptotics.Upper.DenseTerm
import LatinAsymptotics.Upper.RowBoundMain

/-!
# Dense row bound: Steps B–E for a fixed column and a fixed `s`

`E_ξ[Z T / N] ≤ Φ + c₀ a₀ + (∑_w c_w) a`.
-/

open Finset

namespace LatinAsymptotics

namespace RowConst

/-- `Φ(s)` of Proposition "dense" (`m = n`). -/
noncomputable def PhiD (s : ℝ) (d : ℕ) (m : ℝ) : ℝ :=
  1 + e1 s d * (s * (m - 2 * d + 1) * e1 s d + 1 - e1 s d)
    + (1 - e1 s d) * (s * (m - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)

/-- `a₀(s)` of Proposition "dense". -/
noncomputable def a0D (s : ℝ) (d : ℕ) (m : ℝ) : ℝ :=
  s * (e1 s d * (e1 s d - e2 s d) + s * (1 - s) * (m - d) * kappa0 s d)

/-- `a(s)` of Proposition "dense". -/
noncomputable def aD (s : ℝ) (d : ℕ) (m : ℝ) : ℝ :=
  s ^ 2 * (e2 s d * (e2 s d - e3 s d) + s * (1 - s) * (m - d) * kappa s d)

end RowConst

open RowConst

theorem card_eq_inter_add_sum {ι : Type*} [DecidableEq ι] {U V : Finset ι} (hU : U ⊆ V)
    (I : Finset ι) :
    (U.card : ℝ) = ((U ∩ I).card : ℝ) + ∑ x ∈ V \ I, if x ∈ U then (1 : ℝ) else 0 := by
  have h1 : U.card = (U ∩ I).card + (U \ I).card := by
    rw [add_comm]; exact (card_sdiff_add_card_inter U I).symm
  have h2 : (V \ I).filter (· ∈ U) = U \ I := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hU h.1, h.2⟩, h.1⟩⟩
  rw [← sum_filter, h2, sum_const, nsmul_eq_mul, mul_one, h1]
  push_cast; rfl

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- **Steps B–E of Proposition "dense"** for a fixed column `u` and a fixed `s`. -/
theorem BGraph.dense_term_le (G : BGraph C S) (σ : C ≃ S) (u : C) (hadj : ∀ c, G.Adj c (σ c))
    {d : ℕ} (hd : 4 ≤ d) (hregC : ∀ c, (G.nbrC c).card = d) (hregS : ∀ w, (G.nbrS w).card = d)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Eb s (univ.erase u) (fun U ↦ G.Z u (univ.erase u \ U) σ * (1 + (U.card : ℝ))
        / (1 + ((U ∩ ((G.nbrC u).erase (σ u)).image σ.symm).card : ℝ)))
      ≤ PhiD s d (Fintype.card C) + G.c0 σ u * a0D s d (Fintype.card C)
        + (∑ w ∈ (G.nbrC u).erase (σ u), (G.cw σ u w : ℝ)) * aD s d (Fintype.card C) := by
  set n : ℝ := (Fintype.card C : ℝ) with hn
  set V := (univ : Finset C).erase u with hV
  set W := (G.nbrC u).erase (σ u) with hW
  set IN := W.image σ.symm with hIN
  set I0 := (G.nbrS (σ u)).erase u with hI0
  have hw0 : σ u ∈ G.nbrC u := by simp [BGraph.nbrC, hadj u]
  have hd' : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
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
  have hcV : (V.card : ℝ) = n - 1 := by
    rw [hV, card_erase_of_mem (mem_univ u), card_univ, Nat.cast_sub (Fintype.card_pos_iff.2 ⟨u⟩), hn]
    simp
  set F : Finset C → ℝ := fun U ↦
    1 + (∑ x ∈ V \ I0, if x ∈ U then
          1 / (1 + ((U ∩ IN).card : ℝ)) * (1 / (1 + ((U ∩ I0).card : ℝ))) else 0)
      + ∑ w ∈ W, if σ.symm w ∈ U then
          (∑ x ∈ V \ (G.nbrS w).erase u, if x ∈ U then
            1 / (1 + ((U ∩ IN).card : ℝ)) * (1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ)))
            else 0) else 0 with hF
  have hpt : ∀ U ⊆ V, G.Z u (V \ U) σ * (1 + (U.card : ℝ)) / (1 + ((U ∩ IN).card : ℝ)) = F U := by
    intro U hU
    have hM0 : (G.unrev (V \ U) (σ u) : ℝ) = 1 + ((U ∩ I0).card : ℝ) := by
      rw [G.unrev_sdiff u hU (hadj u)]; push_cast; rfl
    have hZ := G.Z_sdiff σ u hadj U
    have hMw : ∀ w ∈ W, (G.unrev (V \ U) w : ℝ) = 1 + ((U ∩ (G.nbrS w).erase u).card : ℝ) := by
      intro w hw
      have : G.Adj u w := by simpa [BGraph.nbrC] using (mem_erase.1 hw).2
      rw [G.unrev_sdiff u hU this]; push_cast; rfl
    set N : ℝ := 1 + ((U ∩ IN).card : ℝ) with hNdef
    have hNpos : 0 < N := by positivity
    have hNsum : N = 1 + ∑ w ∈ W, if σ.symm w ∈ U then (1 : ℝ) else 0 := by
      rw [hNdef, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      rw [← card_image_of_injective _ σ.symm.injective]
      congr 1
      ext c
      simp only [hIN, mem_image, mem_filter, mem_inter]
      constructor
      · rintro ⟨hcU, w, hw, rfl⟩
        exact ⟨w, ⟨hw, hcU⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwU⟩, rfl⟩
        exact ⟨hwU, w, hw, rfl⟩
    have hZT : G.Z u (V \ U) σ * (1 + (U.card : ℝ))
        = N + (∑ x ∈ V \ I0, if x ∈ U then 1 / (1 + ((U ∩ I0).card : ℝ)) else 0)
          + ∑ w ∈ W, if σ.symm w ∈ U then
            (∑ x ∈ V \ (G.nbrS w).erase u, if x ∈ U then
              1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ)) else 0) else 0 := by
      rw [hZ, hM0, add_mul, sum_mul, hNsum]
      have t0 : (1 + ((U ∩ I0).card : ℝ))⁻¹ * (1 + (U.card : ℝ))
          = 1 + ∑ x ∈ V \ I0, if x ∈ U then 1 / (1 + ((U ∩ I0).card : ℝ)) else 0 := by
        rw [card_eq_inter_add_sum hU I0]
        have hp : (1 : ℝ) + ((U ∩ I0).card : ℝ) ≠ 0 := by positivity
        have e : ∑ x ∈ V \ I0, (if x ∈ U then 1 / (1 + ((U ∩ I0).card : ℝ)) else 0)
            = (1 + ((U ∩ I0).card : ℝ))⁻¹ * ∑ x ∈ V \ I0, if x ∈ U then (1 : ℝ) else 0 := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp
        rw [e]
        field_simp
        ring
      have tw : ∀ w ∈ W, (if σ.symm w ∈ U then (G.unrev (V \ U) w : ℝ)⁻¹ else 0)
            * (1 + (U.card : ℝ))
          = (if σ.symm w ∈ U then (1 : ℝ) else 0) + if σ.symm w ∈ U then
            (∑ x ∈ V \ (G.nbrS w).erase u, if x ∈ U then
              1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ)) else 0) else 0 := by
        intro w hw
        split_ifs
        · rw [hMw w hw, card_eq_inter_add_sum hU ((G.nbrS w).erase u)]
          have hp : (1 : ℝ) + ((U ∩ (G.nbrS w).erase u).card : ℝ) ≠ 0 := by positivity
          have e : ∑ x ∈ V \ (G.nbrS w).erase u,
                (if x ∈ U then 1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ)) else 0)
              = (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ))⁻¹
                * ∑ x ∈ V \ (G.nbrS w).erase u, if x ∈ U then (1 : ℝ) else 0 := by
            rw [mul_sum]
            refine sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
          rw [e]
          field_simp
          ring
        · simp
      rw [t0, sum_congr rfl tw, sum_add_distrib]
      ring
    rw [hZT, hF]
    simp only
    rw [← hNdef, add_div, add_div, div_self hNpos.ne', sum_div, sum_div]
    refine congr_arg₂ _ (congr_arg₂ _ rfl (sum_congr rfl fun x _ ↦ ?_))
      (sum_congr rfl fun w _ ↦ ?_)
    · split_ifs
      · field_simp
      · simp
    · split_ifs
      · rw [sum_div]
        refine sum_congr rfl fun x _ ↦ ?_
        split_ifs
        · field_simp
        · simp
      · simp
  rw [Eb_congr s V hpt]
  simp only [hF]
  rw [Eb_add, Eb_add, Eb_const, Eb_sum, Eb_sum]
  have hD := dense_stepD hs0 hs1 (show 3 ≤ d by omega) hINV hI0V hcIN hcI0 hcV
  have hc0 : ((IN ∩ I0).card : ℝ) = G.c0 σ u := rfl
  rw [hc0] at hD
  have hCw : ∀ w ∈ W, Eb s V (fun U ↦ if σ.symm w ∈ U then
          (∑ x ∈ V \ (G.nbrS w).erase u, if x ∈ U then
            1 / (1 + ((U ∩ IN).card : ℝ)) * (1 / (1 + ((U ∩ (G.nbrS w).erase u).card : ℝ)))
            else 0) else 0)
      ≤ s * (e2 s d * (s * (n - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
        + G.cw σ u w * (s * (e2 s d * (e2 s d - e3 s d)
          + s * (1 - s) * (n - d) * kappa s d))) := by
    intro w hw
    set Iw := (G.nbrS w).erase u with hIw
    set x := σ.symm w with hx
    obtain ⟨hwne, hwN⟩ := mem_erase.1 hw
    have hxu : x ≠ u := fun h ↦ hwne (by rw [← Equiv.apply_symm_apply σ w, ← hx, h])
    have hxV : x ∈ V := mem_erase.2 ⟨hxu, mem_univ _⟩
    have hxIN : x ∈ IN := mem_image.2 ⟨w, hw, rfl⟩
    have hxadj : G.Adj x w := by have := hadj x; rwa [hx, Equiv.apply_symm_apply] at this
    have hxIw : x ∈ Iw := mem_erase.2 ⟨hxu, by simp [BGraph.nbrS, hxadj]⟩
    have hIwV : Iw ⊆ V := erase_subset_erase _ (subset_univ _)
    have hcIw : Iw.card = d - 1 := by
      have huw : G.Adj u w := by simpa [BGraph.nbrC] using hwN
      rw [hIw, card_erase_of_mem (by simp [BGraph.nbrS, huw]), hregS]
    rw [Eb_ite_mem s hxV]
    have hset : V \ Iw = V.erase x \ Iw.erase x := by
      ext c
      simp only [mem_sdiff, mem_erase, ne_eq, not_and]
      constructor
      · rintro ⟨hcV, hcI⟩
        exact ⟨⟨fun h ↦ hcI (h ▸ hxIw), hcV⟩, fun _ ↦ hcI⟩
      · rintro ⟨⟨hcx, hcV⟩, h⟩
        exact ⟨hcV, h hcx⟩
    have hcongr : Eb s (V.erase x) (fun U ↦ ∑ y ∈ V \ Iw, if y ∈ insert x U then
          1 / (1 + ((insert x U ∩ IN).card : ℝ)) * (1 / (1 + ((insert x U ∩ Iw).card : ℝ)))
          else 0)
        = Eb s (V.erase x) (fun U ↦ ∑ y ∈ V.erase x \ Iw.erase x, if y ∈ U then
          1 / (2 + ((U ∩ IN.erase x).card : ℝ)) * (1 / (2 + ((U ∩ Iw.erase x).card : ℝ)))
          else 0) := by
      refine Eb_congr s _ fun U hU ↦ ?_
      have hxU : x ∉ U := fun h ↦ (mem_erase.1 (hU h)).1 rfl
      rw [hset]
      refine sum_congr rfl fun y hy ↦ ?_
      have hyx : y ≠ x := (mem_erase.1 (mem_sdiff.1 hy).1).1
      have e1' : (1 : ℝ) + ((insert x U ∩ IN).card : ℝ) = 2 + ((U ∩ IN.erase x).card : ℝ) := by
        rw [card_inter_insert_of_mem hxU hxIN]; push_cast; ring
      have e2' : (1 : ℝ) + ((insert x U ∩ Iw).card : ℝ) = 2 + ((U ∩ Iw.erase x).card : ℝ) := by
        rw [card_inter_insert_of_mem hxU hxIw]; push_cast; ring
      rw [e1', e2']
      simp only [mem_insert, hyx, false_or]
    rw [hcongr, Eb_sum]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    have hC := dense_stepC hs0 hs1 hd (V := V.erase x) (I₁ := IN.erase x) (I₂ := Iw.erase x)
      (m := n) (erase_subset_erase _ hINV) (erase_subset_erase _ hIwV)
      (by rw [card_erase_of_mem hxIN, hcIN]; rfl) (by rw [card_erase_of_mem hxIw, hcIw]; rfl)
      (by
        rw [card_erase_of_mem hxV]
        have h1 : 1 ≤ V.card := card_pos.2 ⟨x, hxV⟩
        rw [Nat.cast_sub h1, hcV]; push_cast; ring)
    exact hC
  have hsum := sum_le_sum hCw
  have h5 : ∑ w ∈ W, s * (e2 s d * (s * (n - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
        + G.cw σ u w * (s * (e2 s d * (e2 s d - e3 s d)
          + s * (1 - s) * (n - d) * kappa s d)))
      = (1 - e1 s d) * (s * (n - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
        + (∑ w ∈ W, (G.cw σ u w : ℝ)) * aD s d n := by
    have he := e2_eq s (show 2 ≤ d by omega)
    have e : ∀ w ∈ W, s * (e2 s d * (s * (n - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d)
          + G.cw σ u w * (s * (e2 s d * (e2 s d - e3 s d)
            + s * (1 - s) * (n - d) * kappa s d)))
        = s * (e2 s d * (s * (n - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d))
          + G.cw σ u w * aD s d n := fun w _ ↦ by unfold aD; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_const, ← sum_mul, hcW, nsmul_eq_mul, hd']
    linear_combination (s * (n - 2 * d + 2) * e2 s d + 1 - 2 * e2 s d) * he
  unfold PhiD a0D
  linarith

end LatinAsymptotics
