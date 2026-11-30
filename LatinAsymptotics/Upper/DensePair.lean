import LatinAsymptotics.Upper.BernoulliMore

/-!
# Dense row bound: expectations of `|U \ I₂| · f₁|U ∩ I₁| · f₂|U ∩ I₂|`
-/

open Finset

namespace LatinAsymptotics

variable {ι : Type*} [DecidableEq ι]

/-- `E (Δf)(B_k)²`. -/
noncomputable def Dsq (s : ℝ) (k : ℕ) (f : ℕ → ℝ) : ℝ := binE s k fun j ↦ (f (j + 1) - f j) ^ 2

theorem Eb_ite_mem (s : ℝ) {V : Finset ι} {x : ι} (hx : x ∈ V) (F : Finset ι → ℝ) :
    Eb s V (fun U ↦ if x ∈ U then F U else 0)
      = s * Eb s (V.erase x) (fun U ↦ F (insert x U)) := by
  rw [Eb_erase s hx]
  have h0 : Eb s (V.erase x) (fun U ↦ if x ∈ U then F U else 0) = 0 := by
    rw [Eb_congr s _ (g := fun _ ↦ (0 : ℝ)) (fun U hU ↦ if_neg fun h ↦ (mem_erase.1 (hU h)).1 rfl),
      Eb_const]
  have h1 : Eb s (V.erase x) (fun U ↦ if x ∈ insert x U then F (insert x U) else 0)
      = Eb s (V.erase x) (fun U ↦ F (insert x U)) :=
    Eb_congr s _ fun U _ ↦ if_pos (mem_insert_self x U)
  rw [h0, h1]; ring

theorem inter_insert_of_notMem {x : ι} {U I : Finset ι} (hx : x ∉ I) :
    insert x U ∩ I = U ∩ I := by
  rw [insert_inter_of_notMem hx]

theorem card_inter_insert_of_mem {x : ι} {U I : Finset ι} (hxU : x ∉ U) (hx : x ∈ I) :
    (insert x U ∩ I).card = (U ∩ I.erase x).card + 1 := by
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
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr hc, hcI⟩
  rw [e, card_insert_of_notMem (fun h ↦ hxU (mem_inter.1 h).1)]

/-- The term of a column `x` outside both index sets. -/
theorem Eb_mem_pair_le_out {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {V I₁ I₂ : Finset ι}
    (h₁ : I₁ ⊆ V) (h₂ : I₂ ⊆ V) {x : ι} (hx : x ∈ V) (hx₁ : x ∉ I₁) (hx₂ : x ∉ I₂)
    (f₁ f₂ : ℕ → ℝ) :
    Eb s V (fun U ↦ if x ∈ U then f₁ (U ∩ I₁).card * f₂ (U ∩ I₂).card else 0)
      ≤ s * (binE s I₁.card f₁ * binE s I₂.card f₂
        + (I₁ ∩ I₂).card * (s * (1 - s)) * √(Dsq s (I₁.card - 1) f₁ * Dsq s (I₂.card - 1) f₂)) := by
  rw [Eb_ite_mem s hx]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  have e : Eb s (V.erase x) (fun U ↦ f₁ (insert x U ∩ I₁).card * f₂ (insert x U ∩ I₂).card)
      = Eb s (V.erase x) (fun U ↦ f₁ (U ∩ I₁).card * f₂ (U ∩ I₂).card) :=
    Eb_congr s _ fun U _ ↦ by
      rw [inter_insert_of_notMem hx₁, inter_insert_of_notMem hx₂]
  rw [e]
  have hV₁ : I₁ ⊆ V.erase x := fun c hc ↦ mem_erase.2 ⟨fun h ↦ hx₁ (h ▸ hc), h₁ hc⟩
  have hV₂ : I₂ ⊆ V.erase x := fun c hc ↦ mem_erase.2 ⟨fun h ↦ hx₂ (h ▸ hc), h₂ hc⟩
  have h := (abs_le.1 (cov_lemma hs0 hs1 (V.erase x) I₁ I₂ f₁ f₂ hV₁ hV₂)).2
  unfold Dsq
  linarith

/-- The term of a column `x` in the first index set only. -/
theorem Eb_mem_pair_le_in {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {V I₁ I₂ : Finset ι}
    (h₁ : I₁ ⊆ V) (h₂ : I₂ ⊆ V) {x : ι} (hx : x ∈ V) (hx₁ : x ∈ I₁) (hx₂ : x ∉ I₂)
    (f₁ f₂ : ℕ → ℝ) :
    Eb s V (fun U ↦ if x ∈ U then f₁ (U ∩ I₁).card * f₂ (U ∩ I₂).card else 0)
      ≤ s * (binE s (I₁.card - 1) (fun j ↦ f₁ (j + 1)) * binE s I₂.card f₂
        + (I₁ ∩ I₂).card * (s * (1 - s))
          * √(Dsq s (I₁.card - 1 - 1) (fun j ↦ f₁ (j + 1)) * Dsq s (I₂.card - 1) f₂)) := by
  rw [Eb_ite_mem s hx]
  refine mul_le_mul_of_nonneg_left ?_ hs0
  have e : Eb s (V.erase x) (fun U ↦ f₁ (insert x U ∩ I₁).card * f₂ (insert x U ∩ I₂).card)
      = Eb s (V.erase x) (fun U ↦ f₁ ((U ∩ I₁.erase x).card + 1) * f₂ (U ∩ I₂).card) :=
    Eb_congr s _ fun U hU ↦ by
      have hxU : x ∉ U := fun h ↦ (mem_erase.1 (hU h)).1 rfl
      rw [card_inter_insert_of_mem hxU hx₁, inter_insert_of_notMem hx₂]
  rw [e]
  have hV₁ : I₁.erase x ⊆ V.erase x := erase_subset_erase _ h₁
  have hV₂ : I₂ ⊆ V.erase x := fun c hc ↦ mem_erase.2 ⟨fun h ↦ hx₂ (h ▸ hc), h₂ hc⟩
  have h := (abs_le.1 (cov_lemma hs0 hs1 (V.erase x) (I₁.erase x) I₂ (fun j ↦ f₁ (j + 1)) f₂
    hV₁ hV₂)).2
  have ei : I₁.erase x ∩ I₂ = I₁ ∩ I₂ := by
    ext c
    simp only [mem_inter, mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨fun hc ↦ hx₂ (hc ▸ h.2), h.1⟩, h.2⟩⟩
  rw [card_erase_of_mem hx₁, ei] at h
  unfold Dsq
  linarith

/-- `E |U \ I₂| f₁|U ∩ I₁| f₂|U ∩ I₂|`. -/
theorem Eb_sum_mem_pair_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {V I₁ I₂ : Finset ι}
    (h₁ : I₁ ⊆ V) (h₂ : I₂ ⊆ V) (f₁ f₂ : ℕ → ℝ) :
    ∑ x ∈ V \ I₂, Eb s V (fun U ↦ if x ∈ U then f₁ (U ∩ I₁).card * f₂ (U ∩ I₂).card else 0)
      ≤ s * ((((V \ I₂).card : ℝ) - (I₁ \ I₂).card)
          * (binE s I₁.card f₁ * binE s I₂.card f₂ + (I₁ ∩ I₂).card * (s * (1 - s))
              * √(Dsq s (I₁.card - 1) f₁ * Dsq s (I₂.card - 1) f₂))
        + (I₁ \ I₂).card
          * (binE s (I₁.card - 1) (fun j ↦ f₁ (j + 1)) * binE s I₂.card f₂
            + (I₁ ∩ I₂).card * (s * (1 - s))
              * √(Dsq s (I₁.card - 1 - 1) (fun j ↦ f₁ (j + 1)) * Dsq s (I₂.card - 1) f₂))) := by
  have hsub : I₁ \ I₂ ⊆ V \ I₂ := sdiff_subset_sdiff h₁ subset_rfl
  rw [← sum_sdiff hsub]
  have hc : (((V \ I₂) \ (I₁ \ I₂)).card : ℝ) = ((V \ I₂).card : ℝ) - (I₁ \ I₂).card := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hA := sum_le_sum fun x (hx : x ∈ (V \ I₂) \ (I₁ \ I₂)) ↦ by
    have hx' := mem_sdiff.1 hx
    have hx'' := mem_sdiff.1 hx'.1
    exact Eb_mem_pair_le_out hs0 hs1 h₁ h₂ hx''.1
      (fun h ↦ hx'.2 (mem_sdiff.2 ⟨h, hx''.2⟩)) hx''.2 f₁ f₂
  have hB := sum_le_sum fun x (hx : x ∈ I₁ \ I₂) ↦ by
    have hx' := mem_sdiff.1 hx
    exact Eb_mem_pair_le_in hs0 hs1 h₁ h₂ (h₁ hx'.1) hx'.1 hx'.2 f₁ f₂
  rw [sum_const, nsmul_eq_mul, hc] at hA
  rw [sum_const, nsmul_eq_mul] at hB
  linarith

end LatinAsymptotics
