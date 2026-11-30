import LatinAsymptotics.Upper.CycleCount
import LatinAsymptotics.Upper.Trunc

/-!
# Counting alternating cycles (a weak form of Lemma "altcount" and Corollary "alt")

In a graph all of whose symbols have degree `d`, an alternating cycle with `ℓ` columns is
determined by one of its columns and `ℓ - 1` steps with at most `d - 1` choices each. Hence
`Σ_γ t^{ℓ(γ)} ≤ |C| t r / (1 - r)` for `r = t (d - 1) < 1`. With `t = θ / d` this is at most
`(n / d) θ² / (1 - θ)`, which is all that the proof of the coefficient `3/2` needs, because `θ`
may be taken arbitrarily small there.
-/

open Finset

namespace LatinAsymptotics

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- `Σ_γ t^{ℓ(γ)} ≤ |C| t r / (1 - r)`, `r = t (d - 1)`, the sum being over the alternating cycles. -/
theorem BGraph.sum_altCycles_le (G : BGraph C S) (σ : C ≃ S)
    (hadj : ∀ c, G.Adj c (σ c)) {d : ℕ}
    (hregS : ∀ w, (G.nbrS w).card = d) {t : ℝ} (ht : 0 ≤ t)
    (hr : t * ((d - 1 : ℕ) : ℝ) < 1) :
    ∑ γ ∈ G.altCycles σ ∅, t ^ γ.support.card
      ≤ Fintype.card C * t * (t * ((d - 1 : ℕ) : ℝ)) / (1 - t * ((d - 1 : ℕ) : ℝ)) := by
  classical
  set r := t * ((d - 1 : ℕ) : ℝ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  set N : C → Finset C := fun p ↦ (G.nbrS (σ p)).erase p with hNdef
  have hN : ∀ p, (N p).card ≤ d - 1 := fun p ↦ by
    simp only [hNdef]
    have hp : p ∈ G.nbrS (σ p) := mem_filter.2 ⟨mem_univ _, hadj p⟩
    rw [card_erase_of_mem hp, hregS]
  have hmem : ∀ γ ∈ G.altCycles σ ∅,
      γ.IsCycle ∧ ∀ c ∈ γ.support, G.Adj c (σ (γ c)) := fun γ h ↦
    ⟨(mem_filter.1 h).2.1, (mem_filter.1 h).2.2.1⟩
  have hmaps : ∀ γ ∈ G.altCycles σ ∅, γ.support.card ∈ Ico 2 (Fintype.card C + 1) := fun γ h ↦
    mem_Ico.2 ⟨(hmem γ h).1.two_le_card_support, Nat.lt_succ_of_le (card_le_univ _)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ ℓ ∈ Ico 2 (Fintype.card C + 1),
      ∑ γ ∈ (G.altCycles σ ∅).filter (fun γ ↦ γ.support.card = ℓ), t ^ γ.support.card
        ≤ Fintype.card C * t * r * r ^ (ℓ - 2) := by
    intro ℓ hℓ
    have h2 : 2 ≤ ℓ := (mem_Ico.1 hℓ).1
    have h1 : ∑ γ ∈ (G.altCycles σ ∅).filter (fun γ ↦ γ.support.card = ℓ), t ^ γ.support.card
        = ((G.altCycles σ ∅).filter (fun γ ↦ γ.support.card = ℓ)).card * t ^ ℓ := by
      rw [sum_congr rfl fun γ hγ ↦ by rw [(mem_filter.1 hγ).2], sum_const, nsmul_eq_mul]
    have hcard : ((G.altCycles σ ∅).filter (fun γ ↦ γ.support.card = ℓ)).card
        ≤ (cycs N ℓ).card := by
      refine card_le_card_of_injOn (fun γ ↦ γ⁻¹) ?_ (inv_injective.injOn)
      intro γ hγ
      obtain ⟨hγA, hγℓ⟩ := mem_filter.1 (mem_coe.1 hγ)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hmem γ hγA).1.inv, ?_, ?_⟩)
      · rw [Equiv.Perm.support_inv]; exact hγℓ
      · intro p hp
        have hp' : γ⁻¹ p ∈ γ.support := by
          rw [Equiv.Perm.support_inv] at hp
          exact Equiv.Perm.apply_mem_support.1 (by simpa using hp)
        refine mem_erase.2 ⟨Equiv.Perm.mem_support.1 hp, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        have := (hmem γ hγA).2 _ hp'
        simpa using this
    have hc2 : ((cycs N ℓ).card : ℝ) ≤ Fintype.card C * ((d - 1 : ℕ) : ℝ) ^ (ℓ - 1) := by
      exact_mod_cast card_cycs_le N hN ℓ
    rw [h1]
    calc (((G.altCycles σ ∅).filter (fun γ ↦ γ.support.card = ℓ)).card : ℝ) * t ^ ℓ
        ≤ (Fintype.card C * ((d - 1 : ℕ) : ℝ) ^ (ℓ - 1)) * t ^ ℓ :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hcard).trans hc2) (by positivity)
      _ = Fintype.card C * t * r * r ^ (ℓ - 2) := by
          obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
          simp only [hrdef, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
          ring
  refine (sum_le_sum hfib).trans ?_
  rw [← mul_sum, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  have hg : (∑ i ∈ range (Fintype.card C + 1 - 2), r ^ i) ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    have : 0 ≤ r ^ (Fintype.card C + 1 - 2) := by positivity
    linarith
  calc Fintype.card C * t * r * ∑ i ∈ range (Fintype.card C + 1 - 2), r ^ i
      ≤ Fintype.card C * t * r * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = Fintype.card C * t * r / (1 - r) := by ring

end LatinAsymptotics
