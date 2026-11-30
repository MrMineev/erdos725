import Mathlib.GroupTheory.Perm.Cycle.Factors
import LatinAsymptotics.Upper.RowGuess

/-!
# Guessing the last columns of a row as one block (Proposition "trunc" of the paper)

`G.extCount B σ` is the number of perfect matchings of `G` that agree with `σ` on `B`. Guessing
`σ u` with the conditional probability of a uniformly random such matching costs
`ln extCount B − ln extCount (B ∪ {u})`. By Lemma "alt", `extCount B ≤ 2 ^ c`, where `c` is the
number of `σ`-alternating cycles all of whose columns lie outside `B`.

A `σ`-alternating cycle is represented by a cyclic permutation `γ` of the columns with
`c ∼ σ (γ c)` for all `c` in the support of `γ`.
-/

open Finset

namespace LatinAsymptotics

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]

/-- The perfect matchings of `G` (injective maps along edges) that agree with `σ` on `B`. -/
noncomputable def BGraph.exts (G : BGraph C S) (B : Finset C) (σ : C → S) : Finset (C → S) :=
  open scoped Classical in
  univ.filter fun τ ↦ Function.Injective τ ∧ (∀ c, G.Adj c (τ c)) ∧ ∀ c ∈ B, τ c = σ c

/-- The number of perfect matchings of `G` that agree with `σ` on `B`. -/
noncomputable def BGraph.extCount (G : BGraph C S) (B : Finset C) (σ : C → S) : ℕ :=
  (G.exts B σ).card

omit [Fintype S] in
theorem BGraph.mem_exts (G : BGraph C S) [Fintype S] {B : Finset C} {σ τ : C → S} :
    τ ∈ G.exts B σ ↔ Function.Injective τ ∧ (∀ c, G.Adj c (τ c)) ∧ ∀ c ∈ B, τ c = σ c := by
  simp [BGraph.exts]

theorem BGraph.exts_congr (G : BGraph C S) {B : Finset C} {σ σ' : C → S}
    (h : ∀ c ∈ B, σ c = σ' c) : G.exts B σ = G.exts B σ' := by
  ext τ
  simp only [G.mem_exts]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c hc ↦ (h3 c hc).trans (h c hc)⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun c hc ↦ (h3 c hc).trans (h c hc).symm⟩

theorem BGraph.sum_extCount_insert (G : BGraph C S) {B : Finset C} {u : C} (hu : u ∉ B)
    (σ : C → S) :
    ∑ w, G.extCount (insert u B) (Function.update σ u w) = G.extCount B σ := by
  classical
  unfold BGraph.extCount
  rw [← card_biUnion]
  · congr 1
    ext τ
    simp only [mem_biUnion, mem_univ, true_and, G.mem_exts]
    constructor
    · rintro ⟨w, h1, h2, h3⟩
      refine ⟨h1, h2, fun c hc ↦ ?_⟩
      have := h3 c (mem_insert_of_mem hc)
      rwa [Function.update_of_ne (fun h ↦ hu (by rwa [h] at hc))] at this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨τ u, h1, h2, fun c hc ↦ ?_⟩
      rcases mem_insert.1 hc with rfl | hc
      · simp
      · rw [Function.update_of_ne (fun h ↦ hu (by rwa [h] at hc))]; exact h3 c hc
  · intro w _ w' _ hww
    refine disjoint_left.2 fun τ h h' ↦ hww ?_
    have e1 := ((G.mem_exts).1 h).2.2 u (mem_insert_self _ _)
    have e2 := ((G.mem_exts).1 h').2.2 u (mem_insert_self _ _)
    simp only [Function.update_self] at e1 e2
    exact e1.symm.trans e2

/-- The guess: the conditional law of a uniformly random perfect matching. -/
noncomputable def BGraph.matchGuess (G : BGraph C S) : Guess C S where
  ρ u B σ w := if u ∈ B then 0 else
    (G.extCount (insert u B) (Function.update σ u w) : ℝ) / G.extCount B σ
  nonneg u B σ w := by
    split_ifs
    · exact le_rfl
    · positivity
  sum_le u B σ := by
    by_cases hu : u ∈ B
    · simp [hu]
    · simp only [hu, if_false]
      rw [← sum_div, ← Nat.cast_sum, G.sum_extCount_insert hu]
      exact div_self_le_one _
  congr u B σ σ' h := by
    funext w
    by_cases hu : u ∈ B
    · simp [hu]
    · simp only [hu, if_false, BGraph.extCount]
      rw [G.exts_congr h, G.exts_congr (σ := Function.update σ u w)
        (σ' := Function.update σ' u w) fun c hc ↦ ?_]
      rcases mem_insert.1 hc with rfl | hc
      · simp
      · rw [Function.update_of_ne (fun h' ↦ hu (by rwa [h'] at hc)),
          Function.update_of_ne (fun h' ↦ hu (by rwa [h'] at hc))]
        exact h c hc

theorem BGraph.extCount_pos (G : BGraph C S) {σ : C → S} (hσ : Function.Injective σ)
    (hadj : ∀ c, G.Adj c (σ c)) (B : Finset C) : 0 < G.extCount B σ :=
  card_pos.2 ⟨σ, (G.mem_exts).2 ⟨hσ, hadj, fun _ _ ↦ rfl⟩⟩

/-- The cost of the guess at a perfect matching `σ`. -/
theorem BGraph.matchGuess_cost (G : BGraph C S) {σ : C → S} (hσ : Function.Injective σ)
    (hadj : ∀ c, G.Adj c (σ c)) {u : C} {B : Finset C} (hu : u ∉ B) :
    0 < G.matchGuess.ρ u B σ (σ u) ∧
      -Real.log (G.matchGuess.ρ u B σ (σ u))
        = Real.log (G.extCount B σ) - Real.log (G.extCount (insert u B) σ) := by
  have h1 : (0 : ℝ) < G.extCount B σ := by exact_mod_cast G.extCount_pos hσ hadj B
  have h2 : (0 : ℝ) < G.extCount (insert u B) σ := by
    exact_mod_cast G.extCount_pos hσ hadj (insert u B)
  have hρ : G.matchGuess.ρ u B σ (σ u)
      = (G.extCount (insert u B) σ : ℝ) / G.extCount B σ := by
    simp [BGraph.matchGuess, hu]
  rw [hρ]
  refine ⟨div_pos h2 h1, ?_⟩
  rw [Real.log_div h2.ne' h1.ne']
  ring

theorem BGraph.extCount_univ (G : BGraph C S) {σ : C → S} (hσ : Function.Injective σ)
    (hadj : ∀ c, G.Adj c (σ c)) : G.extCount univ σ = 1 := by
  refine card_eq_one.2 ⟨σ, ?_⟩
  ext τ
  simp only [G.mem_exts, mem_univ, forall_true_left, mem_singleton]
  constructor
  · rintro ⟨-, -, h⟩; exact funext h
  · rintro rfl; exact ⟨hσ, hadj, fun _ ↦ rfl⟩

/-- The `σ`-alternating cycles all of whose columns lie outside `B`. -/
noncomputable def BGraph.altCycles (G : BGraph C S) (σ : C ≃ S) (B : Finset C) :
    Finset (Equiv.Perm C) :=
  open scoped Classical in
  univ.filter fun γ ↦ γ.IsCycle ∧ (∀ c ∈ γ.support, G.Adj c (σ (γ c))) ∧ Disjoint γ.support B

/-- **Lemma "alt"**: the number of perfect matchings agreeing with `σ` on `B` is at most
`2 ^ c`, `c` being the number of `σ`-alternating cycles outside `B`. -/
theorem BGraph.extCount_le (G : BGraph C S) (σ : C ≃ S) (B : Finset C) :
    G.extCount B σ ≤ 2 ^ (G.altCycles σ B).card := by
  classical
  rw [← card_powerset]
  have hbij : ∀ τ ∈ G.exts B σ, Function.Bijective τ := fun τ hτ ↦
    (Fintype.bijective_iff_injective_and_card τ).2
      ⟨((G.mem_exts).1 hτ).1, Fintype.card_congr σ⟩
  let π : (C → S) → Equiv.Perm C := fun τ ↦
    if h : Function.Bijective τ then (Equiv.ofBijective τ h).trans σ.symm else 1
  have hπ : ∀ τ ∈ G.exts B σ, ∀ c, σ (π τ c) = τ c := by
    intro τ hτ c
    simp only [π]
    rw [dif_pos (hbij τ hτ)]
    simp
  refine card_le_card_of_injOn (fun τ ↦ (π τ).cycleFactorsFinset) ?_ ?_
  · intro τ hτ
    have hτ' := (G.mem_exts).1 (mem_coe.1 hτ)
    refine mem_coe.2 (mem_powerset.2 fun γ hγ ↦ ?_)
    obtain ⟨hcyc, hγπ⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.1 hγ
    refine mem_filter.2 ⟨mem_univ _, hcyc, fun c hc ↦ ?_, disjoint_left.2 fun c hc hcB ↦ ?_⟩
    · rw [hγπ c hc, hπ τ hτ]; exact hτ'.2.1 c
    · have h1 : γ c ≠ c := Equiv.Perm.mem_support.1 hc
      rw [hγπ c hc] at h1
      apply h1
      apply σ.injective
      rw [hπ τ hτ]; exact hτ'.2.2 c hcB
  · intro τ hτ τ' hτ' h
    have := Equiv.Perm.cycleFactorsFinset_injective h
    funext c
    rw [← hπ τ hτ, ← hπ τ' hτ', this]

end LatinAsymptotics
