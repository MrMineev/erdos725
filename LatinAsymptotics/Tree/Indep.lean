import LatinAsymptotics.Upper.BernoulliMore

/-!
# Independence for a Bernoulli random subset

`Eb s V f` is the expectation of `f U` for the random subset `U ⊆ V` containing every point
independently with probability `s`. This file proves Fubini's theorem for a disjoint union
(`Eb_union`), that a function of `U ∩ A` may be integrated over `A` only (`Eb_restrict`), and
the resulting formula for a function of independent variables `g b U`, each depending on
`U ∩ A b` for pairwise disjoint sets `A b` (`Eb_list`).
-/

open Finset

namespace LatinAsymptotics

variable {ι : Type*} [DecidableEq ι]

/-- Fubini for a disjoint union. -/
theorem Eb_union (s : ℝ) : ∀ (A B : Finset ι), Disjoint A B → ∀ f : Finset ι → ℝ,
    Eb s (A ∪ B) f = Eb s A fun U₁ ↦ Eb s B fun U₂ ↦ f (U₁ ∪ U₂) := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro B _ f
    rw [Eb_empty, empty_union]
    exact Eb_congr s B fun U _ ↦ by rw [empty_union]
  | insert a A ha ih =>
    intro B hd f
    have hd' : Disjoint A B := disjoint_of_subset_left (subset_insert a A) hd
    have haB : a ∉ A ∪ B := by
      rw [mem_union]
      rintro (h | h)
      · exact ha h
      · exact disjoint_left.1 hd (mem_insert_self a A) h
    rw [insert_union, Eb_insert s haB, Eb_insert s ha, ih B hd', ih B hd']
    congr 2
    refine Eb_congr s A fun U₁ _ ↦ Eb_congr s B fun U₂ _ ↦ ?_
    rw [insert_union]

/-- A function of `U ∩ A` is integrated over `A`. -/
theorem Eb_restrict (s : ℝ) {A V : Finset ι} (hA : A ⊆ V) (f : Finset ι → ℝ) :
    Eb s V (fun U ↦ f (U ∩ A)) = Eb s A f := by
  have hV : V = A ∪ (V \ A) := (union_sdiff_of_subset hA).symm
  rw [hV, Eb_union s A (V \ A) disjoint_sdiff]
  refine Eb_congr s A fun U₁ h₁ ↦ ?_
  rw [← Eb_const s (V \ A) (f U₁)]
  refine Eb_congr s _ fun U₂ h₂ ↦ ?_
  congr 1
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact absurd hx (mem_sdiff.1 (h₂ h)).2
  · intro h; exact ⟨Or.inl h, h₁ h⟩

variable {κ X : Type*}

/-- The iterated expectation of a function of the list of the variables `g b`, `b ∈ l`. -/
def iterE (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → X) : List κ → (List X → ℝ) → ℝ
  | [], F => F []
  | b :: l, F => Eb s (A b) fun U ↦ iterE s A g l fun xs ↦ F (g b U :: xs)

/-- Independence: the variables `g b U` depend on `U ∩ A b`, and the sets `A b` are pairwise
disjoint. -/
theorem Eb_list (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → X) :
    ∀ (l : List κ) (V : Finset ι), l.Pairwise (fun b b' ↦ Disjoint (A b) (A b')) →
      (∀ b ∈ l, A b ⊆ V) → (∀ b ∈ l, ∀ U, g b U = g b (U ∩ A b)) → ∀ F : List X → ℝ,
      Eb s V (fun U ↦ F (l.map fun b ↦ g b U)) = iterE s A g l F
  | [], V, _, _, _, F => by simp only [List.map_nil, iterE]; rw [Eb_const]
  | b :: l, V, hd, hsub, hdep, F => by
    have hb : A b ⊆ V := hsub b List.mem_cons_self
    have hd' := (List.pairwise_cons.1 hd)
    have hV : V = A b ∪ (V \ A b) := (union_sdiff_of_subset hb).symm
    have hl : ∀ b' ∈ l, A b' ⊆ V \ A b := fun b' hb' x hx ↦
      mem_sdiff.2 ⟨hsub b' (List.mem_cons_of_mem _ hb') hx,
        fun h ↦ disjoint_left.1 (hd'.1 b' hb') h hx⟩
    conv_lhs => rw [hV]
    rw [Eb_union s (A b) (V \ A b) disjoint_sdiff]
    simp only [iterE]
    refine Eb_congr s (A b) fun U₁ h₁ ↦ ?_
    rw [← Eb_list s A g l (V \ A b) hd'.2 hl
      (fun b' hb' ↦ hdep b' (List.mem_cons_of_mem _ hb'))]
    refine Eb_congr s _ fun U₂ h₂ ↦ ?_
    have e1 : g b (U₁ ∪ U₂) = g b U₁ := by
      rw [hdep b List.mem_cons_self (U₁ ∪ U₂)]
      congr 1
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (mem_sdiff.1 (h₂ h)).2
      · intro h; exact ⟨Or.inl h, h₁ h⟩
    have e2 : ∀ b' ∈ l, g b' (U₁ ∪ U₂) = g b' U₂ := by
      intro b' hb'
      have hdep' := hdep b' (List.mem_cons_of_mem _ hb')
      rw [hdep' (U₁ ∪ U₂), hdep' U₂]
      congr 1
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd hx (fun hx ↦ disjoint_left.1 (hd'.1 b' hb') (h₁ h) hx)
        · exact ⟨h, hx⟩
      · rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩
    rw [List.map_cons, e1, List.map_congr_left e2]

end LatinAsymptotics
