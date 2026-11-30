import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype

/-!
# Two-cycles of a permutation after a transposition

`Pt τ` is the set of points `c` with `τ (τ c) = c`.  We record how it changes when `τ` is
multiplied by a transposition; this is the combinatorial core of the switching argument for
intercalates.
-/

open Finset

namespace LatinAsymptotics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The points `c` with `τ (τ c) = c`. -/
def Pt (τ : Equiv.Perm α) : Finset α := univ.filter fun c ↦ τ (τ c) = c

/-- For two rows `a`, `b`: the columns `c` lying in an intercalate of the two rows. -/
def Pp (a b : α → α) : Finset α := univ.filter fun c ↦ ∃ c', a c' = b c ∧ b c' = a c

theorem mem_Pt {τ : Equiv.Perm α} {c : α} : c ∈ Pt τ ↔ τ (τ c) = c := by
  rw [Pt, mem_filter]; simp

theorem mem_Pp {a b : α → α} {c : α} : c ∈ Pp a b ↔ ∃ c', a c' = b c ∧ b c' = a c := by
  rw [Pp, mem_filter]; simp

theorem Pp_eq_Pt (a b : Equiv.Perm α) : Pp a b = Pt (a⁻¹ * b) := by
  ext c
  rw [mem_Pp, mem_Pt]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  constructor
  · rintro ⟨c', h1, h2⟩
    rw [← h1, Equiv.symm_apply_apply, h2, Equiv.symm_apply_apply]
  · intro h
    refine ⟨a.symm (b c), by simp, ?_⟩
    rw [Equiv.symm_apply_eq] at h
    exact h

omit [Fintype α] in
theorem swap_mul_apply_of_ne (τ : Equiv.Perm α) {x y c : α} (h1 : c ≠ x) (h2 : c ≠ y) :
    (τ * Equiv.swap x y) c = τ c := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [Fintype α] in
theorem swap_mul_apply_left (τ : Equiv.Perm α) (x y : α) : (τ * Equiv.swap x y) x = τ y := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

omit [Fintype α] in
theorem swap_mul_apply_right (τ : Equiv.Perm α) (x y : α) : (τ * Equiv.swap x y) y = τ x := by
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- A transposition creates at most four new points. -/
theorem card_Pt_swap_le (τ : Equiv.Perm α) (x y : α) :
    (Pt (τ * Equiv.swap x y)).card ≤ (Pt τ).card + 4 := by
  have hsub : Pt (τ * Equiv.swap x y) ⊆ Pt τ ∪ {x, y, τ.symm x, τ.symm y} := by
    intro c hc
    rw [mem_Pt] at hc
    simp only [mem_union, mem_Pt, mem_insert, mem_singleton]
    by_cases h1 : c = x
    · exact Or.inr (Or.inl h1)
    by_cases h2 : c = y
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : τ c = x
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← h3]; simp))))
    by_cases h4 : τ c = y
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [← h4]; simp))))
    left
    rwa [swap_mul_apply_of_ne τ h1 h2, swap_mul_apply_of_ne τ h3 h4] at hc
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_le_four _))

/-- Away from the "creating" transpositions, no new point appears and `x` is not a point. -/
theorem Pt_swap_subset (τ : Equiv.Perm α) {x y : α} (h0 : ∀ c, τ c ≠ c)
    (hx : τ y ≠ x) (hy : τ x ≠ y) (h1 : τ (τ y) ≠ x) (h2 : τ (τ x) ≠ y) :
    Pt (τ * Equiv.swap x y) ⊆ (Pt τ).erase x := by
  intro c hc
  rw [mem_Pt] at hc
  rw [mem_erase, mem_Pt]
  by_cases c1 : c = x
  · subst c1
    rw [swap_mul_apply_left, swap_mul_apply_of_ne τ hx (h0 y)] at hc
    exact absurd hc h1
  by_cases c2 : c = y
  · subst c2
    rw [swap_mul_apply_right, swap_mul_apply_of_ne τ (h0 x) hy] at hc
    exact absurd hc h2
  rw [swap_mul_apply_of_ne τ c1 c2] at hc
  by_cases c3 : τ c = x
  · rw [c3, swap_mul_apply_left] at hc
    exact absurd (by rw [hc, c3]) h1
  by_cases c4 : τ c = y
  · rw [c4, swap_mul_apply_right] at hc
    exact absurd (by rw [hc, c4]) h2
  rw [swap_mul_apply_of_ne τ c3 c4] at hc
  exact ⟨c1, hc⟩

theorem Pt_not_creating (τ : Equiv.Perm α) {x y : α} (hx : x ∈ Pt τ) (hxy : x ≠ y) :
    τ (τ y) ≠ x ∧ τ (τ x) ≠ y := by
  rw [mem_Pt] at hx
  refine ⟨fun h ↦ hxy ?_, fun h ↦ hxy (hx.symm.trans h)⟩
  exact (τ.injective (τ.injective (h.trans hx.symm))).symm

end LatinAsymptotics
