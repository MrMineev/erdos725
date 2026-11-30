import LatinAsymptotics.RowExtension

/-!
# Latin rectangles avoiding diagonal cells

A rectangle is a family of `m` permutations of `Fin n`, one per row. `Om m n J` is the set of
Latin rectangles in which no row has a fixed point among the first `J` indices. For `J = 0`
these are all Latin rectangles, and for `J = n` they are the rectangles to which the identity
row can be appended.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- Rectangles with `m` rows, each row a permutation of `Fin n`. -/
abbrev PRect (m n : ℕ) := Fin m → Equiv.Perm (Fin n)

/-- No symbol is repeated in a column. -/
def IsLatin (R : PRect m n) : Prop := ∀ c, Function.Injective fun r ↦ R r c

/-- No row has the symbol `i` in column `i`, for `i < J`. -/
def Avoids (J : ℕ) (R : PRect m n) : Prop := ∀ r (i : Fin n), i.val < J → R r i ≠ i

open scoped Classical in
/-- Latin rectangles avoiding the first `J` diagonal cells. -/
noncomputable def Om (m n J : ℕ) : Finset (PRect m n) :=
  univ.filter fun R ↦ IsLatin R ∧ Avoids J R

theorem mem_Om {J : ℕ} {R : PRect m n} : R ∈ Om m n J ↔ IsLatin R ∧ Avoids J R := by
  classical simp [Om]

/-- Symbol `s` occurs in column `c`. -/
def Occ (c s : Fin n) (R : PRect m n) : Prop := ∃ r, R r c = s

theorem Om_succ_subset (J : ℕ) : Om m n (J + 1) ⊆ Om m n J := by
  intro R hR
  rw [mem_Om] at hR ⊢
  exact ⟨hR.1, fun r i hi ↦ hR.2 r i (by omega)⟩

open scoped Classical in
/-- Forbidding one more cell removes the rectangles that use it. -/
theorem Om_succ_eq (J : ℕ) (hJ : J < n) :
    Om m n (J + 1) = (Om m n J).filter fun R ↦ ¬ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R := by
  ext R
  simp only [mem_filter, mem_Om, Occ, not_exists]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun r i hi ↦ h2 r i (by omega)⟩, fun r ↦ h2 r ⟨J, hJ⟩ (by simp)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun r i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact h2 r i h
    · have : i = ⟨J, hJ⟩ := Fin.ext h
      subst this
      exact h3 r

open scoped Classical in
theorem card_Om_succ (J : ℕ) (hJ : J < n) :
    (Om m n (J + 1)).card + ((Om m n J).filter fun R ↦ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R).card
      = (Om m n J).card := by
  rw [Om_succ_eq J hJ, add_comm]
  exact card_filter_add_card_filter_not (s := Om m n J) _

/-- Rectangles of permutations correspond to rectangles of injective rows. -/
noncomputable def rectEquiv :
    {R : PRect m n // IsLatin R} ≃ Rect m n where
  toFun R := ⟨fun r c ↦ R.1 r c, fun r ↦ (R.1 r).injective, R.2⟩
  invFun M := ⟨fun r ↦ Equiv.ofBijective (M.1 r)
      (Finite.injective_iff_bijective.mp (M.2.1 r)), M.2.2⟩
  left_inv R := by
    apply Subtype.ext; funext r; ext c; rfl
  right_inv M := by
    apply Subtype.ext; rfl

theorem card_Om_zero : (Om m n 0).card = Erdos725.L m n := by
  classical
  have h : Om m n 0 = univ.filter fun R : PRect m n ↦ IsLatin R := by
    ext R; simp [mem_Om, Avoids]
  rw [h, Erdos725.L, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact Fintype.card_congr rectEquiv

end LatinAsymptotics.Switching
