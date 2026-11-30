import LatinAsymptotics.Switching.Symm

/-!
# Switching two columns on a closed set of rows

A set `T` of rows is closed for the columns `c`, `c'` if no row outside `T` shares a symbol,
in these two columns, with a row of `T`. Exchanging the entries of the two columns in the rows
of a closed set gives a Latin rectangle again.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- No row outside `T` shares a symbol in columns `c`, `c'` with a row of `T`. -/
def Closed (R : PRect m n) (c c' : Fin n) (T : Finset (Fin m)) : Prop :=
  ∀ r ∈ T, ∀ r' ∉ T, R r c ≠ R r' c' ∧ R r c' ≠ R r' c

/-- Exchange the entries in columns `c` and `c'` in the rows of `T`. -/
def swapOn (T : Finset (Fin m)) (c c' : Fin n) (R : PRect m n) : PRect m n :=
  fun r ↦ if r ∈ T then R r * Equiv.swap c c' else R r

variable {R : PRect m n} {c c' : Fin n} {T : Finset (Fin m)}

theorem swapOn_swapOn : swapOn T c c' (swapOn T c c' R) = R := by
  funext r
  by_cases h : r ∈ T <;> simp [swapOn, h, mul_assoc]

theorem swapOn_left {r : Fin m} (h : r ∈ T) : swapOn T c c' R r c = R r c' := by
  simp [swapOn, h]

theorem swapOn_right {r : Fin m} (h : r ∈ T) : swapOn T c c' R r c' = R r c := by
  simp [swapOn, h]

theorem swapOn_of_not_mem {r : Fin m} (h : r ∉ T) : swapOn T c c' R r = R r := by
  simp [swapOn, h]

theorem swapOn_of_ne {r : Fin m} {x : Fin n} (hc : x ≠ c) (hc' : x ≠ c') :
    swapOn T c c' R r x = R r x := by
  by_cases h : r ∈ T
  · simp [swapOn, h, Equiv.swap_apply_of_ne_of_ne hc hc']
  · simp [swapOn, h]

theorem isLatin_swapOn (hR : IsLatin R) (hT : Closed R c c' T) :
    IsLatin (swapOn T c c' R) := by
  intro x a b hab
  simp only at hab
  by_cases hxc : x = c
  · subst hxc
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · rw [swapOn_left ha, swapOn_left hb] at hab; exact hR _ hab
    · rw [swapOn_left ha, swapOn_of_not_mem hb] at hab; exact absurd hab (hT a ha b hb).2
    · rw [swapOn_of_not_mem ha, swapOn_left hb] at hab; exact absurd hab.symm (hT b hb a ha).2
    · rw [swapOn_of_not_mem ha, swapOn_of_not_mem hb] at hab; exact hR _ hab
  by_cases hxc' : x = c'
  · subst hxc'
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · rw [swapOn_right ha, swapOn_right hb] at hab; exact hR _ hab
    · rw [swapOn_right ha, swapOn_of_not_mem hb] at hab; exact absurd hab (hT a ha b hb).1
    · rw [swapOn_of_not_mem ha, swapOn_right hb] at hab; exact absurd hab.symm (hT b hb a ha).1
    · rw [swapOn_of_not_mem ha, swapOn_of_not_mem hb] at hab; exact hR _ hab
  · rw [swapOn_of_ne hxc hxc', swapOn_of_ne hxc hxc'] at hab; exact hR _ hab

theorem avoids_swapOn {J : ℕ} (hR : Avoids J R) (hc : J ≤ c.val) (hc' : J ≤ c'.val) :
    Avoids J (swapOn T c c' R) := by
  intro r i hi
  rw [swapOn_of_ne (by rintro rfl; omega) (by rintro rfl; omega)]
  exact hR r i hi

theorem swapOn_mem_Om {J : ℕ} (hR : R ∈ Om m n J) (hT : Closed R c c' T) (hc : J ≤ c.val)
    (hc' : J ≤ c'.val) : swapOn T c c' R ∈ Om m n J := by
  rw [mem_Om] at hR ⊢
  exact ⟨isLatin_swapOn hR.1 hT, avoids_swapOn hR.2 hc hc'⟩

theorem closed_swapOn_of_closed (hR : IsLatin R) {T' : Finset (Fin m)}
    (h : Closed R c c' T') : Closed (swapOn T c c' R) c c' T' := by
  intro r hr r' hr'
  have hne : r ≠ r' := by rintro rfl; exact hr' hr
  have h1 := h r hr r' hr'
  have h2 : R r c ≠ R r' c := fun e ↦ hne (hR c e)
  have h3 : R r c' ≠ R r' c' := fun e ↦ hne (hR c' e)
  by_cases ha : r ∈ T <;> by_cases hb : r' ∈ T
  · rw [swapOn_left ha, swapOn_right ha, swapOn_left hb, swapOn_right hb]
    exact ⟨h1.2, h1.1⟩
  · rw [swapOn_left ha, swapOn_right ha, swapOn_of_not_mem hb]
    exact ⟨h3, h2⟩
  · rw [swapOn_of_not_mem ha, swapOn_left hb, swapOn_right hb]
    exact ⟨h2, h3⟩
  · rw [swapOn_of_not_mem ha, swapOn_of_not_mem hb]
    exact h1

theorem closed_swapOn (hR : IsLatin R) (hT : Closed R c c' T) {T' : Finset (Fin m)} :
    Closed (swapOn T c c' R) c c' T' ↔ Closed R c c' T' := by
  refine ⟨fun h ↦ ?_, closed_swapOn_of_closed hR⟩
  have := closed_swapOn_of_closed (T := T) (isLatin_swapOn hR hT) h
  rwa [swapOn_swapOn] at this

theorem occ_swapOn_of_ne {x s : Fin n} (hc : x ≠ c) (hc' : x ≠ c') :
    Occ x s (swapOn T c c' R) ↔ Occ x s R := by
  simp only [Occ, swapOn_of_ne hc hc']

end LatinAsymptotics.Switching
