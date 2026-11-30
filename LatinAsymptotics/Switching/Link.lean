import LatinAsymptotics.Switching.Chain

/-!
# Switching the chain of a symbol

A symbol that occurs in column `c` and not in column `c'` is the first symbol of a chain. The
last symbol of the chain occurs in column `c'` and not in column `c`; the two symbols are
linked. Switching the chain moves the symbol to column `c'`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ} {R : PRect m n} {c c' : Fin n}

theorem closed_comm {T : Finset (Fin m)} : Closed R c' c T ↔ Closed R c c' T :=
  forall₄_congr fun _ _ _ _ ↦ and_comm

theorem swapOn_comm (T : Finset (Fin m)) : swapOn T c' c R = swapOn T c c' R := by
  funext r; simp [swapOn, Equiv.swap_comm]

theorem isStart_comm {r : Fin m} : IsStart R c' c r ↔ IsEnd R c c' r := Iff.rfl

/-- A closed set containing a row contains its chain. -/
theorem chainRows_subset_of_closed {S : Finset (Fin m)} (hS : Closed R c c' S) {r0 : Fin m}
    (h0 : r0 ∈ S) : chainRows R c c' r0 ⊆ S := by
  intro r hr
  obtain ⟨k, rfl⟩ := mem_chainRows.mp hr
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases he : IsEnd R c c' ((nxt R c c')^[k] r0)
    · rw [nxt_of_isEnd he]; exact ih (mem_chainRows.mpr ⟨k, rfl⟩)
    · by_contra hn
      exact (hS _ (ih (mem_chainRows.mpr ⟨k, rfl⟩)) _ hn).2 (nxt_spec he).symm

/-- The first row is the only start in a chain. -/
theorem eq_or_not_isStart_of_mem {r0 r : Fin m} (hr : r ∈ chainRows R c c' r0) :
    r = r0 ∨ ¬ IsStart R c c' r := by
  obtain ⟨k, rfl⟩ := mem_chainRows.mp hr
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases he : IsEnd R c c' ((nxt R c c')^[k] r0)
    · rw [nxt_of_isEnd he]; exact ih (mem_chainRows.mpr ⟨k, rfl⟩)
    · exact Or.inr (not_isStart_nxt he)

section Switch

variable (hR : IsLatin R) {r0 : Fin m} (h0 : IsStart R c c' r0)
include hR h0

theorem isStart_swapOn_chain :
    IsStart (swapOn (chainRows R c c' r0) c c' R) c' c r0 := by
  rintro ⟨r', hr'⟩
  rw [swapOn_right (self_mem_chainRows r0)] at hr'
  by_cases h : r' ∈ chainRows R c c' r0
  · rw [swapOn_left h] at hr'; exact h0 ⟨r', hr'⟩
  · rw [swapOn_of_not_mem h] at hr'; exact h (by rw [hR c hr']; exact self_mem_chainRows r0)

theorem chainRows_swapOn_chain :
    chainRows (swapOn (chainRows R c c' r0) c c' R) c' c r0 = chainRows R c c' r0 := by
  have hT := closed_chainRows hR h0
  have hR' := isLatin_swapOn hR hT
  apply Subset.antisymm
  · exact chainRows_subset_of_closed
      (closed_comm.mpr ((closed_swapOn hR hT).mpr hT)) (self_mem_chainRows r0)
  · have h1 := closed_chainRows hR' (isStart_swapOn_chain hR h0)
    exact chainRows_subset_of_closed ((closed_swapOn hR hT).mp (closed_comm.mp h1))
      (self_mem_chainRows r0)

theorem swapOn_swapOn_chain :
    swapOn (chainRows (swapOn (chainRows R c c' r0) c c' R) c' c r0) c' c
      (swapOn (chainRows R c c' r0) c c' R) = R := by
  rw [chainRows_swapOn_chain hR h0, swapOn_comm, swapOn_swapOn]

/-- After the switch the first symbol is in column `c'` only. -/
theorem not_occ_swapOn_chain :
    ¬ Occ c (R r0 c) (swapOn (chainRows R c c' r0) c c' R) := by
  rintro ⟨r, hr⟩
  by_cases h : r ∈ chainRows R c c' r0
  · rw [swapOn_left h] at hr; exact h0 ⟨r, hr⟩
  · rw [swapOn_of_not_mem h] at hr; exact h (by rw [hR c hr]; exact self_mem_chainRows r0)

/-- A symbol of column `c` other than the first one stays in column `c`. -/
theorem occ_swapOn_chain {y : Fin n} (hy : Occ c y R) (hne : y ≠ R r0 c) :
    Occ c y (swapOn (chainRows R c c' r0) c c' R) := by
  obtain ⟨r, rfl⟩ := hy
  by_cases h : r ∈ chainRows R c c' r0
  · rcases eq_or_not_isStart_of_mem h with rfl | hs
    · exact absurd rfl hne
    · obtain ⟨r', hr'⟩ := not_not.mp hs
      have h' : r' ∈ chainRows R c c' r0 := by
        by_contra hn
        exact ((closed_chainRows hR h0) r h r' hn).1 hr'.symm
      exact ⟨r', by rw [swapOn_left h', hr']⟩
  · exact ⟨r, by rw [swapOn_of_not_mem h]⟩

end Switch

end LatinAsymptotics.Switching
