import LatinAsymptotics.Switching.Overlap

/-!
# Touching chains depend only on the positions of the two symbols
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- A touching chain in the symbols `h`, `h'` depends only on the positions of `h` and `h'`. -/
theorem touch_congr {R R' : PRect m n} (hR' : IsLatin R') {h h' : Fin n}
    (h1 : ∀ r, inv R' r h = inv R r h) (h2 : ∀ r, inv R' r h' = inv R r h') (v x : Fin n) :
    Touch R' h h' v x ↔ Touch R h h' v x := by
  have hn : nxt (inv R') h h' = nxt (inv R) h h' := funext (nxt_congr (isLatin_inv hR') h1 h2)
  have e1 : ∀ r col, (R' r col = h) = (R r col = h) := fun r col ↦ by
    rw [← inv_apply_eq (R := R'), ← inv_apply_eq (R := R), h1]
  have e2 : ∀ r col, (R' r col = h') = (R r col = h') := fun r col ↦ by
    rw [← inv_apply_eq (R := R'), ← inv_apply_eq (R := R), h2]
  simp only [Touch, IsStart, chainRows, h1, h2, e1, e2]
  rw [hn]

/-- The count of a link with a touching chain is the same for all matched columns `v`. -/
theorem cnt_link_touch_matched {J : ℕ} {c c' s g h h' v w : Fin n} (hc : J ≤ c.val)
    (hc' : J ≤ c'.val) (hs : J ≤ s.val) (hg : J ≤ g.val) (hh : J ≤ h.val) (hh' : J ≤ h'.val)
    (hv : v.val < J) (hw : w.val < J) :
    cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' v R)
      = cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' w R) := by
  have hcomp : Compat J (Equiv.swap v w) (Equiv.swap v w) := by
    intro i hi
    refine ⟨?_, rfl⟩
    by_cases h1 : i = v
    · rw [h1, Equiv.swap_apply_left]; exact hw
    by_cases h2 : i = w
    · rw [h2, Equiv.swap_apply_right]; exact hv
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have fix : ∀ a : Fin n, J ≤ a.val → Equiv.swap v w a = a := fun a ha ↦
    Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)
  rw [← cnt_act hcomp (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' w R)]
  refine cnt_congr fun R hR ↦ ?_
  have hL := (mem_Om.mp hR).1
  have l := link_act (π := Equiv.swap v w) (π' := Equiv.swap v w) hL (c := c) (c' := c')
    (s := s) (g := g)
  have t1 := touch_act (π := Equiv.swap v w) (π' := Equiv.swap v w) hL h h' v c
  have t2 := touch_act (π := Equiv.swap v w) (π' := Equiv.swap v w) hL h h' v c'
  simp only [fix c hc, fix c' hc', fix s hs, fix g hg, fix h hh, fix h' hh',
    Equiv.swap_apply_left] at l t1 t2
  rw [TouchPair, TouchPair, l, t1, t2]

end LatinAsymptotics.Switching
