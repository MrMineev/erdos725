import LatinAsymptotics.Switching.LinkSym

/-!
# The switch of two symbols: formula and transport

`symSwap a b v R` exchanges the symbols `a`, `b` in the rows of the chain of the column `v`.
It commutes with the symmetries, and on a fixed column it depends only on that column and on
the positions of `a` and `b`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

theorem swapOn_act (π π' : Equiv.Perm (Fin n)) (T : Finset (Fin m)) (c c' : Fin n)
    (R : PRect m n) :
    act π π' (swapOn T c c' R) = swapOn T (π c) (π c') (act π π' R) := by
  funext r
  by_cases hr : r ∈ T
  · simp only [act, swapOn, if_pos hr, Equiv.swap_apply_apply]
    group
  · simp only [act, swapOn, if_neg hr]

theorem pathSwap_act (π π' : Equiv.Perm (Fin n)) {R : PRect m n} (hR : IsLatin R)
    (c c' g : Fin n) :
    act π π' (pathSwap c c' g R) = pathSwap (π c) (π c') (π' g) (act π π' R) := by
  by_cases h : ∃ r, R r c = g
  · obtain ⟨r, hr⟩ := h
    have hr' : act π π' R r (π c) = π' g := by rw [act_apply, hr]
    rw [pathSwap_eq hR hr, pathSwap_eq (isLatin_act π π' hR) hr', swapOn_act,
      chainRows_act hR]
  · have h' : ¬ ∃ r, act π π' R r (π c) = π' g := fun ⟨r, hr⟩ ↦
      h ⟨r, π'.injective (by rw [← hr, act_apply])⟩
    simp only [pathSwap, dif_neg h, dif_neg h']

theorem act_inv (π π' : Equiv.Perm (Fin n)) (R : PRect m n) :
    act π π' (inv R) = inv (act π' π R) := by
  rw [inv_act]

theorem symSwap_act (π π' : Equiv.Perm (Fin n)) {R : PRect m n} (hR : IsLatin R)
    (a b v : Fin n) :
    act π π' (symSwap a b v R) = symSwap (π' a) (π' b) (π v) (act π π' R) := by
  rw [symSwap, symSwap, act_inv, pathSwap_act π' π (isLatin_inv hR), ← act_inv]

/-- The switch of two symbols, row by row. -/
theorem symSwap_eq {R : PRect m n} (hR : IsLatin R) {a b v : Fin n} {r0 : Fin m}
    (h0 : R r0 v = a) (r : Fin m) :
    symSwap a b v R r =
      if r ∈ chainRows (inv R) a b r0 then Equiv.swap a b * R r else R r := by
  rw [symSwap, pathSwap_eq (isLatin_inv hR) (inv_apply_eq.mpr h0)]
  split_ifs with hr
  · simp only [inv, swapOn, if_pos hr, mul_inv_rev, Equiv.swap_inv, _root_.inv_inv]
  · simp only [inv, swapOn, if_neg hr, _root_.inv_inv]

/-- On a column, the switch of two symbols depends only on that column and on the positions of
the two symbols. -/
theorem symSwap_congr {R R' : PRect m n} (hR : IsLatin R) (hR' : IsLatin R') {a b v col : Fin n}
    (ha : ∀ r x, R' r x = a ↔ R r x = a) (hb : ∀ r x, R' r x = b ↔ R r x = b)
    (hcol : ∀ r, R' r col = R r col) (r : Fin m) :
    symSwap a b v R' r col = symSwap a b v R r col := by
  have ea : ∀ r, inv R' r a = inv R r a := fun r ↦ by
    rw [inv_apply_eq, ha, ← inv_apply_eq]
  have eb : ∀ r, inv R' r b = inv R r b := fun r ↦ by
    rw [inv_apply_eq, hb, ← inv_apply_eq]
  by_cases h : ∃ r0, R r0 v = a
  · obtain ⟨r0, h0⟩ := h
    have h0' : R' r0 v = a := (ha r0 v).mpr h0
    have hn : nxt (inv R') a b = nxt (inv R) a b := funext (nxt_congr (isLatin_inv hR') ea eb)
    have hT : chainRows (inv R') a b r0 = chainRows (inv R) a b r0 := by
      rw [chainRows, chainRows, hn]
    rw [symSwap_eq hR h0, symSwap_eq hR' h0', hT]
    split_ifs <;> simp [hcol]
  · have h' : ¬ ∃ r0, inv R' r0 a = v := fun ⟨r0, e⟩ ↦
      h ⟨r0, (ha r0 v).mp (inv_apply_eq.mp e)⟩
    have h'' : ¬ ∃ r0, inv R r0 a = v := fun ⟨r0, e⟩ ↦ h ⟨r0, inv_apply_eq.mp e⟩
    rw [symSwap, symSwap, pathSwap, pathSwap, dif_neg h', dif_neg h'', inv_inv, inv_inv]
    exact hcol r

/-- The switch of two symbols moves `a` out of the column `v` and `b` into it, and is undone by
the switch in the other order. -/
theorem symSwap_spec {J : ℕ} {R : PRect m n} (hR : R ∈ Om m n J) {a b v : Fin n}
    (ha : J ≤ a.val) (hb : J ≤ b.val) (h1 : Occ v a R) (h2 : ¬ Occ v b R) :
    symSwap a b v R ∈ Om m n J ∧ Occ v b (symSwap a b v R) ∧
      ¬ Occ v a (symSwap a b v R) ∧ symSwap b a v (symSwap a b v R) = R := by
  have h1' : Occ a v (inv R) := (occ_inv R a v).mpr h1
  have h2' : ¬ Occ b v (inv R) := fun e ↦ h2 ((occ_inv R b v).mp e)
  obtain ⟨s1, s2, s3, s4⟩ := pathSwap_spec (inv_mem_Om hR) ha hb h1' h2'
  refine ⟨inv_mem_Om s1, ?_, ?_, ?_⟩
  · rw [symSwap, occ_inv]; exact s2
  · rw [symSwap, occ_inv]; exact s3
  · simp only [symSwap, inv_inv, s4]

end LatinAsymptotics.Switching
