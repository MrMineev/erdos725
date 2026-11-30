import LatinAsymptotics.Switching.Compare

/-!
# The switch of two symbols

Exchanging the roles of columns and symbols turns the switch of two columns into a switch of two
symbols `h`, `h'` along a chain of rows. It changes only the cells that carry `h` or `h'` in the
rows of the chain. A link between two columns that the chain does not touch is unchanged.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

section congr

variable {R R' : PRect m n} {c c' : Fin n}

theorem nxt_congr (hR' : IsLatin R') (h1 : ∀ r, R' r c = R r c) (h2 : ∀ r, R' r c' = R r c')
    (r : Fin m) : nxt R' c c' r = nxt R c c' r := by
  by_cases he : IsEnd R c c' r
  · rw [nxt_of_isEnd he]
    exact nxt_of_isEnd (by simpa only [IsEnd, h1, h2] using he)
  · apply nxt_eq_of_eq hR'
    rw [h1, h2, nxt_spec he]

/-- A link depends only on the two columns. -/
theorem link_congr (hR' : IsLatin R') (h1 : ∀ r, R' r c = R r c) (h2 : ∀ r, R' r c' = R r c')
    (s g : Fin n) : Link R' c c' s g ↔ Link R c c' s g := by
  have hn : nxt R' c c' = nxt R c c' := funext (nxt_congr hR' h1 h2)
  simp only [Link, IsStart, endRow, hn, h1, h2]

end congr

/-- Switch the symbols `h`, `h'` along the chain of the column `v` that carries `h`. -/
noncomputable def symSwap (h h' v : Fin n) (R : PRect m n) : PRect m n :=
  inv (pathSwap h h' v (inv R))

/-- The chain of the column `v` in the symbols `h`, `h'` has a row with `h` or `h'` in column
`x`. -/
def Touch (R : PRect m n) (h h' v x : Fin n) : Prop :=
  ∃ r0, R r0 v = h ∧ IsStart (inv R) h h' r0 ∧
    ∃ r ∈ chainRows (inv R) h h' r0, R r x = h ∨ R r x = h'

theorem inv_apply_eq {R : PRect m n} {r : Fin m} {v h : Fin n} :
    inv R r h = v ↔ R r v = h := by
  simp only [inv]
  rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]

theorem isLatin_inv {R : PRect m n} (hR : IsLatin R) : IsLatin (inv R) := by
  have : R ∈ Om m n 0 := mem_Om.mpr ⟨hR, fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  exact (mem_Om.mp (inv_mem_Om this)).1

theorem symSwap_apply {R : PRect m n} (hR : IsLatin R) {h h' v x : Fin n} {r0 : Fin m}
    (h0 : R r0 v = h) (r : Fin m)
    (hx : r ∈ chainRows (inv R) h h' r0 → R r x ≠ h ∧ R r x ≠ h') :
    symSwap h h' v R r x = R r x := by
  rw [symSwap, pathSwap_eq (isLatin_inv hR) (inv_apply_eq.mpr h0)]
  by_cases hr : r ∈ chainRows (inv R) h h' r0
  · obtain ⟨hx1, hx2⟩ := hx hr
    simp only [inv, swapOn, if_pos hr, mul_inv_rev, Equiv.swap_inv, _root_.inv_inv,
      Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_of_ne_of_ne hx1 hx2
  · simp only [inv, swapOn, if_neg hr, _root_.inv_inv]

theorem symSwap_mem_Om {J : ℕ} {R : PRect m n} (hR : R ∈ Om m n J) {h h' v : Fin n}
    (hh : J ≤ h.val) (hh' : J ≤ h'.val) (h1 : Occ v h R) (h2 : ¬ Occ v h' R) :
    symSwap h h' v R ∈ Om m n J :=
  inv_mem_Om (pathSwap_spec (inv_mem_Om hR) hh hh' ((occ_inv R h v).mpr h1)
    (fun e ↦ h2 ((occ_inv R h' v).mp e))).1

/-- A link of untouched columns is unchanged by the switch of two symbols. -/
theorem link_symSwap {J : ℕ} {R : PRect m n} (hR : R ∈ Om m n J) {h h' v c c' : Fin n}
    (hh : J ≤ h.val) (hh' : J ≤ h'.val) (h1 : Occ v h R) (h2 : ¬ Occ v h' R)
    (hc : ¬ Touch R h h' v c) (hc' : ¬ Touch R h h' v c') (s g : Fin n) :
    Link (symSwap h h' v R) c c' s g ↔ Link R c c' s g := by
  have hL := (mem_Om.mp hR).1
  obtain ⟨r0, h0⟩ := id h1
  have hst : IsStart (inv R) h h' r0 := by
    apply isStart_of_not_occ
    rw [inv_apply_eq.mpr h0, occ_inv]
    exact h2
  have key : ∀ x, ¬ Touch R h h' v x → ∀ r, symSwap h h' v R r x = R r x := by
    intro x hx r
    refine symSwap_apply hL h0 r fun hr ↦ ⟨fun e ↦ hx ⟨r0, h0, hst, r, hr, Or.inl e⟩,
      fun e ↦ hx ⟨r0, h0, hst, r, hr, Or.inr e⟩⟩
  exact link_congr (mem_Om.mp (symSwap_mem_Om hR hh hh' h1 h2)).1 (key c hc) (key c' hc') s g

/-- Comparison of an event on `h ∈ v` and on `h' ∈ v` by the switch of the two symbols. -/
theorem cnt_occ_symSwitch_le {J : ℕ} {h h' : Fin n} (hh : J ≤ h.val) (hh' : J ≤ h'.val)
    (v : Fin n) (Z : PRect m n → Prop) :
    cnt J (fun R ↦ Z R ∧ Occ v h R)
      ≤ cnt J (fun R ↦ Z R ∧ Occ v h' R)
        + cnt J (fun R ↦ (Z R ∧ Occ v h R ∧ ¬ Occ v h' R) ∧ ¬ Z (symSwap h h' v R)) := by
  have key := cnt_occ_switch_le (m := m) hh hh' v (fun R ↦ Z (inv R))
  have e1 := cnt_inv (m := m) (J := J) (fun R ↦ Z (inv R) ∧ Occ h v R)
  have e2 := cnt_inv (m := m) (J := J) (fun R ↦ Z (inv R) ∧ Occ h' v R)
  have e3 := cnt_inv (m := m) (J := J)
    (fun R ↦ (Z (inv R) ∧ Occ h v R ∧ ¬ Occ h' v R) ∧ ¬ Z (inv (pathSwap h h' v R)))
  simp only [inv_inv, occ_inv] at e1 e2 e3
  rw [← e1, ← e2, ← e3] at key
  exact key

/-- The link count with `h` in a column `v` exceeds the one with `h'` in `v` by at most the
count of rectangles where the chain of `v` touches one of the two columns of the link. -/
theorem cnt_link_occ_le {J : ℕ} {h h' : Fin n} (hh : J ≤ h.val) (hh' : J ≤ h'.val)
    (v c c' s g : Fin n) :
    cnt (m := m) J (fun R ↦ Link R c c' s g ∧ Occ v h R)
      ≤ cnt (m := m) J (fun R ↦ Link R c c' s g ∧ Occ v h' R)
        + cnt (m := m) J (fun R ↦ Link R c c' s g ∧
            (Touch R h h' v c ∨ Touch R h h' v c')) := by
  refine (cnt_occ_symSwitch_le hh hh' v _).trans (Nat.add_le_add_left (cnt_le fun R hR ↦ ?_) _)
  rintro ⟨⟨hl, h1, h2⟩, hn⟩
  refine ⟨hl, ?_⟩
  by_contra hT
  push Not at hT
  exact hn ((link_symSwap hR hh hh' h1 h2 hT.1 hT.2 s g).mpr hl)

end LatinAsymptotics.Switching
