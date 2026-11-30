import LatinAsymptotics.Switching.Touch

/-!
# Counting touching chains

The count of rectangles with a link of the columns `c`, `c'` and a chain of a free column `v`
that touches `c` or `c'` does not depend on `v`. Summing over `v` bounds it by the link count.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

theorem inv_act (π π' : Equiv.Perm (Fin n)) (R : PRect m n) :
    inv (act π π' R) = act π' π (inv R) := by
  funext r
  simp [inv, act, mul_assoc]

theorem chainRows_act {π π' : Equiv.Perm (Fin n)} {R : PRect m n} {c c' : Fin n}
    (hR : IsLatin R) (r : Fin m) :
    chainRows (act π π' R) (π c) (π c') r = chainRows R c c' r := by
  have : nxt (act π π' R) (π c) (π c') = nxt R c c' := funext (nxt_act hR)
  rw [chainRows, chainRows, this]

theorem touch_act {π π' : Equiv.Perm (Fin n)} {R : PRect m n} (hR : IsLatin R)
    (h h' v x : Fin n) :
    Touch (act π π' R) (π' h) (π' h') (π v) (π x) ↔ Touch R h h' v x := by
  simp only [Touch, inv_act, isStart_act, chainRows_act (isLatin_inv hR), act_apply,
    π'.injective.eq_iff]

/-- A chain of the column `v` in the symbols `h`, `h'` touches `c` or `c'`. -/
def TouchPair (h h' c c' v : Fin n) (R : PRect m n) : Prop :=
  Touch R h h' v c ∨ Touch R h h' v c'

/-- The count of a link with a touching chain is the same for all free columns `v`. -/
theorem cnt_link_touch_free {J : ℕ} {c c' v w : Fin n} (hv : J ≤ v.val) (hw : J ≤ w.val)
    (hvc : v ≠ c) (hvc' : v ≠ c') (hwc : w ≠ c) (hwc' : w ≠ c') (s g h h' : Fin n) :
    cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' v R)
      = cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' w R) := by
  have hcomp : Compat J (Equiv.swap v w) (1 : Equiv.Perm (Fin n)) :=
    compat_of_fix (swap_fix hv hw) (fun _ _ ↦ rfl)
  rw [← cnt_act hcomp (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' w R)]
  refine cnt_congr fun R hR ↦ ?_
  have hL := (mem_Om.mp hR).1
  have e1 : Equiv.swap v w c = c := Equiv.swap_apply_of_ne_of_ne hvc.symm hwc.symm
  have e2 : Equiv.swap v w c' = c' := Equiv.swap_apply_of_ne_of_ne hvc'.symm hwc'.symm
  have e3 : Equiv.swap v w v = w := Equiv.swap_apply_left v w
  have l := link_act (π := Equiv.swap v w) (π' := 1) hL (c := c) (c' := c') (s := s) (g := g)
  have t1 := touch_act (π := Equiv.swap v w) (π' := 1) hL h h' v c
  have t2 := touch_act (π := Equiv.swap v w) (π' := 1) hL h h' v c'
  simp only [e1, e2, e3, Equiv.Perm.one_apply] at l t1 t2
  rw [TouchPair, TouchPair, l, t1, t2]

/-- There are at least `n - J - 2` free columns other than `c`, `c'`. -/
theorem card_free_ge (J : ℕ) (c c' : Fin n) :
    n - J - 2 ≤ (univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ≠ c ∧ w ≠ c').card := by
  classical
  have h1 : (univ.filter fun w : Fin n ↦ w.val < J).card ≤ J := by
    have := card_le_card_of_injOn (s := univ.filter fun w : Fin n ↦ w.val < J) (t := range J)
      (fun w ↦ w.val) (fun w hw ↦ by
        rw [mem_coe, mem_filter] at hw
        exact mem_coe.mpr (mem_range.mpr hw.2))
      (fun a _ b _ hab ↦ Fin.ext hab)
    simpa using this
  have h2 : (univ : Finset (Fin n)) ⊆ (univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ≠ c ∧ w ≠ c')
      ∪ ((univ.filter fun w : Fin n ↦ w.val < J) ∪ {c, c'}) := by
    intro w _
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases h : w.val < J
    · exact Or.inr (Or.inl h)
    · by_cases hc : w = c
      · exact Or.inr (Or.inr (Or.inl hc))
      · by_cases hc' : w = c'
        · exact Or.inr (Or.inr (Or.inr hc'))
        · exact Or.inl ⟨by omega, hc, hc'⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := card_union_le (univ.filter fun w : Fin n ↦ w.val < J) {c, c'}
  have h5 : ({c, c'} : Finset (Fin n)).card ≤ 2 := card_le_two
  rw [card_univ, Fintype.card_fin] at h3
  omega

/-- The count of a link with a touching chain of a free column is at most `2 / (n - J - 2)`
times the link count. -/
theorem cnt_link_touch_le {J : ℕ} {c c' v : Fin n} (hv : J ≤ v.val) (hvc : v ≠ c)
    (hvc' : v ≠ c') (s g h h' : Fin n) :
    (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' v R)
      ≤ 2 * cnt (m := m) J (fun R ↦ Link R c c' s g) := by
  classical
  set F := univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ≠ c ∧ w ≠ c' with hF
  have h1 : ∑ w ∈ F, cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' w R)
      = F.card * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' v R) := by
    rw [sum_congr rfl fun w hw ↦ ?_, sum_const, smul_eq_mul]
    rw [hF, mem_filter] at hw
    exact cnt_link_touch_free hw.2.1 hv hw.2.2.1 hw.2.2.2 hvc hvc' s g h h'
  have h2 : ∑ w ∈ F, cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' w R)
      ≤ ∑ w, cnt (m := m) J (fun R ↦ Link R c c' s g ∧
          ((w ≠ c ∧ w ≠ c') ∧ TouchPair h h' c c' w R)) := by
    rw [hF, sum_filter]
    refine sum_le_sum fun w _ ↦ ?_
    split_ifs with hw
    · exact cnt_le fun R _ hR ↦ ⟨hR.1, hw.2, hR.2⟩
    · exact Nat.zero_le _
  have h3 := sum_cnt_le (m := m) (J := J) (fun R ↦ Link R c c' s g)
    (fun w R ↦ (w ≠ c ∧ w ≠ c') ∧ TouchPair h h' c c' w R) 2
    (fun R hR ↦ by
      have := card_touch_le_two (mem_Om.mp hR).1 h h' c c'
      convert this using 2
      exact filter_congr fun _ _ ↦ Iff.rfl)
  have h4 := card_free_ge J c c'
  rw [← hF] at h4
  calc (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' v R)
      ≤ F.card * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' v R) :=
        Nat.mul_le_mul_right _ h4
    _ ≤ _ := by rw [← h1]; exact h2.trans h3

end LatinAsymptotics.Switching
