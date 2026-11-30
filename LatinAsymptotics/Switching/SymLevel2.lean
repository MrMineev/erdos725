import LatinAsymptotics.Switching.SymLevel
import LatinAsymptotics.Switching.TouchLevel

/-!
# The bad switch events under a switch of two other columns
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- A path switch in the columns `x`, `f` whose chain avoids the symbols `a`, `b` does not move
these symbols. -/
theorem pathSwap_pos {R : PRect m n} (hR : IsLatin R) {x f y a b : Fin n} (h1 : Occ x y R)
    (h2 : ¬ Occ f y R) (hno : ¬ TouchPair x f a b y (inv R)) :
    ∀ t, (t = a ∨ t = b) → ∀ r col, (pathSwap x f y R r col = t ↔ R r col = t) := by
  obtain ⟨r0, rfl⟩ := h1
  have h0 : IsStart R x f r0 := isStart_of_not_occ h2
  have hno' : ∀ r ∈ chainRows R x f r0, ∀ t, t = a ∨ t = b → R r x ≠ t ∧ R r f ≠ t := by
    intro r hr t ht
    have key : (R r x = t ∨ R r f = t) → Touch (inv R) x f (R r0 x) t := fun e ↦ by
      refine ⟨r0, inv_apply_eq.mpr rfl, ?_, r, ?_, e.imp inv_apply_eq.mpr inv_apply_eq.mpr⟩
      · rw [inv_inv]; exact h0
      · rw [inv_inv]; exact hr
    have hnt : ¬ Touch (inv R) x f (R r0 x) t := by
      rcases ht with rfl | rfl
      · exact fun e ↦ hno (Or.inl e)
      · exact fun e ↦ hno (Or.inr e)
    exact ⟨fun e ↦ hnt (key (Or.inl e)), fun e ↦ hnt (key (Or.inr e))⟩
  intro t ht r col
  rw [pathSwap_eq hR rfl]
  by_cases hr : r ∈ chainRows R x f r0
  · obtain ⟨n1, n2⟩ := hno' r hr t ht
    by_cases hx : col = x
    · subst hx; rw [swapOn_left hr]; exact ⟨fun e ↦ absurd e n2, fun e ↦ absurd e n1⟩
    by_cases hf : col = f
    · subst hf; rw [swapOn_right hr]; exact ⟨fun e ↦ absurd e n1, fun e ↦ absurd e n2⟩
    rw [swapOn_of_ne hx hf]
  · rw [swapOn_of_not_mem hr]

/-- **The bad event is unchanged by a path switch of two other columns that avoids `a`, `b`.** -/
theorem swBad_pathSwap {J : ℕ} {R : PRect m n} (hR : R ∈ Om m n J) {c c' s h a b x f y : Fin n}
    (hxc : x ≠ c) (hxc' : x ≠ c') (hfc : f ≠ c) (hfc' : f ≠ c') (hx : J ≤ x.val)
    (hf : J ≤ f.val) (ha : J ≤ a.val) (hb : J ≤ b.val) (v : Fin n)
    (h1 : Occ x y R) (h2 : ¬ Occ f y R) (hno : ¬ TouchPair x f a b y (inv R)) :
    SwBad c c' s h a b v (pathSwap x f y R) ↔ SwBad c c' s h a b v R := by
  have hL := (mem_Om.mp hR).1
  obtain ⟨p1, -, -, -⟩ := pathSwap_spec hR hx hf h1 h2
  set R' := pathSwap x f y R with hR'
  have hL' := (mem_Om.mp p1).1
  have pa := pathSwap_pos hL h1 h2 hno a (Or.inl rfl)
  have pb := pathSwap_pos hL h1 h2 hno b (Or.inr rfl)
  obtain ⟨r0, rfl⟩ := h1
  have col : ∀ col, col ≠ x → col ≠ f → ∀ r, R' r col = R r col := fun col n1 n2 r ↦ by
    rw [hR', pathSwap_eq hL rfl, swapOn_of_ne n1 n2]
  have oa : Occ v a R' ↔ Occ v a R := exists_congr fun r ↦ pa r v
  have ob : Occ v b R' ↔ Occ v b R := exists_congr fun r ↦ pb r v
  have hl : Link R' c c' s h ↔ Link R c c' s h :=
    link_congr hL' (col c hxc.symm hfc.symm) (col c' hxc'.symm hfc'.symm) s h
  simp only [SwBad, oa, ob, hl]
  refine and_congr_right fun o1 ↦ and_congr_right fun o2 ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨q1, -, -, -⟩ := symSwap_spec p1 ha hb (oa.mpr o1) fun e ↦ o2 (ob.mp e)
  have e1 := symSwap_congr (v := v) hL hL' pa pb (col c hxc.symm hfc.symm)
  have e2 := symSwap_congr (v := v) hL hL' pa pb (col c' hxc'.symm hfc'.symm)
  rw [not_iff_not]
  exact link_congr (mem_Om.mp q1).1 e1 e2 s h

theorem occ_act' (π π' : Equiv.Perm (Fin n)) (R : PRect m n) (c s : Fin n) :
    Occ (π c) (π' s) (act π π' R) ↔ Occ c s R := by
  simp [occ_act]

/-- The bad event is transported by the symmetries. -/
theorem swBad_act (π π' : Equiv.Perm (Fin n)) {R : PRect m n} (hR : IsLatin R)
    (c c' s h a b v : Fin n) :
    SwBad (π c) (π c') (π' s) (π' h) (π' a) (π' b) (π v) (act π π' R)
      ↔ SwBad c c' s h a b v R := by
  have h0 : R ∈ Om m n 0 := mem_Om.mpr ⟨hR, fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  simp only [SwBad, occ_act', link_act hR, ← symSwap_act π π' hR]
  refine and_congr_right fun h1 ↦ and_congr_right fun h2 ↦ and_congr_right fun _ ↦ ?_
  rw [link_act (mem_Om.mp (symSwap_spec h0 (Nat.zero_le _) (Nat.zero_le _) h1 h2).1).1]

/-- **Matched versus free bad events.** At level `K + 1` the counts of the bad event for the
matched column `K` and for a free column `f` differ by at most `2 / (n - K - |{s, h, a, b}|)`
times the count at level `K`. -/
theorem cnt_swBad_level (K : ℕ) (hK : K < n) {c c' f s h a b : Fin n}
    (hc : K + 1 ≤ c.val) (hc' : K + 1 ≤ c'.val) (hf : K + 1 ≤ f.val) (hfc : f ≠ c)
    (hfc' : f ≠ c') (hs : K + 1 ≤ s.val) (hh : K + 1 ≤ h.val) (ha : K + 1 ≤ a.val)
    (hb : K + 1 ≤ b.val) :
    (n - K - ({s, h, a, b} : Finset (Fin n)).card) *
          cnt (m := m) (K + 1) (SwBad c c' s h a b ⟨K, hK⟩)
        ≤ (n - K - ({s, h, a, b} : Finset (Fin n)).card) *
            cnt (m := m) (K + 1) (SwBad c c' s h a b f)
          + 2 * cnt (m := m) K (SwBad c c' s h a b ⟨K, hK⟩) ∧
    (n - K - ({s, h, a, b} : Finset (Fin n)).card) *
          cnt (m := m) (K + 1) (SwBad c c' s h a b f)
        ≤ (n - K - ({s, h, a, b} : Finset (Fin n)).card) *
            cnt (m := m) (K + 1) (SwBad c c' s h a b ⟨K, hK⟩)
          + 2 * cnt (m := m) K (SwBad c c' s h a b ⟨K, hK⟩) := by
  classical
  set x : Fin n := ⟨K, hK⟩ with hx
  have hxv : x.val = K := rfl
  have hxc : x ≠ c := by rintro rfl; omega
  have hxc' : x ≠ c' := by rintro rfl; omega
  have hxf : x ≠ f := by rintro rfl; omega
  set Zx : PRect m n → Prop := SwBad c c' s h a b x with hZx
  set Zf : PRect m n → Prop := SwBad c c' s h a b f with hZf
  have h1 : cnt (K + 1) Zx + cnt K (fun R ↦ Zx R ∧ Occ x x R) = cnt K Zx := cnt_succ K hK Zx
  have h2 : cnt (K + 1) Zf + cnt K (fun R ↦ Zf R ∧ Occ x x R) = cnt K Zf := cnt_succ K hK Zf
  have hcomp : Compat K (Equiv.swap x f) (1 : Equiv.Perm (Fin n)) :=
    compat_of_fix (swap_fix (Nat.le_refl K) (by omega)) (fun _ _ ↦ rfl)
  have e1 : Equiv.swap x f c = c := Equiv.swap_apply_of_ne_of_ne hxc.symm hfc.symm
  have e2 : Equiv.swap x f c' = c' := Equiv.swap_apply_of_ne_of_ne hxc'.symm hfc'.symm
  have e3 : Equiv.swap x f x = f := Equiv.swap_apply_left x f
  have tr : ∀ R ∈ Om m n K, Zf (act (Equiv.swap x f) 1 R) ↔ Zx R := fun R hR ↦ by
    have t := swBad_act (Equiv.swap x f) 1 (mem_Om.mp hR).1 c c' s h a b x
    simp only [e1, e2, e3, Equiv.Perm.one_apply] at t
    exact t
  have h3 : cnt K Zx = cnt K Zf := by
    rw [← cnt_act hcomp Zf]
    exact cnt_congr fun R hR ↦ (tr R hR).symm
  have h4 : cnt K (fun R ↦ Zf R ∧ Occ x x R) = cnt K (fun R ↦ Zx R ∧ Occ f x R) := by
    rw [← cnt_act hcomp (fun R ↦ Zf R ∧ Occ x x R)]
    refine cnt_congr fun R hR ↦ ?_
    simp only [tr R hR, occ_act, Equiv.swap_inv, Equiv.swap_apply_left, inv_one,
      Equiv.Perm.one_apply]
  have h5 := cnt_occ_switch_le (m := m) (c := x) (c' := f) (Nat.le_refl K) (by omega) x Zx
  have h6 := cnt_occ_switch_le (m := m) (c := f) (c' := x) (by omega) (Nat.le_refl K) x Zx
  have h7 : cnt K (fun R ↦ (Zx R ∧ Occ x x R ∧ ¬ Occ f x R) ∧ ¬ Zx (pathSwap x f x R))
      ≤ cnt K (fun R ↦ Zx R ∧ TouchPair x f a b x (inv R)) := by
    refine cnt_le fun R hR hyp ↦ ⟨hyp.1.1, ?_⟩
    by_contra hno
    exact hyp.2 ((swBad_pathSwap hR hxc hxc' hfc hfc' (Nat.le_refl K) (by omega) (by omega)
      (by omega) x hyp.1.2.1 hyp.1.2.2 hno).mpr hyp.1.1)
  have h8 : cnt K (fun R ↦ (Zx R ∧ Occ f x R ∧ ¬ Occ x x R) ∧ ¬ Zx (pathSwap f x x R))
      ≤ cnt K (fun R ↦ Zx R ∧ TouchPair f x a b x (inv R)) := by
    refine cnt_le fun R hR hyp ↦ ⟨hyp.1.1, ?_⟩
    by_contra hno
    exact hyp.2 ((swBad_pathSwap hR hfc hfc' hxc hxc' (by omega) (Nat.le_refl K) (by omega)
      (by omega) x hyp.1.2.1 hyp.1.2.2 hno).mpr hyp.1.1)
  set S : Finset (Fin n) := {s, h, a, b} with hS
  have hmem : ∀ t ∈ S, K + 1 ≤ t.val := by
    intro t ht
    simp only [hS, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hxS : x ∉ S := fun e ↦ by have := hmem x e; omega
  have hinv : ∀ w : Fin n, K ≤ w.val → w ∉ S → ∀ R ∈ Om m n K,
      (Zx (act 1 (Equiv.swap w x) R) ↔ Zx R) := by
    intro w _ hwS R hR
    have fix : ∀ t ∈ S, Equiv.swap w x t = t := fun t ht ↦
      Equiv.swap_apply_of_ne_of_ne (fun e ↦ hwS (e ▸ ht)) (fun e ↦ hxS (e ▸ ht))
    have t := swBad_act 1 (Equiv.swap w x) (mem_Om.mp hR).1 c c' s h a b x
    simp only [fix s (by simp [hS]), fix h (by simp [hS]), fix a (by simp [hS]),
      fix b (by simp [hS]), Equiv.Perm.one_apply] at t
    exact t
  have h9 := cnt_touch_symbol_le (m := m) (J := K) Zx S (a := x) (b := f) (h := a) (h' := b)
    (y := x) (by simp [hS]) (by simp [hS]) (Nat.le_refl K) hxS hinv
  have h10 := cnt_touch_symbol_le (m := m) (J := K) Zx S (a := f) (b := x) (h := a) (h' := b)
    (y := x) (by simp [hS]) (by simp [hS]) (Nat.le_refl K) hxS hinv
  set A := n - K - S.card
  have m1 := congrArg (A * ·) h1
  have m2 := congrArg (A * ·) h2
  have m5 := Nat.mul_le_mul_left A (h5.trans (Nat.add_le_add_left h7 _))
  have m6 := Nat.mul_le_mul_left A (h6.trans (Nat.add_le_add_left h8 _))
  simp only [mul_add] at m1 m2 m5 m6
  rw [h4] at m2
  rw [← h3] at m2
  constructor <;> omega

end LatinAsymptotics.Switching
