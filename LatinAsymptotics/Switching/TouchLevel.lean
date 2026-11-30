import LatinAsymptotics.Switching.TouchCongr

/-!
# Touching chains of a matched and of a free column

The count of a link together with a touching chain of the column `v` is compared for the
matched column `v = K` and a free column at level `K + 1`. The two differ by the count of
rectangles where a path switch in the columns `K`, `f` moves one of the two symbols of the
touching chain; this is again a touching chain, for the inverse rectangle.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- There are at least `n - J - |S|` free indices outside a set `S`. -/
theorem card_free_ge' (J : ℕ) (S : Finset (Fin n)) :
    n - J - S.card ≤ (univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ∉ S).card := by
  classical
  have h1 : (univ.filter fun w : Fin n ↦ w.val < J).card ≤ J := by
    have := card_le_card_of_injOn (s := univ.filter fun w : Fin n ↦ w.val < J) (t := range J)
      (fun w ↦ w.val) (fun w hw ↦ by
        rw [mem_coe, mem_filter] at hw
        exact mem_coe.mpr (mem_range.mpr hw.2))
      (fun a _ b _ hab ↦ Fin.ext hab)
    simpa using this
  have h2 : (univ : Finset (Fin n)) ⊆ (univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ∉ S)
      ∪ ((univ.filter fun w : Fin n ↦ w.val < J) ∪ S) := by
    intro w _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h : w.val < J
    · exact Or.inr (Or.inl h)
    · by_cases hS : w ∈ S
      · exact Or.inr (Or.inr hS)
      · exact Or.inl ⟨by omega, hS⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 := card_union_le (univ.filter fun w : Fin n ↦ w.val < J) S
  rw [card_univ, Fintype.card_fin] at h3
  omega

/-- A touching chain is unchanged by a switch that moves neither of its two symbols. -/
theorem touch_swapOn {R : PRect m n} (hR : IsLatin R) {a b h h' : Fin n} {T : Finset (Fin m)}
    (hT : Closed R a b T)
    (hno : ∀ r ∈ T, ∀ t, t = h ∨ t = h' → R r a ≠ t ∧ R r b ≠ t) (v x : Fin n) :
    Touch (swapOn T a b R) h h' v x ↔ Touch R h h' v x := by
  have key : ∀ t, t = h ∨ t = h' → ∀ r, inv (swapOn T a b R) r t = inv R r t := by
    intro t ht r
    rw [inv_apply_eq]
    have hw : R r (inv R r t) = t := inv_apply_eq.mp rfl
    by_cases hr : r ∈ T
    · obtain ⟨n1, n2⟩ := hno r hr t ht
      have ha : inv R r t ≠ a := fun e ↦ n1 (by rw [← e]; exact hw)
      have hb : inv R r t ≠ b := fun e ↦ n2 (by rw [← e]; exact hw)
      exact (swapOn_of_ne ha hb).trans hw
    · rw [swapOn_of_not_mem hr]
      exact hw
  exact touch_congr (isLatin_swapOn hR hT) (key h (Or.inl rfl)) (key h' (Or.inr rfl)) v x

/-- A path switch in the columns `a`, `b` preserves a link in other columns with a touching
chain, unless the path carries one of the two symbols of the touching chain. -/
theorem link_touch_pathSwap {J : ℕ} {R : PRect m n} (hR : R ∈ Om m n J)
    {a b c c' s g h h' v y : Fin n} (hca : c ≠ a) (hcb : c ≠ b) (hca' : c' ≠ a) (hcb' : c' ≠ b)
    (h1 : Occ a y R) (h2 : ¬ Occ b y R) (hno : ¬ TouchPair a b h h' y (inv R))
    (hZ : Link R c c' s g ∧ TouchPair h h' c c' v R) :
    Link (pathSwap a b y R) c c' s g ∧ TouchPair h h' c c' v (pathSwap a b y R) := by
  have hL := (mem_Om.mp hR).1
  obtain ⟨r0, rfl⟩ := h1
  have h0 : IsStart R a b r0 := isStart_of_not_occ h2
  have hT := closed_chainRows hL h0
  have hno' : ∀ r ∈ chainRows R a b r0, ∀ t, t = h ∨ t = h' → R r a ≠ t ∧ R r b ≠ t := by
    intro r hr t ht
    have key : (R r a = t ∨ R r b = t) → Touch (inv R) a b (R r0 a) t := fun e ↦ by
      refine ⟨r0, inv_apply_eq.mpr rfl, ?_, r, ?_, e.imp inv_apply_eq.mpr inv_apply_eq.mpr⟩
      · rw [inv_inv]; exact h0
      · rw [inv_inv]; exact hr
    have hnt : ¬ Touch (inv R) a b (R r0 a) t := by
      rcases ht with rfl | rfl
      · exact fun e ↦ hno (Or.inl e)
      · exact fun e ↦ hno (Or.inr e)
    exact ⟨fun e ↦ hnt (key (Or.inl e)), fun e ↦ hnt (key (Or.inr e))⟩
  rw [pathSwap_eq hL rfl]
  refine ⟨(link_congr (isLatin_swapOn hL hT) (fun r ↦ swapOn_of_ne hca hcb)
    (fun r ↦ swapOn_of_ne hca' hcb') s g).mpr hZ.1, ?_⟩
  rw [TouchPair, touch_swapOn hL hT hno', touch_swapOn hL hT hno']
  exact hZ.2

/-- If an event does not involve a free symbol `y`, the count of the event together with a
touching chain of `y` in the inverse rectangle is small. -/
theorem cnt_touch_symbol_le {J : ℕ} (Z : PRect m n → Prop) (S : Finset (Fin n))
    {a b h h' y : Fin n} (hh : h ∈ S) (hh' : h' ∈ S) (hy : J ≤ y.val) (hyS : y ∉ S)
    (hZ : ∀ w : Fin n, J ≤ w.val → w ∉ S → ∀ R ∈ Om m n J,
      (Z (act 1 (Equiv.swap w y) R) ↔ Z R)) :
    (n - J - S.card) * cnt J (fun R ↦ Z R ∧ TouchPair a b h h' y (inv R))
      ≤ 2 * cnt J Z := by
  classical
  set F := univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ∉ S with hF
  have h1 : ∑ w ∈ F, cnt J (fun R ↦ Z R ∧ TouchPair a b h h' w (inv R))
      = F.card * cnt J (fun R ↦ Z R ∧ TouchPair a b h h' y (inv R)) := by
    rw [sum_congr rfl fun w hw ↦ ?_, sum_const, smul_eq_mul]
    rw [hF, mem_filter] at hw
    obtain ⟨-, hw, hwS⟩ := hw
    have hcomp : Compat J (1 : Equiv.Perm (Fin n)) (Equiv.swap w y) :=
      compat_of_fix (fun _ _ ↦ rfl) (swap_fix hw hy)
    rw [← cnt_act hcomp (fun R ↦ Z R ∧ TouchPair a b h h' y (inv R))]
    refine cnt_congr fun R hR ↦ ?_
    have hL := isLatin_inv (mem_Om.mp hR).1
    have fix : ∀ t ∈ S, Equiv.swap w y t = t := fun t ht ↦
      Equiv.swap_apply_of_ne_of_ne (fun e ↦ hwS (e ▸ ht)) (fun e ↦ hyS (e ▸ ht))
    have t1 := touch_act (π := Equiv.swap w y) (π' := 1) hL a b w h
    have t2 := touch_act (π := Equiv.swap w y) (π' := 1) hL a b w h'
    simp only [Equiv.swap_apply_left, fix h hh, fix h' hh', Equiv.Perm.one_apply] at t1 t2
    rw [hZ w hw hwS R hR, TouchPair, TouchPair, inv_act, t1, t2]
  have h2 : ∑ w ∈ F, cnt J (fun R ↦ Z R ∧ TouchPair a b h h' w (inv R))
      ≤ ∑ w, cnt J (fun R ↦ Z R ∧ ((w ≠ h ∧ w ≠ h') ∧ TouchPair a b h h' w (inv R))) := by
    rw [hF, sum_filter]
    refine sum_le_sum fun w _ ↦ ?_
    split_ifs with hw
    · exact cnt_le fun R _ hR ↦ ⟨hR.1, ⟨fun e ↦ hw.2 (e ▸ hh), fun e ↦ hw.2 (e ▸ hh')⟩, hR.2⟩
    · exact Nat.zero_le _
  have h3 := sum_cnt_le (m := m) (J := J) Z
    (fun w R ↦ (w ≠ h ∧ w ≠ h') ∧ TouchPair a b h h' w (inv R)) 2
    (fun R hR ↦ by
      have := card_touch_le_two (isLatin_inv (mem_Om.mp hR).1) a b h h'
      convert this using 2
      exact filter_congr fun _ _ ↦ Iff.rfl)
  have h4 := card_free_ge' J S
  rw [← hF] at h4
  calc (n - J - S.card) * cnt J (fun R ↦ Z R ∧ TouchPair a b h h' y (inv R))
      ≤ F.card * cnt J (fun R ↦ Z R ∧ TouchPair a b h h' y (inv R)) :=
        Nat.mul_le_mul_right _ h4
    _ ≤ _ := by rw [← h1]; exact h2.trans h3

/-- **Matched versus free touching chains.** At level `K + 1` the counts of a link with a
touching chain of the matched column `K` and of a free column `f` differ by at most
`2 / (n - K - |{s, g, h, h'}|)` times the count at level `K`. -/
theorem cnt_link_touch_level (K : ℕ) (hK : K < n) {c c' f s g h h' : Fin n}
    (hc : K + 1 ≤ c.val) (hc' : K + 1 ≤ c'.val) (hf : K + 1 ≤ f.val) (hfc : f ≠ c)
    (hfc' : f ≠ c') (hs : K + 1 ≤ s.val) (hg : K + 1 ≤ g.val) (hh : K + 1 ≤ h.val)
    (hh' : K + 1 ≤ h'.val) :
    (n - K - ({s, g, h, h'} : Finset (Fin n)).card) * cnt (m := m) (K + 1)
          (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' ⟨K, hK⟩ R)
        ≤ (n - K - ({s, g, h, h'} : Finset (Fin n)).card) *
            cnt (m := m) (K + 1) (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' f R)
          + 2 * cnt (m := m) K (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' ⟨K, hK⟩ R) ∧
    (n - K - ({s, g, h, h'} : Finset (Fin n)).card) *
        cnt (m := m) (K + 1) (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' f R)
        ≤ (n - K - ({s, g, h, h'} : Finset (Fin n)).card) * cnt (m := m) (K + 1)
            (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' ⟨K, hK⟩ R)
          + 2 * cnt (m := m) K (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' ⟨K, hK⟩ R) := by
  classical
  set x : Fin n := ⟨K, hK⟩ with hx
  have hxv : x.val = K := rfl
  have hxc : x ≠ c := by rintro rfl; omega
  have hxc' : x ≠ c' := by rintro rfl; omega
  have hxf : x ≠ f := by rintro rfl; omega
  set Zx : PRect m n → Prop := fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' x R with hZx
  set Zf : PRect m n → Prop := fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' f R with hZf
  have h1 : cnt (K + 1) Zx + cnt K (fun R ↦ Zx R ∧ Occ x x R) = cnt K Zx := cnt_succ K hK Zx
  have h2 : cnt (K + 1) Zf + cnt K (fun R ↦ Zf R ∧ Occ x x R) = cnt K Zf := cnt_succ K hK Zf
  have h3 : cnt K Zx = cnt K Zf :=
    cnt_link_touch_free (Nat.le_refl K) (by omega) hxc hxc' hfc hfc' s g h h'
  have h4 : cnt K (fun R ↦ Zf R ∧ Occ x x R) = cnt K (fun R ↦ Zx R ∧ Occ f x R) := by
    have hcomp : Compat K (Equiv.swap x f) (1 : Equiv.Perm (Fin n)) :=
      compat_of_fix (swap_fix (Nat.le_refl K) (by omega)) (fun _ _ ↦ rfl)
    rw [← cnt_act hcomp (fun R ↦ Zf R ∧ Occ x x R)]
    refine cnt_congr fun R hR ↦ ?_
    have hL := (mem_Om.mp hR).1
    have e1 : Equiv.swap x f c = c := Equiv.swap_apply_of_ne_of_ne hxc.symm hfc.symm
    have e2 : Equiv.swap x f c' = c' := Equiv.swap_apply_of_ne_of_ne hxc'.symm hfc'.symm
    have e3 : Equiv.swap x f x = f := Equiv.swap_apply_left x f
    have l := link_act (π := Equiv.swap x f) (π' := 1) hL (c := c) (c' := c') (s := s) (g := g)
    have t1 := touch_act (π := Equiv.swap x f) (π' := 1) hL h h' x c
    have t2 := touch_act (π := Equiv.swap x f) (π' := 1) hL h h' x c'
    simp only [e1, e2, e3, Equiv.Perm.one_apply] at l t1 t2
    rw [hZf, hZx]
    simp only [TouchPair, l, t1, t2, occ_act, Equiv.swap_inv, Equiv.swap_apply_left, inv_one,
      Equiv.Perm.one_apply]
  have h5 := cnt_occ_switch_le (m := m) (c := x) (c' := f) (Nat.le_refl K) (by omega) x Zx
  have h6 := cnt_occ_switch_le (m := m) (c := f) (c' := x) (by omega) (Nat.le_refl K) x Zx
  have h7 : cnt K (fun R ↦ (Zx R ∧ Occ x x R ∧ ¬ Occ f x R) ∧ ¬ Zx (pathSwap x f x R))
      ≤ cnt K (fun R ↦ Zx R ∧ TouchPair x f h h' x (inv R)) := by
    refine cnt_le fun R hR hyp ↦ ⟨hyp.1.1, ?_⟩
    by_contra hno
    exact hyp.2 (link_touch_pathSwap hR hxc.symm hfc.symm hxc'.symm hfc'.symm hyp.1.2.1
      hyp.1.2.2 hno hyp.1.1)
  have h8 : cnt K (fun R ↦ (Zx R ∧ Occ f x R ∧ ¬ Occ x x R) ∧ ¬ Zx (pathSwap f x x R))
      ≤ cnt K (fun R ↦ Zx R ∧ TouchPair f x h h' x (inv R)) := by
    refine cnt_le fun R hR hyp ↦ ⟨hyp.1.1, ?_⟩
    by_contra hno
    exact hyp.2 (link_touch_pathSwap hR hfc.symm hxc.symm hfc'.symm hxc'.symm hyp.1.2.1
      hyp.1.2.2 hno hyp.1.1)
  set S : Finset (Fin n) := {s, g, h, h'} with hS
  have hmem : ∀ t ∈ S, K + 1 ≤ t.val := by
    intro t ht
    simp only [hS, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hxS : x ∉ S := fun e ↦ by have := hmem x e; omega
  have hinv : ∀ w : Fin n, K ≤ w.val → w ∉ S → ∀ R ∈ Om m n K,
      (Zx (act 1 (Equiv.swap w x) R) ↔ Zx R) := by
    intro w _ hwS R hR
    have hL := (mem_Om.mp hR).1
    have fix : ∀ t ∈ S, Equiv.swap w x t = t := fun t ht ↦
      Equiv.swap_apply_of_ne_of_ne (fun e ↦ hwS (e ▸ ht)) (fun e ↦ hxS (e ▸ ht))
    have fs := fix s (by simp [hS])
    have fg := fix g (by simp [hS])
    have fh := fix h (by simp [hS])
    have fh' := fix h' (by simp [hS])
    have l := link_act (π := 1) (π' := Equiv.swap w x) hL (c := c) (c' := c') (s := s) (g := g)
    have t1 := touch_act (π := 1) (π' := Equiv.swap w x) hL h h' x c
    have t2 := touch_act (π := 1) (π' := Equiv.swap w x) hL h h' x c'
    simp only [fs, fg, fh, fh', Equiv.Perm.one_apply] at l t1 t2
    rw [hZx]
    simp only [TouchPair, l, t1, t2]
  have h9 := cnt_touch_symbol_le (m := m) (J := K) Zx S (a := x) (b := f) (h := h) (h' := h')
    (y := x) (by simp [hS]) (by simp [hS]) (Nat.le_refl K) hxS hinv
  have h10 := cnt_touch_symbol_le (m := m) (J := K) Zx S (a := f) (b := x) (h := h) (h' := h')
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

/-- **The sum rule for touching chains**, over the free and the matched columns. -/
theorem cnt_link_touch_sum {J : ℕ} {c c' f x s g h h' : Fin n} (hc : J ≤ c.val)
    (hc' : J ≤ c'.val) (hs : J ≤ s.val) (hg : J ≤ g.val) (hh : J ≤ h.val) (hh' : J ≤ h'.val)
    (hf : J ≤ f.val) (hfc : f ≠ c) (hfc' : f ≠ c') (hx : x.val < J) :
    (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' f R)
        + J * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' x R)
      ≤ 2 * cnt (m := m) J (fun R ↦ Link R c c' s g) := by
  classical
  set F := univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ≠ c ∧ w ≠ c' with hF
  set M := univ.filter fun w : Fin n ↦ w.val < J with hM
  set t : Fin n → ℕ := fun w ↦ cnt (m := m) J (fun R ↦ Link R c c' s g ∧
      ((w ≠ c ∧ w ≠ c') ∧ TouchPair h h' c c' w R)) with ht
  have hdis : Disjoint F M := by
    rw [disjoint_left]
    intro w hw hw'
    rw [hF, mem_filter] at hw
    rw [hM, mem_filter] at hw'
    omega
  have h1 : ∑ w ∈ F, t w
      = F.card * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' f R) := by
    rw [sum_congr rfl fun w hw ↦ ?_, sum_const, smul_eq_mul]
    rw [hF, mem_filter] at hw
    rw [ht, ← cnt_link_touch_free hw.2.1 hf hw.2.2.1 hw.2.2.2 hfc hfc' s g h h']
    exact cnt_congr fun R _ ↦ by simp [hw.2.2.1, hw.2.2.2]
  have h2 : ∑ w ∈ M, t w
      = M.card * cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' x R) := by
    rw [sum_congr rfl fun w hw ↦ ?_, sum_const, smul_eq_mul]
    rw [hM, mem_filter] at hw
    have n1 : w ≠ c := by rintro rfl; omega
    have n2 : w ≠ c' := by rintro rfl; omega
    rw [ht, ← cnt_link_touch_matched hc hc' hs hg hh hh' hw.2 hx]
    exact cnt_congr fun R _ ↦ by simp [n1, n2]
  have h3 := sum_cnt_le (m := m) (J := J) (fun R ↦ Link R c c' s g)
    (fun w R ↦ (w ≠ c ∧ w ≠ c') ∧ TouchPair h h' c c' w R) 2
    (fun R hR ↦ by
      have := card_touch_le_two (mem_Om.mp hR).1 h h' c c'
      convert this using 2
      exact filter_congr fun _ _ ↦ Iff.rfl)
  have h4 : ∑ w ∈ F ∪ M, t w ≤ ∑ w, t w :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_union hdis, h1, h2] at h4
  have h5 := card_free_ge J c c'
  rw [← hF] at h5
  have h6 : M.card = J := by
    rw [hM, Fin.card_filter_val_lt]
    have := c.isLt
    omega
  rw [h6] at h4
  have h7 := Nat.mul_le_mul_right
    (cnt (m := m) J (fun R ↦ Link R c c' s g ∧ TouchPair h h' c c' f R)) h5
  have h8 := h4.trans h3
  omega

end LatinAsymptotics.Switching
