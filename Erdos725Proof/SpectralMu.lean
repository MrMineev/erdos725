import Erdos725Proof.SpectralXp
import Erdos725Proof.SettingIdentities

/-!
# Section 8: the bounds under `μ_K` behind Corollary `cor:four`

By the invariance of `μ_K` under all relabellings (`Spectral.Wt_act`), an event indexed by a
vertex has the same `μ_K`-measure for all vertices outside the labels of the conditioning event
(`Spectral.Wt_avg`).  This gives the three bounds used for `cor:four`: for a second link
(`Spectral.mu_link`), for the touching events of the symbol switch (`Spectral.mu_touch`) and of
the column switch (`Spectral.mu_inv_touch`).
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

variable {m n : ℕ}

open scoped Classical in
/-- Averaging over the vertices `v ∈ T`: if the events `Z ∩ B v`, `v ∈ T`, are images of
`Z ∩ B x` under relabellings, and at most `k` of them hold, then
`|T| μ_K(Z ∩ B x) ≤ k μ_K(Z)`. -/
theorem Wt_avg (J : ℕ) (Z : PRect m n → Prop) (B : Fin n → PRect m n → Prop) (x : Fin n)
    (T : Finset (Fin n)) (k : ℕ)
    (hT : ∀ v ∈ T, ∃ π π' : Equiv.Perm (Fin n), ∀ R, IsLatin R →
      ((Z (act π π' R) ∧ B x (act π π' R)) ↔ (Z R ∧ B v R)))
    (hk : ∀ R : PRect m n, IsLatin R → Z R → (T.filter fun v ↦ B v R).card ≤ k) :
    (T.card : ℝ) * Wt J (fun R ↦ Z R ∧ B x R) ≤ k * Wt J Z := by
  have h1 : ∑ v ∈ T, Wt J (fun R ↦ Z R ∧ B v R) = T.card * Wt J (fun R ↦ Z R ∧ B x R) := by
    rw [sum_congr rfl fun v hv ↦ ?_, sum_const, nsmul_eq_mul]
    obtain ⟨π, π', h⟩ := hT v hv
    rw [← Wt_act π π' J (fun R ↦ Z R ∧ B x R)]
    exact Wt_congr J fun R hR ↦ (h R hR).symm
  rw [← h1]
  exact sum_Wt_le J Z B T k hk

/-- `μ_K` of two disjoint events. -/
theorem Wt_add_le (J : ℕ) {P Q : PRect m n → Prop} (h : ∀ R, IsLatin R → P R → ¬ Q R) :
    Wt J P + Wt J Q ≤ Wt J (fun R ↦ P R ∨ Q R) := by
  classical
  simp_rw [Wt_eq_ite]
  rw [← sum_add_distrib]
  refine sum_le_sum fun R hR ↦ ?_
  have hR' := (mem_filter.1 hR).2
  by_cases hP : P R
  · simp [hP, h R hR' hP]
  · by_cases hQ : Q R <;> simp [hP, hQ]

open scoped Classical in
theorem mem_filter_cl {T : Finset (Fin n)} {p : Fin n → Prop} {a : Fin n}
    (h : a ∈ T.filter p) : a ∈ T ∧ p a :=
  mem_filter.1 h

theorem card_compl_ge (S : Finset (Fin n)) : (n : ℝ) - S.card ≤ ((Sᶜ).card : ℝ) := by
  rw [card_compl, Fintype.card_fin, Nat.cast_sub]
  exact (card_le_univ S).trans (by simp)

/-- **A second link under `μ_K`** (for `cor:four`(ii)): for columns `f`, `x` outside `c`, `c'`
and a symbol `y` outside `s`, `h`, `2 (n - 2) μ_K(Link c c' s h ∩ Link f x y h) ≤
μ_K(Link c c' s h)`. -/
theorem mu_link (J : ℕ) {c c' f x s h y : Fin n} (hfc : f ≠ c) (hfc' : f ≠ c') (hxc : x ≠ c)
    (hxc' : x ≠ c') (hys : y ≠ s) (hyh : y ≠ h) :
    2 * ((n : ℝ) - 2) * Wt (m := m) J (fun R ↦ Link R c c' s h ∧ Link R f x y h)
      ≤ Wt (m := m) J (fun R ↦ Link R c c' s h) := by
  classical
  set Z : PRect m n → Prop := fun R ↦ Link R c c' s h with hZ
  set B : Fin n → PRect m n → Prop := fun y R ↦ Link R f x y h ∨ Link R x f y h with hB
  have hsw : Wt (m := m) J (fun R ↦ Z R ∧ Link R x f y h)
      = Wt (m := m) J (fun R ↦ Z R ∧ Link R f x y h) := by
    rw [← Wt_act (Equiv.swap f x) 1 J (fun R ↦ Z R ∧ Link R x f y h)]
    refine Wt_congr J fun R hR ↦ ?_
    have l1 := link_act (π := Equiv.swap f x) (π' := 1) hR (c := c) (c' := c') (s := s) (g := h)
    have l2 := link_act (π := Equiv.swap f x) (π' := 1) hR (c := f) (c' := x) (s := y) (g := h)
    rw [Equiv.swap_apply_of_ne_of_ne hfc.symm hxc.symm,
      Equiv.swap_apply_of_ne_of_ne hfc'.symm hxc'.symm] at l1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at l2
    simp only [Equiv.Perm.one_apply] at l1 l2
    rw [hZ]
    exact and_congr l1 l2
  have hadd := Wt_add_le (m := m) J (P := fun R ↦ Z R ∧ Link R f x y h)
    (Q := fun R ↦ Z R ∧ Link R x f y h)
    (fun R hR h1 h2 ↦ Link.not_occ_right hR h2.2 h1.2.occ_right)
  have hor : Wt (m := m) J (fun R ↦ (Z R ∧ Link R f x y h) ∨ (Z R ∧ Link R x f y h))
      = Wt (m := m) J (fun R ↦ Z R ∧ B y R) := Wt_congr J fun R _ ↦ by rw [hB]; tauto
  rw [hsw, hor] at hadd
  have havg := Wt_avg (m := m) J Z B y ({s, h}ᶜ) 1
    (fun v hv ↦ by
      rw [mem_compl, mem_insert, mem_singleton, not_or] at hv
      refine ⟨1, Equiv.swap y v, fun R hR ↦ ?_⟩
      have l1 := link_act_symbol hR (Equiv.swap y v) c c' s h
      have l2 := link_act_symbol hR (Equiv.swap y v) f x v h
      have l3 := link_act_symbol hR (Equiv.swap y v) x f v h
      have es : Equiv.swap y v s = s := Equiv.swap_apply_of_ne_of_ne hys.symm (Ne.symm hv.1)
      have eh : Equiv.swap y v h = h := Equiv.swap_apply_of_ne_of_ne hyh.symm (Ne.symm hv.2)
      rw [es, eh] at l1
      rw [Equiv.swap_apply_right, eh] at l2 l3
      rw [hZ, hB]
      exact and_congr l1 (or_congr l2 l3))
    (fun R hR _ ↦ by
      rw [card_le_one]
      intro a ha b hb
      rcases (mem_filter_cl ha).2 with ha' | ha' <;> rcases (mem_filter_cl hb).2 with hb' | hb'
      · exact link_start_unique hR ha' hb'
      · exact absurd ha'.occ_right (Link.not_occ_right hR hb')
      · exact absurd hb'.occ_right (Link.not_occ_right hR ha')
      · exact link_start_unique hR ha' hb')
  have hc := card_compl_ge ({s, h} : Finset (Fin n))
  have hc2 : ((({s, h} : Finset (Fin n)).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  have h0 := Wt_nonneg (m := m) J (fun R ↦ Z R ∧ B y R)
  have h00 := Wt_nonneg (m := m) J (fun R ↦ Z R ∧ Link R f x y h)
  have h3 : ((n : ℝ) - 2) * Wt (m := m) J (fun R ↦ Z R ∧ B y R)
      ≤ ((({s, h} : Finset (Fin n))ᶜ).card : ℝ) * Wt (m := m) J (fun R ↦ Z R ∧ B y R) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  rw [Nat.cast_one, one_mul] at havg
  by_cases hn : (n : ℝ) - 2 ≤ 0
  · have := Wt_nonneg (m := m) J Z
    nlinarith
  · push Not at hn
    nlinarith

/-- **Touching chains of a symbol switch under `μ_K`** (for `cor:four`(iii), (iv)): for a
column `v` outside `c`, `c'`, `(n - 2) μ_K(Z ∩ {v touches c, c' in the symbols g, k}) ≤
4 μ_K(Z)` for every event `Z` in columns other than `v`. -/
theorem mu_touch (J : ℕ) {c c' v g k : Fin n} (hvc : v ≠ c) (hvc' : v ≠ c')
    (Z : PRect m n → Prop)
    (hZ : ∀ w : Fin n, w ≠ c → w ≠ c' → ∀ R, IsLatin R → (Z (act (Equiv.swap v w) 1 R) ↔ Z R)) :
    ((n : ℝ) - 2) * Wt (m := m) J
        (fun R ↦ Z R ∧ (TouchPair g k c c' v R ∨ TouchPair k g c c' v R))
      ≤ 4 * Wt (m := m) J Z := by
  classical
  set B : Fin n → PRect m n → Prop :=
    fun v R ↦ TouchPair g k c c' v R ∨ TouchPair k g c c' v R with hB
  have havg := Wt_avg (m := m) J Z B v ({c, c'}ᶜ) 4
    (fun w hw ↦ by
      rw [mem_compl, mem_insert, mem_singleton, not_or] at hw
      refine ⟨Equiv.swap v w, 1, fun R hR ↦ and_congr (hZ w hw.1 hw.2 R hR) ?_⟩
      have ec : Equiv.swap v w c = c := Equiv.swap_apply_of_ne_of_ne hvc.symm (Ne.symm hw.1)
      have ec' : Equiv.swap v w c' = c' := Equiv.swap_apply_of_ne_of_ne hvc'.symm (Ne.symm hw.2)
      have t : ∀ a b d : Fin n, Equiv.swap v w d = d →
          (Touch (act (Equiv.swap v w) 1 R) a b v d ↔ Touch R a b w d) := fun a b d hd ↦ by
        have := touch_act (π := Equiv.swap v w) (π' := 1) hR a b w d
        rwa [Equiv.swap_apply_right, hd] at this
      simp only [hB, TouchPair, t _ _ _ ec, t _ _ _ ec'])
    (fun R hR _ ↦ by
      have h1 := card_touch_le_two hR g k c c'
      have h2 := card_touch_le_two hR k g c c'
      refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
      intro w hw
      have hw := mem_filter_cl hw
      rw [mem_compl, mem_insert, mem_singleton, not_or] at hw
      rw [mem_union, mem_filter, mem_filter]
      rcases hw.2 with h | h
      · exact Or.inl ⟨mem_univ _, hw.1, h⟩
      · exact Or.inr ⟨mem_univ _, hw.1, h⟩)
  have hc := card_compl_ge ({c, c'} : Finset (Fin n))
  have hc2 : ((({c, c'} : Finset (Fin n)).card : ℕ) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
  have h0 := Wt_nonneg (m := m) J (fun R ↦ Z R ∧ B v R)
  have h3 : ((n : ℝ) - 2) * Wt (m := m) J (fun R ↦ Z R ∧ B v R)
      ≤ ((({c, c'} : Finset (Fin n))ᶜ).card : ℝ) * Wt (m := m) J (fun R ↦ Z R ∧ B v R) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4] at havg
  exact h3.trans havg

/-- **Touching chains of a column switch under `μ_K`** (for `cor:four`(iv)): for a symbol `y`
outside a set `S ⊇ {a, b}` of symbols, `(n - |S|) μ_K(Z ∩ {y touches a, b in the columns x, f})
≤ 4 μ_K(Z)` for every event `Z` in symbols of `S`. -/
theorem mu_inv_touch (J : ℕ) {x f a b y : Fin n} (S : Finset (Fin n)) (ha : a ∈ S)
    (hb : b ∈ S) (hy : y ∉ S) (Z : PRect m n → Prop)
    (hZ : ∀ w : Fin n, w ∉ S → ∀ R, IsLatin R → (Z (act 1 (Equiv.swap y w) R) ↔ Z R)) :
    ((n : ℝ) - S.card) * Wt (m := m) J
        (fun R ↦ Z R ∧ (TouchPair x f a b y (inv R) ∨ TouchPair f x a b y (inv R)))
      ≤ 4 * Wt (m := m) J Z := by
  classical
  set B : Fin n → PRect m n → Prop :=
    fun y R ↦ TouchPair x f a b y (inv R) ∨ TouchPair f x a b y (inv R) with hB
  have hya : y ≠ a := fun e ↦ hy (e ▸ ha)
  have hyb : y ≠ b := fun e ↦ hy (e ▸ hb)
  have havg := Wt_avg (m := m) J Z B y Sᶜ 4
    (fun w hw ↦ by
      rw [mem_compl] at hw
      have hwa : w ≠ a := fun e ↦ hw (e ▸ ha)
      have hwb : w ≠ b := fun e ↦ hw (e ▸ hb)
      refine ⟨1, Equiv.swap y w, fun R hR ↦ and_congr (hZ w hw R hR) ?_⟩
      have ea : Equiv.swap y w a = a := Equiv.swap_apply_of_ne_of_ne hya.symm hwa.symm
      have eb : Equiv.swap y w b = b := Equiv.swap_apply_of_ne_of_ne hyb.symm hwb.symm
      have t : ∀ p q d : Fin n, Equiv.swap y w d = d →
          (Touch (inv (act 1 (Equiv.swap y w) R)) p q y d ↔ Touch (inv R) p q w d) :=
        fun p q d hd ↦ by
          have := touch_act (π := Equiv.swap y w) (π' := 1) (isLatin_inv hR) p q w d
          rwa [Equiv.swap_apply_right, hd, ← inv_act] at this
      simp only [hB, TouchPair, t _ _ _ ea, t _ _ _ eb])
    (fun R hR _ ↦ by
      have h1 := card_touch_le_two (isLatin_inv hR) x f a b
      have h2 := card_touch_le_two (isLatin_inv hR) f x a b
      refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
      intro w hw
      have hw := mem_filter_cl hw
      rw [mem_compl] at hw
      have hwa : w ≠ a := fun e ↦ hw.1 (e ▸ ha)
      have hwb : w ≠ b := fun e ↦ hw.1 (e ▸ hb)
      rw [mem_union, mem_filter, mem_filter]
      rcases hw.2 with h | h
      · exact Or.inl ⟨mem_univ _, ⟨hwa, hwb⟩, h⟩
      · exact Or.inr ⟨mem_univ _, ⟨hwa, hwb⟩, h⟩)
  have hc := card_compl_ge S
  have h0 := Wt_nonneg (m := m) J (fun R ↦ Z R ∧ B y R)
  have h3 : ((n : ℝ) - S.card) * Wt (m := m) J (fun R ↦ Z R ∧ B y R)
      ≤ ((Sᶜ).card : ℝ) * Wt (m := m) J (fun R ↦ Z R ∧ B y R) :=
    mul_le_mul_of_nonneg_right hc h0
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4] at havg
  exact h3.trans havg

end Erdos725Proof.Spectral
