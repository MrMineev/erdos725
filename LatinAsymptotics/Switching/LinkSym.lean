import LatinAsymptotics.Switching.LinkOccLevel

/-!
# A link with a third symbol in its first column

On the event `Link R c c' s h` the column `c` contains `s`, does not contain `h`, and contains
`m - 1` other symbols. This gives a sum rule for the counts of `Link R c c' s h ∧ Occ c g R`
over the third symbol `g`, and a comparison of the matched symbol `g = J` with a free symbol at
level `J + 1`, by a switch of the two symbols.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

theorem Link.not_occ_right {R : PRect m n} (hR : IsLatin R) {c c' s g : Fin n}
    (h : Link R c c' s g) : ¬ Occ c g R := by
  obtain ⟨r0, -, h0, rfl⟩ := h
  exact isEnd_endRow hR h0

open scoped Classical in
/-- A column of a Latin rectangle contains exactly `m` symbols. -/
theorem card_filter_occ_col {R : PRect m n} (hR : IsLatin R) (c : Fin n) :
    (univ.filter fun g ↦ Occ c g R).card = m := by
  have : (univ.filter fun g ↦ Occ c g R) = univ.image fun r ↦ R r c := by
    ext g
    rw [mem_filter, mem_image]
    simp [Occ]
  rw [this, card_image_of_injective _ (hR c), card_univ, Fintype.card_fin]

/-- The count is the same for all free third symbols. -/
theorem cnt_link_sym_free {J : ℕ} {c c' s h g g' : Fin n} (hg : J ≤ g.val) (hg' : J ≤ g'.val)
    (hgs : g ≠ s) (hgh : g ≠ h) (hgs' : g' ≠ s) (hgh' : g' ≠ h) :
    cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c g R)
      = cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c g' R) := by
  rw [← cnt_act (compat_of_fix (fun _ _ ↦ rfl) (swap_fix hg hg')) (π := 1)
    (fun R ↦ Link R c c' s h ∧ Occ c g' R)]
  refine cnt_congr fun R hR ↦ ?_
  have l := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap g g') c c' s h
  rw [Equiv.swap_apply_of_ne_of_ne hgs.symm hgs'.symm,
    Equiv.swap_apply_of_ne_of_ne hgh.symm hgh'.symm] at l
  rw [l, occ_act, Equiv.swap_inv, Equiv.swap_apply_right]
  simp

/-- The sum rule. Here `VM` is the common count for a matched third symbol. -/
theorem sum_cnt_link_sym (J : ℕ) {c c' s h g : Fin n} (hs : J ≤ s.val) (hh : J ≤ h.val)
    (hg : J ≤ g.val) (hsh : s ≠ h) (hgs : g ≠ s) (hgh : g ≠ h) (VM : ℕ)
    (hVM : ∀ y : Fin n, y.val < J →
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c y R) = VM) :
    J * VM + (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c g R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h)
      = m * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  classical
  have hsum : ∑ y, cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c y R)
      = m * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
    simp_rw [cnt_eq, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun R hR ↦ ?_
    by_cases hl : Link R c c' s h
    · simp only [hl, true_and, if_true, mul_one]
      rw [← card_filter]
      exact card_filter_occ_col (mem_Om.mp hR).1 c
    · simp [hl]
  set T := cnt (m := m) J (fun R ↦ Link R c c' s h) with hT
  set V := cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c g R) with hV
  have hterm : ∀ y ∈ (univ : Finset (Fin n)),
      cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c y R)
        + ((if y = s then V else 0) + (if y = h then V else 0))
      = (if y.val < J then VM else V) + (if y = s then T else 0) := by
    intro y _
    by_cases h1 : y = s
    · subst h1
      have e : cnt (m := m) J (fun R ↦ Link R c c' y h ∧ Occ c y R) = T :=
        cnt_congr fun R _ ↦ ⟨fun a ↦ a.1, fun a ↦ ⟨a, a.occ_left⟩⟩
      rw [e, if_pos rfl, if_neg hsh, if_neg (by omega), if_pos rfl]; omega
    · by_cases h2 : y = h
      · subst h2
        have e : cnt (m := m) J (fun R ↦ Link R c c' s y ∧ Occ c y R) = 0 := by
          rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
          exact fun R hR a ↦ a.1.not_occ_right (mem_Om.mp hR).1 a.2
        rw [e, if_neg h1, if_pos rfl, if_neg (by omega), if_neg h1]; omega
      · rw [if_neg h1, if_neg h2, if_neg h1]
        by_cases h3 : y.val < J
        · rw [if_pos h3, hVM y h3]
        · rw [if_neg h3, cnt_link_sym_free (by omega) hg h1 h2 hgs hgh]
  have h1 := sum_congr rfl hterm
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true] at h1
  rw [hsum, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  have hlt : (univ.filter fun g : Fin n ↦ g.val < J).card = J := by
    rw [Fin.card_filter_val_lt]
    have := s.isLt
    omega
  have hge : (univ.filter fun g : Fin n ↦ ¬ g.val < J).card = n - J := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun g : Fin n ↦ g.val < J)
    rw [hlt, card_univ, Fintype.card_fin] at this
    omega
  rw [hlt, hge] at h1
  have hn : J + 2 ≤ n := by
    have h1 := s.isLt
    have h2 := h.isLt
    have : s.val ≠ h.val := fun e ↦ hsh (Fin.ext e)
    omega
  have e : (n - J) * V = (n - J - 2) * V + 2 * V := by
    rw [← add_mul]; congr 1; omega
  rw [e] at h1
  omega

/-- A switch of two symbols along the chain of a column `x` preserves a link of two other
columns and the content of its first column, unless the chain touches these columns. -/
theorem link_occ_symSwap {J : ℕ} {R : PRect m n} (hR : R ∈ Om m n J) {a b x c c' s h y : Fin n}
    (ha : J ≤ a.val) (hb : J ≤ b.val) (h1 : Occ x a R) (h2 : ¬ Occ x b R)
    (hno : ¬ TouchPair a b c c' x R) (hZ : Link R c c' s h ∧ Occ c y R) :
    Link (symSwap a b x R) c c' s h ∧ Occ c y (symSwap a b x R) := by
  have hL := (mem_Om.mp hR).1
  have hc : ¬ Touch R a b x c := fun e ↦ hno (Or.inl e)
  have hc' : ¬ Touch R a b x c' := fun e ↦ hno (Or.inr e)
  refine ⟨(link_symSwap hR ha hb h1 h2 hc hc' s h).mpr hZ.1, ?_⟩
  obtain ⟨r0, h0⟩ := id h1
  have hst : IsStart (inv R) a b r0 := by
    apply isStart_of_not_occ
    rw [inv_apply_eq.mpr h0, occ_inv]
    exact h2
  obtain ⟨r, hr⟩ := hZ.2
  refine ⟨r, ?_⟩
  rw [symSwap_apply hL h0 r fun hr' ↦ ⟨fun e ↦ hc ⟨r0, h0, hst, r, hr', Or.inl e⟩,
    fun e ↦ hc ⟨r0, h0, hst, r, hr', Or.inr e⟩⟩]
  exact hr

/-- **Matched versus free third symbol.** -/
theorem cnt_link_sym_level (J : ℕ) (hJ : J < n) {c c' s h g : Fin n} (hc : J + 1 ≤ c.val)
    (hc' : J + 1 ≤ c'.val) (hs : J + 1 ≤ s.val) (hh : J + 1 ≤ h.val) (hg : J + 1 ≤ g.val)
    (hgs : g ≠ s) (hgh : g ≠ h) :
    (n - J - 2) * cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c ⟨J, hJ⟩ R)
        ≤ (n - J - 2) * cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c g R)
          + 2 * cnt (m := m) J (fun R ↦ Link R c c' s h) ∧
    (n - J - 2) * cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c g R)
        ≤ (n - J - 2) * cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c ⟨J, hJ⟩ R)
          + 2 * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  set y : Fin n := ⟨J, hJ⟩ with hy
  have hyv : y.val = J := rfl
  have hys : y ≠ s := by rintro rfl; omega
  have hyh : y ≠ h := by rintro rfl; omega
  have hyc : y ≠ c := by rintro rfl; omega
  have hyc' : y ≠ c' := by rintro rfl; omega
  have hcomp : Compat J (1 : Equiv.Perm (Fin n)) (Equiv.swap y g) :=
    compat_of_fix (fun _ _ ↦ rfl) (swap_fix (Nat.le_refl J) (by omega))
  have hl : ∀ R ∈ Om m n J, (Link (act 1 (Equiv.swap y g) R) c c' s h ↔ Link R c c' s h) := by
    intro R hR
    have l := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap y g) c c' s h
    rwa [Equiv.swap_apply_of_ne_of_ne hys.symm hgs.symm,
      Equiv.swap_apply_of_ne_of_ne hyh.symm hgh.symm] at l
  have h1 := cnt_succ (m := m) J hJ (fun R ↦ Link R c c' s h ∧ Occ c y R)
  have h2 := cnt_succ (m := m) J hJ (fun R ↦ Link R c c' s h ∧ Occ c g R)
  have h3 : cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c g R)
      = cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ c y R) := by
    rw [← cnt_act hcomp (fun R ↦ Link R c c' s h ∧ Occ c g R)]
    refine cnt_congr fun R hR ↦ ?_
    rw [hl R hR, occ_act]
    simp
  have h4 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c g R) ∧ Occ y y R)
      = cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c y R) ∧ Occ y g R) := by
    rw [← cnt_act hcomp (fun R ↦ (Link R c c' s h ∧ Occ c g R) ∧ Occ y y R)]
    refine cnt_congr fun R hR ↦ ?_
    rw [hl R hR, occ_act, occ_act]
    simp
  have h5 := cnt_occ_symSwitch_le (m := m) (J := J) (h := y) (h' := g) (Nat.le_refl J)
    (by omega) y (fun R ↦ Link R c c' s h ∧ Occ c y R)
  have h6 := cnt_occ_symSwitch_le (m := m) (J := J) (h := g) (h' := y) (by omega)
    (Nat.le_refl J) y (fun R ↦ Link R c c' s h ∧ Occ c y R)
  have h7 : cnt (m := m) J (fun R ↦ ((Link R c c' s h ∧ Occ c y R) ∧ Occ y y R ∧ ¬ Occ y g R) ∧
        ¬ (Link (symSwap y g y R) c c' s h ∧ Occ c y (symSwap y g y R)))
      ≤ cnt (m := m) J (fun R ↦ Link R c c' s h ∧ TouchPair y g c c' y R) := by
    refine cnt_le fun R hR ↦ ?_
    rintro ⟨⟨hZ, o1, o2⟩, hn⟩
    refine ⟨hZ.1, ?_⟩
    by_contra hT
    exact hn (link_occ_symSwap hR (Nat.le_refl J) (by omega) o1 o2 hT hZ)
  have h8 : cnt (m := m) J (fun R ↦ ((Link R c c' s h ∧ Occ c y R) ∧ Occ y g R ∧ ¬ Occ y y R) ∧
        ¬ (Link (symSwap g y y R) c c' s h ∧ Occ c y (symSwap g y y R)))
      ≤ cnt (m := m) J (fun R ↦ Link R c c' s h ∧ TouchPair g y c c' y R) := by
    refine cnt_le fun R hR ↦ ?_
    rintro ⟨⟨hZ, o1, o2⟩, hn⟩
    refine ⟨hZ.1, ?_⟩
    by_contra hT
    exact hn (link_occ_symSwap hR (by omega) (Nat.le_refl J) o1 o2 hT hZ)
  have h9 := cnt_link_touch_le (m := m) (J := J) (c := c) (c' := c') (v := y) (Nat.le_refl J)
    hyc hyc' s h y g
  have h10 := cnt_link_touch_le (m := m) (J := J) (c := c) (c' := c') (v := y) (Nat.le_refl J)
    hyc hyc' s h g y
  beta_reduce at h1 h2 h5 h6
  rw [← hy] at h1 h2
  have hA : cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c y R)
      ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c g R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ TouchPair g y c c' y R) := by omega
  have hB : cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c g R)
      ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c y R)
        + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ TouchPair y g c c' y R) := by omega
  have hA' := Nat.mul_le_mul_left (n - J - 2) hA
  have hB' := Nat.mul_le_mul_left (n - J - 2) hB
  rw [mul_add] at hA' hB'
  exact ⟨hA'.trans (Nat.add_le_add_left h10 _), hB'.trans (Nat.add_le_add_left h9 _)⟩

end LatinAsymptotics.Switching
