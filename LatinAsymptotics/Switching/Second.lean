import LatinAsymptotics.Switching.TauApprox
import LatinAsymptotics.Switching.LinkOccLevel
import LatinAsymptotics.Switching.LinkSym
import LatinAsymptotics.Switching.LinkSym2
import LatinAsymptotics.Switching.LinkCol
import LatinAsymptotics.Switching.SymLevel2

/-!
# The integer identities of the second-order analysis, for the last three columns and symbols
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- Two events that correspond under a symmetry have the same count. -/
theorem cnt_perm {J : ℕ} {π π' : Equiv.Perm (Fin n)} (hc : Compat J π π')
    (P Q : PRect m n → Prop) (h : ∀ R, IsLatin R → (P (act π π' R) ↔ Q R)) :
    cnt J P = cnt J Q := by
  rw [← cnt_act hc P]
  exact cnt_congr fun R hR ↦ h R (mem_Om.mp hR).1

theorem swap_apply_ge {J : ℕ} {x x' a : Fin n} (hx : x.val < J) (hx' : x'.val < J)
    (ha : J ≤ a.val) : Equiv.swap x x' a = a :=
  Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega) (by rintro rfl; omega)

theorem compat_swap {J : ℕ} {x x' : Fin n} (hx : x.val < J) (hx' : x'.val < J) :
    Compat J (Equiv.swap x x') (Equiv.swap x x') := fun i hi ↦ by
  refine ⟨?_, rfl⟩
  by_cases h1 : i = x
  · rw [h1, Equiv.swap_apply_left]; exact hx'
  by_cases h2 : i = x'
  · rw [h2, Equiv.swap_apply_right]; exact hx
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi

/-- Exchanging two matched indices in an occupation event next to a link of free indices. -/
theorem cnt_link_occ_swap {J : ℕ} {x x' : Fin n} (hx : x.val < J) (hx' : x'.val < J)
    {c c' s h : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) (hs : J ≤ s.val) (hh : J ≤ h.val)
    (v g : Fin n) :
    cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ (Equiv.swap x x' v) (Equiv.swap x x' g) R)
      = cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v g R) := by
  refine cnt_perm (compat_swap hx hx') _ _ fun R hR ↦ ?_
  have l := link_act (π := Equiv.swap x x') (π' := Equiv.swap x x') hR (c := c) (c' := c')
    (s := s) (g := h)
  rw [swap_apply_ge hx hx' hc, swap_apply_ge hx hx' hc', swap_apply_ge hx hx' hs,
    swap_apply_ge hx hx' hh] at l
  rw [l, occ_act']

section
variable (m n) (hn : 3 ≤ n)

local notation "tA" => top (two_le hn)
local notation "tB" => top' (two_le hn)
local notation "tC" => top'' hn

/-- The link count for the last two columns and symbols. -/
noncomputable def cT (J : ℕ) : ℕ := cnt (m := m) J (fun R ↦ Link R tA tB tA tB)

/-- The end symbol of the link also lies in a third column. -/
noncomputable def cU (J : ℕ) : ℕ := cnt (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Occ tC tB R)

/-- A third symbol lies in a third column. -/
noncomputable def cW (J : ℕ) : ℕ := cnt (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Occ tC tC R)

/-- A third symbol lies in the first column of the link. -/
noncomputable def cV (J : ℕ) : ℕ := cnt (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Occ tA tC R)

/-- A third symbol lies in the second column of the link. -/
noncomputable def cV' (J : ℕ) : ℕ := cnt (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Occ tB tC R)

/-- The two bad events of the symbol switch in a third column. -/
noncomputable def cB1 (J : ℕ) : ℕ := cnt (m := m) J (SwBad tA tB tA tB tC tB tC)

noncomputable def cB2 (J : ℕ) : ℕ := cnt (m := m) J (SwBad tA tB tA tB tB tC tC)

/-- The two touching events. -/
noncomputable def cZ1 (J : ℕ) : ℕ := cnt (m := m) J (TouchEv hn tC tB tC)

noncomputable def cZ2 (J : ℕ) : ℕ := cnt (m := m) J (TouchEv hn tB tC tC)

end

section
variable (hn : 3 ≤ n)

local notation "tA" => top (two_le hn)
local notation "tB" => top' (two_le hn)
local notation "tC" => top'' hn

theorem cU_le (J : ℕ) : cU m n hn J ≤ cT m n hn J := cnt_le fun _ _ h ↦ h.1

theorem cW_sub {J : ℕ} (hJ : J ≤ n - 3) :
    cW m n hn J + cB2 m n hn J = cU m n hn J + cB1 m n hn J :=
  cnt_link_occ_sub (by simp; omega) (by simp; omega)

theorem cB1_le {J : ℕ} (hJ : J ≤ n - 3) : cB1 m n hn J ≤ cZ1 m n hn J :=
  cnt_swBad_le (by simp; omega) (by simp; omega)

theorem cB2_le {J : ℕ} (hJ : J ≤ n - 3) : cB2 m n hn J ≤ cZ2 m n hn J :=
  cnt_swBad_le (by simp; omega) (by simp; omega)

/-- **Lemma 7** at level `K + 1`. -/
theorem cU_level {K : ℕ} (hK : K + 4 ≤ n) :
    ∃ X : ℕ, (K + 1) * (cU m n hn (K + 1) + X) + (n - K - 3) * cU m n hn (K + 1)
        + cT m n hn (K + 1) = m * cT m n hn (K + 1) ∧
      (n - K - 2) * X ≤ cT m n hn K := by
  have hKn : K < n := by omega
  have t1 : tA ≠ tB := top_ne_top' _
  have hA : K + 1 ≤ (tA).val := by simp; omega
  have hB : K + 1 ≤ (tB).val := by simp; omega
  have hC : K + 1 ≤ (tC).val := by simp; omega
  obtain ⟨l1, l2⟩ := cnt_link_occ_level_end (m := m) K hKn (c := tA) (c' := tB) (f := tC)
    (s := tA) (h := tB) hA hB hC (top''_ne_top hn) (top''_ne_top' hn) hA hB
  refine ⟨_, ?_, l2⟩
  have key := sum_cnt_link_col (m := m) (K + 1) (c := tA) (c' := tB) (v := tC) (s := tA)
    (h := tB) (g := tB) hA hB hC t1 (top''_ne_top hn) (top''_ne_top' hn)
    (cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ ⟨K, hKn⟩ tB R))
    (fun x hx ↦ by
      have := cnt_link_occ_swap (m := m) (J := K + 1) (x := ⟨K, hKn⟩) (x' := x)
        (Nat.lt_succ_self K) hx hA hB hA hB ⟨K, hKn⟩ tB
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self K) hx hB] at this)
  have z : cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tA tB R) = 0 := by
    classical
    rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
    exact fun R hR h ↦ Link.not_occ_right (mem_Om.mp hR).1 h.1 h.2
  have o : cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tB tB R)
      = cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB) :=
    cnt_congr fun R _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.occ_right⟩⟩
  rw [z, o, l1, add_zero] at key
  have e : n - (K + 1) - 2 = n - K - 3 := by omega
  rw [e] at key
  exact key

/-- **Lemma 8** at level `K + 1`, for the first column of the link. -/
theorem cV_level {K : ℕ} (hK : K + 4 ≤ n) :
    ∃ VM : ℕ, (K + 1) * VM + (n - K - 3) * cV m n hn (K + 1)
        + cT m n hn (K + 1) = m * cT m n hn (K + 1) ∧
      (n - K - 2) * VM ≤ (n - K - 2) * cV m n hn (K + 1) + 2 * cT m n hn K ∧
      (n - K - 2) * cV m n hn (K + 1) ≤ (n - K - 2) * VM + 2 * cT m n hn K := by
  have hKn : K < n := by omega
  have t1 : tA ≠ tB := top_ne_top' _
  have hA : K + 1 ≤ (tA).val := by simp; omega
  have hB : K + 1 ≤ (tB).val := by simp; omega
  have hC : K + 1 ≤ (tC).val := by simp; omega
  obtain ⟨l1, l2⟩ := cnt_link_sym_level (m := m) K hKn (c := tA) (c' := tB) (s := tA)
    (h := tB) (g := tC) hA hB hA hB hC (top''_ne_top hn) (top''_ne_top' hn)
  refine ⟨_, ?_, l1, l2⟩
  have key := sum_cnt_link_sym (m := m) (K + 1) (c := tA) (c' := tB) (s := tA)
    (h := tB) (g := tC) hA hB hC t1 (top''_ne_top hn) (top''_ne_top' hn)
    (cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tA ⟨K, hKn⟩ R))
    (fun y hy ↦ by
      have := cnt_link_occ_swap (m := m) (J := K + 1) (x := ⟨K, hKn⟩) (x' := y)
        (Nat.lt_succ_self K) hy hA hB hA hB tA ⟨K, hKn⟩
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self K) hy hA] at this)
  have e : n - (K + 1) - 2 = n - K - 3 := by omega
  rw [e] at key
  exact key

/-- **Lemma 8** at level `K + 1`, for the second column of the link. -/
theorem cV'_level {K : ℕ} (hK : K + 4 ≤ n) :
    ∃ VM : ℕ, (K + 1) * VM + (n - K - 3) * cV' m n hn (K + 1)
        + cT m n hn (K + 1) = m * cT m n hn (K + 1) ∧
      (n - K - 2) * VM ≤ (n - K - 2) * cV' m n hn (K + 1) + 2 * cT m n hn K ∧
      (n - K - 2) * cV' m n hn (K + 1) ≤ (n - K - 2) * VM + 2 * cT m n hn K := by
  have hKn : K < n := by omega
  have t1 : tA ≠ tB := top_ne_top' _
  have hA : K + 1 ≤ (tA).val := by simp; omega
  have hB : K + 1 ≤ (tB).val := by simp; omega
  have hC : K + 1 ≤ (tC).val := by simp; omega
  obtain ⟨l1, l2⟩ := cnt_link_sym_level' (m := m) K hKn (c := tA) (c' := tB) (s := tA)
    (h := tB) (g := tC) hA hB hA hB hC (top''_ne_top hn) (top''_ne_top' hn)
  refine ⟨_, ?_, l1, l2⟩
  have key := sum_cnt_link_sym' (m := m) (K + 1) (c := tA) (c' := tB) (s := tA)
    (h := tB) (g := tC) hA hB hC t1 (top''_ne_top hn) (top''_ne_top' hn)
    (cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tB ⟨K, hKn⟩ R))
    (fun y hy ↦ by
      have := cnt_link_occ_swap (m := m) (J := K + 1) (x := ⟨K, hKn⟩) (x' := y)
        (Nat.lt_succ_self K) hy hA hB hA hB tB ⟨K, hKn⟩
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self K) hy hB] at this)
  have e : n - (K + 1) - 2 = n - K - 3 := by omega
  rw [e] at key
  exact key

/-- **Lemma 9** at level `K + 1`: the sum rule and the matched/free comparison of the bad
events. -/
theorem cD_level {K : ℕ} (hK : K + 4 ≤ n) :
    ∃ PM QM b1 b2 a1 a2 : ℕ,
      (K + 1) * PM + (n - K - 3) * cW m n hn (K + 1) + cV m n hn (K + 1) + cV' m n hn (K + 1)
        = (K + 1) * QM + (n - K - 3) * cU m n hn (K + 1) + cT m n hn (K + 1) ∧
      PM + b2 = QM + b1 ∧ n - K - 3 ≤ a1 ∧ n - K - 3 ≤ a2 ∧
      a1 * b1 ≤ a1 * cB1 m n hn (K + 1) + 2 * cZ1 m n hn K ∧
      a1 * cB1 m n hn (K + 1) ≤ a1 * b1 + 2 * cZ1 m n hn K ∧
      a2 * b2 ≤ a2 * cB2 m n hn (K + 1) + 2 * cZ2 m n hn K ∧
      a2 * cB2 m n hn (K + 1) ≤ a2 * b2 + 2 * cZ2 m n hn K := by
  have hKn : K < n := by omega
  have t1 : tA ≠ tB := top_ne_top' _
  have hA : K + 1 ≤ (tA).val := by simp; omega
  have hB : K + 1 ≤ (tB).val := by simp; omega
  have hC : K + 1 ≤ (tC).val := by simp; omega
  have hA0 : K ≤ (tA).val := by omega
  have hB0 : K ≤ (tB).val := by omega
  have hC0 : K ≤ (tC).val := by omega
  have xA : (⟨K, hKn⟩ : Fin n) ≠ tA := by rintro e; rw [← e] at hA; simp at hA
  have xB : (⟨K, hKn⟩ : Fin n) ≠ tB := by rintro e; rw [← e] at hB; simp at hB
  have key := sum_cnt_link_diff (m := m) (K + 1) (c := tA) (c' := tB) (v := tC) (s := tA)
    (h := tB) (h'' := tC) hA hB hC t1 (top''_ne_top hn) (top''_ne_top' hn)
    (cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ ⟨K, hKn⟩ tC R))
    (cnt (m := m) (K + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ ⟨K, hKn⟩ tB R))
    (fun x hx ↦ by
      have := cnt_link_occ_swap (m := m) (J := K + 1) (x := ⟨K, hKn⟩) (x' := x)
        (Nat.lt_succ_self K) hx hA hB hA hB ⟨K, hKn⟩ tC
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self K) hx hC] at this)
    (fun x hx ↦ by
      have := cnt_link_occ_swap (m := m) (J := K + 1) (x := ⟨K, hKn⟩) (x' := x)
        (Nat.lt_succ_self K) hx hA hB hA hB ⟨K, hKn⟩ tB
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self K) hx hB] at this)
  have e : n - (K + 1) - 2 = n - K - 3 := by omega
  rw [e] at key
  have sub := cnt_link_occ_sub (m := m) (J := K + 1) (c := tA) (c' := tB) (s := tA) (h := tB)
    (a := tC) (b := tB) (v := ⟨K, hKn⟩) hC hB
  obtain ⟨p1, p2⟩ := cnt_swBad_level (m := m) K hKn (c := tA) (c' := tB) (f := tC) (s := tA)
    (h := tB) (a := tC) (b := tB) hA hB hC (top''_ne_top hn) (top''_ne_top' hn) hA hB hC hB
  obtain ⟨q1, q2⟩ := cnt_swBad_level (m := m) K hKn (c := tA) (c' := tB) (f := tC) (s := tA)
    (h := tB) (a := tB) (b := tC) hA hB hC (top''_ne_top hn) (top''_ne_top' hn) hA hB hB hC
  have c1 := card_four_le hn (h := tC) (h' := tB) (Or.inr rfl) (Or.inl rfl)
  have c2 := card_four_le hn (h := tB) (h' := tC) (Or.inl rfl) (Or.inr rfl)
  have cn := cnt_touch_canon (m := m) hn (J := K) (by omega) (c := tA) (c' := tB)
    (v := ⟨K, hKn⟩) (s := tA) (g := tB) (k := tC) hA0 hB0 le_rfl hA0 hB0 hC0 t1 xA.symm xB.symm
    t1 (top''_ne_top hn).symm (top''_ne_top' hn).symm
  have z1 : cnt (m := m) K (SwBad tA tB tA tB tC tB ⟨K, hKn⟩) ≤ cZ1 m n hn K :=
    (cnt_swBad_le hC0 hB0).trans cn.2.le
  have z2 : cnt (m := m) K (SwBad tA tB tA tB tB tC ⟨K, hKn⟩) ≤ cZ2 m n hn K :=
    (cnt_swBad_le hB0 hC0).trans cn.1.le
  exact ⟨_, _, _, _, _, _, key, sub, by omega, by omega,
    p1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 z1) _),
    p2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 z1) _),
    q1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 z2) _),
    q2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 z2) _)⟩

/-- Canonical form of the count of a link together with an occupation of a third column. -/
theorem cnt_link_occ_canon {J : ℕ} (hJ : J ≤ n - 3) {c c' v s g k : Fin n}
    (hc : J ≤ c.val) (hc' : J ≤ c'.val) (hv : J ≤ v.val) (hs : J ≤ s.val) (hg : J ≤ g.val)
    (hk : J ≤ k.val) (c1 : c ≠ c') (c2 : c ≠ v) (c3 : c' ≠ v) (s1 : s ≠ g) (s2 : s ≠ k)
    (s3 : g ≠ k) :
    cnt (m := m) J (fun R ↦ Link R c c' s g ∧ Occ v g R) = cU m n hn J ∧
    cnt (m := m) J (fun R ↦ Link R c c' s g ∧ Occ v k R) = cW m n hn J := by
  have t1 : tA ≠ tB := top_ne_top' _
  have t2 : tA ≠ tC := (top''_ne_top hn).symm
  have t3 : tB ≠ tC := (top''_ne_top' hn).symm
  obtain ⟨π, p0, p1, p2, p3⟩ := exists_perm_three (J := J) hc hc' hv
    (b := tA) (b' := tB) (b'' := tC)
    (by simp; omega) (by simp; omega) (by simp; omega) c1 c2 c3 t1 t2 t3
  obtain ⟨π', q0, q1, q2, q3⟩ := exists_perm_three (J := J) hs hg hk
    (b := tA) (b' := tB) (b'' := tC)
    (by simp; omega) (by simp; omega) (by simp; omega) s1 s2 s3 t1 t2 t3
  have hcomp : Compat J π π' := compat_of_fix p0 q0
  constructor
  · refine (cnt_perm hcomp _ _ fun R hR ↦ ?_).symm
    have l := link_act (π := π) (π' := π') hR (c := c) (c' := c') (s := s) (g := g)
    have o := occ_act' π π' R v g
    simp only [p1, p2, p3, q1, q2] at l o
    rw [l, o]
  · refine (cnt_perm hcomp _ _ fun R hR ↦ ?_).symm
    have l := link_act (π := π) (π' := π') hR (c := c) (c' := c') (s := s) (g := g)
    have o := occ_act' π π' R v k
    simp only [p1, p2, p3, q1, q2, q3] at l o
    rw [l, o]

/-- **The exact identity** for the link count at level `J + 1` in terms of the counts at level
`J`. -/
theorem tau_ident {J : ℕ} (hJ : J ≤ n - 3) :
    (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (cT m n hn (J + 1) : ℝ)
        - (m : ℝ) * ((n : ℝ) - m) * ((Om m n (J + 1)).card : ℝ)
      = ((J : ℝ) + 1) * (-(((n : ℝ) - m) * (cT m n hn J : ℝ)) + (n : ℝ) * (cU m n hn J : ℝ)
          - (n : ℝ) * ((n : ℝ) - 1) * ((cW m n hn J : ℝ) - (cU m n hn J : ℝ))) := by
  have hJn : J < n := by omega
  have h2n : 2 ≤ n := two_le hn
  have t1 : tA ≠ tB := top_ne_top' _
  have hc : J + 1 ≤ (tA).val := by simp; omega
  have hc' : J + 1 ≤ (tB).val := by simp; omega
  have hc0 : J ≤ (tA).val := by omega
  have hc0' : J ≤ (tB).val := by omega
  have hy1 : (⟨J, hJn⟩ : Fin n) ≠ tA := by
    intro e; have := congrArg Fin.val e; simp only [top_val] at this; omega
  have hy2 : (⟨J, hJn⟩ : Fin n) ≠ tB := by
    intro e; have := congrArg Fin.val e; simp only [top'_val] at this; omega
  have f1 := cnt_occ_recursion (m := m) J (by omega) (f := tA) (s := tA) hc hc
  have e1 : cnt (m := m) J (fun R ↦ Link R tA ⟨J, by omega⟩ ⟨J, by omega⟩ tA)
      = cnt (m := m) J (fun R ↦ Link R tA tB tA tB) :=
    cnt_link_free (by omega) le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
      (by omega) hy1.symm hy1 t1 t1
  rw [e1] at f1
  have f2 := cnt_link_sum_eq (m := m) J hJn hc hc' hc hc' t1 t1
  have f2' := cnt_split (m := m) (J + 1) (Occ tA tA) (Occ tB tA)
  have f3 := cnt_overlap_sum_eq (m := m) J hJn hc hc' hc t1
  have f4 := cnt_overlap_matched_eq (m := m) J hJn hc hc' hc t1
  have f5 := cnt_link_matched_eq (m := m) J hJn (c := tA) (c' := tB) hc hc' t1
  -- canonical forms
  have u1 : cnt (m := m) J (fun R ↦ Occ tA tA R ∧ Link R tB ⟨J, hJn⟩ ⟨J, hJn⟩ tA)
      = cU m n hn J := by
    rw [← (cnt_link_occ_canon (m := m) hn hJ (c := tB) (c' := ⟨J, hJn⟩) (v := tA)
      (s := ⟨J, hJn⟩) (g := tA) (k := tB) hc0' le_rfl hc0 le_rfl hc0 hc0' hy2.symm t1.symm hy1
      hy1 hy2 t1).1]
    exact cnt_congr fun R _ ↦ and_comm
  have u2 := (cnt_link_occ_canon (m := m) hn hJ (c := tA) (c' := tB) (v := ⟨J, hJn⟩)
    (s := tA) (g := ⟨J, hJn⟩) (k := tB) hc0 hc0' le_rfl hc0 le_rfl hc0' t1 hy1.symm hy2.symm
    hy1.symm t1 hy2)
  rw [u1] at f4
  rw [u2.1, u2.2] at f5
  have c2 : ((n - J - 2 : ℕ) : ℝ) = (n : ℝ) - J - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have c3 : ((n - (J + 1) : ℕ) : ℝ) = (n : ℝ) - J - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have g1 : (n : ℝ) * (cnt (m := m) (J + 1) (Occ tA tA) : ℝ)
      + ((J : ℝ) + 1) * (cT m n hn J : ℝ) = (m : ℝ) * ((Om m n (J + 1)).card : ℝ) := by
    unfold cT; exact_mod_cast f1
  have g2 : ((J : ℝ) + 1) * (cnt (m := m) (J + 1)
        (fun R ↦ Link R tA tB tA ⟨J, hJn⟩) : ℝ)
      + ((n : ℝ) - J - 2) * (cT m n hn (J + 1) : ℝ)
      = (cnt (m := m) (J + 1) (Occ tA tA) : ℝ)
        - (cnt (m := m) (J + 1) (fun R ↦ Occ tA tA R ∧ Occ tB tA R) : ℝ) := by
    rw [eq_sub_iff_add_eq, ← c2]
    have h : (J + 1) * cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA ⟨J, hJn⟩)
        + (n - J - 2) * cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB)
        + cnt (m := m) (J + 1) (fun R ↦ Occ tA tA R ∧ Occ tB tA R)
        = cnt (m := m) (J + 1) (Occ tA tA) := by
      rw [f2', ← f2]; ring
    unfold cT; exact_mod_cast h
  have g3 : ((J : ℝ) + 1) * (cnt (m := m) (J + 1)
        (fun R ↦ Occ tA tA R ∧ Occ ⟨J, hJn⟩ tA R) : ℝ)
      + ((n : ℝ) - J - 1) * (cnt (m := m) (J + 1) (fun R ↦ Occ tA tA R ∧ Occ tB tA R) : ℝ)
      + (cnt (m := m) (J + 1) (Occ tA tA) : ℝ)
      = (m : ℝ) * (cnt (m := m) (J + 1) (Occ tA tA) : ℝ)
        + (cnt (m := m) (J + 1) (fun R ↦ Occ tA tA R ∧ Occ tB tA R) : ℝ) := by
    rw [← c3]; exact_mod_cast f3
  have g4 : (cnt (m := m) (J + 1) (fun R ↦ Occ tA tA R ∧ Occ ⟨J, hJn⟩ tA R) : ℝ)
      = (cnt (m := m) (J + 1) (fun R ↦ Occ tA tA R ∧ Occ tB tA R) : ℝ)
        + (cU m n hn J : ℝ) := by
    exact_mod_cast f4
  have g5 : (cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA ⟨J, hJn⟩) : ℝ) + (cU m n hn J : ℝ)
      = (cT m n hn (J + 1) : ℝ) + (cW m n hn J : ℝ) := by
    unfold cT; exact_mod_cast f5
  rw [g4] at g3
  linear_combination ((n : ℝ) * ((n : ℝ) - 1)) * g2 - (n : ℝ) * g3 + ((n : ℝ) - m) * g1
    - ((n : ℝ) * ((n : ℝ) - 1) * ((J : ℝ) + 1)) * g5

end

end LatinAsymptotics.Switching
