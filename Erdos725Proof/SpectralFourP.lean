import Erdos725Proof.SpectralMu

/-!
# Section 8: the three exchangeability bounds behind Corollary `cor:four`

From Lemma `lem:Xp` (`Spectral.xp_of_mu`) and the bounds under `μ_K` of `SpectralMu.lean`: at
level `J`, for the matched vertex `x` (`x.val = J`) and the three top labels `tA`, `tB`, `tC`,

* `Spectral.p_link`: `P_J(Link ∩ Link tC x x tB) ≤ 1.6 P_J(Link) / (n - 3) + e^{-n}`;
* `Spectral.p_touch`: `P_J(Link ∩ {x touches tA, tB}) ≤ 12.8 P_J(Link) / (n - 3) + e^{-n}`;
* `Spectral.p_inv_touch`: `P_J(Z ∩ B₉) ≤ 12.8 P_J(Z) / (n - 3) + e^{-n}` for the bad event
  `Z = SwBad` of the symbol switch in the column `x`.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

variable {m n : ℕ}

/-- The conclusion of Lemma `lem:Xp` (`Spectral.xp_of_mu`) at a level `J`. -/
def XpAt (m n J : ℕ) : Prop :=
  ∀ CP SP CZ SZ : Finset (Fin n), CP.card ≤ 4 → SP.card ≤ 4 → CP.card ≤ n - J →
    SP.card ≤ n - J → (∀ c ∈ CP, J ≤ c.val) → (∀ s ∈ SP, J ≤ s.val) →
    CZ.card ≤ 4 → SZ.card ≤ 4 → CZ.card ≤ n - J →
    SZ.card ≤ n - J → (∀ c ∈ CZ, J ≤ c.val) → (∀ s ∈ SZ, J ≤ s.val) →
    ∀ P Z : PRect m n → Prop, InLabels CP SP P → InLabels CZ SZ Z →
    ∀ c : ℝ, 0 ≤ c → c ≤ 4 → ((n : ℝ) - 3) * Wt J P ≤ c * Wt J Z →
      Setting.prob J P ≤ 3.2 * c * Setting.prob J Z / ((n : ℝ) - 3) + Real.exp (-(n : ℝ))

theorem xpAt : ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ m : ℕ, 1 ≤ m → m < n →
    (n : ℝ) ^ (11 / 20 : ℝ) ≤ ((n - m : ℕ) : ℝ) → ∀ J : ℕ, J ≤ n - 1 → XpAt m n J :=
  xp_of_mu

theorem prob_mono (J : ℕ) {P Q : PRect m n → Prop} (h : ∀ R ∈ Om m n J, P R → Q R) :
    Setting.prob J P ≤ Setting.prob J Q :=
  div_le_div_of_nonneg_right (by exact_mod_cast cnt_le h) (Nat.cast_nonneg _)

section
variable (hn : 3 ≤ n) {J : ℕ} (hJ : J + 4 ≤ n)

local notation "tA" => top (two_le hn)
local notation "tB" => top' (two_le hn)
local notation "tC" => top'' hn

include hJ

theorem free4 (a b c d : Fin n) (ha : J ≤ a.val) (hb : J ≤ b.val) (hc : J ≤ c.val)
    (hd : J ≤ d.val) : ({a, b, c, d} : Finset (Fin n)).card ≤ 4 ∧
      ({a, b, c, d} : Finset (Fin n)).card ≤ n - J ∧
      ∀ v ∈ ({a, b, c, d} : Finset (Fin n)), J ≤ v.val := by
  have h4 := card_le_four (a := a) (b := b) (c := c) (d := d)
  refine ⟨h4, by omega, fun v hv ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> assumption

/-- The bound for `cor:four`(ii). -/
theorem p_link (hX : XpAt m n J) {x : Fin n} (hx : x.val = J) :
    Setting.prob (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Link R tC x x tB)
      ≤ 3.2 * (1 / 2) * Setting.prob (m := m) J (fun R ↦ Link R tA tB tA tB) / ((n : ℝ) - 3)
        + Real.exp (-(n : ℝ)) := by
  have vA : J ≤ (tA).val := by simp; omega
  have vB : J ≤ (tB).val := by simp; omega
  have vC : J ≤ (tC).val := by simp; omega
  have vx : J ≤ x.val := hx.ge
  have nA : x ≠ tA := by intro e; have := congrArg Fin.val e; simp at this; omega
  have nB : x ≠ tB := by intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨c1, c2, c3⟩ := free4 hJ tA tB tC x vA vB vC vx
  obtain ⟨s1, s2, s3⟩ := free4 hJ tA tB x x vA vB vx vx
  obtain ⟨z1, z2, z3⟩ := free4 hJ tA tB tB tB vA vB vB vB
  refine hX _ _ _ _ c1 s1 c2 s2 c3 s3 z1 z1 z2 z2 z3 z3 _ _ ?_ ?_ (1 / 2) (by norm_num)
    (by norm_num) ?_
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := tA) (c' := tB) (s := tA) (g := tB)
    have l2 := link_act (π := π) (π' := π') hR (c := tC) (c' := x) (s := x) (g := tB)
    rw [hπ tA (by simp), hπ tB (by simp), hπ' tA (by simp), hπ' tB (by simp)] at l1
    rw [hπ tC (by simp), hπ x (by simp), hπ' x (by simp), hπ' tB (by simp)] at l2
    exact and_congr l1 l2
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := tA) (c' := tB) (s := tA) (g := tB)
    rwa [hπ tA (by simp), hπ tB (by simp), hπ' tA (by simp), hπ' tB (by simp)] at l1
  · have h := mu_link (m := m) J (c := tA) (c' := tB) (f := tC) (x := x) (s := tA) (h := tB)
      (y := x) (top''_ne_top hn) (top''_ne_top' hn) nA nB nA nB
    have h0 := Wt_nonneg (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Link R tC x x tB)
    nlinarith

/-- The bound for `cor:four`(iii) and for the second step of `cor:four`(iv). -/
theorem p_touch (hX : XpAt m n J) {x : Fin n} (hx : x.val = J) (a b : Fin n) (ha : J ≤ a.val) (hb : J ≤ b.val) :
    Setting.prob (m := m) J (fun R ↦ Link R tA tB tA tB ∧
        (TouchPair a b tA tB x R ∨ TouchPair b a tA tB x R))
      ≤ 3.2 * 4 * Setting.prob (m := m) J (fun R ↦ Link R tA tB tA tB) / ((n : ℝ) - 3)
        + Real.exp (-(n : ℝ)) := by
  have vA : J ≤ (tA).val := by simp; omega
  have vB : J ≤ (tB).val := by simp; omega
  have vx : J ≤ x.val := hx.ge
  have nA : x ≠ tA := by intro e; have := congrArg Fin.val e; simp at this; omega
  have nB : x ≠ tB := by intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨c1, c2, c3⟩ := free4 hJ tA tB x x vA vB vx vx
  obtain ⟨s1, s2, s3⟩ := free4 hJ tA tB a b vA vB ha hb
  obtain ⟨z1, z2, z3⟩ := free4 hJ tA tB tB tB vA vB vB vB
  refine hX _ _ _ _ c1 s1 c2 s2 c3 s3 z1 z1 z2 z2 z3 z3 _ _ ?_ ?_ 4 (by norm_num)
    (by norm_num) ?_
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := tA) (c' := tB) (s := tA) (g := tB)
    rw [hπ tA (by simp), hπ tB (by simp), hπ' tA (by simp), hπ' tB (by simp)] at l1
    have t : ∀ p q d : Fin n, π' p = p → π' q = q → π d = d →
        (Touch (act π π' R) p q x d ↔ Touch R p q x d) := fun p q d hp hq hd ↦ by
      have := touch_act (π := π) (π' := π') hR p q x d
      rwa [hp, hq, hd, hπ x (by simp)] at this
    have ea := hπ' a (by simp)
    have eb := hπ' b (by simp)
    have eA := hπ tA (by simp)
    have eB := hπ tB (by simp)
    simp only [TouchPair, t _ _ _ ea eb eA, t _ _ _ ea eb eB, t _ _ _ eb ea eA,
      t _ _ _ eb ea eB, l1]
  · intro π π' hπ hπ' R hR
    have l1 := link_act (π := π) (π' := π') hR (c := tA) (c' := tB) (s := tA) (g := tB)
    rwa [hπ tA (by simp), hπ tB (by simp), hπ' tA (by simp), hπ' tB (by simp)] at l1
  · have h := mu_touch (m := m) J (c := tA) (c' := tB) (v := x) (g := a) (k := b) nA nB
      (fun R ↦ Link R tA tB tA tB) (fun w hw hw' R hR ↦ by
        have l1 := link_act (π := Equiv.swap x w) (π' := 1) hR (c := tA) (c' := tB) (s := tA)
          (g := tB)
        rwa [Equiv.swap_apply_of_ne_of_ne nA.symm hw.symm,
          Equiv.swap_apply_of_ne_of_ne nB.symm hw'.symm] at l1)
    have h0 := Wt_nonneg (m := m) J (fun R ↦ Link R tA tB tA tB ∧
        (TouchPair a b tA tB x R ∨ TouchPair b a tA tB x R))
    nlinarith

/-- The bound for the first step of `cor:four`(iv). -/
theorem p_inv_touch (hX : XpAt m n J) {x : Fin n} (hx : x.val = J) (a b : Fin n)
    (ha : a ∈ ({tA, tB, tC} : Finset (Fin n))) (hb : b ∈ ({tA, tB, tC} : Finset (Fin n))) :
    Setting.prob (m := m) J (fun R ↦ SwBad tA tB tA tB a b x R ∧
        Setting.B9 x tC tB tC R)
      ≤ 3.2 * 4 * Setting.prob (m := m) J (SwBad tA tB tA tB a b x) / ((n : ℝ) - 3)
        + Real.exp (-(n : ℝ)) := by
  have vA : J ≤ (tA).val := by simp; omega
  have vB : J ≤ (tB).val := by simp; omega
  have vC : J ≤ (tC).val := by simp; omega
  have vx : J ≤ x.val := hx.ge
  have nS : x ∉ ({tA, tB, tC} : Finset (Fin n)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> · intro e; have := congrArg Fin.val e; simp at this; omega
  obtain ⟨c1, c2, c3⟩ := free4 hJ tA tB x tC vA vB vx vC
  obtain ⟨s1, s2, s3⟩ := free4 hJ tA tB tC x vA vB vC vx
  obtain ⟨z1, z2, z3⟩ := free4 hJ tA tB x x vA vB vx vx
  obtain ⟨y1, y2, y3⟩ := free4 hJ tA tB tC tC vA vB vC vC
  have hSsub : ∀ {π' : Equiv.Perm (Fin n)} {S : Finset (Fin n)},
      ({tA, tB, tC} : Finset (Fin n)) ⊆ S → (∀ s ∈ S, π' s = s) → π' a = a ∧ π' b = b :=
    fun hS h ↦ ⟨h a (hS ha), h b (hS hb)⟩
  refine hX _ _ _ _ c1 s1 c2 s2 c3 s3 z1 y1 z2 y2 z3 y3 _ _ ?_ ?_ 4 (by norm_num)
    (by norm_num) ?_
  · intro π π' hπ hπ' R hR
    obtain ⟨ea, eb⟩ := hSsub (S := {tA, tB, tC, x}) (by intro v; simp; tauto) hπ'
    have l1 := swBad_act π π' hR tA tB tA tB a b x
    rw [hπ tA (by simp), hπ tB (by simp), hπ' tA (by simp), hπ' tB (by simp), ea, eb,
      hπ x (by simp)] at l1
    have t : ∀ p q v d : Fin n, π p = p → π q = q → π' v = v → π' d = d →
        (Touch (inv (act π π' R)) p q v d ↔ Touch (inv R) p q v d) :=
      fun p q v d hp hq hv hd ↦ by
        have := touch_act (π := π') (π' := π) (isLatin_inv hR) p q v d
        rwa [hp, hq, hv, hd, ← inv_act] at this
    have ex := hπ x (by simp)
    have eC := hπ tC (by simp)
    have ex' := hπ' x (by simp)
    have eB' := hπ' tB (by simp)
    have eC' := hπ' tC (by simp)
    simp only [Setting.B9, TouchPair, t _ _ _ _ ex eC ex' eB', t _ _ _ _ ex eC ex' eC',
      t _ _ _ _ eC ex ex' eB', t _ _ _ _ eC ex ex' eC', l1]
  · intro π π' hπ hπ' R hR
    obtain ⟨ea, eb⟩ := hSsub (S := {tA, tB, tC, tC}) (by intro v; simp) hπ'
    have l1 := swBad_act π π' hR tA tB tA tB a b x
    rwa [hπ tA (by simp), hπ tB (by simp), hπ' tA (by simp), hπ' tB (by simp), ea, eb,
      hπ x (by simp)] at l1
  · have h := mu_inv_touch (m := m) J (x := x) (f := tC) (a := tB) (b := tC) (y := x)
      {tA, tB, tC} (by simp) (by simp) nS (SwBad tA tB tA tB a b x) (fun w hw R hR ↦ by
        have e : ∀ s ∈ ({tA, tB, tC} : Finset (Fin n)), Equiv.swap x w s = s := fun s hs ↦
          Equiv.swap_apply_of_ne_of_ne (fun e ↦ nS (e ▸ hs)) (fun e ↦ hw (e ▸ hs))
        have l1 := swBad_act 1 (Equiv.swap x w) hR tA tB tA tB a b x
        rwa [e tA (by simp), e tB (by simp), e a ha, e b hb] at l1)
    have h0 := Wt_nonneg (m := m) J (fun R ↦ SwBad tA tB tA tB a b x R ∧
        (TouchPair x tC tB tC x (inv R) ∨ TouchPair tC x tB tC x (inv R)))
    have hc : ((({tA, tB, tC} : Finset (Fin n)).card : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast card_le_three
    have h' : ((n : ℝ) - 3) * Wt (m := m) J (fun R ↦ SwBad tA tB tA tB a b x R ∧
        (TouchPair x tC tB tC x (inv R) ∨ TouchPair tC x tB tC x (inv R)))
        ≤ 4 * Wt (m := m) J (SwBad tA tB tA tB a b x) := by nlinarith
    exact h'

end

end Erdos725Proof.Spectral
