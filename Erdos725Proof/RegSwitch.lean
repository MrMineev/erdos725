import Erdos725Proof.RegPairing

/-!
# Switchings in the pairing model

A point `p` of a pairing `σ` is *doubled* if another point gives the same edge. `cls n j d` is the
set of pairings with no triple edge and exactly `d` double edges (`2 d` doubled points).

This file proves that the three switchings used to count simple pairings map between these
classes:

* `fwd_mem`: removing a double edge with the help of two simple edges (`cls (d+1) → cls d`);
* `bwd_mem`: the inverse operation (`cls d → cls (d+1)`);
* `tail_mem`: exchanging two double edges (`cls (d+2) → cls d`).
-/

open Finset

namespace Erdos725Proof

namespace Pairing

section Abstract

variable {P E : Type*}

/-- The point `p` is doubled: another point has the same value. -/
def Dbl (f : P → E) (p : P) : Prop := ∃ p', p' ≠ p ∧ f p' = f p

/-- No value is taken three times. -/
def NoTriple (f : P → E) : Prop :=
  ∀ p p' p'', p' ≠ p → p'' ≠ p → f p' = f p → f p'' = f p → p' = p''

variable {f f' : P → E} {A : P → Prop}

theorem mem_iff_of_eq (hoff : ∀ p, ¬A p → f' p = f p) (hfresh : ∀ a, A a → ∀ p, f' a ≠ f p)
    {x y : P} (h : f' x = f' y) (hx : A x) : A y := by
  by_contra hy
  exact hfresh x hx y (h.trans (hoff y hy))

theorem dbl_change_off (hoff : ∀ p, ¬A p → f' p = f p) (hfresh : ∀ a, A a → ∀ p, f' a ≠ f p)
    {p : P} (hp : ¬A p) : Dbl f' p ↔ ∃ p', ¬A p' ∧ p' ≠ p ∧ f p' = f p := by
  constructor
  · rintro ⟨p', hne, h⟩
    have hp' : ¬A p' := fun h' ↦ hp (mem_iff_of_eq hoff hfresh h h')
    exact ⟨p', hp', hne, by rw [← hoff p' hp', ← hoff p hp, h]⟩
  · rintro ⟨p', hp', hne, h⟩
    exact ⟨p', hne, by rw [hoff p' hp', hoff p hp, h]⟩

theorem dbl_change_on (hoff : ∀ p, ¬A p → f' p = f p) (hfresh : ∀ a, A a → ∀ p, f' a ≠ f p)
    {a : P} (ha : A a) : Dbl f' a ↔ ∃ a', A a' ∧ a' ≠ a ∧ f' a' = f' a := by
  constructor
  · rintro ⟨p', hne, h⟩
    exact ⟨p', mem_iff_of_eq hoff hfresh h.symm ha, hne, h⟩
  · rintro ⟨a', -, hne, h⟩
    exact ⟨a', hne, h⟩

theorem noTriple_change (hoff : ∀ p, ¬A p → f' p = f p) (hfresh : ∀ a, A a → ∀ p, f' a ≠ f p)
    (hf : NoTriple f)
    (hA : ∀ a a' a'', A a → A a' → A a'' → a' ≠ a → a'' ≠ a → f' a' = f' a → f' a'' = f' a →
      a' = a'') : NoTriple f' := by
  intro p p' p'' h1 h2 e1 e2
  by_cases hp : A p
  · exact hA p p' p'' hp (mem_iff_of_eq hoff hfresh e1.symm hp)
      (mem_iff_of_eq hoff hfresh e2.symm hp) h1 h2 e1 e2
  · have hp' : ¬A p' := fun h' ↦ hp (mem_iff_of_eq hoff hfresh e1 h')
    have hp'' : ¬A p'' := fun h' ↦ hp (mem_iff_of_eq hoff hfresh e2 h')
    refine hf p p' p'' h1 h2 ?_ ?_
    · rw [← hoff p' hp', ← hoff p hp, e1]
    · rw [← hoff p'' hp'', ← hoff p hp, e2]

open scoped Classical in
/-- The set of doubled points. -/
noncomputable def dblSet [Fintype P] (f : P → E) : Finset P := univ.filter (Dbl f)

theorem mem_dblSet [Fintype P] {f : P → E} {p : P} : p ∈ dblSet f ↔ Dbl f p := by
  classical simp [dblSet]

end Abstract

variable {n j : ℕ}

/-- The switching: exchange the images of `p1`, `p3` and the images of `p2`, `p4`. -/
def sw (σ : Equiv.Perm (Pt n j)) (p1 p2 p3 p4 : Pt n j) : Equiv.Perm (Pt n j) :=
  σ * Equiv.swap p1 p3 * Equiv.swap p2 p4

section sw

variable {σ : Equiv.Perm (Pt n j)} {p1 p2 p3 p4 : Pt n j}

theorem sw_apply_1 (h12 : p1 ≠ p2) (h14 : p1 ≠ p4) : sw σ p1 p2 p3 p4 p1 = σ p3 := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne h12 h14]

theorem sw_apply_3 (h32 : p3 ≠ p2) (h34 : p3 ≠ p4) : sw σ p1 p2 p3 p4 p3 = σ p1 := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne h32 h34]

theorem sw_apply_2 (h14 : p1 ≠ p4) (h34 : p3 ≠ p4) : sw σ p1 p2 p3 p4 p2 = σ p4 := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne (Ne.symm h14) (Ne.symm h34)]

theorem sw_apply_4 (h12 : p1 ≠ p2) (h32 : p3 ≠ p2) : sw σ p1 p2 p3 p4 p4 = σ p2 := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne (Ne.symm h12) (Ne.symm h32)]

theorem sw_apply_of_ne {p : Pt n j} (h1 : p ≠ p1) (h2 : p ≠ p2) (h3 : p ≠ p3) (h4 : p ≠ p4) :
    sw σ p1 p2 p3 p4 p = σ p := by
  simp [sw, Equiv.swap_apply_of_ne_of_ne h2 h4, Equiv.swap_apply_of_ne_of_ne h1 h3]

end sw

open scoped Classical in
/-- The pairings with no triple edge and exactly `d` double edges. -/
noncomputable def cls (n j d : ℕ) : Finset (Equiv.Perm (Pt n j)) :=
  univ.filter fun σ ↦ NoTriple (edge σ) ∧ (dblSet (edge σ)).card = 2 * d

theorem mem_cls {d : ℕ} {σ : Equiv.Perm (Pt n j)} :
    σ ∈ cls n j d ↔ NoTriple (edge σ) ∧ (dblSet (edge σ)).card = 2 * d := by
  classical simp [cls]

/-- The conditions for the forward switching: `p1`, `p2` form a double edge `(c, s)`, the points
`p3`, `p4` are not doubled, have different columns and different symbols, and none of the four
new edges is an edge of `σ`. -/
structure Fwd (σ : Equiv.Perm (Pt n j)) (p1 p2 p3 p4 : Pt n j) : Prop where
  ne12 : p1 ≠ p2
  e12 : edge σ p1 = edge σ p2
  nd3 : ¬Dbl (edge σ) p3
  nd4 : ¬Dbl (edge σ) p4
  s34 : (σ p3).1 ≠ (σ p4).1
  c34 : p3.1 ≠ p4.1
  f1 : ∀ p, edge σ p ≠ (p1.1, (σ p3).1)
  f2 : ∀ p, edge σ p ≠ (p1.1, (σ p4).1)
  f3 : ∀ p, edge σ p ≠ (p3.1, (σ p1).1)
  f4 : ∀ p, edge σ p ≠ (p4.1, (σ p1).1)

/-- The conditions for the backward switching: `p1`, `p2` are in the same column `c`, the images
of `p3`, `p4` are in the same symbol `s`, none of the four points is doubled, and none of the
three new edges is an edge of `σ`. -/
structure Bwd (σ : Equiv.Perm (Pt n j)) (p1 p2 p3 p4 : Pt n j) : Prop where
  ne12 : p1 ≠ p2
  c12 : p1.1 = p2.1
  ne34 : p3 ≠ p4
  s34 : (σ p3).1 = (σ p4).1
  nd1 : ¬Dbl (edge σ) p1
  nd2 : ¬Dbl (edge σ) p2
  nd3 : ¬Dbl (edge σ) p3
  nd4 : ¬Dbl (edge σ) p4
  g0 : ∀ p, edge σ p ≠ (p1.1, (σ p3).1)
  g3 : ∀ p, edge σ p ≠ (p3.1, (σ p1).1)
  g4 : ∀ p, edge σ p ≠ (p4.1, (σ p2).1)

section membership

variable {σ : Equiv.Perm (Pt n j)} {p1 p2 p3 p4 : Pt n j} {d : ℕ}

/-- **Forward switching.** It removes one double edge and creates no multiple edge. -/
theorem fwd_mem (hσ : σ ∈ cls n j (d + 1)) (h : Fwd σ p1 p2 p3 p4) :
    sw σ p1 p2 p3 p4 ∈ cls n j d := by
  classical
  rw [mem_cls] at hσ ⊢
  obtain ⟨hNT, hcard⟩ := hσ
  have hD1 : Dbl (edge σ) p1 := ⟨p2, h.ne12.symm, h.e12.symm⟩
  have hD2 : Dbl (edge σ) p2 := ⟨p1, h.ne12, h.e12⟩
  have h31 : p3 ≠ p1 := fun e ↦ h.nd3 (e ▸ hD1)
  have h32 : p3 ≠ p2 := fun e ↦ h.nd3 (e ▸ hD2)
  have h41 : p4 ≠ p1 := fun e ↦ h.nd4 (e ▸ hD1)
  have h42 : p4 ≠ p2 := fun e ↦ h.nd4 (e ▸ hD2)
  have h34 : p3 ≠ p4 := fun e ↦ h.c34 (e ▸ rfl)
  have hc : p2.1 = p1.1 := (congrArg Prod.fst h.e12).symm
  have hs : (σ p2).1 = (σ p1).1 := (congrArg Prod.snd h.e12).symm
  have e1 : edge (sw σ p1 p2 p3 p4) p1 = (p1.1, (σ p3).1) := by
    simp [edge, sw_apply_1 h.ne12 h41.symm]
  have e2 : edge (sw σ p1 p2 p3 p4) p2 = (p1.1, (σ p4).1) := by
    simp [edge, sw_apply_2 h41.symm h34, hc]
  have e3 : edge (sw σ p1 p2 p3 p4) p3 = (p3.1, (σ p1).1) := by
    simp [edge, sw_apply_3 h32 h34]
  have e4 : edge (sw σ p1 p2 p3 p4) p4 = (p4.1, (σ p1).1) := by
    simp [edge, sw_apply_4 h.ne12 h32, hs]
  set A : Pt n j → Prop := fun p ↦ p = p1 ∨ p = p2 ∨ p = p3 ∨ p = p4 with hAdef
  have hoff : ∀ p, ¬A p → edge (sw σ p1 p2 p3 p4) p = edge σ p := by
    intro p hp
    simp only [hAdef, not_or] at hp
    simp [edge, sw_apply_of_ne hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  have hfresh : ∀ a, A a → ∀ p, edge (sw σ p1 p2 p3 p4) a ≠ edge σ p := by
    rintro a (rfl | rfl | rfl | rfl) p
    · rw [e1]; exact (h.f1 p).symm
    · rw [e2]; exact (h.f2 p).symm
    · rw [e3]; exact (h.f3 p).symm
    · rw [e4]; exact (h.f4 p).symm
  have n12 : edge (sw σ p1 p2 p3 p4) p1 ≠ edge (sw σ p1 p2 p3 p4) p2 := by
    rw [e1, e2]; exact fun e ↦ h.s34 (Prod.mk.inj e).2
  have n34 : edge (sw σ p1 p2 p3 p4) p3 ≠ edge (sw σ p1 p2 p3 p4) p4 := by
    rw [e3, e4]; exact fun e ↦ h.c34 (Prod.mk.inj e).1
  have n13 : edge (sw σ p1 p2 p3 p4) p1 ≠ edge (sw σ p1 p2 p3 p4) p3 := by
    rw [e1, e3]; intro e
    refine h.f1 p1 ?_
    rw [edge, (Prod.mk.inj e).2]
  have n14 : edge (sw σ p1 p2 p3 p4) p1 ≠ edge (sw σ p1 p2 p3 p4) p4 := by
    rw [e1, e4]; intro e
    refine h.f1 p1 ?_
    rw [edge, (Prod.mk.inj e).2]
  have n23 : edge (sw σ p1 p2 p3 p4) p2 ≠ edge (sw σ p1 p2 p3 p4) p3 := by
    rw [e2, e3]; intro e
    refine h.f2 p1 ?_
    rw [edge, (Prod.mk.inj e).2]
  have n24 : edge (sw σ p1 p2 p3 p4) p2 ≠ edge (sw σ p1 p2 p3 p4) p4 := by
    rw [e2, e4]; intro e
    refine h.f2 p1 ?_
    rw [edge, (Prod.mk.inj e).2]
  have hinj : ∀ a a', A a → A a' → a' ≠ a →
      edge (sw σ p1 p2 p3 p4) a' ≠ edge (sw σ p1 p2 p3 p4) a := by
    rintro a a' (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hne <;>
      first
        | exact absurd rfl hne
        | exact n12 | exact n12.symm | exact n34 | exact n34.symm | exact n13 | exact n13.symm
        | exact n14 | exact n14.symm | exact n23 | exact n23.symm | exact n24 | exact n24.symm
  have hdbl : ∀ p, Dbl (edge (sw σ p1 p2 p3 p4)) p ↔ Dbl (edge σ) p ∧ p ≠ p1 ∧ p ≠ p2 := by
    intro p
    by_cases hp : A p
    · rw [dbl_change_on hoff hfresh hp]
      constructor
      · rintro ⟨a', ha', hne, e⟩
        exact absurd e (hinj p a' hp ha' hne)
      · rintro ⟨hd, hn1, hn2⟩
        rcases hp with rfl | rfl | rfl | rfl
        · exact absurd rfl hn1
        · exact absurd rfl hn2
        · exact absurd hd h.nd3
        · exact absurd hd h.nd4
    · rw [dbl_change_off hoff hfresh hp]
      have hp' := hp
      simp only [hAdef, not_or] at hp'
      constructor
      · rintro ⟨p', -, hne, e⟩
        exact ⟨⟨p', hne, e⟩, hp'.1, hp'.2.1⟩
      · rintro ⟨⟨p', hne, e⟩, -, -⟩
        refine ⟨p', ?_, hne, e⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hp'.2.1 (hNT p' p p2 hne.symm h.ne12.symm e.symm h.e12.symm)
        · exact hp'.1 (hNT p' p p1 hne.symm h.ne12 e.symm h.e12)
        · exact h.nd3 ⟨p, hne.symm, e.symm⟩
        · exact h.nd4 ⟨p, hne.symm, e.symm⟩
  refine ⟨noTriple_change hoff hfresh hNT ?_, ?_⟩
  · intro a a' a'' ha ha' _ hne _ e _
    exact absurd e (hinj a a' ha ha' hne)
  · have hset : dblSet (edge (sw σ p1 p2 p3 p4)) = ((dblSet (edge σ)).erase p1).erase p2 := by
      ext p
      rw [mem_dblSet, hdbl, mem_erase, mem_erase, mem_dblSet]
      tauto
    rw [hset, card_erase_of_mem, card_erase_of_mem (mem_dblSet.mpr hD1), hcard]
    · omega
    · exact mem_erase.mpr ⟨h.ne12.symm, mem_dblSet.mpr hD2⟩

/-- **Backward switching.** It creates one double edge and no other multiple edge. -/
theorem bwd_mem (hσ : σ ∈ cls n j d) (h : Bwd σ p1 p2 p3 p4) :
    sw σ p1 p2 p3 p4 ∈ cls n j (d + 1) ∧
      edge (sw σ p1 p2 p3 p4) p1 = edge (sw σ p1 p2 p3 p4) p2 := by
  classical
  rw [mem_cls] at hσ
  rw [mem_cls]
  obtain ⟨hNT, hcard⟩ := hσ
  have h13 : p1 ≠ p3 := fun e ↦ h.g0 p1 (by rw [edge, ← e])
  have h14 : p1 ≠ p4 := fun e ↦ h.g0 p4 (by rw [edge, ← h.s34, e])
  have h23 : p2 ≠ p3 := fun e ↦ h.g0 p3 (by rw [edge, ← e, h.c12])
  have h24 : p2 ≠ p4 := fun e ↦ h.g0 p4 (by rw [edge, ← h.s34, h.c12, e])
  have e1 : edge (sw σ p1 p2 p3 p4) p1 = (p1.1, (σ p3).1) := by
    simp [edge, sw_apply_1 h.ne12 h14]
  have e2 : edge (sw σ p1 p2 p3 p4) p2 = (p1.1, (σ p3).1) := by
    simp [edge, sw_apply_2 h14 h.ne34, h.c12, h.s34]
  have e3 : edge (sw σ p1 p2 p3 p4) p3 = (p3.1, (σ p1).1) := by
    simp [edge, sw_apply_3 h23.symm h.ne34]
  have e4 : edge (sw σ p1 p2 p3 p4) p4 = (p4.1, (σ p2).1) := by
    simp [edge, sw_apply_4 h.ne12 h23.symm]
  refine ⟨?_, e1.trans e2.symm⟩
  set A : Pt n j → Prop := fun p ↦ p = p1 ∨ p = p2 ∨ p = p3 ∨ p = p4 with hAdef
  have hoff : ∀ p, ¬A p → edge (sw σ p1 p2 p3 p4) p = edge σ p := by
    intro p hp
    simp only [hAdef, not_or] at hp
    simp [edge, sw_apply_of_ne hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  have hfresh : ∀ a, A a → ∀ p, edge (sw σ p1 p2 p3 p4) a ≠ edge σ p := by
    rintro a (rfl | rfl | rfl | rfl) p
    · rw [e1]; exact (h.g0 p).symm
    · rw [e2]; exact (h.g0 p).symm
    · rw [e3]; exact (h.g3 p).symm
    · rw [e4]; exact (h.g4 p).symm
  have n34 : edge (sw σ p1 p2 p3 p4) p3 ≠ edge (sw σ p1 p2 p3 p4) p4 := by
    rw [e3, e4]; intro e
    refine h.nd3 ⟨p4, h.ne34.symm, ?_⟩
    rw [edge, edge, (Prod.mk.inj e).1, h.s34]
  have n13 : edge (sw σ p1 p2 p3 p4) p1 ≠ edge (sw σ p1 p2 p3 p4) p3 := by
    rw [e1, e3]; intro e
    refine h.g0 p3 ?_
    rw [edge, (Prod.mk.inj e).1]
  have n14 : edge (sw σ p1 p2 p3 p4) p1 ≠ edge (sw σ p1 p2 p3 p4) p4 := by
    rw [e1, e4]; intro e
    refine h.g0 p4 ?_
    rw [edge, (Prod.mk.inj e).1, h.s34]
  have n23 : edge (sw σ p1 p2 p3 p4) p2 ≠ edge (sw σ p1 p2 p3 p4) p3 := by
    rw [e2, ← e1]; exact n13
  have n24 : edge (sw σ p1 p2 p3 p4) p2 ≠ edge (sw σ p1 p2 p3 p4) p4 := by
    rw [e2, ← e1]; exact n14
  -- inside `A`, the only coincidence is between `p1` and `p2`
  have hpair : ∀ a a', A a → A a' → a' ≠ a →
      edge (sw σ p1 p2 p3 p4) a' = edge (sw σ p1 p2 p3 p4) a →
      (a = p1 ∧ a' = p2) ∨ (a = p2 ∧ a' = p1) := by
    rintro a a' (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hne e <;>
      first
        | exact absurd rfl hne
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr ⟨rfl, rfl⟩
        | exact absurd e n34 | exact absurd e.symm n34 | exact absurd e n13
        | exact absurd e.symm n13 | exact absurd e n14 | exact absurd e.symm n14
        | exact absurd e n23 | exact absurd e.symm n23 | exact absurd e n24
        | exact absurd e.symm n24
  have hdbl : ∀ p, Dbl (edge (sw σ p1 p2 p3 p4)) p ↔ Dbl (edge σ) p ∨ p = p1 ∨ p = p2 := by
    intro p
    by_cases hp : A p
    · rw [dbl_change_on hoff hfresh hp]
      constructor
      · rintro ⟨a', ha', hne, e⟩
        rcases hpair p a' hp ha' hne e with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · rintro (hd | rfl | rfl)
        · rcases hp with rfl | rfl | rfl | rfl
          · exact absurd hd h.nd1
          · exact absurd hd h.nd2
          · exact absurd hd h.nd3
          · exact absurd hd h.nd4
        · exact ⟨p2, Or.inr (Or.inl rfl), h.ne12.symm, e2.trans e1.symm⟩
        · exact ⟨p1, Or.inl rfl, h.ne12, e1.trans e2.symm⟩
    · rw [dbl_change_off hoff hfresh hp]
      have hp' := hp
      simp only [hAdef, not_or] at hp'
      constructor
      · rintro ⟨p', -, hne, e⟩
        exact Or.inl ⟨p', hne, e⟩
      · rintro (⟨p', hne, e⟩ | h1 | h1)
        · refine ⟨p', ?_, hne, e⟩
          rintro (rfl | rfl | rfl | rfl)
          · exact h.nd1 ⟨p, hne.symm, e.symm⟩
          · exact h.nd2 ⟨p, hne.symm, e.symm⟩
          · exact h.nd3 ⟨p, hne.symm, e.symm⟩
          · exact h.nd4 ⟨p, hne.symm, e.symm⟩
        · exact absurd h1 hp'.1
        · exact absurd h1 hp'.2.1
  refine ⟨noTriple_change hoff hfresh hNT ?_, ?_⟩
  · intro a a' a'' ha ha' ha'' hne hne' e e'
    rcases hpair a a' ha ha' hne e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hpair a a'' ha ha'' hne' e' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h2, h4]
    · exact absurd (h1.symm.trans h3) h.ne12
    · exact absurd (h3.symm.trans h1) h.ne12
    · rw [h2, h4]
  · have hset : dblSet (edge (sw σ p1 p2 p3 p4)) = insert p1 (insert p2 (dblSet (edge σ))) := by
      ext p
      rw [mem_dblSet, hdbl, mem_insert, mem_insert, mem_dblSet]
      tauto
    rw [hset, card_insert_of_notMem, card_insert_of_notMem, hcard]
    · omega
    · rw [mem_dblSet]; exact h.nd2
    · rw [mem_insert, mem_dblSet]
      rintro (e | e)
      · exact h.ne12 e
      · exact h.nd1 e

end membership

/-- The conditions for the exchange of two double edges: `p1` and `p3` are doubled and the two
new edges are not edges of `σ`. -/
structure Tl (σ : Equiv.Perm (Pt n j)) (p1 p3 : Pt n j) : Prop where
  d1 : Dbl (edge σ) p1
  d3 : Dbl (edge σ) p3
  f1 : ∀ p, edge σ p ≠ (p1.1, (σ p3).1)
  f3 : ∀ p, edge σ p ≠ (p3.1, (σ p1).1)

/-- **Exchange of two double edges.** It removes two double edges and creates no multiple edge;
in the new pairing there is a point `p2` in the column of `p1` whose symbol is the symbol of
`p3`. -/
theorem tail_mem {σ : Equiv.Perm (Pt n j)} {p1 p3 : Pt n j} {d : ℕ} (hσ : σ ∈ cls n j (d + 2))
    (h : Tl σ p1 p3) :
    σ * Equiv.swap p1 p3 ∈ cls n j d ∧
      ∃ p2, p2.1 = p1.1 ∧ ((σ * Equiv.swap p1 p3) p2).1 = ((σ * Equiv.swap p1 p3) p3).1 := by
  classical
  rw [mem_cls] at hσ
  rw [mem_cls]
  obtain ⟨hNT, hcard⟩ := hσ
  obtain ⟨p2, h21, e21⟩ := h.d1
  obtain ⟨p4, h43, e43⟩ := h.d3
  have hne : edge σ p3 ≠ edge σ p1 := by
    intro e
    have e' : p3.1 = p1.1 := (Prod.ext_iff.mp e).1
    refine h.f1 p3 ?_
    rw [edge, e']
  have h31 : p3 ≠ p1 := fun e ↦ hne (e ▸ rfl)
  have h32 : p3 ≠ p2 := fun e ↦ hne (e ▸ e21)
  have h41 : p4 ≠ p1 := fun e ↦ hne (e43.symm.trans (e ▸ rfl))
  have h42 : p4 ≠ p2 := fun e ↦ hne (e43.symm.trans (e ▸ e21))
  have s1 : (σ * Equiv.swap p1 p3) p1 = σ p3 := by simp
  have s3 : (σ * Equiv.swap p1 p3) p3 = σ p1 := by simp
  have so : ∀ p, p ≠ p1 → p ≠ p3 → (σ * Equiv.swap p1 p3) p = σ p := by
    intro p hp1 hp3
    simp [Equiv.swap_apply_of_ne_of_ne hp1 hp3]
  have e1 : edge (σ * Equiv.swap p1 p3) p1 = (p1.1, (σ p3).1) := by rw [edge, s1]
  have e3 : edge (σ * Equiv.swap p1 p3) p3 = (p3.1, (σ p1).1) := by rw [edge, s3]
  refine ⟨?_, p2, (Prod.ext_iff.mp e21).1, ?_⟩
  swap
  · rw [so p2 h21 h32.symm, s3]
    exact (Prod.ext_iff.mp e21).2
  set A : Pt n j → Prop := fun p ↦ p = p1 ∨ p = p3 with hAdef
  have hoff : ∀ p, ¬A p → edge (σ * Equiv.swap p1 p3) p = edge σ p := by
    intro p hp
    simp only [hAdef, not_or] at hp
    rw [edge, so p hp.1 hp.2, edge]
  have hfresh : ∀ a, A a → ∀ p, edge (σ * Equiv.swap p1 p3) a ≠ edge σ p := by
    rintro a (rfl | rfl) p
    · rw [e1]; exact (h.f1 p).symm
    · rw [e3]; exact (h.f3 p).symm
  have n13 : edge (σ * Equiv.swap p1 p3) p1 ≠ edge (σ * Equiv.swap p1 p3) p3 := by
    rw [e1, e3]; intro e
    refine h.f1 p3 ?_
    rw [edge, (Prod.mk.inj e).1]
  have hinj : ∀ a a', A a → A a' → a' ≠ a →
      edge (σ * Equiv.swap p1 p3) a' ≠ edge (σ * Equiv.swap p1 p3) a := by
    rintro a a' (rfl | rfl) (rfl | rfl) hne' <;>
      first | exact absurd rfl hne' | exact n13 | exact n13.symm
  have hdbl : ∀ p, Dbl (edge (σ * Equiv.swap p1 p3)) p ↔
      Dbl (edge σ) p ∧ p ≠ p1 ∧ p ≠ p2 ∧ p ≠ p3 ∧ p ≠ p4 := by
    intro p
    by_cases hp : A p
    · rw [dbl_change_on hoff hfresh hp]
      constructor
      · rintro ⟨a', ha', hne', e⟩
        exact absurd e (hinj p a' hp ha' hne')
      · rintro ⟨-, hn1, -, hn3, -⟩
        rcases hp with rfl | rfl
        · exact absurd rfl hn1
        · exact absurd rfl hn3
    · rw [dbl_change_off hoff hfresh hp]
      have hp' := hp
      simp only [hAdef, not_or] at hp'
      constructor
      · rintro ⟨p', hp'A, hne', e⟩
        simp only [hAdef, not_or] at hp'A
        refine ⟨⟨p', hne', e⟩, hp'.1, ?_, hp'.2, ?_⟩
        · rintro rfl
          exact hp'A.1 (hNT p p' p1 hne' h21.symm e e21.symm)
        · rintro rfl
          exact hp'A.2 (hNT p p' p3 hne' h43.symm e e43.symm)
      · rintro ⟨⟨p', hne', e⟩, -, hn2, -, hn4⟩
        refine ⟨p', ?_, hne', e⟩
        rintro (rfl | rfl)
        · exact hn2 (hNT p' p p2 hne'.symm h21 e.symm e21)
        · exact hn4 (hNT p' p p4 hne'.symm h43 e.symm e43)
  refine ⟨noTriple_change hoff hfresh hNT ?_, ?_⟩
  · intro a a' a'' ha ha' _ hne' _ e _
    exact absurd e (hinj a a' ha ha' hne')
  · have hset : dblSet (edge (σ * Equiv.swap p1 p3))
        = ((((dblSet (edge σ)).erase p1).erase p2).erase p3).erase p4 := by
      ext p
      simp only [mem_dblSet, hdbl, mem_erase]
      tauto
    have m1 : p1 ∈ dblSet (edge σ) := mem_dblSet.mpr ⟨p2, h21, e21⟩
    have m2 : p2 ∈ dblSet (edge σ) := mem_dblSet.mpr ⟨p1, h21.symm, e21.symm⟩
    have m3 : p3 ∈ dblSet (edge σ) := mem_dblSet.mpr ⟨p4, h43, e43⟩
    have m4 : p4 ∈ dblSet (edge σ) := mem_dblSet.mpr ⟨p3, h43.symm, e43.symm⟩
    rw [hset, card_erase_of_mem, card_erase_of_mem, card_erase_of_mem, card_erase_of_mem m1,
      hcard]
    · omega
    · exact mem_erase.mpr ⟨h21, m2⟩
    · exact mem_erase.mpr ⟨h32, mem_erase.mpr ⟨h31, m3⟩⟩
    · exact mem_erase.mpr ⟨h43, mem_erase.mpr ⟨h42, mem_erase.mpr ⟨h41, m4⟩⟩⟩

end Pairing

end Erdos725Proof
