import Erdos725Proof.RegSwitch

/-!
# Double counting for the switchings in the pairing model

Let `M = n j` be the number of points and `a d = (cls n j d).card` the number of pairings with no
triple edge and exactly `d` double edges. This file proves the inequalities given by double
counting the switchings of `RegSwitch.lean`:

* `switch_upper`: `a (d+1) · 2(d+1) · (M² - M(4(d+1) + 4j² + 2j)) ≤ a d · (M(j-1))²`;
* `switch_lower`: `a d · ((M(j-1))² - M(j-1)²(8d + 3j²)) ≤ a (d+1) · 2(d+1) · M²`;
* `switch_tail`: `a (d+2) · 2(d+2) · (2(d+2) - 2j²) ≤ a d · M j²`;
* `triple_bound`: the number `t` of pairings with a triple edge satisfies
  `t · (M-3)(M-4) ≤ M! · M (j-1)⁴`;
* `card_perm_eq`: `M! = ∑_{d ≤ M} a d + t`;
* `cls_zero`: `cls n j 0` is the set of simple pairings.
-/

open Finset

namespace Erdos725Proof

namespace Pairing

section General

variable {α β : Type*}

theorem card_filter_product (s : Finset α) (t : Finset β) (G : α → β → Prop)
    [∀ a, DecidablePred (G a)] [DecidablePred fun x : α × β ↦ G x.1 x.2] :
    ((s ×ˢ t).filter fun x ↦ G x.1 x.2).card = ∑ a ∈ s, (t.filter (G a)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.card_filter]
  refine sum_congr rfl fun b _ ↦ ?_
  by_cases h : G a b <;> simp [h]

theorem card_filter_product_right (s : Finset α) (t : Finset β) (G : α → β → Prop)
    [∀ b, DecidablePred fun a ↦ G a b] [DecidablePred fun x : α × β ↦ G x.1 x.2] :
    ((s ×ˢ t).filter fun x ↦ G x.1 x.2).card = ∑ b ∈ t, (s.filter fun a ↦ G a b).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Finset.card_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : G a b <;> simp [h]

theorem card_filter_product_le (s : Finset α) (t : Finset β) (G : α → β → Prop)
    [∀ a, DecidablePred (G a)] [DecidablePred fun x : α × β ↦ G x.1 x.2] (k : ℕ)
    (h : ∀ a ∈ s, (t.filter (G a)).card ≤ k) :
    ((s ×ˢ t).filter fun x ↦ G x.1 x.2).card ≤ s.card * k := by
  rw [card_filter_product]
  simpa using Finset.sum_le_card_nsmul s _ k h

theorem card_filter_product_right_le (s : Finset α) (t : Finset β) (G : α → β → Prop)
    [∀ b, DecidablePred fun a ↦ G a b] [DecidablePred fun x : α × β ↦ G x.1 x.2] (k : ℕ)
    (h : ∀ b ∈ t, (s.filter fun a ↦ G a b).card ≤ k) :
    ((s ×ˢ t).filter fun x ↦ G x.1 x.2).card ≤ k * t.card := by
  rw [card_filter_product_right, mul_comm]
  simpa using Finset.sum_le_card_nsmul t _ k h

theorem le_card_filter_product (s : Finset α) (t : Finset β) (G : α → β → Prop)
    [∀ a, DecidablePred (G a)] [DecidablePred fun x : α × β ↦ G x.1 x.2] (k : ℕ)
    (h : ∀ a ∈ s, k ≤ (t.filter (G a)).card) :
    s.card * k ≤ ((s ×ˢ t).filter fun x ↦ G x.1 x.2).card := by
  rw [card_filter_product]
  simpa using Finset.card_nsmul_le_sum s _ k h

/-- Removing the elements with one of finitely many bad properties. -/
theorem card_le_good_add_bad {ι : Type*} [Fintype ι] (s : Finset α) (B : ι → α → Prop)
    [∀ i, DecidablePred (B i)] [DecidablePred fun x ↦ ∀ i, ¬B i x] :
    s.card ≤ (s.filter fun x ↦ ∀ i, ¬B i x).card + ∑ i, (s.filter (B i)).card := by
  classical
  have hsub : s ⊆ (s.filter fun x ↦ ∀ i, ¬B i x) ∪ univ.biUnion fun i ↦ s.filter (B i) := by
    intro x hx
    by_cases h : ∀ i, ¬B i x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
    · simp only [not_forall, not_not] at h
      obtain ⟨i, hi⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx, hi⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

end General

variable {n j : ℕ}

section Basic

open scoped Classical in
theorem card_col (c : Fin n) : (univ.filter fun p : Pt n j ↦ p.1 = c).card = j := by
  have : (univ.filter fun p : Pt n j ↦ p.1 = c) = ({c} : Finset (Fin n)) ×ˢ univ := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [this]; simp

open scoped Classical in
theorem card_sym (σ : Equiv.Perm (Pt n j)) (s : Fin n) :
    (univ.filter fun p : Pt n j ↦ (σ p).1 = s).card = j := by
  refine (card_bij (fun p _ ↦ σ p) ?_ ?_ ?_).trans (card_col s)
  · intro p hp; simpa using hp
  · intro p _ q _ h; exact σ.injective h
  · intro q hq
    exact ⟨σ.symm q, by simpa using hq, by simp⟩

open scoped Classical in
theorem card_col_ne (a : Pt n j) :
    (univ.filter fun p : Pt n j ↦ a ≠ p ∧ a.1 = p.1).card = j - 1 := by
  have : (univ.filter fun p : Pt n j ↦ a ≠ p ∧ a.1 = p.1)
      = (univ.filter fun p : Pt n j ↦ p.1 = a.1).erase a := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
  rw [this, card_erase_of_mem (by simp), card_col]

open scoped Classical in
theorem card_sym_ne (σ : Equiv.Perm (Pt n j)) (a : Pt n j) :
    (univ.filter fun p : Pt n j ↦ a ≠ p ∧ (σ a).1 = (σ p).1).card = j - 1 := by
  have : (univ.filter fun p : Pt n j ↦ a ≠ p ∧ (σ a).1 = (σ p).1)
      = (univ.filter fun p : Pt n j ↦ (σ p).1 = (σ a).1).erase a := by
    ext p; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
  rw [this, card_erase_of_mem (by simp), card_sym]

/-- Some point of the column `c` has the same symbol as `p3`. -/
def XP (σ : Equiv.Perm (Pt n j)) (c : Fin n) (p3 : Pt n j) : Prop :=
  ∃ p : Pt n j, p.1 = c ∧ (σ p).1 = (σ p3).1

/-- Some point of the column of `p3` has the symbol `s`. -/
def YP (σ : Equiv.Perm (Pt n j)) (s : Fin n) (p3 : Pt n j) : Prop :=
  ∃ p : Pt n j, p.1 = p3.1 ∧ (σ p).1 = s

theorem not_XP {σ : Equiv.Perm (Pt n j)} {c : Fin n} {p3 : Pt n j} :
    ¬XP σ c p3 ↔ ∀ p, edge σ p ≠ (c, (σ p3).1) := by
  constructor
  · intro h p e
    exact h ⟨p, (Prod.ext_iff.mp e).1, (Prod.ext_iff.mp e).2⟩
  · rintro h ⟨p, hp, e⟩
    exact h p (Prod.ext hp e)

theorem not_YP {σ : Equiv.Perm (Pt n j)} {s : Fin n} {p3 : Pt n j} :
    ¬YP σ s p3 ↔ ∀ p, edge σ p ≠ (p3.1, s) := by
  constructor
  · intro h p e
    exact h ⟨p, (Prod.ext_iff.mp e).1, (Prod.ext_iff.mp e).2⟩
  · rintro h ⟨p, hp, e⟩
    exact h p (Prod.ext hp e)

open scoped Classical in
theorem card_XP (σ : Equiv.Perm (Pt n j)) (c : Fin n) (s : Finset (Pt n j)) :
    (s.filter (XP σ c)).card ≤ j * j := by
  have hsub : s.filter (XP σ c) ⊆ (univ.filter fun p : Pt n j ↦ p.1 = c).biUnion
      fun p ↦ univ.filter fun p3 : Pt n j ↦ (σ p3).1 = (σ p).1 := by
    intro p3 hp3
    obtain ⟨p, hp, e⟩ := (mem_filter.mp hp3).2
    exact mem_biUnion.mpr ⟨p, by simpa using hp, by simpa using e.symm⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ j ?_).trans ?_)
  · intro p _; rw [card_sym]
  · rw [card_col]

open scoped Classical in
theorem card_YP (σ : Equiv.Perm (Pt n j)) (t : Fin n) (s : Finset (Pt n j)) :
    (s.filter (YP σ t)).card ≤ j * j := by
  have hsub : s.filter (YP σ t) ⊆ (univ.filter fun p : Pt n j ↦ (σ p).1 = t).biUnion
      fun p ↦ univ.filter fun p3 : Pt n j ↦ p3.1 = p.1 := by
    intro p3 hp3
    obtain ⟨p, hp, e⟩ := (mem_filter.mp hp3).2
    exact mem_biUnion.mpr ⟨p, by simpa using e, by simpa using hp.symm⟩
  refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ j ?_).trans ?_)
  · intro p _; rw [card_col]
  · rw [card_sym]

/-- The ordered pairs of distinct points with the same value of `g`. -/
noncomputable def prs (g : Pt n j → Fin n) : Finset (Pt n j × Pt n j) := by
  classical exact (univ ×ˢ univ).filter fun u ↦ u.1 ≠ u.2 ∧ g u.1 = g u.2

theorem mem_prs {g : Pt n j → Fin n} {u : Pt n j × Pt n j} :
    u ∈ prs g ↔ u.1 ≠ u.2 ∧ g u.1 = g u.2 := by
  classical simp [prs]

open scoped Classical in
theorem prs_fst_le {g : Pt n j → Fin n}
    (hg : ∀ a, (univ.filter fun p : Pt n j ↦ a ≠ p ∧ g a = g p).card = j - 1)
    (X : Pt n j → Prop) (k : ℕ) (hX : (univ.filter X).card ≤ k) :
    ((prs g).filter fun u ↦ X u.1).card ≤ k * (j - 1) := by
  have : (prs g).filter (fun u ↦ X u.1)
      = ((univ.filter X) ×ˢ univ).filter fun u ↦ u.1 ≠ u.2 ∧ g u.1 = g u.2 := by
    ext u; simp only [mem_filter, mem_prs, mem_product, mem_univ, true_and, and_true]; tauto
  rw [this]
  refine (card_filter_product_le _ _ (fun a b ↦ a ≠ b ∧ g a = g b) (j - 1)
    fun a _ ↦ (hg a).le).trans ?_
  exact Nat.mul_le_mul_right _ hX

open scoped Classical in
theorem prs_snd_le {g : Pt n j → Fin n}
    (hg : ∀ a, (univ.filter fun p : Pt n j ↦ a ≠ p ∧ g a = g p).card = j - 1)
    (X : Pt n j → Prop) (k : ℕ) (hX : (univ.filter X).card ≤ k) :
    ((prs g).filter fun u ↦ X u.2).card ≤ k * (j - 1) := by
  have : (prs g).filter (fun u ↦ X u.2)
      = (univ ×ˢ (univ.filter X)).filter fun u ↦ u.1 ≠ u.2 ∧ g u.1 = g u.2 := by
    ext u; simp only [mem_filter, mem_prs, mem_product, mem_univ, true_and]; tauto
  rw [this, mul_comm]
  refine (card_filter_product_right_le _ _ (fun a b ↦ a ≠ b ∧ g a = g b) (j - 1)
    fun b _ ↦ ?_).trans ?_
  · rw [← hg b]
    refine (card_le_card fun p hp ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1.symm, hp.2.symm⟩
  · exact Nat.mul_le_mul_left _ hX

open scoped Classical in
theorem card_prs {g : Pt n j → Fin n}
    (hg : ∀ a, (univ.filter fun p : Pt n j ↦ a ≠ p ∧ g a = g p).card = j - 1) :
    (prs g).card = n * j * (j - 1) := by
  rw [prs, card_filter_product _ _ (fun a b ↦ a ≠ b ∧ g a = g b), sum_congr rfl fun a _ ↦ hg a]
  simp

theorem card_prs_col : (prs fun p : Pt n j ↦ p.1).card = n * j * (j - 1) := by
  classical exact card_prs card_col_ne

theorem card_prs_sym (σ : Equiv.Perm (Pt n j)) :
    (prs fun p : Pt n j ↦ (σ p).1).card = n * j * (j - 1) := by
  classical exact card_prs (card_sym_ne σ)

end Basic

section Counting

theorem card_fst (X : Pt n j → Prop) [DecidablePred X]
    [DecidablePred fun v : Pt n j × Pt n j ↦ X v.1] :
    (univ.filter fun v : Pt n j × Pt n j ↦ X v.1).card = (univ.filter X).card * (n * j) := by
  have : (univ.filter fun v : Pt n j × Pt n j ↦ X v.1) = (univ.filter X) ×ˢ univ := by
    ext v; simp
  rw [this]; simp

theorem card_snd (X : Pt n j → Prop) [DecidablePred X]
    [DecidablePred fun v : Pt n j × Pt n j ↦ X v.2] :
    (univ.filter fun v : Pt n j × Pt n j ↦ X v.2).card = (univ.filter X).card * (n * j) := by
  have : (univ.filter fun v : Pt n j × Pt n j ↦ X v.2) = univ ×ˢ (univ.filter X) := by
    ext v; simp
  rw [this, mul_comm]; simp

theorem card_rel_le (R : Pt n j → Pt n j → Prop) [∀ a, DecidablePred (R a)]
    [DecidablePred fun v : Pt n j × Pt n j ↦ R v.1 v.2] (k : ℕ)
    (h : ∀ a, (univ.filter (R a)).card ≤ k) :
    (univ.filter fun v : Pt n j × Pt n j ↦ R v.1 v.2).card ≤ n * j * k := by
  rw [← univ_product_univ]
  refine (card_filter_product_le _ _ R k fun a _ ↦ h a).trans ?_
  simp

variable {σ : Equiv.Perm (Pt n j)}

/-- The ordered pairs of points forming a double edge. -/
noncomputable def dp (σ : Equiv.Perm (Pt n j)) : Finset (Pt n j × Pt n j) := by
  classical exact (univ ×ˢ univ).filter fun u ↦ u.1 ≠ u.2 ∧ edge σ u.1 = edge σ u.2

theorem mem_dp {u : Pt n j × Pt n j} : u ∈ dp σ ↔ u.1 ≠ u.2 ∧ edge σ u.1 = edge σ u.2 := by
  classical simp [dp]

theorem card_dp (h : NoTriple (edge σ)) : (dp σ).card = (dblSet (edge σ)).card := by
  classical
  rw [dp, card_filter_product _ _ (fun a b ↦ a ≠ b ∧ edge σ a = edge σ b), dblSet,
    Finset.card_filter]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs with ha
  · obtain ⟨b, hb, e⟩ := ha
    rw [Finset.card_eq_one]
    refine ⟨b, ?_⟩
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hp, e'⟩
      exact h a p b hp.symm hb e'.symm e
    · rintro rfl; exact ⟨hb.symm, e.symm⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨hp, e'⟩
    exact ha ⟨p, hp.symm, e'.symm⟩

open scoped Classical in
/-- The number of forward switchings of a pairing with `d + 1` double edges. -/
theorem fwd_count {d : ℕ} (hσ : σ ∈ cls n j (d + 1)) :
    2 * (d + 1) * (n * j * (n * j) - n * j * (4 * (d + 1) + 4 * (j * j) + 2 * j)) ≤
      ((univ : Finset ((Pt n j × Pt n j) × (Pt n j × Pt n j))).filter
        fun q ↦ Fwd σ q.1.1 q.1.2 q.2.1 q.2.2).card := by
  classical
  obtain ⟨hNT, hcard⟩ := mem_cls.mp hσ
  set B : Pt n j × Pt n j → Fin 8 → Pt n j × Pt n j → Prop := fun u i v ↦
    ![Dbl (edge σ) v.1, Dbl (edge σ) v.2, (σ v.1).1 = (σ v.2).1, v.1.1 = v.2.1,
      XP σ u.1.1 v.1, XP σ u.1.1 v.2, YP σ (σ u.1).1 v.1, YP σ (σ u.1).1 v.2] i with hB
  have hsub : ((dp σ) ×ˢ univ).filter (fun q ↦ ∀ i, ¬B q.1 i q.2) ⊆
      univ.filter fun q : (Pt n j × Pt n j) × (Pt n j × Pt n j) ↦
        Fwd σ q.1.1 q.1.2 q.2.1 q.2.2 := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    have hu := mem_dp.mp (mem_product.mp hq1).1
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact
      { ne12 := hu.1
        e12 := hu.2
        nd3 := by simpa [hB] using hq2 0
        nd4 := by simpa [hB] using hq2 1
        s34 := by simpa [hB] using hq2 2
        c34 := by simpa [hB] using hq2 3
        f1 := not_XP.mp (by simpa [hB] using hq2 4)
        f2 := not_XP.mp (by simpa [hB] using hq2 5)
        f3 := not_YP.mp (by simpa [hB] using hq2 6)
        f4 := not_YP.mp (by simpa [hB] using hq2 7) }
  refine le_trans ?_ (card_le_card hsub)
  rw [← hcard, ← card_dp hNT]
  refine le_card_filter_product _ _ (fun u v ↦ ∀ i, ¬B u i v) _ fun u _ ↦ ?_
  have key := card_le_good_add_bad (univ : Finset (Pt n j × Pt n j)) (B u)
  have hD : (univ.filter (Dbl (edge σ))).card = 2 * (d + 1) := hcard
  have b0 : (univ.filter (B u 0)).card ≤ 2 * (d + 1) * (n * j) :=
    (card_fst (Dbl (edge σ))).le.trans (by rw [hD])
  have b1 : (univ.filter (B u 1)).card ≤ 2 * (d + 1) * (n * j) :=
    (card_snd (Dbl (edge σ))).le.trans (by rw [hD])
  have b2 : (univ.filter (B u 2)).card ≤ n * j * j := by
    convert card_rel_le (fun a b : Pt n j ↦ (σ a).1 = (σ b).1) j ?_
    · exact Iff.rfl
    intro a
    exact (card_le_card fun p hp ↦ by simpa [eq_comm] using hp).trans (card_sym σ (σ a).1).le
  have b3 : (univ.filter (B u 3)).card ≤ n * j * j := by
    convert card_rel_le (fun a b : Pt n j ↦ a.1 = b.1) j ?_
    · exact Iff.rfl
    intro a
    exact (card_le_card fun p hp ↦ by simpa [eq_comm] using hp).trans (card_col a.1).le
  have b4 : (univ.filter (B u 4)).card ≤ j * j * (n * j) :=
    (card_fst (XP σ u.1.1)).le.trans (Nat.mul_le_mul_right _ (card_XP σ _ _))
  have b5 : (univ.filter (B u 5)).card ≤ j * j * (n * j) :=
    (card_snd (XP σ u.1.1)).le.trans (Nat.mul_le_mul_right _ (card_XP σ _ _))
  have b6 : (univ.filter (B u 6)).card ≤ j * j * (n * j) :=
    (card_fst (YP σ (σ u.1).1)).le.trans (Nat.mul_le_mul_right _ (card_YP σ _ _))
  have b7 : (univ.filter (B u 7)).card ≤ j * j * (n * j) :=
    (card_snd (YP σ (σ u.1).1)).le.trans (Nat.mul_le_mul_right _ (card_YP σ _ _))
  rw [Fin.sum_univ_eight, card_univ, Fintype.card_prod, card_pt] at key
  rw [Nat.sub_le_iff_le_add]
  linarith

/-- **Upper switching inequality.** Double counting the forward switchings:
`a (d+1) · 2(d+1) · (M² - M(4(d+1) + 4j² + 2j)) ≤ a d · (M(j-1))²`, where `M = n j`. -/
theorem switch_upper (d : ℕ) :
    (cls n j (d + 1)).card *
        (2 * (d + 1) * (n * j * (n * j) - n * j * (4 * (d + 1) + 4 * (j * j) + 2 * j))) ≤
      (cls n j d).card * (n * j * (j - 1) * (n * j * (j - 1))) := by
  classical
  have h1 := le_card_filter_product (cls n j (d + 1))
    (univ : Finset ((Pt n j × Pt n j) × (Pt n j × Pt n j)))
    (fun σ q ↦ Fwd σ q.1.1 q.1.2 q.2.1 q.2.2) _ fun σ hσ ↦ fwd_count hσ
  have h2 := card_filter_product_le (cls n j d)
    (univ : Finset ((Pt n j × Pt n j) × (Pt n j × Pt n j)))
    (fun τ q ↦ q.1 ∈ prs (fun p : Pt n j ↦ p.1) ∧ q.2 ∈ prs fun p : Pt n j ↦ (τ p).1)
    (n * j * (j - 1) * (n * j * (j - 1))) fun τ _ ↦ by
      have : (univ.filter fun q : (Pt n j × Pt n j) × (Pt n j × Pt n j) ↦
          q.1 ∈ prs (fun p : Pt n j ↦ p.1) ∧ q.2 ∈ prs fun p : Pt n j ↦ (τ p).1)
          = prs (fun p : Pt n j ↦ p.1) ×ˢ prs fun p : Pt n j ↦ (τ p).1 := by
        ext q; simp
      rw [this, card_product, card_prs_col, card_prs_sym]
  refine h1.trans (le_trans ?_ h2)
  refine card_le_card_of_injOn (fun x ↦ (sw x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2, x.2)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    obtain ⟨hx1, hF⟩ := mem_filter.mp hx
    have hσ := (mem_product.mp hx1).1
    have hD2 : Dbl (edge x.1) x.2.1.2 := ⟨x.2.1.1, hF.ne12, hF.e12⟩
    have h32 : x.2.2.1 ≠ x.2.1.2 := fun e ↦ hF.nd3 (e ▸ hD2)
    have h34 : x.2.2.1 ≠ x.2.2.2 := fun e ↦ hF.c34 (e ▸ rfl)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨fwd_mem hσ hF, mem_univ _⟩,
      mem_prs.mpr ⟨hF.ne12, (Prod.ext_iff.mp hF.e12).1⟩, mem_prs.mpr ⟨h34, ?_⟩⟩
    change (sw x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 x.2.2.1).1
      = (sw x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 x.2.2.2).1
    rw [sw_apply_3 h32 h34, sw_apply_4 hF.ne12 h32]
    exact (Prod.ext_iff.mp hF.e12).2
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only at h1 h2
    refine Prod.ext ?_ h2
    rw [h2] at h1
    simpa [sw] using h1

open scoped Classical in
/-- The number of backward switchings of a pairing with `d` double edges. -/
theorem bwd_count {d : ℕ} (hσ : σ ∈ cls n j d) :
    n * j * (j - 1) * (n * j * (j - 1)) - n * j * (j - 1) * (j - 1) * (8 * d + 3 * (j * j)) ≤
      ((univ : Finset ((Pt n j × Pt n j) × (Pt n j × Pt n j))).filter
        fun q : (Pt n j × Pt n j) × (Pt n j × Pt n j) ↦ Bwd σ q.1.1 q.1.2 q.2.1 q.2.2).card := by
  classical
  obtain ⟨hNT, hcard⟩ := mem_cls.mp hσ
  set A := prs (fun p : Pt n j ↦ p.1) with hA
  set C := prs (fun p : Pt n j ↦ (σ p).1) with hC
  set B : Fin 7 → (Pt n j × Pt n j) × (Pt n j × Pt n j) → Prop := fun i q ↦
    ![Dbl (edge σ) q.1.1, Dbl (edge σ) q.1.2, Dbl (edge σ) q.2.1, Dbl (edge σ) q.2.2,
      XP σ q.1.1.1 q.2.1, YP σ (σ q.1.1).1 q.2.1, YP σ (σ q.1.2).1 q.2.2] i with hB
  have hsub : (A ×ˢ C).filter (fun q ↦ ∀ i, ¬B i q) ⊆
      univ.filter fun q : (Pt n j × Pt n j) × (Pt n j × Pt n j) ↦
        Bwd σ q.1.1 q.1.2 q.2.1 q.2.2 := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
    have hu := mem_prs.mp (mem_product.mp hq1).1
    have hv := mem_prs.mp (mem_product.mp hq1).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact
      { ne12 := hu.1
        c12 := hu.2
        ne34 := hv.1
        s34 := hv.2
        nd1 := by simpa [hB] using hq2 0
        nd2 := by simpa [hB] using hq2 1
        nd3 := by simpa [hB] using hq2 2
        nd4 := by simpa [hB] using hq2 3
        g0 := not_XP.mp (by simpa [hB] using hq2 4)
        g3 := not_YP.mp (by simpa [hB] using hq2 5)
        g4 := not_YP.mp (by simpa [hB] using hq2 6) }
  refine le_trans ?_ (card_le_card hsub)
  have key := card_le_good_add_bad (A ×ˢ C) B
  have hD : (univ.filter (Dbl (edge σ))).card ≤ 2 * d := hcard.le
  have cA : A.card = n * j * (j - 1) := card_prs_col
  have cC : C.card = n * j * (j - 1) := card_prs_sym σ
  have b0 : ((A ×ˢ C).filter (B 0)).card ≤ 2 * d * (j - 1) * (n * j * (j - 1)) := by
    have e : (A ×ˢ C).filter (B 0) = (A ×ˢ C).filter (fun q ↦ Dbl (edge σ) q.1.1) :=
      filter_congr fun q _ ↦ by simp [hB]
    rw [e, ← cC]
    refine card_filter_product_right_le A C (fun u _ ↦ Dbl (edge σ) u.1) _ fun _ _ ↦ ?_
    exact prs_fst_le (g := fun p : Pt n j ↦ p.1) card_col_ne (Dbl (edge σ)) _ hD
  have b1 : ((A ×ˢ C).filter (B 1)).card ≤ 2 * d * (j - 1) * (n * j * (j - 1)) := by
    have e : (A ×ˢ C).filter (B 1) = (A ×ˢ C).filter (fun q ↦ Dbl (edge σ) q.1.2) :=
      filter_congr fun q _ ↦ by simp [hB]
    rw [e, ← cC]
    refine card_filter_product_right_le A C (fun u _ ↦ Dbl (edge σ) u.2) _ fun _ _ ↦ ?_
    exact prs_snd_le (g := fun p : Pt n j ↦ p.1) card_col_ne (Dbl (edge σ)) _ hD
  have b2 : ((A ×ˢ C).filter (B 2)).card ≤ n * j * (j - 1) * (2 * d * (j - 1)) := by
    have e : (A ×ˢ C).filter (B 2) = (A ×ˢ C).filter (fun q ↦ Dbl (edge σ) q.2.1) :=
      filter_congr fun q _ ↦ by simp [hB]
    rw [e, ← cA]
    refine card_filter_product_le A C (fun _ v ↦ Dbl (edge σ) v.1) _ fun _ _ ↦ ?_
    exact prs_fst_le (g := fun p : Pt n j ↦ (σ p).1) (card_sym_ne σ) (Dbl (edge σ)) _ hD
  have b3 : ((A ×ˢ C).filter (B 3)).card ≤ n * j * (j - 1) * (2 * d * (j - 1)) := by
    have e : (A ×ˢ C).filter (B 3) = (A ×ˢ C).filter (fun q ↦ Dbl (edge σ) q.2.2) :=
      filter_congr fun q _ ↦ by simp [hB]
    rw [e, ← cA]
    refine card_filter_product_le A C (fun _ v ↦ Dbl (edge σ) v.2) _ fun _ _ ↦ ?_
    exact prs_snd_le (g := fun p : Pt n j ↦ (σ p).1) (card_sym_ne σ) (Dbl (edge σ)) _ hD
  have b4 : ((A ×ˢ C).filter (B 4)).card ≤ n * j * (j - 1) * (j * j * (j - 1)) := by
    have e : (A ×ˢ C).filter (B 4) = (A ×ˢ C).filter (fun q ↦ XP σ q.1.1.1 q.2.1) :=
      filter_congr fun q _ ↦ by simp [hB]
    rw [e, ← cA]
    refine card_filter_product_le A C (fun u v ↦ XP σ u.1.1 v.1) _ fun u _ ↦ ?_
    exact prs_fst_le (g := fun p : Pt n j ↦ (σ p).1) (card_sym_ne σ) (XP σ u.1.1) _
      (card_XP σ _ _)
  have b5 : ((A ×ˢ C).filter (B 5)).card ≤ n * j * (j - 1) * (j * j * (j - 1)) := by
    have e : (A ×ˢ C).filter (B 5) = (A ×ˢ C).filter (fun q ↦ YP σ (σ q.1.1).1 q.2.1) :=
      filter_congr fun q _ ↦ by simp [hB]
    rw [e, ← cA]
    refine card_filter_product_le A C (fun u v ↦ YP σ (σ u.1).1 v.1) _ fun u _ ↦ ?_
    exact prs_fst_le (g := fun p : Pt n j ↦ (σ p).1) (card_sym_ne σ) (YP σ (σ u.1).1) _
      (card_YP σ _ _)
  have b6 : ((A ×ˢ C).filter (B 6)).card ≤ n * j * (j - 1) * (j * j * (j - 1)) := by
    have e : (A ×ˢ C).filter (B 6) = (A ×ˢ C).filter (fun q ↦ YP σ (σ q.1.2).1 q.2.2) :=
      filter_congr fun q _ ↦ by simp [hB]
    rw [e, ← cA]
    refine card_filter_product_le A C (fun u v ↦ YP σ (σ u.2).1 v.2) _ fun u _ ↦ ?_
    exact prs_snd_le (g := fun p : Pt n j ↦ (σ p).1) (card_sym_ne σ) (YP σ (σ u.2).1) _
      (card_YP σ _ _)
  rw [Fin.sum_univ_seven, card_product, cA, cC] at key
  rw [Nat.sub_le_iff_le_add]
  linarith

/-- **Lower switching inequality.** Double counting the backward switchings:
`a d · ((M(j-1))² - M(j-1)²(8d + 3j²)) ≤ a (d+1) · 2(d+1) · M²`, where `M = n j`. -/
theorem switch_lower (d : ℕ) :
    (cls n j d).card *
        (n * j * (j - 1) * (n * j * (j - 1)) - n * j * (j - 1) * (j - 1) * (8 * d + 3 * (j * j)))
      ≤ (cls n j (d + 1)).card * (2 * (d + 1) * (n * j * (n * j))) := by
  classical
  have h1 := le_card_filter_product (cls n j d)
    (univ : Finset ((Pt n j × Pt n j) × (Pt n j × Pt n j)))
    (fun σ q ↦ Bwd σ q.1.1 q.1.2 q.2.1 q.2.2) _ fun σ hσ ↦ bwd_count hσ
  have h2 := card_filter_product_le (cls n j (d + 1))
    (univ : Finset ((Pt n j × Pt n j) × (Pt n j × Pt n j)))
    (fun σ q ↦ q.1 ∈ dp σ) (2 * (d + 1) * (n * j * (n * j))) fun σ hσ ↦ by
      obtain ⟨hNT, hcard⟩ := mem_cls.mp hσ
      have : (univ.filter fun q : (Pt n j × Pt n j) × (Pt n j × Pt n j) ↦ q.1 ∈ dp σ)
          = dp σ ×ˢ univ := by
        ext q; simp
      rw [this, card_product, card_dp hNT, hcard, card_univ, Fintype.card_prod, card_pt]
  refine h1.trans (le_trans ?_ h2)
  refine card_le_card_of_injOn (fun x ↦ (sw x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2, x.2)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    obtain ⟨hx1, hF⟩ := mem_filter.mp hx
    obtain ⟨hm, he⟩ := bwd_mem (mem_product.mp hx1).1 hF
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hm, mem_univ _⟩, mem_dp.mpr ⟨hF.ne12, he⟩⟩
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only at h1 h2
    refine Prod.ext ?_ h2
    rw [h2] at h1
    simpa [sw] using h1

open scoped Classical in
/-- The number of exchanges of two double edges of a pairing with `d + 2` double edges. -/
theorem tail_count {d : ℕ} (hσ : σ ∈ cls n j (d + 2)) :
    2 * (d + 2) * (2 * (d + 2) - 2 * (j * j)) ≤
      ((univ : Finset (Pt n j × Pt n j)).filter
        fun u : Pt n j × Pt n j ↦ Tl σ u.1 u.2).card := by
  classical
  obtain ⟨hNT, hcard⟩ := mem_cls.mp hσ
  set D := dblSet (edge σ) with hDdef
  have hsub : (D ×ˢ D).filter (fun u ↦ ¬XP σ u.1.1 u.2 ∧ ¬YP σ (σ u.1).1 u.2) ⊆
      univ.filter fun u : Pt n j × Pt n j ↦ Tl σ u.1 u.2 := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
    obtain ⟨m1, m2⟩ := mem_product.mp hu1
    exact mem_filter.mpr ⟨mem_univ _,
      ⟨mem_dblSet.mp m1, mem_dblSet.mp m2, not_XP.mp hu2.1, not_YP.mp hu2.2⟩⟩
  refine le_trans ?_ (card_le_card hsub)
  rw [← hcard]
  refine le_card_filter_product D D (fun a b ↦ ¬XP σ a.1 b ∧ ¬YP σ (σ a).1 b) _ fun a _ ↦ ?_
  have key := card_le_good_add_bad D (fun (i : Fin 2) b ↦ ![XP σ a.1 b, YP σ (σ a).1 b] i)
  have b0 : (D.filter fun b ↦ ![XP σ a.1 b, YP σ (σ a).1 b] 0).card ≤ j * j := card_XP σ a.1 D
  have b1 : (D.filter fun b ↦ ![XP σ a.1 b, YP σ (σ a).1 b] 1).card ≤ j * j :=
    card_YP σ (σ a).1 D
  have h2 : (D.filter fun x ↦ ∀ i : Fin 2, ¬![XP σ a.1 x, YP σ (σ a).1 x] i)
      = D.filter fun b ↦ ¬XP σ a.1 b ∧ ¬YP σ (σ a).1 b := by
    ext b; simp [Fin.forall_fin_two]
  rw [Fin.sum_univ_two, h2] at key
  rw [Nat.sub_le_iff_le_add]
  linarith

/-- **Tail switching inequality.** Double counting the exchanges of two double edges:
`a (d+2) · 2(d+2) · (2(d+2) - 2j²) ≤ a d · M j²`, where `M = n j`. -/
theorem switch_tail (d : ℕ) :
    (cls n j (d + 2)).card * (2 * (d + 2) * (2 * (d + 2) - 2 * (j * j))) ≤
      (cls n j d).card * (n * j * (j * j)) := by
  classical
  have h1 := le_card_filter_product (cls n j (d + 2)) (univ : Finset (Pt n j × Pt n j))
    (fun σ u ↦ Tl σ u.1 u.2) _ fun σ hσ ↦ tail_count hσ
  have h2 := card_filter_product_le (cls n j d) (univ : Finset (Pt n j × Pt n j))
    (fun τ u ↦ XP τ u.1.1 u.2) (n * j * (j * j)) fun τ _ ↦
      card_rel_le (fun a b ↦ XP τ a.1 b) (j * j) fun a ↦ card_XP τ a.1 univ
  refine h1.trans (le_trans ?_ h2)
  refine card_le_card_of_injOn (fun x ↦ (x.1 * Equiv.swap x.2.1 x.2.2, x.2)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    obtain ⟨hx1, hF⟩ := mem_filter.mp hx
    obtain ⟨hm, p2, hp2, e⟩ := tail_mem (mem_product.mp hx1).1 hF
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hm, mem_univ _⟩, p2, hp2, e⟩
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only at h1 h2
    refine Prod.ext ?_ h2
    rw [h2] at h1
    exact mul_right_cancel h1

/-- The pairings with a triple edge. -/
noncomputable def trip (n j : ℕ) : Finset (Equiv.Perm (Pt n j)) := by
  classical exact univ.filter fun σ ↦ ¬NoTriple (edge σ)

theorem mem_trip : σ ∈ trip n j ↔ ¬NoTriple (edge σ) := by
  classical simp [trip]

/-- `p, p', p''` give a triple edge and `q, q'` are two further distinct points. -/
def Tr (σ : Equiv.Perm (Pt n j)) (p p' p'' q q' : Pt n j) : Prop :=
  (p' ≠ p ∧ p'' ≠ p ∧ p' ≠ p'' ∧ edge σ p' = edge σ p ∧ edge σ p'' = edge σ p) ∧
    (q ≠ p ∧ q ≠ p' ∧ q ≠ p'') ∧ q' ≠ p ∧ q' ≠ p' ∧ q' ≠ p'' ∧ q' ≠ q

open scoped Classical in
theorem trip_count (hσ : ¬NoTriple (edge σ)) :
    (n * j - 3) * (n * j - 4) ≤
      ((univ : Finset (Pt n j × (Pt n j × Pt n j) × (Pt n j × Pt n j))).filter
        fun x : Pt n j × (Pt n j × Pt n j) × (Pt n j × Pt n j) ↦
          Tr σ x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2).card := by
  classical
  simp only [NoTriple, not_forall] at hσ
  obtain ⟨p, p', p'', h1, h2, e1, e2, h3⟩ := hσ
  set F : Finset (Pt n j) := {p, p', p''} with hF
  have hF3 : F.card ≤ 3 := Finset.card_le_three
  have hc : ∀ S : Finset (Pt n j), (univ.filter fun b ↦ b ∉ S).card = n * j - S.card := by
    intro S
    have : (univ.filter fun b ↦ b ∉ S) = Sᶜ := by ext b; simp
    rw [this, card_compl, card_pt]
  have hW := le_card_filter_product (univ.filter fun a ↦ a ∉ F) (univ : Finset (Pt n j))
    (fun a b ↦ b ∉ insert a F) (n * j - 4) fun a _ ↦ by
      rw [hc]
      have := card_insert_le a F
      omega
  rw [hc] at hW
  refine le_trans (Nat.mul_le_mul_right _ (by omega)) (hW.trans ?_)
  refine card_le_card_of_injOn (fun v ↦ (p, (p', p''), v)) ?_ ?_
  · intro v hv
    rw [Finset.mem_coe] at hv ⊢
    obtain ⟨hv1, hv2⟩ := mem_filter.mp hv
    have hv3 := (mem_filter.mp (mem_product.mp hv1).1).2
    simp only [hF, mem_insert, mem_singleton, not_or] at hv2 hv3
    exact mem_filter.mpr ⟨mem_univ _, ⟨h1, h2, h3, e1, e2⟩, ⟨hv3.1, hv3.2.1, hv3.2.2⟩,
      hv2.2.1, hv2.2.2.1, hv2.2.2.2, hv2.1⟩
  · intro v _ w _ h
    exact (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2

/-- **Triple edges are rare.** The number `t` of pairings with a triple edge satisfies
`t · (M-3)(M-4) ≤ M! · M (j-1)⁴`, where `M = n j`. -/
theorem triple_bound :
    (trip n j).card * ((n * j - 3) * (n * j - 4)) ≤
      (n * j).factorial * (n * j * ((j - 1) * (j - 1) * ((j - 1) * (j - 1)))) := by
  classical
  have h1 := le_card_filter_product (trip n j)
    (univ : Finset (Pt n j × (Pt n j × Pt n j) × (Pt n j × Pt n j)))
    (fun σ x ↦ Tr σ x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) _ fun σ hσ ↦ trip_count (mem_trip.mp hσ)
  set CA : Pt n j → Finset (Pt n j) := fun p ↦ univ.filter fun p' ↦ p ≠ p' ∧ p.1 = p'.1 with hCA
  set CB : Equiv.Perm (Pt n j) → Pt n j → Finset (Pt n j) := fun τ p ↦
    univ.filter fun q ↦ p ≠ q ∧ (τ p).1 = (τ q).1 with hCB
  have h2 := card_filter_product_le (univ : Finset (Equiv.Perm (Pt n j)))
    (univ : Finset (Pt n j × (Pt n j × Pt n j) × (Pt n j × Pt n j)))
    (fun τ x ↦ x.2.1 ∈ CA x.1 ×ˢ CA x.1 ∧ x.2.2 ∈ CB τ x.1 ×ˢ CB τ x.1)
    (n * j * ((j - 1) * (j - 1) * ((j - 1) * (j - 1)))) fun τ _ ↦ by
      rw [← univ_product_univ]
      refine (card_filter_product_le univ univ
        (fun p (y : (Pt n j × Pt n j) × (Pt n j × Pt n j)) ↦
          y.1 ∈ CA p ×ˢ CA p ∧ y.2 ∈ CB τ p ×ˢ CB τ p)
        ((j - 1) * (j - 1) * ((j - 1) * (j - 1))) fun p _ ↦ ?_).trans ?_
      · have : (univ.filter fun y : (Pt n j × Pt n j) × (Pt n j × Pt n j) ↦
            y.1 ∈ CA p ×ˢ CA p ∧ y.2 ∈ CB τ p ×ˢ CB τ p)
            = (CA p ×ˢ CA p) ×ˢ (CB τ p ×ˢ CB τ p) := by
          ext y; simp
        rw [this, card_product, card_product, card_product]
        simp only [hCA, hCB]
        rw [card_col_ne, card_sym_ne]
      · rw [card_univ, card_pt]
  have hc : (univ : Finset (Equiv.Perm (Pt n j))).card = (n * j).factorial := by
    rw [card_univ, Fintype.card_perm, card_pt]
  rw [hc] at h2
  refine h1.trans (le_trans ?_ h2)
  refine card_le_card_of_injOn
    (fun x ↦ (x.1 * Equiv.swap x.2.2.1.1 x.2.2.2.1 * Equiv.swap x.2.2.1.2 x.2.2.2.2, x.2)) ?_ ?_
  · rintro ⟨σ, p, ⟨p', p''⟩, ⟨q, q'⟩⟩ hx
    rw [Finset.mem_coe] at hx ⊢
    obtain ⟨-, ⟨h1, h2, h3, e1, e2⟩, ⟨k1, k2, k3⟩, l1, l2, l3, l4⟩ := mem_filter.mp hx
    have tp : (σ * Equiv.swap p' q * Equiv.swap p'' q') p = σ p := by
      simp [Equiv.swap_apply_of_ne_of_ne h2.symm l1.symm,
        Equiv.swap_apply_of_ne_of_ne h1.symm k1.symm]
    have tq : (σ * Equiv.swap p' q * Equiv.swap p'' q') q = σ p' := by
      simp [Equiv.swap_apply_of_ne_of_ne k3 l4.symm]
    have tq' : (σ * Equiv.swap p' q * Equiv.swap p'' q') q' = σ p'' := by
      simp [Equiv.swap_apply_of_ne_of_ne h3.symm k3.symm]
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_, ?_⟩
    · simp only [hCA, mem_product, mem_filter, mem_univ, true_and]
      exact ⟨⟨h1.symm, (Prod.ext_iff.mp e1).1.symm⟩, h2.symm, (Prod.ext_iff.mp e2).1.symm⟩
    · simp only [hCB, mem_product, mem_filter, mem_univ, true_and]
      rw [tp, tq, tq']
      exact ⟨⟨k1.symm, (Prod.ext_iff.mp e1).2.symm⟩, l1.symm, (Prod.ext_iff.mp e2).2.symm⟩
  · intro x _ y _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    simp only at h1 h2
    refine Prod.ext ?_ h2
    rw [h2] at h1
    exact mul_right_cancel (mul_right_cancel h1)

/-- Without triple edges, the doubled points come in pairs. -/
theorem exists_card_dblSet (h : NoTriple (edge σ)) :
    ∃ d, d ≤ n * j ∧ (dblSet (edge σ)).card = 2 * d := by
  classical
  set D := dblSet (edge σ) with hD
  have hfib : ∀ b ∈ D.image (edge σ), (D.filter fun a ↦ edge σ a = b).card = 2 := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    obtain ⟨p', hne, e⟩ := mem_dblSet.mp hp
    have : D.filter (fun a ↦ edge σ a = edge σ p) = {p, p'} := by
      ext a
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, ea⟩
        by_cases hap : a = p
        · exact Or.inl hap
        · exact Or.inr (h p a p' hap hne ea e)
      · rintro (ha | ha)
        · rw [ha]; exact ⟨hp, rfl⟩
        · rw [ha]; exact ⟨mem_dblSet.mpr ⟨p, hne.symm, e.symm⟩, e⟩
    rw [this, card_pair hne.symm]
  have hc : D.card = (D.image (edge σ)).card * 2 := by
    rw [card_eq_sum_card_image (edge σ) D, sum_congr rfl hfib]; simp
  have hle : D.card ≤ n * j := by simpa using card_le_univ D
  exact ⟨(D.image (edge σ)).card, by omega, by omega⟩

/-- **Partition of all pairings**: `M! = ∑_{d ≤ M} a d + t`, where `M = n j`. -/
theorem card_perm_eq :
    (n * j).factorial = ∑ d ∈ range (n * j + 1), (cls n j d).card + (trip n j).card := by
  classical
  have hdisj : ∀ d ∈ range (n * j + 1), ∀ d' ∈ range (n * j + 1), d ≠ d' →
      Disjoint (cls n j d) (cls n j d') := by
    intro d _ d' _ hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have := (mem_cls.mp h1).2.symm.trans (mem_cls.mp h2).2
    exact hne (by omega)
  have hu : (univ : Finset (Equiv.Perm (Pt n j)))
      = (range (n * j + 1)).biUnion (cls n j) ∪ trip n j := by
    ext σ
    simp only [mem_univ, true_iff, mem_union, mem_biUnion, mem_range, mem_trip]
    by_cases h : NoTriple (edge σ)
    · obtain ⟨d, hd, hc⟩ := exists_card_dblSet h
      exact Or.inl ⟨d, by omega, mem_cls.mpr ⟨h, hc⟩⟩
    · exact Or.inr h
  have hd2 : Disjoint ((range (n * j + 1)).biUnion (cls n j)) (trip n j) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    obtain ⟨d, -, hd⟩ := mem_biUnion.mp h1
    exact mem_trip.mp h2 (mem_cls.mp hd).1
  rw [← card_biUnion hdisj, ← card_union_of_disjoint hd2, ← hu, card_univ, Fintype.card_perm,
    card_pt]

/-- The pairings without multiple edges are the simple pairings. -/
theorem cls_zero : cls n j 0 = simple n j := by
  classical
  ext σ
  have hs : σ ∈ simple n j ↔ Function.Injective (edge σ) := by simp [simple]
  rw [mem_cls, hs]
  constructor
  · rintro ⟨-, hc⟩ p p' e
    by_contra hne
    have hp : p ∈ dblSet (edge σ) := mem_dblSet.mpr ⟨p', fun h ↦ hne h.symm, e.symm⟩
    have hD : dblSet (edge σ) = ∅ := card_eq_zero.mp (by simpa using hc)
    rw [hD] at hp
    exact absurd hp (notMem_empty _)
  · intro hinj
    refine ⟨fun p p' p'' h1 _ e1 _ ↦ absurd (hinj e1) h1, ?_⟩
    rw [mul_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨p', hne, e⟩ := mem_dblSet.mp hp
    exact hne (hinj e)

end Counting

end Pairing

end Erdos725Proof
