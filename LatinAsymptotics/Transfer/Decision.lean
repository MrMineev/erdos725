import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
# Decision trees: comparison of a pulled-back Bernoulli field with an independent one

An adaptive algorithm queries vertices `τ : V` and receives bits. In the *graph model* the bit
of `τ` is `ξ (φ τ)` for independent Bernoulli(`s`) bits `ξ` on `C` and a map `φ : V → C`, so a
repeated image gives a repeated answer. In the *tree model* every query is answered by a new
independent Bernoulli(`s`) bit. `DTree.graphE_le` (the coupling lemma of the paper in
inductive form): for values in `[0, B]`,
`E_graph ≤ E_tree + B * bad`, where `bad` charges `1` for a repeated image whose earlier answer
was `1` and `s` for a repeated image whose earlier answer was `0`. `DTree.bad_le` bounds `bad` by
tree-model probabilities of pairs of queries with the same image.
-/

namespace LatinAsymptotics

/-- A decision tree with queries in `V` and values in `α` at the leaves. -/
inductive DTree (V : Type*) (α : Type*) where
  | leaf (x : α) : DTree V α
  | node (τ : V) (t0 t1 : DTree V α) : DTree V α

namespace DTree

variable {V C α : Type*} [DecidableEq C]

/-- The value of the tree on the answers `η`. -/
def eval (η : V → Bool) : DTree V α → α
  | leaf x => x
  | node τ t0 t1 => if η τ then eval η t1 else eval η t0

/-- Apply a function to the leaves. -/
def map {β : Type*} (F : α → β) : DTree V α → DTree V β
  | leaf x => leaf (F x)
  | node τ t0 t1 => node τ (map F t0) (map F t1)

theorem eval_map {β : Type*} (F : α → β) (η : V → Bool) :
    ∀ t : DTree V α, eval η (map F t) = F (eval η t)
  | leaf _ => rfl
  | node τ t0 t1 => by
    simp only [map, eval]
    split_ifs
    · exact eval_map F η t1
    · exact eval_map F η t0

/-- Expectation in the tree model: every query is answered by a new Bernoulli(`s`) bit. -/
def treeE (s : ℝ) : DTree V ℝ → ℝ
  | leaf x => x
  | node _ t0 t1 => (1 - s) * treeE s t0 + s * treeE s t1

/-- Expectation in the graph model, given the answers `h` already known. -/
def graphE (s : ℝ) (φ : V → C) : (C → Option Bool) → DTree V ℝ → ℝ
  | _, leaf x => x
  | h, node τ t0 t1 =>
    match h (φ τ) with
    | some true => graphE s φ h t1
    | some false => graphE s φ h t0
    | none => (1 - s) * graphE s φ (Function.update h (φ τ) (some false)) t0
        + s * graphE s φ (Function.update h (φ τ) (some true)) t1

/-- The charge for the repeated images. -/
def bad (s : ℝ) (φ : V → C) : (C → Option Bool) → DTree V α → ℝ
  | _, leaf _ => 0
  | h, node τ t0 t1 =>
    match h (φ τ) with
    | some true => 1
    | some false => s + (1 - s) * bad s φ h t0
    | none => (1 - s) * bad s φ (Function.update h (φ τ) (some false)) t0
        + s * bad s φ (Function.update h (φ τ) (some true)) t1

/-- All leaves have values in `[0, B]`. -/
def Bdd (B : ℝ) : DTree V ℝ → Prop
  | leaf x => 0 ≤ x ∧ x ≤ B
  | node _ t0 t1 => Bdd B t0 ∧ Bdd B t1

theorem treeE_nonneg {s B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∀ {t : DTree V ℝ}, Bdd B t → 0 ≤ treeE s t ∧ treeE s t ≤ B
  | leaf x, h => h
  | node _ t0 t1, h => by
    obtain ⟨h0, h0'⟩ := treeE_nonneg hs0 hs1 h.1
    obtain ⟨h1, h1'⟩ := treeE_nonneg hs0 hs1 h.2
    simp only [treeE]
    constructor
    · have := mul_nonneg (sub_nonneg.2 hs1) h0
      have := mul_nonneg hs0 h1
      linarith
    · nlinarith

theorem bad_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (φ : V → C) :
    ∀ (t : DTree V α) (h : C → Option Bool), 0 ≤ bad s φ h t
  | leaf _, _ => le_rfl
  | node τ t0 t1, h => by
    simp only [bad]
    rcases hh : h (φ τ) with _ | _ | _
    · simp only
      have := mul_nonneg (sub_nonneg.2 hs1) (bad_nonneg hs0 hs1 φ t0 (Function.update h (φ τ) (some false)))
      have := mul_nonneg hs0 (bad_nonneg hs0 hs1 φ t1 (Function.update h (φ τ) (some true)))
      linarith
    · simp only
      have := mul_nonneg (sub_nonneg.2 hs1) (bad_nonneg hs0 hs1 φ t0 h)
      linarith
    · simp only
      exact zero_le_one

theorem graphE_le_bound {s B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (φ : V → C) :
    ∀ (t : DTree V ℝ) (h : C → Option Bool), Bdd B t → graphE s φ h t ≤ B
  | leaf _, _, hb => hb.2
  | node τ t0 t1, h, hb => by
    have i0 := fun h' ↦ graphE_le_bound hs0 hs1 φ t0 h' hb.1
    have i1 := fun h' ↦ graphE_le_bound hs0 hs1 φ t1 h' hb.2
    simp only [graphE]
    rcases hh : h (φ τ) with _ | _ | _
    · simp only
      have j0 := mul_le_mul_of_nonneg_left (i0 (Function.update h (φ τ) (some false)))
        (sub_nonneg.2 hs1)
      have j1 := mul_le_mul_of_nonneg_left (i1 (Function.update h (φ τ) (some true))) hs0
      nlinarith
    · simp only
      exact i0 h
    · simp only
      exact i1 h

/-- The coupling lemma: the graph model costs at most the tree model plus `B` times the charge
for the repeated images. -/
theorem graphE_le {s B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hB : 0 ≤ B) (φ : V → C) :
    ∀ (t : DTree V ℝ) (h : C → Option Bool), Bdd B t →
      graphE s φ h t ≤ treeE s t + B * bad s φ h t
  | leaf _, _, _ => by simp [graphE, treeE, bad]
  | node τ t0 t1, h, hb => by
    have i0 := fun h' ↦ graphE_le hs0 hs1 hB φ t0 h' hb.1
    have i1 := fun h' ↦ graphE_le hs0 hs1 hB φ t1 h' hb.2
    obtain ⟨a0, a0'⟩ := treeE_nonneg (V := V) hs0 hs1 hb.1
    obtain ⟨a1, a1'⟩ := treeE_nonneg (V := V) hs0 hs1 hb.2
    simp only [graphE, treeE, bad]
    rcases hh : h (φ τ) with _ | _ | _
    · simp only
      have j0 := mul_le_mul_of_nonneg_left (i0 (Function.update h (φ τ) (some false)))
        (sub_nonneg.2 hs1)
      have j1 := mul_le_mul_of_nonneg_left (i1 (Function.update h (φ τ) (some true))) hs0
      nlinarith
    · simp only
      have j0 := mul_le_mul_of_nonneg_left (i0 h) (sub_nonneg.2 hs1)
      have hle : s * graphE s φ h t0 ≤ s * B :=
        mul_le_mul_of_nonneg_left (graphE_le_bound hs0 hs1 φ t0 h hb.1) hs0
      have : 0 ≤ s * treeE s t1 := mul_nonneg hs0 a1
      nlinarith
    · simp only
      have j1 := i1 h
      have b1 := bad_nonneg hs0 hs1 φ t1 h
      have hle : graphE s φ h t1 ≤ B := graphE_le_bound hs0 hs1 φ t1 h hb.2
      have : 0 ≤ (1 - s) * treeE s t0 := mul_nonneg (sub_nonneg.2 hs1) a0
      have : 0 ≤ s * treeE s t1 := mul_nonneg hs0 a1
      nlinarith

section Reach

variable [DecidableEq V]

/-- Tree-model bound for the probability that `τ` is queried. -/
def reach (s : ℝ) (τ : V) : DTree V α → ℝ
  | leaf _ => 0
  | node σ t0 t1 => (if σ = τ then 1 else 0) + ((1 - s) * reach s τ t0 + s * reach s τ t1)

/-- Tree-model bound for the probability that `τ` is queried and answered `1`. -/
def reach1 (s : ℝ) (τ : V) : DTree V α → ℝ
  | leaf _ => 0
  | node σ t0 t1 => (if σ = τ then s else 0) + ((1 - s) * reach1 s τ t0 + s * reach1 s τ t1)

/-- Tree-model bound for the probability that `τ'` is queried, then `τ` is queried, and one of
the two answers is `1`. -/
def hit (s : ℝ) (τ' τ : V) : DTree V α → ℝ
  | leaf _ => 0
  | node σ t0 t1 => (if σ = τ' then (1 - s) * reach1 s τ t0 + s * reach s τ t1 else 0)
      + ((1 - s) * hit s τ' τ t0 + s * hit s τ' τ t1)

theorem reach_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : V) : ∀ t : DTree V α, 0 ≤ reach s τ t
  | leaf _ => le_rfl
  | node σ t0 t1 => by
    simp only [reach]
    have := mul_nonneg (sub_nonneg.2 hs1) (reach_nonneg hs0 hs1 τ t0)
    have := mul_nonneg hs0 (reach_nonneg hs0 hs1 τ t1)
    split_ifs <;> linarith

theorem reach1_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : V) :
    ∀ t : DTree V α, 0 ≤ reach1 s τ t
  | leaf _ => le_rfl
  | node σ t0 t1 => by
    simp only [reach1]
    have := mul_nonneg (sub_nonneg.2 hs1) (reach1_nonneg hs0 hs1 τ t0)
    have := mul_nonneg hs0 (reach1_nonneg hs0 hs1 τ t1)
    split_ifs <;> linarith

theorem hit_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ' τ : V) :
    ∀ t : DTree V α, 0 ≤ hit s τ' τ t
  | leaf _ => le_rfl
  | node σ t0 t1 => by
    simp only [hit]
    have := mul_nonneg (sub_nonneg.2 hs1) (hit_nonneg hs0 hs1 τ' τ t0)
    have := mul_nonneg hs0 (hit_nonneg hs0 hs1 τ' τ t1)
    have := mul_nonneg (sub_nonneg.2 hs1) (reach1_nonneg hs0 hs1 τ t0)
    have := mul_nonneg hs0 (reach_nonneg hs0 hs1 τ t1)
    split_ifs <;> linarith

/-- All the queries of the tree lie in `Q`. -/
def Within (Q : Finset V) : DTree V α → Prop
  | leaf _ => True
  | node τ t0 t1 => τ ∈ Q ∧ Within Q t0 ∧ Within Q t1

/-- The right-hand side of `bad_le`. -/
def badBound (s : ℝ) (φ : V → C) (Q : Finset V) (h : C → Option Bool) (t : DTree V α) : ℝ :=
  (∑ τ ∈ Q, if h (φ τ) = some true then reach s τ t else 0)
    + (∑ τ ∈ Q, if h (φ τ) = some false then reach1 s τ t else 0)
    + ∑ τ' ∈ Q, ∑ τ ∈ Q, if φ τ' = φ τ then hit s τ' τ t else 0

/-- The charge for the repeated images is bounded by tree-model probabilities. -/
theorem bad_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (φ : V → C) (Q : Finset V) :
    ∀ (t : DTree V α) (h : C → Option Bool), Within Q t → bad s φ h t ≤ badBound s φ Q h t
  | leaf _, _, _ => by simp [bad, badBound, reach, reach1, hit]
  | node σ t0 t1, h, hw => by
    have hσQ : σ ∈ Q := hw.1
    have hs1' := sub_nonneg.2 hs1
    have i0 := fun h' ↦ bad_le hs0 hs1 φ Q t0 h' hw.2.1
    have i1 := fun h' ↦ bad_le hs0 hs1 φ Q t1 h' hw.2.2
    -- the three sums are nonnegative
    have nA : ∀ (h' : C → Option Bool) (t : DTree V α),
        0 ≤ ∑ τ ∈ Q, if h' (φ τ) = some true then reach s τ t else 0 := fun h' t ↦
      Finset.sum_nonneg fun τ _ ↦ by split_ifs; exacts [reach_nonneg hs0 hs1 τ t, le_rfl]
    have nB : ∀ (h' : C → Option Bool) (t : DTree V α),
        0 ≤ ∑ τ ∈ Q, if h' (φ τ) = some false then reach1 s τ t else 0 := fun h' t ↦
      Finset.sum_nonneg fun τ _ ↦ by split_ifs; exacts [reach1_nonneg hs0 hs1 τ t, le_rfl]
    have nC : ∀ t : DTree V α, 0 ≤ ∑ τ' ∈ Q, ∑ τ ∈ Q, if φ τ' = φ τ then hit s τ' τ t else 0 := fun t ↦
      Finset.sum_nonneg fun τ' _ ↦ Finset.sum_nonneg fun τ _ ↦ by
        split_ifs; exacts [hit_nonneg hs0 hs1 τ' τ t, le_rfl]
    -- decomposition of the three sums at a node
    have key : ∀ (P : V → Prop) [DecidablePred P] (c : ℝ),
        (∑ τ ∈ Q, if P τ then (if σ = τ then c else 0) else 0) = if P σ then c else 0 := by
      intro P _ c
      rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hτ
        simp [Ne.symm hτ]
      · exact fun h ↦ absurd hσQ h
    have eA : ∀ h' : C → Option Bool,
        (∑ τ ∈ Q, if h' (φ τ) = some true then reach s τ (node σ t0 t1) else 0)
          = (if h' (φ σ) = some true then 1 else 0)
            + ((1 - s) * ∑ τ ∈ Q, (if h' (φ τ) = some true then reach s τ t0 else 0)
              + s * ∑ τ ∈ Q, if h' (φ τ) = some true then reach s τ t1 else 0) := by
      intro h'
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← key (fun τ ↦ h' (φ τ) = some true), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [reach]
      split_ifs <;> simp
    have eB : ∀ h' : C → Option Bool,
        (∑ τ ∈ Q, if h' (φ τ) = some false then reach1 s τ (node σ t0 t1) else 0)
          = (if h' (φ σ) = some false then s else 0)
            + ((1 - s) * ∑ τ ∈ Q, (if h' (φ τ) = some false then reach1 s τ t0 else 0)
              + s * ∑ τ ∈ Q, if h' (φ τ) = some false then reach1 s τ t1 else 0) := by
      intro h'
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← key (fun τ ↦ h' (φ τ) = some false), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [reach1]
      split_ifs <;> simp
    have eC : (∑ τ' ∈ Q, ∑ τ ∈ Q, if φ τ' = φ τ then hit s τ' τ (node σ t0 t1) else 0)
          = ((1 - s) * ∑ τ ∈ Q, (if φ σ = φ τ then reach1 s τ t0 else 0)
              + s * ∑ τ ∈ Q, if φ σ = φ τ then reach s τ t1 else 0)
            + ((1 - s) * ∑ τ' ∈ Q, ∑ τ ∈ Q, (if φ τ' = φ τ then hit s τ' τ t0 else 0)
              + s * ∑ τ' ∈ Q, ∑ τ ∈ Q, if φ τ' = φ τ then hit s τ' τ t1 else 0) := by
      have e1 : ((1 - s) * ∑ τ ∈ Q, (if φ σ = φ τ then reach1 s τ t0 else 0)
              + s * ∑ τ ∈ Q, if φ σ = φ τ then reach s τ t1 else 0)
          = ∑ τ' ∈ Q, if σ = τ' then ∑ τ ∈ Q, (if φ τ' = φ τ then
              (1 - s) * reach1 s τ t0 + s * reach s τ t1 else 0) else 0 := by
        rw [Finset.sum_ite_eq Q σ]
        simp only [hσQ, if_true]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        split_ifs <;> simp
      rw [e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      by_cases hσ : σ = τ'
      · rw [if_pos hσ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [hit, if_pos hσ]
        split_ifs <;> simp
      · rw [if_neg hσ, zero_add]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [hit, if_neg hσ]
        split_ifs <;> simp
    simp only [badBound, bad]
    rw [eA, eB, eC]
    have nR1 : 0 ≤ ∑ τ ∈ Q, (if φ σ = φ τ then reach1 s τ t0 else 0) :=
      Finset.sum_nonneg fun τ _ ↦ by split_ifs; exacts [reach1_nonneg hs0 hs1 τ t0, le_rfl]
    have nR : 0 ≤ ∑ τ ∈ Q, (if φ σ = φ τ then reach s τ t1 else 0) :=
      Finset.sum_nonneg fun τ _ ↦ by split_ifs; exacts [reach_nonneg hs0 hs1 τ t1, le_rfl]
    rcases hh : h (φ σ) with _ | _ | _
    · simp only [reduceCtorEq, if_false, zero_add]
      -- the updated histories
      have u0 := i0 (Function.update h (φ σ) (some false))
      have u1 := i1 (Function.update h (φ σ) (some true))
      simp only [badBound] at u0 u1
      have a0 : (∑ τ ∈ Q, if Function.update h (φ σ) (some false) (φ τ) = some true
          then reach s τ t0 else 0) = ∑ τ ∈ Q, if h (φ τ) = some true then reach s τ t0 else 0 := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases e : φ τ = φ σ
        · simp [e, hh]
        · simp [Function.update_of_ne e]
      have b0 : (∑ τ ∈ Q, if Function.update h (φ σ) (some false) (φ τ) = some false
          then reach1 s τ t0 else 0) = (∑ τ ∈ Q, if h (φ τ) = some false then reach1 s τ t0 else 0)
            + ∑ τ ∈ Q, if φ σ = φ τ then reach1 s τ t0 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases e : φ τ = φ σ
        · simp [e, hh]
        · simp [Function.update_of_ne e, Ne.symm e]
      have a1 : (∑ τ ∈ Q, if Function.update h (φ σ) (some true) (φ τ) = some true
          then reach s τ t1 else 0) = (∑ τ ∈ Q, if h (φ τ) = some true then reach s τ t1 else 0)
            + ∑ τ ∈ Q, if φ σ = φ τ then reach s τ t1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases e : φ τ = φ σ
        · simp [e, hh]
        · simp [Function.update_of_ne e, Ne.symm e]
      have b1 : (∑ τ ∈ Q, if Function.update h (φ σ) (some true) (φ τ) = some false
          then reach1 s τ t1 else 0) = ∑ τ ∈ Q, if h (φ τ) = some false then reach1 s τ t1 else 0 := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        by_cases e : φ τ = φ σ
        · simp [e, hh]
        · simp [Function.update_of_ne e]
      rw [a0, b0] at u0
      rw [a1, b1] at u1
      have := mul_le_mul_of_nonneg_left u0 hs1'
      have := mul_le_mul_of_nonneg_left u1 hs0
      linarith
    · simp only [reduceCtorEq, if_false, if_true, zero_add, Option.some.injEq]
      have u0 := i0 h
      simp only [badBound] at u0
      have := mul_le_mul_of_nonneg_left u0 hs1'
      have := mul_nonneg hs0 (nA h t1)
      have := mul_nonneg hs0 (nB h t1)
      have := mul_nonneg hs0 (nC t1)
      have := mul_nonneg hs1' nR1
      have := mul_nonneg hs0 nR
      linarith
    · simp only [if_true, Option.some.injEq, Bool.true_eq_false, if_false, zero_add]
      have := mul_nonneg hs1' (nA h t0)
      have := mul_nonneg hs0 (nA h t1)
      have := mul_nonneg hs1' (nB h t0)
      have := mul_nonneg hs0 (nB h t1)
      have := mul_nonneg hs1' (nC t0)
      have := mul_nonneg hs0 (nC t1)
      have := mul_nonneg hs1' nR1
      have := mul_nonneg hs0 nR
      linarith

end Reach

end DTree

end LatinAsymptotics
