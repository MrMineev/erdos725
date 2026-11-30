import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-!
# The set of points before a given point in a uniformly random order

For a list `L` without repetitions and `u ∉ L`, summing `F (before u l)` over all orders `l` of
`L ++ [u]` gives `Σ_{R ⊆ L} |R|! (|L| - |R|)! F R`.
-/

open Finset

namespace LatinAsymptotics

variable {C : Type*} [DecidableEq C]

/-- The set of elements of a list that come before `u`. -/
def before (u : C) : List C → Finset C
  | [] => ∅
  | y :: l => if y = u then ∅ else insert y (before u l)

theorem before_subset (u : C) : ∀ l : List C, before u l ⊆ l.toFinset
  | [] => by simp [before]
  | y :: l => by
    unfold before
    split_ifs
    · exact empty_subset _
    · rw [List.toFinset_cons]
      exact insert_subset_insert _ (before_subset u l)

theorem notMem_before (u : C) (l : List C) : u ∉ before u l := by
  induction l with
  | nil => simp [before]
  | cons y l ih =>
    unfold before
    split_ifs with h
    · simp
    · simp only [mem_insert, not_or]
      exact ⟨fun h' ↦ h h'.symm, ih⟩

/-- Inserting `c` at all places of `l`. -/
theorem sum_before_permutations'Aux (u c : C) (hcu : c ≠ u) : ∀ (l : List C), l.Nodup → u ∈ l →
    c ∉ l → ∀ F : Finset C → ℝ,
    ((List.permutations'Aux c l).map fun l' ↦ F (before u l')).sum
      = ((before u l).card + 1) * F (insert c (before u l))
        + (l.length - (before u l).card : ℕ) * F (before u l)
  | [], _, hu, _, _ => by simp at hu
  | y :: ys, hnd, hu, hc, F => by
    have hnd' := List.nodup_cons.1 hnd
    have hcy : c ≠ y := fun h ↦ hc (h ▸ List.mem_cons_self)
    have hcys : c ∉ ys := fun h ↦ hc (List.mem_cons_of_mem _ h)
    simp only [List.permutations'Aux, List.map_cons, List.sum_cons, List.map_map]
    by_cases hyu : y = u
    · subst hyu
      have h1 : before y (c :: y :: ys) = {c} := by simp [before, hcy]
      have h2 : ∀ l', before y (y :: l') = ∅ := fun l' ↦ by simp [before]
      have h3 : (F ∘ before y) ∘ List.cons y = fun _ ↦ F ∅ := by
        funext l'; simp [h2]
      rw [h1]
      simp only [Function.comp_def] at h3 ⊢
      rw [h3, h2]
      simp [List.length_permutations'Aux]
    · have hu' : u ∈ ys := (List.mem_cons.1 hu).resolve_left (fun h ↦ hyu h.symm)
      have ih := sum_before_permutations'Aux u c hcu ys hnd'.2 hu' hcys (fun B ↦ F (insert y B))
      have h1 : before u (c :: y :: ys) = insert c (insert y (before u ys)) := by
        simp [before, hcu, hyu]
      have h2 : before u (y :: ys) = insert y (before u ys) := by simp [before, hyu]
      have h3 : (fun l' ↦ F (before u l')) ∘ List.cons y
          = fun l' ↦ F (insert y (before u l')) := by
        funext l'; simp [before, hyu]
      have hy : y ∉ before u ys := fun h ↦ hnd'.1 (List.mem_toFinset.1 (before_subset u ys h))
      have hle : (before u ys).card ≤ ys.length := by
        refine (card_le_card (before_subset u ys)).trans (List.toFinset_card_le ys)
      rw [h3, ih, h1, h2, card_insert_of_notMem hy, Finset.insert_comm c y, List.length_cons]
      have e : ((ys.length + 1 - ((before u ys).card + 1) : ℕ) : ℝ)
          = ((ys.length - (before u ys).card : ℕ) : ℝ) := by
        congr 1
        omega
      rw [e]
      push_cast
      ring

theorem sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun x ↦ ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- Summing over all orders of `L ++ [u]`. -/
theorem sum_before_permutations' (u : C) : ∀ (L : List C), L.Nodup → u ∉ L →
    ∀ F : Finset C → ℝ,
    ((List.permutations' (L ++ [u])).map fun l ↦ F (before u l)).sum
      = ∑ R ∈ L.toFinset.powerset, ((R.card.factorial * (L.length - R.card).factorial : ℕ) : ℝ) * F R
  | [], _, _, F => by simp [List.permutations', before]
  | c :: L, hnd, hu, F => by
    have hnd' := List.nodup_cons.1 hnd
    have hcu : c ≠ u := fun h ↦ hu (h ▸ List.mem_cons_self)
    have huL : u ∉ L := fun h ↦ hu (List.mem_cons_of_mem _ h)
    have hstep : ∀ l' ∈ List.permutations' (L ++ [u]),
        ((List.permutations'Aux c l').map fun l ↦ F (before u l)).sum
          = ((before u l').card + 1) * F (insert c (before u l'))
            + ((L.length + 1 - (before u l').card : ℕ) : ℝ) * F (before u l') := by
      intro l' hl'
      have hp := List.mem_permutations'.1 hl'
      have hnd'' : l'.Nodup := hp.nodup_iff.2 (by
        rw [List.nodup_append]
        exact ⟨hnd'.2, List.nodup_singleton u, fun a ha b hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ huL (h ▸ ha)⟩)
      have hul : u ∈ l' := hp.mem_iff.2 (by simp)
      have hcl : c ∉ l' := fun h ↦ by
        have := hp.mem_iff.1 h
        rw [List.mem_append, List.mem_singleton] at this
        exact this.elim hnd'.1 hcu
      have hlen : l'.length = L.length + 1 := by rw [hp.length_eq]; simp
      rw [sum_before_permutations'Aux u c hcu l' hnd'' hul hcl F, hlen]
    have e1 : List.permutations' (c :: L ++ [u])
        = (List.permutations' (L ++ [u])).flatMap (List.permutations'Aux c) := rfl
    rw [e1, sum_map_flatMap, List.map_congr_left hstep, List.sum_map_add,
      sum_before_permutations' u L hnd'.2 huL (fun B ↦ (B.card + 1) * F (insert c B)),
      sum_before_permutations' u L hnd'.2 huL
        (fun B ↦ ((L.length + 1 - B.card : ℕ) : ℝ) * F B),
      List.toFinset_cons, sum_powerset_insert (fun h ↦ hnd'.1 (List.mem_toFinset.1 h)), add_comm]
    congr 1
    · refine sum_congr rfl fun R hR ↦ ?_
      have hle : R.card ≤ L.length :=
        (card_le_card (mem_powerset.1 hR)).trans (List.toFinset_card_le L)
      rw [List.length_cons, ← mul_assoc]
      congr 1
      rw [Nat.succ_sub hle, Nat.factorial_succ]
      push_cast
      ring
    · refine sum_congr rfl fun R hR ↦ ?_
      have hcR : c ∉ R := fun h ↦ hnd'.1 (List.mem_toFinset.1 (mem_powerset.1 hR h))
      rw [card_insert_of_notMem hcR, List.length_cons, Nat.add_sub_add_right,
        Nat.factorial_succ, ← mul_assoc]
      congr 1
      push_cast
      ring

end LatinAsymptotics
