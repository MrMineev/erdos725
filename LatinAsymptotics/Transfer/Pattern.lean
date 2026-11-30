import LatinAsymptotics.Upper.ExchQ0
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Patterns and their copies in a Latin square

A pattern on `K` vertices is a finite set `T` of ordered pairs of distinct vertices whose
underlying graph is connected, and one more ordered pair `f ∉ T`. A copy of the pattern in the
row `k` of a Latin square `X` is an injective map `c : Fin K → Fin n` (columns) such that for
every pair `(a, b)` of the pattern the edge from the column `c a` to the symbol `X k (c b)` lies
in a row after `k`.

This file contains the definitions and two lemmas which do not use the order of the rows:
a copy is determined by one of its columns and by the rows of the edges of a connected set of
pairs (`eq_of_erow_eq`), and the exchange lemma for connected sets of pairs (`exists_exchange`).
-/

open Finset

namespace LatinAsymptotics

variable {n K : ℕ}

/-- The graph on `Fin K` of a set of ordered pairs. -/
def pairGraph (S : Finset (Fin K × Fin K)) : SimpleGraph (Fin K) :=
  SimpleGraph.fromRel fun a b ↦ (a, b) ∈ S

theorem pairGraph_adj {S : Finset (Fin K × Fin K)} {a b : Fin K} :
    (pairGraph S).Adj a b ↔ a ≠ b ∧ ((a, b) ∈ S ∨ (b, a) ∈ S) := Iff.rfl

/-- A pattern: a connected set `T` of ordered pairs and one more pair `f`. -/
structure Pattern (K : ℕ) where
  /-- The pairs of a connected spanning set. -/
  T : Finset (Fin K × Fin K)
  /-- The additional pair. -/
  f : Fin K × Fin K
  hT : ∀ e ∈ T, e.1 ≠ e.2
  hf : f.1 ≠ f.2
  hfT : f ∉ T
  conn : (pairGraph T).Connected

/-- All pairs of a pattern. -/
def Pattern.E (P : Pattern K) : Finset (Fin K × Fin K) := insert P.f P.T

theorem Pattern.ne_of_mem (P : Pattern K) {e : Fin K × Fin K} (he : e ∈ P.E) : e.1 ≠ e.2 := by
  rcases mem_insert.1 he with rfl | h
  · exact P.hf
  · exact P.hT e h

/-- The row of the edge from the column `c e.1` to the symbol `X m (c e.2)`. -/
noncomputable def erow (X : Rect n n) (m : Fin n) (c : Fin K → Fin n) (e : Fin K × Fin K) :
    Fin n :=
  rowOf X (c e.1) (X.1 m (c e.2))

theorem erow_permRows (π : Equiv.Perm (Fin n)) (X : Rect n n) (k : Fin n) (c : Fin K → Fin n)
    (e : Fin K × Fin K) : erow (permRows π X) k c e = π.symm (erow X (π k) c e) := by
  simp [erow, rowOf_permRows]

theorem erow_ne (X : Rect n n) (m : Fin n) {c : Fin K → Fin n} (hc : Function.Injective c)
    {e : Fin K × Fin K} (he : e.1 ≠ e.2) : erow X m c e ≠ m := by
  intro h
  rw [erow, rowOf_eq_iff] at h
  exact he (hc (X.2.1 m h))

/-- The copies of the pattern `P` in the row `k` of `X`. -/
noncomputable def copies (P : Pattern K) (X : Rect n n) (k : Fin n) : Finset (Fin K → Fin n) :=
  univ.filter fun c ↦ Function.Injective c ∧ ∀ e ∈ P.E, k < erow X k c e

/-- A map is determined by one value and the rows of the edges of a connected set of pairs. -/
theorem eq_of_erow_eq (X : Rect n n) (m : Fin n) {S : Finset (Fin K × Fin K)}
    (hS : (pairGraph S).Connected) {c c' : Fin K → Fin n} {v : Fin K} (hv : c v = c' v)
    (h : ∀ e ∈ S, erow X m c e = erow X m c' e) : c = c' := by
  have key : ∀ {a b : Fin K} (_ : (pairGraph S).Walk a b), c a = c' a → c b = c' b := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a x b hax _ ih =>
      intro ha
      refine ih ?_
      rcases (pairGraph_adj.1 hax).2 with hm | hm
      · have e := h _ hm
        simp only [erow] at e
        rw [← ha] at e
        have e2 := congrArg (fun r ↦ X.1 r (c a)) e
        simp only [apply_rowOf] at e2
        exact X.2.1 m e2
      · have e := h _ hm
        simp only [erow] at e
        rw [← ha] at e
        have e1 : X.1 (rowOf X (c x) (X.1 m (c a))) (c x) = X.1 m (c a) := apply_rowOf X _ _
        have e2 : X.1 (rowOf X (c' x) (X.1 m (c a))) (c' x) = X.1 m (c a) := apply_rowOf X _ _
        rw [← e] at e2
        exact X.2.1 _ (e1.trans e2.symm)
  funext w
  obtain ⟨p⟩ := hS.preconnected v w
  exact key p hv

/-- Exchange: if `T` is connected, `f ∉ T` and `g ∈ T` is not the reversed pair of `f`, then some
`g' ∈ T`, `g' ≠ g`, can be replaced by `f` keeping the set connected. -/
theorem exists_exchange (P : Pattern K) {g : Fin K × Fin K}
    (hgf : g ≠ (P.f.2, P.f.1)) :
    ∃ g' ∈ P.T, g' ≠ g ∧ (pairGraph (insert P.f (P.T.erase g'))).Connected := by
  classical
  set a := P.f.1 with ha
  set b := P.f.2 with hb
  have hfab : P.f = (a, b) := rfl
  have hab : a ≠ b := P.hf
  set H := pairGraph P.T with hH
  by_cases hadj : H.Adj a b
  · have hba : (b, a) ∈ P.T := by
      rcases (pairGraph_adj.1 hadj).2 with h | h
      · exact absurd (hfab ▸ h) P.hfT
      · exact h
    refine ⟨(b, a), hba, fun h ↦ hgf h.symm, P.conn.mono ?_⟩
    intro x y hxy
    obtain ⟨hne, h⟩ := pairGraph_adj.1 hxy
    refine pairGraph_adj.2 ⟨hne, ?_⟩
    rcases h with h | h
    · by_cases e : (x, y) = (b, a)
      · right
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact mem_insert_self _ _
      · exact Or.inl (mem_insert_of_mem (mem_erase.2 ⟨e, h⟩))
    · by_cases e : (y, x) = (b, a)
      · left
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact mem_insert_self _ _
      · exact Or.inr (mem_insert_of_mem (mem_erase.2 ⟨e, h⟩))
  · set H' := H ⊔ SimpleGraph.edge a b with hH'
    have hab' : H'.Adj a b := Or.inr ((SimpleGraph.edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
    have hle0 : H ≤ H'.deleteEdges {s(a, b)} := by
      intro x y h
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨Or.inl h, fun hs ↦ hadj ?_⟩
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hs) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    have hreach : (H'.deleteEdges {s(a, b)}).Reachable a b := (P.conn.preconnected a b).mono hle0
    obtain ⟨u, p, hp, -⟩ :=
      SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.1 ⟨hab', hreach⟩
    have hex : ∃ e ∈ p.edges, e ≠ s(a, b) ∧ e ≠ s(g.1, g.2) := by
      by_contra hcon
      push Not at hcon
      have hsub : p.edges.toFinset ⊆ {s(a, b), s(g.1, g.2)} := by
        intro e he
        rw [List.mem_toFinset] at he
        by_cases h1 : e = s(a, b)
        · simp [h1]
        · simp [hcon e he h1]
      have h1 := card_le_card hsub
      rw [List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges] at h1
      have h2 := hp.three_le_length
      have h3 : ({s(a, b), s(g.1, g.2)} : Finset (Sym2 (Fin K))).card ≤ 2 := card_le_two
      omega
    obtain ⟨e, hep, he1, he2⟩ := hex
    induction e using Sym2.ind with
    | _ x y =>
    have hmem : s(x, y) ∈ H'.edgeSet := p.edges_subset_edgeSet hep
    have hnb : ¬ H'.IsBridge s(x, y) := fun hbr ↦
      (SimpleGraph.isBridge_iff_forall_cycle_notMem hmem).1 hbr p hp hep
    have hconn := (P.conn.mono (le_sup_left : H ≤ H')).connected_delete_edge_of_not_isBridge hnb
    have hHxy : H.Adj x y := by
      rcases hmem with h | h
      · exact h
      · exact absurd ((SimpleGraph.adj_edge _ _).1 h).1.symm he1
    have hle : ∀ g' : Fin K × Fin K, s(g'.1, g'.2) = s(x, y) →
        H'.deleteEdges {s(x, y)} ≤ pairGraph (insert P.f (P.T.erase g')) := by
      intro g' hg' x' y' h
      rw [SimpleGraph.deleteEdges_adj] at h
      obtain ⟨h1, h2⟩ := h
      rcases h1 with h1 | h1
      · obtain ⟨hne, h1⟩ := pairGraph_adj.1 h1
        refine pairGraph_adj.2 ⟨hne, ?_⟩
        rcases h1 with h1 | h1
        · refine Or.inl (mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h2 ?_, h1⟩))
          rw [Set.mem_singleton_iff, ← hg', ← e]
        · refine Or.inr (mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ h2 ?_, h1⟩))
          rw [Set.mem_singleton_iff, ← hg', ← e]
          exact Sym2.eq_swap
      · obtain ⟨h1, hne⟩ := (SimpleGraph.edge_adj _ _ _ _).1 h1
        refine pairGraph_adj.2 ⟨hne, ?_⟩
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (mem_insert_self _ _)
        · exact Or.inr (mem_insert_self _ _)
    rcases (pairGraph_adj.1 hHxy).2 with h | h
    · exact ⟨(x, y), h, fun e ↦ he2 (by rw [← e]), hconn.mono (hle (x, y) rfl)⟩
    · exact ⟨(y, x), h, fun e ↦ he2 (by rw [← e]; exact Sym2.eq_swap),
        hconn.mono (hle (y, x) Sym2.eq_swap)⟩

end LatinAsymptotics
