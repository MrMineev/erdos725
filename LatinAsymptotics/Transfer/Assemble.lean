import LatinAsymptotics.Transfer.CollideCount
import LatinAsymptotics.Transfer.GraphModel

/-!
# The cost of an exploration in the graph and on the tree

For a bounded function `F` of the outcome of the guarded exploration, the expectation in the
graph model is at most the expectation in the tree model plus the charge for the repeated
columns (`graphE_run_le`).
-/

open Finset

namespace LatinAsymptotics

namespace DTree

variable {V C α : Type*} [DecidableEq C]

theorem graphE_map_add (s : ℝ) (φ : V → C) (F1 F2 : α → ℝ) :
    ∀ (t : DTree V α) (h : C → Option Bool),
      graphE s φ h (map (fun a ↦ F1 a + F2 a) t)
        = graphE s φ h (map F1 t) + graphE s φ h (map F2 t)
  | leaf _, _ => rfl
  | node τ t0 t1, h => by
    simp only [map]
    rcases hh : h (φ τ) with _ | _ | _
    · rw [graphE_node_none _ _ hh, graphE_node_none _ _ hh, graphE_node_none _ _ hh,
        graphE_map_add s φ F1 F2 t0, graphE_map_add s φ F1 F2 t1]
      ring
    · rw [graphE_node_false _ _ hh, graphE_node_false _ _ hh, graphE_node_false _ _ hh,
        graphE_map_add s φ F1 F2 t0]
    · rw [graphE_node_true _ _ hh, graphE_node_true _ _ hh, graphE_node_true _ _ hh,
        graphE_map_add s φ F1 F2 t1]

theorem bdd_map {B : ℝ} (F : α → ℝ) (hF : ∀ a, 0 ≤ F a ∧ F a ≤ B) :
    ∀ t : DTree V α, Bdd B (map F t)
  | leaf a => hF a
  | node _ t0 t1 => ⟨bdd_map F hF t0, bdd_map F hF t1⟩

end DTree

variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C] (o : I)

/-- Graph model against tree model for the guarded exploration. -/
theorem graphE_run_le {s B : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hB : 0 ≤ B) (φ : List I → C)
    (N : ℕ) (F : Finset (List I) → ℝ) (hF : ∀ O, 0 ≤ F O ∧ F O ≤ B) :
    DTree.graphE s φ (fun c ↦ if c = φ [] then some true else none)
        (DTree.map F (DTree.run (Req o) (Llist o N) ∅))
      ≤ DTree.treeE s (DTree.map F (DTree.run (Req o) (Llist o N) ∅))
        + B * (2 * ∑ x ∈ insert [] (Lset N) ×ˢ insert [] (Lset N), collW o s φ x) := by
  have h1 := DTree.graphE_le hs0 hs1 hB φ _ (fun c ↦ if c = φ [] then some true else none)
    (DTree.bdd_map F hF (DTree.run (Req o) (Llist o N) ∅))
  have h2 := DTree.bad_le hs0 hs1 φ (Lset N) _ (fun c ↦ if c = φ [] then some true else none)
    (DTree.within_map F _ (DTree.within_run (Req := Req o) (Llist o N) ∅
      (fun τ hτ ↦ (mem_Llist o).1 hτ)))
  rw [DTree.badBound_map] at h2
  have h3 := badBound_run_le o hs0 hs1 φ N
  have := mul_le_mul_of_nonneg_left (h2.trans h3) hB
  linarith

end LatinAsymptotics
