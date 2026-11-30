import LatinAsymptotics.Transfer.TransferThm

/-!
# The tree model as independent answers

A decision tree which never repeats a query has the same expectation in the tree model as under
independent answers (`DTree.treeE_eq_Eb`). Hence `treeCost` is the expectation of the cost of
the cavity rule on the tree of words whose even reduced words of length at most `2 N` are open
independently with probability `s` (`treeCost_eq`); the exploration disappears.
-/

open Finset

namespace LatinAsymptotics

namespace DTree

variable {V α : Type*} [DecidableEq V]

/-- All the queries lie in `Q` and no query is repeated on a branch. -/
def Fresh : Finset V → DTree V α → Prop
  | _, leaf _ => True
  | Q, node τ t0 t1 => τ ∈ Q ∧ Fresh (Q.erase τ) t0 ∧ Fresh (Q.erase τ) t1

theorem Fresh.mono : ∀ {t : DTree V α} {Q Q' : Finset V}, Q ⊆ Q' → Fresh Q t → Fresh Q' t
  | leaf _, _, _, _, _ => trivial
  | node τ _ _, _, _, h, ht =>
    ⟨h ht.1, Fresh.mono (erase_subset_erase τ h) ht.2.1, Fresh.mono (erase_subset_erase τ h) ht.2.2⟩

theorem eval_congr_fresh : ∀ {t : DTree V α} {Q : Finset V}, Fresh Q t →
    ∀ {η η' : V → Bool}, (∀ τ ∈ Q, η τ = η' τ) → eval η t = eval η' t
  | leaf _, _, _, _, _, _ => rfl
  | node τ t0 t1, Q, ht, η, η', h => by
    simp only [eval]
    rw [h τ ht.1, eval_congr_fresh ht.2.1 (fun σ hσ ↦ h σ (mem_of_mem_erase hσ)),
      eval_congr_fresh ht.2.2 (fun σ hσ ↦ h σ (mem_of_mem_erase hσ))]

/-- The tree model is the model of independent answers. -/
theorem treeE_eq_Eb (s : ℝ) : ∀ (t : DTree V ℝ) (Q : Finset V), Fresh Q t →
    treeE s t = Eb s Q (fun U ↦ eval (fun τ ↦ decide (τ ∈ U)) t)
  | leaf x, Q, _ => by simp only [treeE, eval]; rw [Eb_const]
  | node τ t0 t1, Q, ht => by
    rw [Eb_erase s ht.1, treeE, treeE_eq_Eb s t0 _ ht.2.1, treeE_eq_Eb s t1 _ ht.2.2]
    have e1 : Eb s (Q.erase τ) (fun U ↦ eval (fun σ ↦ decide (σ ∈ insert τ U)) (node τ t0 t1))
        = Eb s (Q.erase τ) (fun U ↦ eval (fun σ ↦ decide (σ ∈ U)) t1) := by
      refine Eb_congr s _ fun U _ ↦ ?_
      simp only [eval, mem_insert, true_or, decide_true, if_true]
      refine eval_congr_fresh ht.2.2 fun σ hσ ↦ ?_
      have : σ ≠ τ := (mem_erase.1 hσ).1
      simp [this]
    have e0 : Eb s (Q.erase τ) (fun U ↦ eval (fun σ ↦ decide (σ ∈ U)) (node τ t0 t1))
        = Eb s (Q.erase τ) (fun U ↦ eval (fun σ ↦ decide (σ ∈ U)) t0) := by
      refine Eb_congr s _ fun U hU ↦ ?_
      have : τ ∉ U := fun h ↦ (mem_erase.1 (hU h)).1 rfl
      simp only [eval, this, decide_false, Bool.false_eq_true, if_false]
    rw [e1, e0]
    ring

theorem fresh_map {β : Type*} (F : α → β) : ∀ {t : DTree V α} {Q : Finset V}, Fresh Q t →
    Fresh Q (map F t)
  | leaf _, _, _ => trivial
  | node _ _ _, _, ht => ⟨ht.1, fresh_map F ht.2.1, fresh_map F ht.2.2⟩

theorem fresh_run (Req : V → Finset V) : ∀ (L : List V) (O : Finset V) (Q : Finset V),
    L.Nodup → (∀ τ ∈ L, τ ∈ Q) → Fresh Q (run Req L O)
  | [], _, _, _, _ => trivial
  | τ :: L, O, Q, hnd, hQ => by
    have hL : ∀ σ ∈ L, σ ∈ Q.erase τ := fun σ hσ ↦
      mem_erase.2 ⟨fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ hσ), hQ σ (List.mem_cons_of_mem _ hσ)⟩
    have hnd' := (List.nodup_cons.1 hnd).2
    simp only [run]
    split_ifs
    · exact ⟨hQ τ List.mem_cons_self, fresh_run Req L O _ hnd' hL,
        fresh_run Req L _ _ hnd' hL⟩
    · exact (fresh_run Req L O _ hnd' hL).mono (erase_subset _ _)

end DTree

variable {I : Type*} [Fintype I] [DecidableEq I] (o : I)

/-- The bounded part of the cost of the cavity rule for the answers `η`. -/
noncomputable def costT (r m : ℕ) (ε : ℝ) (η : List I → Bool) : ℝ :=
  if (availT o η).card ≤ m then -Real.log (guessT o η r m ε) else 0

theorem leafMain_final (η : List I → Bool) {N r : ℕ} (hr : r + 2 ≤ 2 * N) (m : ℕ) (ε : ℝ) :
    leafMain o r m ε (finalSet o η N) = costT o r m ε η := by
  have hav : availT o η = availT o (etaF o η N) :=
    filter_congr fun b _ ↦ avail_final o (p := []) (i := 0) List.isChain_nil rfl rfl (by omega)
      (mem_univ b)
  unfold leafMain costT availCard
  rw [guessT_final o η hr m ε, hav]
  rfl

/-- `treeCost` as an expectation over independent answers. -/
theorem treeCost_eq {d : ℕ} (o : Fin d) {N r : ℕ} (hr : r + 2 ≤ 2 * N) (m : ℕ) (ε s : ℝ) :
    treeCost o N r m ε s
      = Eb s (Lset N) (fun U ↦ costT o r m ε fun τ ↦ decide (τ ∈ U)) := by
  unfold treeCost
  rw [DTree.treeE_eq_Eb s _ (Lset N) (DTree.fresh_map _ (DTree.fresh_run (Req o) (Llist o N) ∅ _
    (nodup_Llist o N) fun τ hτ ↦ (mem_Llist o).1 hτ))]
  refine Eb_congr s _ fun U _ ↦ ?_
  rw [DTree.eval_map, DTree.eval_run]
  exact leafMain_final o _ hr m ε

end LatinAsymptotics
