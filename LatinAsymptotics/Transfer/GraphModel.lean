import LatinAsymptotics.Transfer.Decision
import LatinAsymptotics.Upper.BernoulliMore

/-!
# The graph model is the Bernoulli model on the columns

If every column of `V` is revealed independently with probability `x`, and the query `τ` asks
whether the column `φ τ` is unrevealed, then the expectation of a decision tree is `graphE`
with `s = 1 - x`.
-/

open Finset

namespace LatinAsymptotics

namespace DTree

variable {W C : Type*} [DecidableEq C]

theorem graphE_node_none {s : ℝ} {φ : W → C} {h : C → Option Bool} {τ : W} (t0 t1 : DTree W ℝ)
    (hh : h (φ τ) = none) : graphE s φ h (node τ t0 t1)
      = (1 - s) * graphE s φ (Function.update h (φ τ) (some false)) t0
        + s * graphE s φ (Function.update h (φ τ) (some true)) t1 := by
  simp only [graphE, hh]

theorem graphE_node_false {s : ℝ} {φ : W → C} {h : C → Option Bool} {τ : W} (t0 t1 : DTree W ℝ)
    (hh : h (φ τ) = some false) : graphE s φ h (node τ t0 t1) = graphE s φ h t0 := by
  simp only [graphE, hh]

theorem graphE_node_true {s : ℝ} {φ : W → C} {h : C → Option Bool} {τ : W} (t0 t1 : DTree W ℝ)
    (hh : h (φ τ) = some true) : graphE s φ h (node τ t0 t1) = graphE s φ h t1 := by
  simp only [graphE, hh]

theorem Eb_eval_eq_graphE (x : ℝ) (φ : W → C) : ∀ (t : DTree W ℝ) (h : C → Option Bool)
    (V : Finset C), (∀ c, h c = none ↔ c ∈ V) →
    Eb x V (fun B ↦ eval (fun τ ↦ decide (φ τ ∉ B ∧ h (φ τ) ≠ some false)) t)
      = graphE (1 - x) φ h t
  | leaf y, h, V, _ => by simp only [eval, graphE]; exact Eb_const x V y
  | node τ t0 t1, h, V, hV => by
    have h3 : h (φ τ) = none ∨ h (φ τ) = some false ∨ h (φ τ) = some true := by
      rcases h (φ τ) with _ | _ | _ <;> simp
    simp only [eval]
    rcases h3 with hh | hh | hh
    · have hc : φ τ ∈ V := (hV _).1 hh
      rw [graphE_node_none t0 t1 hh, Eb_erase x hc, sub_sub_cancel]
      have h0 : ∀ c, Function.update h (φ τ) (some false) c = none ↔ c ∈ V.erase (φ τ) := by
        intro c
        by_cases e : c = φ τ
        · subst e; simp
        · rw [Function.update_of_ne e, hV, mem_erase]; tauto
      have h1 : ∀ c, Function.update h (φ τ) (some true) c = none ↔ c ∈ V.erase (φ τ) := by
        intro c
        by_cases e : c = φ τ
        · subst e; simp
        · rw [Function.update_of_ne e, hV, mem_erase]; tauto
      rw [← Eb_eval_eq_graphE x φ t0 _ _ h0, ← Eb_eval_eq_graphE x φ t1 _ _ h1]
      congr 2
      · refine Eb_congr x _ fun U hU ↦ ?_
        rw [if_neg (by simp)]
        congr 1
        funext τ'
        by_cases e : φ τ' = φ τ
        · simp [e]
        · simp [e]
      · refine Eb_congr x _ fun U hU ↦ ?_
        have hU' : φ τ ∉ U := fun h' ↦ (mem_erase.1 (hU h')).1 rfl
        rw [if_pos (by simp [hU', hh])]
        congr 1
        funext τ'
        by_cases e : φ τ' = φ τ
        · simp [e, hU', hh]
        · simp [Function.update_of_ne e]
    · rw [graphE_node_false t0 t1 hh, ← Eb_eval_eq_graphE x φ t0 h V hV]
      refine Eb_congr x _ fun U _ ↦ ?_
      rw [if_neg (by simp [hh])]
    · rw [graphE_node_true t0 t1 hh, ← Eb_eval_eq_graphE x φ t1 h V hV]
      refine Eb_congr x _ fun U hU ↦ ?_
      have hU' : φ τ ∉ U := fun h' ↦ by
        have := (hV _).2 (hU h'); rw [hh] at this; exact absurd this (by simp)
      rw [if_pos (by simp [hU', hh])]

/-- The graph model for the column `u`: the other columns are revealed with probability `x`. -/
theorem Eb_eval_root [Fintype C] (x : ℝ) (φ : W → C) (u : C) (t : DTree W ℝ) :
    Eb x (univ.erase u) (fun B ↦ eval (fun τ ↦ decide (φ τ ∉ B)) t)
      = graphE (1 - x) φ (fun c ↦ if c = u then some true else none) t := by
  rw [← Eb_eval_eq_graphE x φ t _ (univ.erase u) (fun c ↦ by
    by_cases e : c = u <;> simp [e])]
  refine Eb_congr x _ fun U _ ↦ ?_
  congr 1
  funext τ
  by_cases e : φ τ = u <;> simp [e]

end DTree

end LatinAsymptotics
