import LatinAsymptotics.Upper.Sequential
import LatinAsymptotics.Upper.Beta

/-!
# Step 1 of the row bound: revealing the values in a uniformly random order

For a `Guess`, the geometric mean over all orders of the sequential probabilities is a
sub-probability distribution `Q`, and `-ln Q σ` is the sum over the points `u` of the average
cost of guessing `σ u`, where the set of revealed points is a mixture of Bernoulli sets.
-/

open Finset intervalIntegral

namespace LatinAsymptotics

theorem sum_fin_get {α : Type*} (l : List α) (h : α → ℝ) :
    ∑ i : Fin l.length, h (l.get i) = (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    show ∑ i : Fin (l.length + 1), h ((a :: l).get i) = (List.map h (a :: l)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

theorem list_sum_map_neg {α : Type*} (l : List α) (h : α → ℝ) :
    (l.map fun x ↦ -h x).sum = -(l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]

theorem exists_order_rule (g : Guess C S) (T : Finset (C → S))
    (hpos : ∀ σ ∈ T, ∀ u R, u ∉ R → 0 < g.ρ u R σ (σ u)) :
    ∃ Q : (C → S) → ℝ, (∀ σ, 0 ≤ Q σ) ∧ ∑ σ, Q σ ≤ 1 ∧ ∀ σ ∈ T, 0 < Q σ ∧
      -Real.log (Q σ) = ∑ u, ∫ s in (0 : ℝ)..1, ∑ R ∈ (univ.erase u).powerset,
        (1 - s) ^ R.card * s ^ (Fintype.card C - 1 - R.card)
          * -Real.log (g.ρ u R σ (σ u)) := by
  classical
  set L0 : List C := (univ : Finset C).toList with hL0
  have hL0nd : L0.Nodup := nodup_toList _
  have hL0len : L0.length = Fintype.card C := by rw [hL0, length_toList, card_univ]
  set perms := List.permutations' L0 with hperms
  have hmem : ∀ i : Fin perms.length, (perms.get i).Nodup ∧
      (perms.get i).length = Fintype.card C ∧ (perms.get i).toFinset = univ := by
    intro i
    have hp := List.mem_permutations'.1 (List.get_mem perms i)
    refine ⟨hp.nodup_iff.2 hL0nd, by rw [hp.length_eq, hL0len], ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp, hL0, toList_toFinset]
  have hN : perms.length = (Fintype.card C).factorial := by
    rw [hperms, ← (List.permutations_perm_permutations' L0).length_eq, List.length_permutations,
      hL0len]
  have hNpos : (0 : ℝ) < perms.length := by rw [hN]; exact_mod_cast Nat.factorial_pos _
  set P : Fin perms.length → (C → S) → ℝ := fun i σ ↦ g.seqProb ∅ (perms.get i) σ with hP
  have hP0 : ∀ i σ, 0 ≤ P i σ := fun i σ ↦ g.seqProb_nonneg _ _ _
  refine ⟨fun σ ↦ ∏ i, P i σ ^ ((perms.length : ℝ)⁻¹), fun σ ↦ prod_nonneg fun i _ ↦
    Real.rpow_nonneg (hP0 i σ) _, ?_, ?_⟩
  · -- AM-GM
    have hw : ∑ _i : Fin perms.length, (perms.length : ℝ)⁻¹ = 1 := by
      simp [hNpos.ne']
    calc ∑ σ, ∏ i, P i σ ^ ((perms.length : ℝ)⁻¹)
        ≤ ∑ σ, ∑ i, (perms.length : ℝ)⁻¹ * P i σ :=
          sum_le_sum fun σ _ ↦ Real.geom_mean_le_arith_mean_weighted univ _ _
            (fun _ _ ↦ inv_nonneg.2 hNpos.le) hw (fun i _ ↦ hP0 i σ)
      _ = ∑ i, (perms.length : ℝ)⁻¹ * ∑ σ, P i σ := by
          rw [sum_comm]; simp [mul_sum]
      _ ≤ ∑ _i : Fin perms.length, (perms.length : ℝ)⁻¹ * 1 :=
          sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (g.sum_seqProb_le_one _ (hmem i).1 (hmem i).2.1) (inv_nonneg.2 hNpos.le)
      _ = 1 := by simp [hNpos.ne']
  · intro σ hσ
    have hPpos : ∀ i, 0 < P i σ := fun i ↦
      g.seqProb_pos σ (hpos σ hσ) _ ∅ (fun a _ ↦ notMem_empty a) (hmem i).1
    refine ⟨prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hPpos i) _, ?_⟩
    rw [Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (hPpos i) _).ne')]
    have hlog : ∀ i, Real.log (P i σ ^ ((perms.length : ℝ)⁻¹))
        = (perms.length : ℝ)⁻¹ * ∑ u, Real.log (g.ρ u (before u (perms.get i)) σ (σ u)) := by
      intro i
      rw [Real.log_rpow (hPpos i), hP]
      simp only
      rw [g.log_seqProb σ (hpos σ hσ) _ ∅ (fun a _ ↦ notMem_empty a) (hmem i).1, (hmem i).2.2]
      simp
    simp only [hlog]
    rw [← mul_sum, sum_comm, ← neg_mul, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    set Lu : List C := (univ.erase u).toList with hLu
    have hLund : Lu.Nodup := nodup_toList _
    have huLu : u ∉ Lu := by simp [hLu]
    have hcard : Fintype.card C - 1 + 1 = Fintype.card C :=
      Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨u⟩)
    have hLulen : Lu.length = Fintype.card C - 1 := by
      rw [hLu, length_toList, card_erase_of_mem (mem_univ u), card_univ]
    have hperm : L0.Perm (Lu ++ [u]) := by
      refine List.perm_of_nodup_nodup_toFinset_eq hL0nd ?_ ?_
      · rw [List.nodup_append]
        exact ⟨hLund, List.nodup_singleton u, fun a ha b hb ↦ by
          rw [List.mem_singleton] at hb; subst hb; exact fun h ↦ huLu (h ▸ ha)⟩
      · ext x
        by_cases hx : x = u <;> simp [hL0, hLu, hx]
    have hsum := avg_before_eq_integral u Lu hLund huLu (fun R ↦ -Real.log (g.ρ u R σ (σ u)))
    rw [hLulen, hcard] at hsum
    rw [hLu, toList_toFinset] at hsum
    rw [← hsum, sum_fin_get perms (fun l ↦ Real.log (g.ρ u (before u l) σ (σ u))),
      (hperm.permutations'.map _).sum_eq, list_sum_map_neg, hN]
    ring

end LatinAsymptotics
