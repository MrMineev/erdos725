import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic

/-!
# Counting cycles by walks

If every point `p` has at most `D` admissible successors `N p`, there are at most `|C| D^(ℓ-1)`
cyclic permutations with `ℓ` points all of whose steps are admissible.
-/

open Finset

namespace LatinAsymptotics

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Walks with `m` steps, as lists with the last point first. -/
def walks (N : C → Finset C) : ℕ → Finset (List C)
  | 0 => univ.image fun c ↦ [c]
  | m + 1 => (walks N m).biUnion fun l ↦ (l.head?.elim ∅ N).image (· :: l)

theorem card_walks_le (N : C → Finset C) {D : ℕ} (hN : ∀ p, (N p).card ≤ D) :
    ∀ m, (walks N m).card ≤ Fintype.card C * D ^ m
  | 0 => by simpa [walks] using card_image_le (s := (univ : Finset C)) (f := fun c ↦ [c])
  | m + 1 => by
    refine card_biUnion_le.trans ?_
    have : ∀ l ∈ walks N m, ((l.head?.elim ∅ N).image (· :: l)).card ≤ D := by
      intro l _
      refine card_image_le.trans ?_
      cases l with
      | nil => simp
      | cons p l => simpa using hN p
    refine (sum_le_sum this).trans ?_
    rw [sum_const, smul_eq_mul, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (card_walks_le N hN m)

/-- The orbit of `c` under `δ`, with `m` steps. -/
def orbitList (δ : Equiv.Perm C) (c : C) : ℕ → List C
  | 0 => [c]
  | m + 1 => (δ ^ (m + 1)) c :: orbitList δ c m

omit [Fintype C] [DecidableEq C] in
theorem head_orbitList (δ : Equiv.Perm C) (c : C) : ∀ m, (orbitList δ c m).head? = some ((δ ^ m) c)
  | 0 => rfl
  | _ + 1 => rfl

theorem orbitList_mem_walks (N : C → Finset C) (δ : Equiv.Perm C) (c : C) (hc : c ∈ δ.support)
    (hδ : ∀ p ∈ δ.support, δ p ∈ N p) : ∀ m, orbitList δ c m ∈ walks N m
  | 0 => by simp [walks, orbitList]
  | m + 1 => by
    refine mem_biUnion.2 ⟨orbitList δ c m, orbitList_mem_walks N δ c hc hδ m, ?_⟩
    rw [head_orbitList]
    refine mem_image.2 ⟨(δ ^ (m + 1)) c, ?_, rfl⟩
    have := hδ ((δ ^ m) c) (Equiv.Perm.pow_apply_mem_support.2 hc)
    simpa [pow_succ'] using this

omit [Fintype C] [DecidableEq C] in
theorem orbitList_inj {δ δ' : Equiv.Perm C} {c c' : C} :
    ∀ m, orbitList δ c m = orbitList δ' c' m → ∀ j ≤ m, (δ ^ j) c = (δ' ^ j) c'
  | 0, h, j, hj => by
    obtain rfl : j = 0 := by omega
    simpa [orbitList] using h
  | m + 1, h, j, hj => by
    simp only [orbitList, List.cons.injEq] at h
    rcases Nat.lt_or_ge j (m + 1) with hlt | hge
    · exact orbitList_inj m h.2 j (by omega)
    · obtain rfl : j = m + 1 := by omega
      exact h.1

/-- The cyclic permutations with `ℓ` points all of whose steps are admissible. -/
noncomputable def cycs (N : C → Finset C) (ℓ : ℕ) : Finset (Equiv.Perm C) :=
  open scoped Classical in
  univ.filter fun δ ↦ δ.IsCycle ∧ δ.support.card = ℓ ∧ ∀ p ∈ δ.support, δ p ∈ N p

theorem card_cycs_le (N : C → Finset C) {D : ℕ} (hN : ∀ p, (N p).card ≤ D) (ℓ : ℕ) :
    (cycs N ℓ).card ≤ Fintype.card C * D ^ (ℓ - 1) := by
  classical
  refine le_trans ?_ (card_walks_le N hN (ℓ - 1))
  have hmem : ∀ δ ∈ cycs N ℓ, δ.IsCycle ∧ δ.support.card = ℓ ∧ ∀ p ∈ δ.support, δ p ∈ N p :=
    fun δ h ↦ (mem_filter.1 h).2
  have hne : ∀ δ ∈ cycs N ℓ, δ.support.Nonempty := fun δ h ↦ by
    obtain ⟨c, hc, -⟩ := (hmem δ h).1
    exact ⟨c, Equiv.Perm.mem_support.2 hc⟩
  let F : Equiv.Perm C → List C := fun δ ↦
    if h : δ.support.Nonempty then orbitList δ h.choose (ℓ - 1) else []
  have hF : ∀ δ (h : δ ∈ cycs N ℓ), F δ = orbitList δ (hne δ h).choose (ℓ - 1) :=
    fun δ h ↦ dif_pos (hne δ h)
  refine card_le_card_of_injOn F ?_ ?_
  · intro δ hδ
    rw [mem_coe, hF δ hδ]
    exact orbitList_mem_walks N δ _ (hne δ hδ).choose_spec (hmem δ hδ).2.2 _
  · intro δ hδ δ' hδ' h
    have hδ := mem_coe.1 hδ
    have hδ' := mem_coe.1 hδ'
    rw [hF δ hδ, hF δ' hδ'] at h
    set c := (hne δ hδ).choose with hc
    set c' := (hne δ' hδ').choose with hc'
    have hcs : c ∈ δ.support := (hne δ hδ).choose_spec
    have hcs' : c' ∈ δ'.support := (hne δ' hδ').choose_spec
    have hj := orbitList_inj (ℓ - 1) h
    have hcc : c = c' := by simpa using hj 0 (Nat.zero_le _)
    have hℓ : 0 < ℓ := by
      rw [← (hmem δ hδ).2.1]; exact card_pos.2 (hne δ hδ)
    have ho : orderOf δ = ℓ := (hmem δ hδ).1.orderOf.trans (hmem δ hδ).2.1
    have ho' : orderOf δ' = ℓ := (hmem δ' hδ').1.orderOf.trans (hmem δ' hδ').2.1
    have hall : ∀ i : ℕ, (δ ^ i) c = (δ' ^ i) c := by
      intro i
      have h1 : δ ^ (i % ℓ) = δ ^ i := by rw [← ho]; exact pow_mod_orderOf δ i
      have h2 : δ' ^ (i % ℓ) = δ' ^ i := by rw [← ho']; exact pow_mod_orderOf δ' i
      rw [← h1, ← h2]
      have := hj (i % ℓ) (by have := Nat.mod_lt i hℓ; omega)
      rwa [← hcc] at this
    have key : ∀ x, x ∈ δ.support → δ x = δ' x := by
      intro x hx
      obtain ⟨i, hi⟩ := (hmem δ hδ).1.exists_pow_eq (Equiv.Perm.mem_support.1 hcs)
        (Equiv.Perm.mem_support.1 hx)
      have e1 : δ x = (δ ^ (i + 1)) c := by rw [pow_succ', Equiv.Perm.mul_apply, hi]
      have e2 : δ' x = (δ' ^ (i + 1)) c := by
        rw [pow_succ', Equiv.Perm.mul_apply, ← hall i, hi]
      rw [e1, e2, hall]
    have key' : ∀ x, x ∈ δ'.support → δ x = δ' x := by
      intro x hx
      obtain ⟨i, hi⟩ := (hmem δ' hδ').1.exists_pow_eq (Equiv.Perm.mem_support.1 hcs')
        (Equiv.Perm.mem_support.1 hx)
      rw [← hcc] at hi
      have e1 : δ x = (δ ^ (i + 1)) c := by
        rw [pow_succ', Equiv.Perm.mul_apply, hall i, hi]
      have e2 : δ' x = (δ' ^ (i + 1)) c := by rw [pow_succ', Equiv.Perm.mul_apply, hi]
      rw [e1, e2, hall]
    ext x
    by_cases hx : x ∈ δ.support
    · exact key x hx
    · by_cases hx' : x ∈ δ'.support
      · exact key' x hx'
      · rw [Equiv.Perm.notMem_support.1 hx, Equiv.Perm.notMem_support.1 hx']

end LatinAsymptotics
