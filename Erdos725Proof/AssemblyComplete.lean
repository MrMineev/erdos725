import Erdos725Proof.Identities

/-!
# Latin squares and Latin rectangles with one missing row

`L(n, n) = L(n - 1, n)`: a Latin rectangle with `n - 1` rows has exactly one completion
(Remark `rem:kn` of the paper). The proof uses the duality identities with `d = 1`: a `1`-regular
graph is the graph of a permutation and has exactly one decomposition into one perfect matching.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching

variable {n : ℕ}

/-- A `1`-regular bipartite graph has exactly one decomposition into one perfect matching. -/
theorem decompCount_one {B : Graph n} (hB : IsRegular 1 B) : decompCount 1 B = 1 := by
  classical
  have hex : ∀ c, ∃ s, (c, s) ∈ B := by
    intro c
    obtain ⟨p, hp⟩ := card_pos.mp (by rw [hB.1 c]; exact Nat.one_pos)
    simp only [colCells, mem_filter] at hp
    exact ⟨p.2, by rw [← hp.2]; exact hp.1⟩
  choose f hf using hex
  have huniq : ∀ c s, (c, s) ∈ B → s = f c := by
    intro c s hs
    have h := card_le_one.mp (hB.1 c).le (c, s) (by simp [colCells, hs]) (c, f c)
      (by simp [colCells, hf c])
    exact (Prod.mk.inj h).2
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := card_le_one.mp (hB.2 (f c)).le (c, f c) (by simp [symCells, hf c]) (c', f c)
      (by simp only [symCells, mem_filter, and_true]; rw [h]; exact hf c')
    exact (Prod.mk.inj h1).1
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ c, σ c = f c := fun c ↦ rfl
  rw [decompCount, card_eq_one]
  refine ⟨fun _ ↦ σ, ?_⟩
  ext R
  rw [mem_decomps, mem_singleton]
  constructor
  · rintro ⟨-, hs⟩
    funext r
    ext c
    have : (c, R r c) ∈ supp R := mem_supp.mpr ⟨r, rfl⟩
    rw [hs] at this
    rw [huniq c _ this, hσ]
  · rintro rfl
    have hL : IsLatin (fun _ : Fin 1 ↦ σ) := fun c r r' _ ↦ Subsingleton.elim r r'
    refine ⟨hL, eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_⟩
    · obtain ⟨-, hr⟩ := mem_supp.mp hp
      have h2 : p = (p.1, f p.1) := Prod.ext rfl (by rw [← hσ]; exact hr.symm)
      rw [h2]
      exact hf p.1
    · rw [hB.card_eq, (isRegular_supp hL).card_eq]

/-- **A Latin rectangle with `n - 1` rows has a unique completion:** `L(n, n) = L(n - 1, n)`
(Remark `rem:kn`). For `n = 0` both sides are `L(0, 0)`. -/
theorem L_self_eq_L_pred (n : ℕ) : Erdos725.L n n = Erdos725.L (n - 1) n := by
  rcases n with _ | m
  · rfl
  · have h := L_eq_sum_decompCount_compl (d := 1) (n := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h ⊢
    rw [L_square_eq_sum m 1, h]
    refine sum_congr rfl fun B hB ↦ ?_
    rw [decompCount_one (mem_regGraphs.mp hB), one_mul]

end Erdos725Proof
