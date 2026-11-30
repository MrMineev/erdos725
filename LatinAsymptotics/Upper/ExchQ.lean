import LatinAsymptotics.Upper.Exch

/-!
# Exchangeability: the bound `E Q ≤ d^3 + d^2` (Lemma "exch" of the paper), counting form
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- `Q(G_k, σ_k)` for the row `k` of the Latin square `X`. -/
noncomputable def Qrow (X : Rect n n) (k : Fin n) : ℕ :=
  ∑ u, ∑ w ∈ ((leftover (trunc X k k.2.le).1).nbrC u).erase (X.1 k u),
    (leftover (trunc X k k.2.le).1).cw (rowEquiv X k) u w

theorem lt_rowOf {X : Rect n n} {k c w : Fin n} (h : (leftover (trunc X k k.2.le).1).Adj c w)
    (hne : X.1 k c ≠ w) : k < rowOf X c w := by
  refine lt_of_le_of_ne ((leftover_adj_iff X k c w).1 h) fun h' ↦ hne ?_
  rw [h']; simp

theorem Qrow_le (X : Rect n n) (k : Fin n) : Qrow X k ≤ (QT X k).card := by
  classical
  set G := leftover (trunc X k k.2.le).1
  set σ := rowEquiv X k
  unfold Qrow BGraph.cw
  simp_rw [← card_sigma]
  refine card_le_card_of_injOn (fun p ↦ (p.1, p.2.2, rowOf X p.1 p.2.1)) ?_ ?_
  · rintro ⟨u, w, x⟩ hp
    simp only [coe_sigma, coe_univ, Set.mem_sigma_iff, Set.mem_univ, mem_coe, true_and, mem_inter,
      mem_erase, mem_image, BGraph.nbrC, BGraph.nbrS, mem_filter, mem_univ, ne_eq] at hp
    obtain ⟨⟨hwu, hw⟩, ⟨hxw, w', ⟨hw'u, hw'⟩, hx⟩, -, hxu, hxadj⟩ := hp
    have hw'x : w' = X.1 k x := by rw [← hx]; exact (Equiv.apply_symm_apply σ w').symm
    subst hw'x
    have hxw' : X.1 k x ≠ w := fun h ↦ hxw (by rw [← h]; exact (Equiv.symm_apply_apply σ x).symm)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, hxu, ?_, ?_, ?_, ?_⟩)
    · simpa using fun h ↦ hxw' h.symm
    · exact lt_rowOf hw fun h ↦ hwu h.symm
    · exact lt_rowOf hw' fun h ↦ hw'u h.symm
    · simpa [cRow] using lt_rowOf hxadj hxw'
  · rintro ⟨u, w, x⟩ - ⟨u', w', x'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have : w = w' := by
      have := congrArg (fun r ↦ X.1 r u) h3
      simpa using this
    subst this
    rfl

/-- **Lemma "exch", first part**: `E Q(G_k, σ_k) ≤ d^3 + d^2` for a uniformly random Latin
square. -/
theorem sum_Qrow_le (k : Fin n) :
    ∑ X : Rect n n, (Qrow X k : ℝ)
      ≤ (((n - k : ℕ) : ℝ) ^ 3 + ((n - k : ℕ) : ℝ) ^ 2) * Erdos725.L n n := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  refine le_of_mul_le_mul_left ?_ hf
  rw [sum_rect_eq_sum_perm]
  have hL : (Erdos725.L n n : ℝ) = ∑ _X : Rect n n, (1 : ℝ) := by
    simp [Erdos725.L, Nat.card_eq_fintype_card]
  rw [hL, mul_sum, mul_sum]
  refine sum_le_sum fun X _ ↦ ?_
  have h1 : ∑ π : Equiv.Perm (Fin n), (Qrow (permRows π X) k : ℝ)
      ≤ ∑ π : Equiv.Perm (Fin n), ((QT (permRows π X) k).card : ℝ) :=
    sum_le_sum fun π _ ↦ by exact_mod_cast Qrow_le _ k
  refine h1.trans ?_
  have h2 := sum_perm_card_QT X k
  have h3 : (∑ π : Equiv.Perm (Fin n), ((QT (permRows π X) k).card : ℝ))
      ≤ ((n.factorial * ((n - k) ^ 3 + (n - k) ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
  refine h3.trans (le_of_eq ?_)
  push_cast
  ring

end LatinAsymptotics
