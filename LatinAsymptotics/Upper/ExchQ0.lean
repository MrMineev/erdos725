import LatinAsymptotics.Upper.ExchQ
import LatinAsymptotics.Intercalates

/-!
# Exchangeability: the bound for `Q⁰` (Lemma "exch" of the paper), counting form
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- Triples `(m, u, y)`, `y ≠ u`, such that the rows `m` and `rowOf X u (X m y)` and the columns
`u`, `y` form an intercalate. -/
noncomputable def icTriples (X : Rect n n) : Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun t ↦ t.2.2 ≠ t.2.1 ∧ bRow X t.1 t.2.1 t.2.2 = bRow X t.1 t.2.2 t.2.1

theorem card_icTriples_le (X : Rect n n) : (icTriples X).card ≤ 4 * intercalates X.1 := by
  classical
  let S := (univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun q ↦
    q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧
      X.1 q.1.1 q.2.1 = X.1 q.1.2 q.2.2 ∧ X.1 q.1.1 q.2.2 = X.1 q.1.2 q.2.1
  let g : Fin n × Fin n × Fin n → ((Fin n × Fin n) × (Fin n × Fin n)) × Bool × Bool := fun t ↦
    ((if t.1 < bRow X t.1 t.2.1 t.2.2 then (t.1, bRow X t.1 t.2.1 t.2.2)
        else (bRow X t.1 t.2.1 t.2.2, t.1),
      if t.2.1 < t.2.2 then (t.2.1, t.2.2) else (t.2.2, t.2.1)),
      decide (t.1 < bRow X t.1 t.2.1 t.2.2), decide (t.2.1 < t.2.2))
  let h : ((Fin n × Fin n) × (Fin n × Fin n)) × Bool × Bool → Fin n × Fin n × Fin n := fun p ↦
    (if p.2.1 then p.1.1.1 else p.1.1.2, if p.2.2 then p.1.2.1 else p.1.2.2,
      if p.2.2 then p.1.2.2 else p.1.2.1)
  have hgh : ∀ t, h (g t) = t := by
    rintro ⟨m, u, y⟩
    simp only [h, g]
    by_cases h1 : m < bRow X m u y <;> by_cases h2 : u < y <;> simp [h1, h2]
  have hcard : (S ×ˢ (univ : Finset (Bool × Bool))).card = 4 * intercalates X.1 := by
    rw [card_product, mul_comm]; rfl
  rw [← hcard]
  refine card_le_card_of_injOn g ?_ fun t _ t' _ e ↦ by rw [← hgh t, ← hgh t', e]
  rintro ⟨m, u, y⟩ ht
  have ht := (mem_filter.1 (mem_coe.1 ht)).2
  obtain ⟨hyu, hf⟩ := ht
  simp only at hyu hf
  have e1 : X.1 (bRow X m u y) u = X.1 m y := apply_rowOf X u _
  have e2 : X.1 (bRow X m u y) y = X.1 m u := by rw [hf]; exact apply_rowOf X y _
  have hfm : bRow X m u y ≠ m := fun h' ↦ hyu (X.2.1 m (by rw [h'] at e1; exact e1.symm))
  refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩)
  by_cases h1 : m < bRow X m u y <;> by_cases h2 : u < y
  · simp only [g, if_pos h1, if_pos h2]
    exact ⟨h1, h2, e2.symm, e1.symm⟩
  · simp only [g, if_pos h1, if_neg h2]
    exact ⟨h1, lt_of_le_of_ne (not_lt.1 h2) hyu, e1.symm, e2.symm⟩
  · simp only [g, if_neg h1, if_pos h2]
    exact ⟨lt_of_le_of_ne (not_lt.1 h1) hfm, h2, e1, e2⟩
  · simp only [g, if_neg h1, if_neg h2]
    exact ⟨lt_of_le_of_ne (not_lt.1 h1) hfm, lt_of_le_of_ne (not_lt.1 h2) hyu, e2, e1⟩

/-- Pairs `(u, y)` counted by `Q⁰`. -/
noncomputable def Q0T (X : Rect n n) (k : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun t ↦ t.2 ≠ t.1 ∧ k < bRow X k t.1 t.2 ∧ k < bRow X k t.2 t.1

theorem card_perm_Q0 (X : Rect n n) (k m u y : Fin n) (hy : y ≠ u) :
    n ^ 3 * (univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m
        ∧ k < π.symm (bRow X m u y) ∧ k < π.symm (bRow X m y u)).card
      ≤ n.factorial * (n - k) ^ 2
        + if (m, u, y) ∈ icTriples X then n * (n.factorial * (n - k)) else 0 := by
  set b := bRow X m u y with hb
  set c := bRow X m y u with hc
  have hset : (univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m
        ∧ k < π.symm b ∧ k < π.symm c)
      = univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m ∧ ∀ x ∈ ({b, c} : Finset (Fin n)),
          k < π.symm x := by
    ext π; simp
  rw [hset]
  by_cases hm : m ∈ ({b, c} : Finset (Fin n))
  · have : (univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m ∧
        ∀ x ∈ ({b, c} : Finset (Fin n)), k < π.symm x) = ∅ := by
      refine filter_eq_empty_iff.2 fun π _ h ↦ ?_
      have h1 := h.2 m hm
      rw [← h.1, Equiv.symm_apply_apply] at h1
      exact lt_irrefl _ h1
    rw [this]; simp
  · have h := card_perm_rows k m {b, c} hm
    by_cases hbc : b = c
    · have hmem : (m, u, y) ∈ icTriples X := mem_filter.2 ⟨mem_univ _, hy, hbc⟩
      rw [if_pos hmem]
      have hcard : ({b, c} : Finset (Fin n)).card = 1 := by rw [hbc]; simp
      rw [hcard] at h
      calc n ^ 3 * _ = n * (n ^ (1 + 1) * _) := by ring
        _ ≤ n * (n.factorial * (n - k) ^ 1) := Nat.mul_le_mul_left _ h
        _ = n * (n.factorial * (n - k)) := by rw [pow_one]
        _ ≤ _ := Nat.le_add_left _ _
    · rw [card_pair hbc] at h
      exact h.trans (Nat.le_add_right _ _)

theorem sum_perm_card_Q0T (X : Rect n n) (k : Fin n) :
    n ^ 2 * ∑ π : Equiv.Perm (Fin n), (Q0T (permRows π X) k).card
      ≤ n.factorial * (n ^ 2 * (n - k) ^ 2 + 4 * intercalates X.1 * (n - k)) := by
  classical
  let P : Equiv.Perm (Fin n) → Fin n × Fin n × Fin n → Prop := fun π t ↦
    t.2.2 ≠ t.2.1 ∧ π k = t.1 ∧ k < π.symm (bRow X t.1 t.2.1 t.2.2)
      ∧ k < π.symm (bRow X t.1 t.2.2 t.2.1)
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (Q0T (permRows π X) k).card = (univ.filter fun t ↦ P π t).card := by
    intro π
    refine card_bij' (fun t _ ↦ (π k, t.1, t.2)) (fun t _ ↦ (t.2.1, t.2.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Q0T, mem_filter, mem_univ, true_and, permRows_apply, bRow,
        rowOf_permRows] at ht
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [P, bRow]
      exact ⟨ht.1, trivial, ht.2.1, ht.2.2⟩
    · intro t ht
      simp only [mem_filter, mem_univ, true_and, P] at ht
      simp only [Q0T, mem_filter, mem_univ, true_and, permRows_apply, bRow,
        rowOf_permRows, ht.2.1]
      exact ⟨ht.1, ht.2.2.1, ht.2.2.2⟩
    · intro t _; simp
    · intro t ht
      simp only [mem_filter, mem_univ, true_and, P] at ht
      simp [ht.2.1]
  have h2 : ∑ π : Equiv.Perm (Fin n), (Q0T (permRows π X) k).card
      = ∑ t : Fin n × Fin n × Fin n, (univ.filter fun π ↦ P π t).card := by
    simp_rw [h1, card_filter]
    exact sum_comm
  have hn : 0 < n := Fin.pos k
  have h3 : ∀ t : Fin n × Fin n × Fin n, n ^ 3 * (univ.filter fun π ↦ P π t).card
      ≤ n.factorial * (n - k) ^ 2
        + if t ∈ icTriples X then n * (n.factorial * (n - k)) else 0 := by
    intro t
    by_cases hR : t.2.2 ≠ t.2.1
    · have hset : (univ.filter fun π ↦ P π t) = univ.filter fun π : Equiv.Perm (Fin n) ↦
          π k = t.1 ∧ k < π.symm (bRow X t.1 t.2.1 t.2.2)
            ∧ k < π.symm (bRow X t.1 t.2.2 t.2.1) := by
        ext π; simp [P, hR]
      rw [hset]
      exact card_perm_Q0 X k t.1 t.2.1 t.2.2 hR
    · have : (univ.filter fun π ↦ P π t) = ∅ :=
        filter_eq_empty_iff.2 fun π _ h ↦ hR h.1
      rw [this]; simp
  refine Nat.le_of_mul_le_mul_left ?_ hn
  rw [h2, ← mul_assoc, mul_sum]
  calc ∑ t, n * n ^ 2 * (univ.filter fun π ↦ P π t).card
      ≤ ∑ t : Fin n × Fin n × Fin n, (n.factorial * (n - k) ^ 2
          + if t ∈ icTriples X then n * (n.factorial * (n - k)) else 0) :=
        sum_le_sum fun t _ ↦ by
          have := h3 t
          rwa [show n ^ 3 = n * n ^ 2 by ring] at this
    _ = n ^ 3 * (n.factorial * (n - k) ^ 2)
          + (icTriples X).card * (n * (n.factorial * (n - k))) := by
        rw [sum_add_distrib, sum_const, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
          card_univ]
        simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ n ^ 3 * (n.factorial * (n - k) ^ 2)
          + 4 * intercalates X.1 * (n * (n.factorial * (n - k))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_icTriples_le X)) _
    _ = n * (n.factorial * (n ^ 2 * (n - k) ^ 2 + 4 * intercalates X.1 * (n - k))) := by ring

/-- `Q⁰(G_k, σ_k)` for the row `k` of the Latin square `X`. -/
noncomputable def Q0row (X : Rect n n) (k : Fin n) : ℕ :=
  ∑ u, (leftover (trunc X k k.2.le).1).c0 (rowEquiv X k) u

theorem Q0row_le (X : Rect n n) (k : Fin n) : Q0row X k ≤ (Q0T X k).card := by
  classical
  set σ := rowEquiv X k
  unfold Q0row BGraph.c0
  simp_rw [← card_sigma]
  refine card_le_card_of_injOn (fun p ↦ (p.1, p.2)) ?_ ?_
  · rintro ⟨u, x⟩ hp
    simp only [coe_sigma, coe_univ, Set.mem_sigma_iff, Set.mem_univ, mem_coe, true_and, mem_inter,
      mem_erase, mem_image, BGraph.nbrC, BGraph.nbrS, mem_filter, mem_univ, ne_eq] at hp
    obtain ⟨⟨w', ⟨hw'u, hw'⟩, hx⟩, hxu, hxadj⟩ := hp
    have hw'x : w' = X.1 k x := by rw [← hx]; exact (Equiv.apply_symm_apply σ w').symm
    subst hw'x
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, hxu, ?_, ?_⟩)
    · exact lt_rowOf hw' fun h ↦ hw'u h.symm
    · exact lt_rowOf hxadj fun h ↦ hxu (X.2.1 k h)
  · rintro ⟨u, x⟩ - ⟨u', x'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- **Lemma "exch", second part**: `E Q⁰(G_k, σ_k) ≤ d^2 + 4 d E I(X) / n^2` for a uniformly
random Latin square, multiplied by `n^2 L`. -/
theorem sum_Q0row_le (k : Fin n) :
    (n : ℝ) ^ 2 * ∑ X : Rect n n, (Q0row X k : ℝ)
      ≤ (n : ℝ) ^ 2 * ((n - k : ℕ) : ℝ) ^ 2 * Erdos725.L n n
        + 4 * ((n - k : ℕ) : ℝ) * ∑ X : Rect n n, (intercalates X.1 : ℝ) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  refine le_of_mul_le_mul_left ?_ hf
  rw [mul_left_comm, sum_rect_eq_sum_perm]
  have hL : (Erdos725.L n n : ℝ) = ∑ _X : Rect n n, (1 : ℝ) := by
    simp [Erdos725.L, Nat.card_eq_fintype_card]
  rw [hL, mul_sum, mul_sum, mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun X _ ↦ ?_
  have h1 : ∑ π : Equiv.Perm (Fin n), (Q0row (permRows π X) k : ℝ)
      ≤ ∑ π : Equiv.Perm (Fin n), ((Q0T (permRows π X) k).card : ℝ) :=
    sum_le_sum fun π _ ↦ by exact_mod_cast Q0row_le _ k
  have h2 := sum_perm_card_Q0T X k
  have h3 : (n : ℝ) ^ 2 * (∑ π : Equiv.Perm (Fin n), ((Q0T (permRows π X) k).card : ℝ))
      ≤ ((n.factorial * (n ^ 2 * (n - k) ^ 2 + 4 * intercalates X.1 * (n - k)) : ℕ) : ℝ) := by
    exact_mod_cast h2
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h3.trans (le_of_eq ?_))
  push_cast
  ring

/-- The pointwise bound `Q⁰ ≤ n (d - 1)`. -/
theorem Q0row_le_mul (X : Rect n n) (k : Fin n) : Q0row X k ≤ n * (n - k - 1) := by
  unfold Q0row
  have : ∀ u ∈ (univ : Finset (Fin n)),
      (leftover (trunc X k k.2.le).1).c0 (rowEquiv X k) u ≤ n - k - 1 := by
    intro u _
    refine (card_le_card inter_subset_left).trans (card_image_le.trans ?_)
    rw [card_erase_of_mem, leftover_nbrC_card (trunc X k k.2.le).2]
    exact mem_filter.2 ⟨mem_univ _, leftover_adj_row X k u⟩
  simpa using sum_le_sum this

end LatinAsymptotics
