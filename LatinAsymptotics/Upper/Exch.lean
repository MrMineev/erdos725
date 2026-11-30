import LatinAsymptotics.Upper.RowPerm

/-!
# Exchangeability (Lemma "exch" of the paper), counting form
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- The row of the edge `(u, X m y)`. -/
noncomputable def bRow (X : Rect n n) (m u y : Fin n) : Fin n := rowOf X u (X.1 m y)

/-- The row of the edge `(y, X a u)`. -/
noncomputable def cRow (X : Rect n n) (u y a : Fin n) : Fin n := rowOf X y (X.1 a u)

theorem card_perm_Q (X : Rect n n) (k m u y a : Fin n) (hy : y ≠ u)
    (hne : X.1 a u ≠ X.1 m y) :
    n ^ 4 * (univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m ∧ k < π.symm a
        ∧ k < π.symm (bRow X m u y) ∧ k < π.symm (cRow X u y a)).card
      ≤ n.factorial * (n - k) ^ 3
        + if bRow X m u y = cRow X u y a then n * (n.factorial * (n - k) ^ 2) else 0 := by
  set b := bRow X m u y with hb
  set c := cRow X u y a with hc
  have hab : a ≠ b := by
    intro h
    apply hne
    have : X.1 b u = X.1 m y := apply_rowOf X u _
    rw [h]; exact this
  have hac : a ≠ c := by
    intro h
    have h1 : X.1 c y = X.1 a u := apply_rowOf X y _
    rw [← h] at h1
    exact hy (X.2.1 a h1)
  have hset : (univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m ∧ k < π.symm a
        ∧ k < π.symm b ∧ k < π.symm c)
      = univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m ∧ ∀ x ∈ ({a, b, c} : Finset (Fin n)),
          k < π.symm x := by
    ext π; simp
  rw [hset]
  by_cases hm : m ∈ ({a, b, c} : Finset (Fin n))
  · have : (univ.filter fun π : Equiv.Perm (Fin n) ↦ π k = m ∧
        ∀ x ∈ ({a, b, c} : Finset (Fin n)), k < π.symm x) = ∅ := by
      refine filter_eq_empty_iff.2 fun π _ h ↦ ?_
      have h1 := h.2 m hm
      rw [← h.1, Equiv.symm_apply_apply] at h1
      exact lt_irrefl _ h1
    rw [this]; simp
  · have h := card_perm_rows k m {a, b, c} hm
    by_cases hbc : b = c
    · rw [if_pos hbc]
      have hcard : ({a, b, c} : Finset (Fin n)).card = 2 := by
        rw [hbc]; simp [hac]
      rw [hcard] at h
      calc n ^ 4 * _ = n * (n ^ (2 + 1) * _) := by ring
        _ ≤ n * (n.factorial * (n - k) ^ 2) := Nat.mul_le_mul_left _ h
        _ ≤ _ := Nat.le_add_left _ _
    · have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      rw [hcard] at h
      exact h.trans (Nat.le_add_right _ _)

/-- Triples `(u, y, a)`: with `w' = X k y` and `w = X a u`, the edges `(u, w')`, `(u, w)`,
`(y, w)` lie in rows after `k`. They parametrize the triples counted by `Q`. -/
noncomputable def QT (X : Rect n n) (k : Fin n) : Finset (Fin n × Fin n × Fin n) :=
  univ.filter fun t ↦ t.2.1 ≠ t.1 ∧ X.1 t.2.2 t.1 ≠ X.1 k t.2.1 ∧ k < t.2.2
    ∧ k < bRow X k t.1 t.2.1 ∧ k < cRow X t.1 t.2.1 t.2.2

theorem sum_perm_card_QT (X : Rect n n) (k : Fin n) :
    ∑ π : Equiv.Perm (Fin n), (QT (permRows π X) k).card
      ≤ n.factorial * ((n - k) ^ 3 + (n - k) ^ 2) := by
  classical
  let R : Fin n × Fin n × Fin n × Fin n → Prop := fun t ↦
    t.2.2.1 ≠ t.2.1 ∧ X.1 t.2.2.2 t.2.1 ≠ X.1 t.1 t.2.2.1
  let P : Equiv.Perm (Fin n) → Fin n × Fin n × Fin n × Fin n → Prop := fun π t ↦
    R t ∧ π k = t.1 ∧ k < π.symm t.2.2.2 ∧ k < π.symm (bRow X t.1 t.2.1 t.2.2.1)
      ∧ k < π.symm (cRow X t.2.1 t.2.2.1 t.2.2.2)
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (QT (permRows π X) k).card = (univ.filter fun t ↦ P π t).card := by
    intro π
    refine card_bij' (fun t _ ↦ (π k, t.1, t.2.1, π t.2.2))
      (fun t _ ↦ (t.2.1, t.2.2.1, π.symm t.2.2.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [QT, mem_filter, mem_univ, true_and, permRows_apply, bRow, cRow,
        rowOf_permRows] at ht
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      simp only [P, R, bRow, cRow, Equiv.symm_apply_apply]
      exact ⟨⟨ht.1, ht.2.1⟩, trivial, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
    · intro t ht
      simp only [mem_filter, mem_univ, true_and, P, R] at ht
      simp only [QT, mem_filter, mem_univ, true_and, permRows_apply, bRow, cRow,
        rowOf_permRows, Equiv.apply_symm_apply, ht.2.1]
      exact ⟨ht.1.1, ht.1.2, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
    · intro t _; simp
    · intro t ht
      simp only [mem_filter, mem_univ, true_and, P] at ht
      simp [ht.2.1]
  have h2 : ∑ π : Equiv.Perm (Fin n), (QT (permRows π X) k).card
      = ∑ t : Fin n × Fin n × Fin n × Fin n, (univ.filter fun π ↦ P π t).card := by
    simp_rw [h1, card_filter]
    exact sum_comm
  have hn : 0 < n := Fin.pos k
  set E := (univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun t ↦
    R t ∧ bRow X t.1 t.2.1 t.2.2.1 = cRow X t.2.1 t.2.2.1 t.2.2.2 with hE
  have h3 : ∀ t : Fin n × Fin n × Fin n × Fin n, n ^ 4 * (univ.filter fun π ↦ P π t).card
      ≤ n.factorial * (n - k) ^ 3 + if t ∈ E then n * (n.factorial * (n - k) ^ 2) else 0 := by
    intro t
    by_cases hR : R t
    · have := card_perm_Q X k t.1 t.2.1 t.2.2.1 t.2.2.2 hR.1 hR.2
      have hset : (univ.filter fun π ↦ P π t) = univ.filter fun π : Equiv.Perm (Fin n) ↦
          π k = t.1 ∧ k < π.symm t.2.2.2 ∧ k < π.symm (bRow X t.1 t.2.1 t.2.2.1)
            ∧ k < π.symm (cRow X t.2.1 t.2.2.1 t.2.2.2) := by
        ext π; simp [P, hR]
      rw [hset]
      refine this.trans (Nat.add_le_add_left ?_ _)
      simp only [hE, mem_filter, mem_univ, true_and, hR]
      exact le_rfl
    · have : (univ.filter fun π ↦ P π t) = ∅ :=
        filter_eq_empty_iff.2 fun π _ h ↦ hR h.1
      rw [this]; simp
  have h4 : E.card ≤ n ^ 3 := by
    have : (univ : Finset (Fin n × Fin n × Fin n)).card = n ^ 3 := by
      simp [Fintype.card_prod]; ring
    rw [← this]
    refine card_le_card_of_injOn (fun t ↦ (t.1, t.2.1, t.2.2.1)) (fun _ _ ↦ mem_univ _) ?_
    intro t ht t' ht' h
    have ht := (mem_filter.1 (mem_coe.1 ht)).2
    have ht' := (mem_filter.1 (mem_coe.1 ht')).2
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1', h2', h3'⟩ := h
    have key : ∀ t : Fin n × Fin n × Fin n × Fin n,
        bRow X t.1 t.2.1 t.2.2.1 = cRow X t.2.1 t.2.2.1 t.2.2.2 →
        t.2.2.2 = rowOf X t.2.1 (X.1 (bRow X t.1 t.2.1 t.2.2.1) t.2.2.1) := by
      intro t h
      rw [h, cRow, apply_rowOf, rowOf_apply]
    have e1 := key t ht.2
    have e2 := key t' ht'.2
    rw [h1', h2', h3'] at e1
    refine Prod.ext h1' (Prod.ext h2' (Prod.ext h3' (e1.trans e2.symm)))
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hn 4)
  rw [h2, mul_sum]
  calc ∑ t, n ^ 4 * (univ.filter fun π ↦ P π t).card
      ≤ ∑ t : Fin n × Fin n × Fin n × Fin n, (n.factorial * (n - k) ^ 3
          + if t ∈ E then n * (n.factorial * (n - k) ^ 2) else 0) := sum_le_sum fun t _ ↦ h3 t
    _ = n ^ 4 * (n.factorial * (n - k) ^ 3) + E.card * (n * (n.factorial * (n - k) ^ 2)) := by
        rw [sum_add_distrib, sum_const, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
          card_univ]
        simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ n ^ 4 * (n.factorial * (n - k) ^ 3) + n ^ 3 * (n * (n.factorial * (n - k) ^ 2)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
    _ = n ^ 4 * (n.factorial * ((n - k) ^ 3 + (n - k) ^ 2)) := by ring

end LatinAsymptotics
