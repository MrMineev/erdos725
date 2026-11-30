import LatinAsymptotics.Switching.Swap

/-!
# Chains of rows in two columns

For columns `c`, `c'` the successor of a row `r` is the row whose entry in column `c` is the
entry of `r` in column `c'`. A row without successor is an end, a row without predecessor is
a start. The rows reached from a start form a closed set containing exactly one end.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ} (R : PRect m n) (c c' : Fin n)

/-- The entry of `r` in column `c'` does not occur in column `c`. -/
def IsEnd (r : Fin m) : Prop := ¬ ∃ r', R r' c = R r c'

/-- The entry of `r` in column `c` does not occur in column `c'`. -/
def IsStart (r : Fin m) : Prop := ¬ ∃ r', R r' c' = R r c

open scoped Classical in
/-- The successor of a row, or the row itself if it is an end. -/
noncomputable def nxt (r : Fin m) : Fin m :=
  if h : ∃ r', R r' c = R r c' then h.choose else r

variable {R c c'}

theorem nxt_spec {r : Fin m} (h : ¬ IsEnd R c c' r) : R (nxt R c c' r) c = R r c' := by
  have h' : ∃ r', R r' c = R r c' := not_not.mp h
  simp only [nxt, dif_pos h']
  exact h'.choose_spec

theorem nxt_of_isEnd {r : Fin m} (h : IsEnd R c c' r) : nxt R c c' r = r := by
  simp only [nxt]
  rw [dif_neg h]

theorem nxt_eq_of_eq (hR : IsLatin R) {r r' : Fin m} (h : R r' c = R r c') :
    nxt R c c' r = r' :=
  hR c ((nxt_spec (R := R) (not_not.mpr ⟨r', h⟩)).trans h.symm)

theorem nxt_inj (hR : IsLatin R) {a b : Fin m} (ha : ¬ IsEnd R c c' a)
    (hb : ¬ IsEnd R c c' b) (h : nxt R c c' a = nxt R c c' b) : a = b := by
  apply hR c'
  simp only
  rw [← nxt_spec ha, ← nxt_spec hb, h]

theorem not_isStart_nxt {r : Fin m} (h : ¬ IsEnd R c c' r) : ¬ IsStart R c c' (nxt R c c' r) :=
  not_not.mpr ⟨r, (nxt_spec h).symm⟩

theorem iterate_nxt_of_isEnd {r : Fin m} (h : IsEnd R c c' r) (k : ℕ) :
    (nxt R c c')^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, nxt_of_isEnd h]

theorem iterate_nxt_eq_of_isEnd {r0 : Fin m} {a b : ℕ} (hab : a ≤ b)
    (hea : IsEnd R c c' ((nxt R c c')^[a] r0)) :
    (nxt R c c')^[b] r0 = (nxt R c c')^[a] r0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, Function.iterate_add_apply, iterate_nxt_of_isEnd hea]

/-- Along the chain of a start, rows are distinct until an end is reached. -/
theorem iterate_nxt_injOn (hR : IsLatin R) {r0 : Fin m} (h0 : IsStart R c c' r0) {N : ℕ}
    (hN : ∀ k < N, ¬ IsEnd R c c' ((nxt R c c')^[k] r0)) :
    ∀ a b, a < b → b ≤ N → (nxt R c c')^[a] r0 ≠ (nxt R c c')^[b] r0 := by
  intro a
  induction a with
  | zero =>
    intro b hab hb e
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [Function.iterate_zero, id, Function.iterate_succ_apply'] at e
    exact not_isStart_nxt (hN j (by omega)) (e ▸ h0)
  | succ a ih =>
    intro b hab hb e
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at e
    exact ih j (by omega) (by omega) (nxt_inj hR (hN a (by omega)) (hN j (by omega)) e)

/-- The chain of a start reaches an end within `m` steps. -/
theorem exists_isEnd (hR : IsLatin R) {r0 : Fin m} (h0 : IsStart R c c' r0) :
    ∃ k < m, IsEnd R c c' ((nxt R c c')^[k] r0) := by
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn (fun k ↦ (nxt R c c')^[k] r0) (range (m + 1) : Set ℕ) := by
    intro a ha b hb e
    simp only [coe_range, Set.mem_Iio] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact iterate_nxt_injOn hR h0 hcon a b h (by omega) e
    · exact iterate_nxt_injOn hR h0 hcon b a h (by omega) e.symm
  have := card_le_card_of_injOn (s := range (m + 1)) (t := (univ : Finset (Fin m)))
    (fun k ↦ (nxt R c c')^[k] r0) (fun _ _ ↦ mem_univ _) hinj
  simp at this

variable (R c c')

/-- The last row of the chain from `r0`. -/
noncomputable def endRow (r0 : Fin m) : Fin m := (nxt R c c')^[m] r0

open scoped Classical in
/-- The rows of the chain from `r0`. -/
noncomputable def chainRows (r0 : Fin m) : Finset (Fin m) :=
  univ.filter fun r ↦ ∃ k, (nxt R c c')^[k] r0 = r

variable {R c c'}

theorem mem_chainRows {r0 r : Fin m} :
    r ∈ chainRows R c c' r0 ↔ ∃ k, (nxt R c c')^[k] r0 = r := by
  classical simp [chainRows]

theorem self_mem_chainRows (r0 : Fin m) : r0 ∈ chainRows R c c' r0 :=
  mem_chainRows.mpr ⟨0, rfl⟩

theorem isEnd_endRow (hR : IsLatin R) {r0 : Fin m} (h0 : IsStart R c c' r0) :
    IsEnd R c c' (endRow R c c' r0) := by
  obtain ⟨k, hk, he⟩ := exists_isEnd hR h0
  have : endRow R c c' r0 = (nxt R c c')^[k] r0 := iterate_nxt_eq_of_isEnd hk.le he
  rwa [this]

theorem endRow_mem_chainRows (r0 : Fin m) : endRow R c c' r0 ∈ chainRows R c c' r0 :=
  mem_chainRows.mpr ⟨m, rfl⟩

/-- The only end in the chain is `endRow`. -/
theorem eq_endRow_of_isEnd (hR : IsLatin R) {r0 r : Fin m} (h0 : IsStart R c c' r0)
    (hr : r ∈ chainRows R c c' r0) (he : IsEnd R c c' r) : r = endRow R c c' r0 := by
  obtain ⟨k, rfl⟩ := mem_chainRows.mp hr
  obtain ⟨j, -, hj⟩ := exists_isEnd hR h0
  have h1 : ∀ a b, a ≤ b → IsEnd R c c' ((nxt R c c')^[a] r0) →
      (nxt R c c')^[b] r0 = (nxt R c c')^[a] r0 := fun a b hab hea ↦
    iterate_nxt_eq_of_isEnd hab hea
  have h2 : endRow R c c' r0 = (nxt R c c')^[j] r0 := by
    obtain ⟨j', hj', hj''⟩ := exists_isEnd hR h0
    rw [show endRow R c c' r0 = _ from h1 j' m hj'.le hj'']
    rcases le_total j j' with h | h
    · exact h1 j j' h hj
    · exact (h1 j' j h hj'').symm
  rw [h2]
  rcases le_total k j with h | h
  · exact (h1 k j h he).symm
  · exact h1 j k h hj

/-- The chain of a start is closed. -/
theorem closed_chainRows (hR : IsLatin R) {r0 : Fin m} (h0 : IsStart R c c' r0) :
    Closed R c c' (chainRows R c c' r0) := by
  have key : ∀ k r', R ((nxt R c c')^[k] r0) c = R r' c' → r' ∈ chainRows R c c' r0 := by
    intro k
    induction k with
    | zero =>
      intro r' e
      exact absurd (show ∃ r', R r' c' = R r0 c from ⟨r', e.symm⟩) h0
    | succ k ih =>
      intro r' e
      rw [Function.iterate_succ_apply'] at e
      by_cases hend : IsEnd R c c' ((nxt R c c')^[k] r0)
      · rw [nxt_of_isEnd hend] at e
        exact ih r' e
      · have h1 : nxt R c c' r' = nxt R c c' ((nxt R c c')^[k] r0) := nxt_eq_of_eq hR e
        have h2 : ¬ IsEnd R c c' r' := not_not.mpr ⟨_, e⟩
        rw [nxt_inj hR h2 hend h1]
        exact mem_chainRows.mpr ⟨k, rfl⟩
  intro r hr r' hr'
  obtain ⟨k, rfl⟩ := mem_chainRows.mp hr
  refine ⟨fun e ↦ hr' (key k r' e), fun e ↦ hr' ?_⟩
  have h1 : nxt R c c' ((nxt R c c')^[k] r0) = r' := nxt_eq_of_eq hR e.symm
  exact mem_chainRows.mpr ⟨k + 1, by rw [Function.iterate_succ_apply', h1]⟩

end LatinAsymptotics.Switching
