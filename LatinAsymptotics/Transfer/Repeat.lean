import LatinAsymptotics.Transfer.Words
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A repeated column in the exploration gives an additional edge

Contract the matching `ρ o`: every word of the exploration other than the root has a parent
(`par`) and an ordered pair of columns (`wedge`), such that the column `(wedge v).1` is joined by
a matching `ρ j`, `j ≠ o`, to the partner of `(wedge v).2`. If a parent-closed set `A` of words
has two words at the same column, then the pair of one word can be deleted and all the columns
of `A` remain connected by the other pairs (`exists_extra`).
-/

open Finset

namespace LatinAsymptotics

variable {I C S : Type*} [DecidableEq I] [DecidableEq C] (ρ : I → C ≃ S) (o : I) (u : C)

/-- The parent of a column word. -/
def par : List I → List I
  | b :: a :: p => if b = o ∨ a = o then p else o :: a :: p
  | _ => []

omit [DecidableEq C] in
theorem par_cons_cons (b a : I) (p : List I) :
    par o (b :: a :: p) = if b = o ∨ a = o then p else o :: a :: p := rfl

/-- The ordered pair of columns of a column word. -/
def wedge (v : List I) : C × C :=
  if v.head? = some o then (posC ρ u (par o v), posC ρ u v) else (posC ρ u v, posC ρ u (par o v))

/-- The graph on the columns of a set of ordered pairs. -/
def pg (T : Finset (C × C)) : SimpleGraph C := SimpleGraph.fromRel fun x y ↦ (x, y) ∈ T

omit [DecidableEq C] in
theorem pg_mono {T T' : Finset (C × C)} (h : T ⊆ T') : pg T ≤ pg T' := by
  intro x y hxy
  exact ⟨hxy.1, hxy.2.imp (fun e ↦ h e) (fun e ↦ h e)⟩

/-- The pairs of the words of `A`. -/
def wedges (A : Finset (List I)) : Finset (C × C) := (A.erase []).image (wedge ρ o u)

/-- `A` contains the root and the parents of its words, which are reduced. -/
def Closed (A : Finset (List I)) : Prop :=
  [] ∈ A ∧ ∀ v ∈ A, v ≠ [] → ∃ b a p, v = b :: a :: p ∧ Red v ∧ par o v ∈ A

omit [DecidableEq C] in
theorem rank_par_lt (b a : I) (p : List I) : rank o (par o (b :: a :: p)) < rank o (b :: a :: p) := by
  rw [par_cons_cons]
  split_ifs with h
  · unfold rank; simp only [List.length_cons]; split_ifs <;> omega
  · push Not at h
    simp [rank, h.1]

omit [DecidableEq C] in
theorem posC_par_of_ne {b a : I} (p : List I) (hb : b ≠ o) :
    posC ρ u (par o (b :: a :: p)) = (ρ o).symm (ρ a (posC ρ u p)) := by
  rw [par_cons_cons]
  by_cases ha : a = o
  · rw [if_pos (Or.inr ha), ha, Equiv.symm_apply_apply]
  · rw [if_neg (by tauto)]; rfl

omit [DecidableEq C] in
theorem wedge_eq (v : List I) : wedge ρ o u v = (posC ρ u (par o v), posC ρ u v) ∨
    wedge ρ o u v = (posC ρ u v, posC ρ u (par o v)) := by
  unfold wedge; split_ifs <;> simp

omit [DecidableEq C] in
/-- The pair of a reduced word is an edge of a matching other than `ρ o`. -/
theorem wedge_late {b a : I} {p : List I} (hred : Red (b :: a :: p)) :
    ∃ j, j ≠ o ∧ ρ j (wedge ρ o u (b :: a :: p)).1 = ρ o (wedge ρ o u (b :: a :: p)).2 := by
  have hba : b ≠ a := (List.isChain_cons_cons.1 hred).1
  unfold wedge
  by_cases hb : b = o
  · subst hb
    have hp : par b (b :: a :: p) = p := by simp [par]
    refine ⟨a, fun h ↦ hba h.symm, ?_⟩
    simp only [List.head?_cons, if_true, hp]
    simp [posC]
  · refine ⟨b, hb, ?_⟩
    rw [if_neg (by simpa using hb)]
    simp only [posC_par_of_ne ρ o u p hb]
    simp [posC]

theorem reach_wedge {T : Finset (C × C)} {v : List I} (h : wedge ρ o u v ∈ T) :
    (pg T).Reachable (posC ρ u (par o v)) (posC ρ u v) := by
  by_cases e : posC ρ u (par o v) = posC ρ u v
  · rw [e]
  · refine SimpleGraph.Adj.reachable ⟨e, ?_⟩
    rcases wedge_eq ρ o u v with h' | h'
    · left; show (_, _) ∈ T; rw [← h']; exact h
    · right; show (_, _) ∈ T; rw [← h']; exact h

/-- The pairs of a closed set connect its columns. -/
theorem tree_reach {A : Finset (List I)} (hA : Closed o A) {T : Finset (C × C)}
    (hT : wedges ρ o u A ⊆ T) : ∀ (k : ℕ) (v : List I), rank o v = k → v ∈ A →
      (pg T).Reachable u (posC ρ u v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk hv
    by_cases h0 : v = []
    · subst h0; exact SimpleGraph.Reachable.refl _
    · obtain ⟨b, a, p, rfl, -, hp⟩ := hA.2 v hv h0
      have h1 := ih _ (hk ▸ rank_par_lt o b a p) _ rfl hp
      exact h1.trans (reach_wedge ρ o u
        (hT (mem_image_of_mem _ (mem_erase.2 ⟨h0, hv⟩))))

variable {ρ o}

omit [DecidableEq C] in
/-- A new word at an old column has a new pair. -/
theorem wedge_ne (hinj : ∀ c i j, ρ i c = ρ j c → i = j)
    (hinj' : ∀ w i j, (ρ i).symm w = (ρ j).symm w → i = j) {A : Finset (List I)}
    (hA : Closed o A) (hinjA : Set.InjOn (posC ρ u) A) {b a : I} {p : List I}
    (hl : b :: a :: p ∉ A) (hred : Red (b :: a :: p)) (hpar : par o (b :: a :: p) ∈ A)
    {w : List I} (hw : w ∈ A) (hw0 : w ≠ []) :
    wedge ρ o u w ≠ wedge ρ o u (b :: a :: p) := by
  obtain ⟨b', a', p', rfl, hrw, hpw⟩ := hA.2 w hw hw0
  intro he
  have hba : b ≠ a := (List.isChain_cons_cons.1 hred).1
  have hba' : b' ≠ a' := (List.isChain_cons_cons.1 hrw).1
  have hra : Red (a :: p) := hred.tail
  have hra' : Red (a' :: p') := hrw.tail
  unfold wedge at he
  simp only [List.head?_cons, Option.some.injEq] at he
  by_cases hb : b = o <;> by_cases hb' : b' = o
  · rw [if_pos hb, if_pos hb'] at he
    have e1 : par o (b :: a :: p) = p := by simp [par, hb]
    have e1' : par o (b' :: a' :: p') = p' := by simp [par, hb']
    rw [e1] at hpar
    rw [e1'] at hpw
    rw [e1, e1'] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hp := hinjA hpw hpar h1
    subst hp
    simp only [posC] at h2
    rw [hb, hb'] at h2
    have := hinj _ _ _ ((ρ o).symm.injective h2)
    subst this
    rw [hb, ← hb'] at hl
    exact hl hw
  · rw [if_pos hb, if_neg hb'] at he
    have e1 : par o (b :: a :: p) = p := by simp [par, hb]
    rw [e1] at hpar he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hp := hinjA hw hpar h1
    subst hp
    rw [posC_par_of_ne ρ o u p' hb'] at h2
    have h3 : posC ρ u (b :: a :: b' :: a' :: p') = (ρ b).symm (ρ a (posC ρ u (b' :: a' :: p'))) :=
      rfl
    rw [h3, hb] at h2
    have h4 := (ρ o).symm.injective h2
    have h5 : ρ b' (posC ρ u (b' :: a' :: p')) = ρ a' (posC ρ u p') := by simp [posC]
    rw [← h5] at h4
    exact (List.isChain_cons_cons.1 hra).1 (hinj _ _ _ h4).symm
  · rw [if_neg hb, if_pos hb'] at he
    have e1' : par o (b' :: a' :: p') = p' := by simp [par, hb']
    rw [e1'] at hpw he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hp := hinjA hw hpar h2
    by_cases ha : a = o
    · have : par o (b :: a :: p) = p := by simp [par, ha]
      rw [this] at hp
      rw [← hp, ha, hb'] at hra
      exact (List.isChain_cons_cons.1 hra).1 rfl
    · have : par o (b :: a :: p) = o :: a :: p := by simp [par, ha, hb]
      rw [this] at hp
      simp only [List.cons.injEq] at hp
      obtain ⟨-, rfl, rfl⟩ := hp
      have h3 : posC ρ u (b :: a' :: p') = (ρ b).symm (ρ a' (posC ρ u p')) := rfl
      rw [h3, Equiv.eq_symm_apply] at h1
      exact hba (hinj _ _ _ h1.symm).symm
  · rw [if_neg hb, if_neg hb'] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hp := hinjA hpw hpar h2
    have key : a' = a ∧ p' = p := by
      by_cases ha : a = o <;> by_cases ha' : a' = o
      · have e : par o (b :: a :: p) = p := by simp [par, ha]
        have e' : par o (b' :: a' :: p') = p' := by simp [par, ha']
        rw [e, e'] at hp
        exact ⟨ha'.trans ha.symm, hp⟩
      · have e : par o (b :: a :: p) = p := by simp [par, ha]
        have e' : par o (b' :: a' :: p') = o :: a' :: p' := by simp [par, ha', hb']
        rw [e, e'] at hp
        rw [← hp, ha] at hra
        exact absurd rfl (List.isChain_cons_cons.1 hra).1
      · have e : par o (b :: a :: p) = o :: a :: p := by simp [par, ha, hb]
        have e' : par o (b' :: a' :: p') = p' := by simp [par, ha']
        rw [e, e'] at hp
        rw [hp, ha'] at hra'
        exact absurd rfl (List.isChain_cons_cons.1 hra').1
      · have e : par o (b :: a :: p) = o :: a :: p := by simp [par, ha, hb]
        have e' : par o (b' :: a' :: p') = o :: a' :: p' := by simp [par, ha', hb']
        rw [e, e'] at hp
        simp only [List.cons.injEq] at hp
        exact ⟨hp.2.1, hp.2.2⟩
    obtain ⟨rfl, rfl⟩ := key
    simp only [posC] at h1
    have := hinj' _ _ _ h1
    subst this
    exact hl hw

/-- If two words of a closed set are at the same column, the pair of one word can be deleted
without disconnecting the columns. -/
theorem exists_extra (hinj : ∀ c i j, ρ i c = ρ j c → i = j)
    (hinj' : ∀ w i j, (ρ i).symm w = (ρ j).symm w → i = j) :
    ∀ (n : ℕ) (A : Finset (List I)), A.card = n → Closed o A → ¬ Set.InjOn (posC ρ u) A →
      ∃ v ∈ A, v ≠ [] ∧ ∀ w ∈ A,
        (pg ((wedges ρ o u A).erase (wedge ρ o u v))).Reachable u (posC ρ u w) := by
  intro n
  induction n with
  | zero =>
    intro A hc hA
    rw [card_eq_zero] at hc
    rw [hc] at hA
    exact absurd hA.1 (notMem_empty _)
  | succ n ih =>
    intro A hc hA hni
    have hne : (A.erase []).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      apply hni
      intro x hx y hy _
      have hx' : x = [] := by
        by_contra h'; exact notMem_empty x (h ▸ mem_erase.2 ⟨h', hx⟩)
      have hy' : y = [] := by
        by_contra h'; exact notMem_empty y (h ▸ mem_erase.2 ⟨h', hy⟩)
      rw [hx', hy']
    obtain ⟨l, hl, hmax⟩ := exists_max_image (A.erase []) (rank o) hne
    obtain ⟨hl0, hlA⟩ := mem_erase.1 hl
    obtain ⟨b, a, p, rfl, hred, hpar⟩ := hA.2 l hlA hl0
    set l := b :: a :: p with hldef
    have hparl : par o l ≠ l := fun e ↦ by
      have := rank_par_lt o b a p; rw [← hldef, e] at this; exact lt_irrefl _ this
    have hA' : Closed o (A.erase l) := by
      refine ⟨mem_erase.2 ⟨Ne.symm hl0, hA.1⟩, fun v hv hv0 ↦ ?_⟩
      obtain ⟨hvl, hvA⟩ := mem_erase.1 hv
      obtain ⟨b', a', p', rfl, hr, hp⟩ := hA.2 v hvA hv0
      refine ⟨b', a', p', rfl, hr, mem_erase.2 ⟨fun e ↦ ?_, hp⟩⟩
      have h1 := rank_par_lt o b' a' p'
      have h2 := hmax _ (mem_erase.2 ⟨hv0, hvA⟩)
      rw [e] at h1
      omega
    have hcard : (A.erase l).card = n := by rw [card_erase_of_mem hlA, hc]; rfl
    have hparl' : par o l ∈ A.erase l := mem_erase.2 ⟨hparl, hpar⟩
    have hsub : wedges ρ o u (A.erase l) ⊆ wedges ρ o u A := by
      unfold wedges
      refine image_subset_image fun x hx ↦ ?_
      obtain ⟨h1, h2⟩ := mem_erase.1 hx
      exact mem_erase.2 ⟨h1, (mem_erase.1 h2).2⟩
    have hlw : wedge ρ o u l ∈ wedges ρ o u A := mem_image_of_mem _ hl
    by_cases hinjA : Set.InjOn (posC ρ u) (A.erase l : Finset (List I))
    · refine ⟨l, hlA, hl0, ?_⟩
      have hT : wedges ρ o u (A.erase l) ⊆ (wedges ρ o u A).erase (wedge ρ o u l) := by
        intro e he
        refine mem_erase.2 ⟨?_, hsub he⟩
        obtain ⟨w, hw, rfl⟩ := mem_image.1 he
        obtain ⟨hw0, hw'⟩ := mem_erase.1 hw
        exact wedge_ne u hinj hinj' hA' hinjA (notMem_erase l A) hred hparl' hw' hw0
      have hreach := fun w hw ↦ tree_reach ρ o u hA' hT _ w rfl hw
      intro w hw
      by_cases hwl : w = l
      · have : ∃ w' ∈ A.erase l, posC ρ u w' = posC ρ u l := by
          by_contra hno
          push Not at hno
          apply hni
          intro x hx y hy hxy
          by_cases hxl : x = l <;> by_cases hyl : y = l
          · rw [hxl, hyl]
          · exact absurd (hxl ▸ hxy.symm) (hno y (mem_erase.2 ⟨hyl, hy⟩))
          · exact absurd (hyl ▸ hxy) (hno x (mem_erase.2 ⟨hxl, hx⟩))
          · exact hinjA (mem_erase.2 ⟨hxl, hx⟩) (mem_erase.2 ⟨hyl, hy⟩) hxy
        obtain ⟨w', hw', e⟩ := this
        rw [hwl, ← e]
        exact hreach w' hw'
      · exact hreach w (mem_erase.2 ⟨hwl, hw⟩)
    · obtain ⟨v, hv, hv0, hreach⟩ := ih (A.erase l) hcard hA' hinjA
      refine ⟨v, (mem_erase.1 hv).2, hv0, ?_⟩
      have hmono : pg ((wedges ρ o u (A.erase l)).erase (wedge ρ o u v))
          ≤ pg ((wedges ρ o u A).erase (wedge ρ o u v)) :=
        pg_mono (erase_subset_erase _ hsub)
      have hreach' := fun w hw ↦ (hreach w hw).mono hmono
      intro w hw
      by_cases hwl : w = l
      · rw [hwl]
        by_cases he : wedge ρ o u l = wedge ρ o u v
        · obtain ⟨bv, av, pv, rfl, -, hpv⟩ := hA'.2 v hv hv0
          have r1 := hreach' _ hv
          have r2 := hreach' _ hpv
          have r3 := hreach' _ hparl'
          rcases wedge_eq ρ o u l with h1 | h1 <;>
            rcases wedge_eq ρ o u (bv :: av :: pv) with h2 | h2 <;>
            · rw [h1, h2] at he
              obtain ⟨e1, e2⟩ := Prod.mk.inj he
              first
                | (rw [e1]; assumption)
                | (rw [e2]; assumption)
        · exact (hreach' _ hparl').trans (reach_wedge ρ o u (mem_erase.2 ⟨he, hlw⟩))
      · exact hreach' w (mem_erase.2 ⟨hwl, hw⟩)

end LatinAsymptotics
