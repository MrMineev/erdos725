import LatinAsymptotics.Transfer.Repeat
import LatinAsymptotics.Transfer.LatinCover
import LatinAsymptotics.Transfer.Pattern

/-!
# Two words at the same column give a copy of a pattern (Lemma "patterns" of the paper)

Let `τ ≠ τ'` be two words of the exploration from the column `u` in the row `k` of a Latin
square `X` which end at the same column. Then the columns of the words required by `τ` and `τ'`
carry a copy of a pattern with at most `|need τ ∪ need τ'| - 1` pairs in its connected part
(`exists_copy`). The words are determined by the copy and by a bounded amount of data, their
traces (`trace_injective`).
-/

open Finset

namespace LatinAsymptotics

section pattern

variable {n K : ℕ}

/-- A pattern from a connected set of late pairs of columns and one more late pair. -/
theorem exists_pattern (X : Rect n n) (k : Fin n) (c : Fin K → Fin n)
    (hc : Function.Injective c) (T' : Finset (Fin n × Fin n)) (f' : Fin n × Fin n) (u0 : Fin K)
    (hlate : ∀ e ∈ insert f' T', k < rowOf X e.1 (X.1 k e.2))
    (hrange : ∀ e ∈ insert f' T', (∃ a, c a = e.1) ∧ ∃ b, c b = e.2)
    (hf' : f' ∉ T') (hreach : ∀ i, (pg T').Reachable (c u0) (c i)) :
    ∃ P : Pattern K, P.T.card ≤ T'.card ∧ c ∈ copies P X k := by
  classical
  have hne : ∀ e ∈ insert f' T', e.1 ≠ e.2 := by
    intro e he h
    have h1 := hlate e he
    rw [h, rowOf_apply] at h1
    exact lt_irrefl _ h1
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hrange f' (mem_insert_self _ _)
  let T : Finset (Fin K × Fin K) := univ.filter fun e ↦ (c e.1, c e.2) ∈ T'
  have hTmem : ∀ e, e ∈ T ↔ (c e.1, c e.2) ∈ T' := by simp [T]
  have key : ∀ x y, (pg T').Walk x y → ∀ i, c i = x →
      ∃ j, c j = y ∧ (pairGraph T).Reachable i j := by
    intro x y p
    induction p with
    | nil => exact fun i hi ↦ ⟨i, hi, SimpleGraph.Reachable.refl i⟩
    | @cons x z y hxz _ ih =>
      intro i hi
      have hz : ∃ j, c j = z ∧ (pairGraph T).Adj i j := by
        rcases hxz.2 with h | h
        · have h' : (x, z) ∈ T' := h
          obtain ⟨-, j, hj⟩ := hrange _ (mem_insert_of_mem h')
          have hj : c j = z := hj
          refine ⟨j, hj, fun e ↦ hxz.1 (by rw [← hi, ← hj, e]), Or.inl ((hTmem _).2 ?_)⟩
          simpa [hi, hj] using h'
        · have h' : (z, x) ∈ T' := h
          obtain ⟨⟨j, hj⟩, -⟩ := hrange _ (mem_insert_of_mem h')
          have hj : c j = z := hj
          refine ⟨j, hj, fun e ↦ hxz.1 (by rw [← hi, ← hj, e]), Or.inr ((hTmem _).2 ?_)⟩
          simpa [hi, hj] using h'
      obtain ⟨j, hj, hadj⟩ := hz
      obtain ⟨l, hl, hr⟩ := ih j hj
      exact ⟨l, hl, hadj.reachable.trans hr⟩
  have hre : ∀ i, (pairGraph T).Reachable u0 i := by
    intro i
    obtain ⟨p⟩ := hreach i
    obtain ⟨j, hj, hr⟩ := key _ _ p u0 rfl
    rwa [hc hj] at hr
  refine ⟨⟨T, (a, b), fun e he h ↦ hne (c e.1, c e.2) (mem_insert_of_mem ((hTmem e).1 he))
      (congrArg c h), fun h ↦ hne f' (mem_insert_self _ _) (by rw [← ha, ← hb]; exact congrArg c h),
      fun h ↦ hf' (by have := (hTmem _).1 h; rw [ha, hb] at this; exact this),
      (SimpleGraph.connected_iff _).2 ⟨fun i j ↦ (hre i).symm.trans (hre j), ⟨u0⟩⟩⟩, ?_, ?_⟩
  · exact card_le_card_of_injOn (fun e ↦ (c e.1, c e.2)) (fun e he ↦ (hTmem e).1 (mem_coe.1 he))
      (fun e _ e' _ h ↦ Prod.ext (hc (congrArg Prod.fst h)) (hc (congrArg Prod.snd h)))
  · simp only [copies, mem_filter, mem_univ, true_and]
    refine ⟨hc, fun e he ↦ ?_⟩
    rcases mem_insert.1 he with rfl | h
    · show k < rowOf X (c a) (X.1 k (c b))
      rw [ha, hb]
      exact hlate f' (mem_insert_self _ _)
    · exact hlate _ (mem_insert_of_mem ((hTmem e).1 h))

end pattern

section words

variable {I C S : Type*} [DecidableEq I] (ρ : I → C ≃ S) (o : I) (u : C)

theorem self_mem_need : ∀ p : List I, p.length % 2 = 0 → p = [] ∨ p ∈ need o p
  | [], _ => Or.inl rfl
  | [_], h => by simp at h
  | b :: a :: p, _ => Or.inr (by rw [need_cons_cons]; exact mem_insert_self _ _)

theorem card_need_le : ∀ (m : ℕ) (τ : List I), τ.length = m → (need o τ).card ≤ τ.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro τ hm
    rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
    · simp [need]
    · simp [need]
    · have h1 := ih p.length (by rw [← hm]; simp) p rfl
      have h2 : (if b = o ∨ a = o then (∅ : Finset (List I)) else {o :: a :: p}).card ≤ 1 := by
        split_ifs <;> simp
      have h3 := card_insert_le (b :: a :: p)
        (need o p ∪ if b = o ∨ a = o then ∅ else {o :: a :: p})
      have h4 := card_union_le (need o p) (if b = o ∨ a = o then ∅ else {o :: a :: p})
      simp only [need, List.length_cons]
      omega

/-- The words required by a reduced word of even length, with the root, are closed. -/
theorem need_closed : ∀ (m : ℕ) (τ : List I), τ.length = m → τ.length % 2 = 0 → Red τ →
    ∀ v ∈ need o τ, ∃ b a p, v = b :: a :: p ∧ Red v ∧ par o v ∈ insert [] (need o τ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro τ hm hev hred v hv
    rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
    · simp [need] at hv
    · simp [need] at hv
    · have hpe : p.length % 2 = 0 := by simp only [List.length_cons] at hev; omega
      have hpm : p ∈ insert [] (need o (b :: a :: p)) := by
        rcases self_mem_need o p hpe with h | h
        · rw [h]; exact mem_insert_self _ _
        · simp only [need, mem_insert, mem_union]; tauto
      simp only [need, mem_insert, mem_union] at hv
      rcases hv with rfl | hv | hv
      · refine ⟨b, a, p, rfl, hred, ?_⟩
        rw [par_cons_cons]
        split_ifs with h
        · exact hpm
        · simp [need, h]
      · obtain ⟨b', a', p', rfl, hr, hpar⟩ :=
          ih p.length (by rw [← hm]; simp) p rfl hpe hred.tail.tail v hv
        refine ⟨b', a', p', rfl, hr, ?_⟩
        simp only [need, mem_insert, mem_union] at hpar ⊢
        tauto
      · split_ifs at hv with h
        · simp at hv
        · push Not at h
          rw [mem_singleton] at hv
          subst hv
          refine ⟨o, a, p, rfl, Red.cons (Ne.symm h.2) hred.tail, ?_⟩
          rw [par_cons_cons, if_pos (Or.inl rfl)]
          exact hpm

/-- The trace of a word: the columns it visits. -/
def trace : List I → List (C × C)
  | b :: a :: p => ((ρ o).symm (ρ a (posC ρ u p)), posC ρ u (b :: a :: p)) :: trace p
  | _ => []

omit [DecidableEq I] in
theorem length_trace : ∀ (m : ℕ) (τ : List I), τ.length = m →
    2 * (trace ρ o u τ).length ≤ τ.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro τ hm
    rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
    · simp [trace]
    · simp [trace]
    · have h1 := ih p.length (by rw [← hm]; simp) p rfl
      simp only [trace, List.length_cons]
      omega

/-- The columns of the trace are columns of required words. -/
theorem trace_mem : ∀ (m : ℕ) (τ : List I), τ.length = m → τ.length % 2 = 0 →
    ∀ e ∈ trace ρ o u τ, (∃ v ∈ insert [] (need o τ), posC ρ u v = e.1) ∧
      ∃ v ∈ insert [] (need o τ), posC ρ u v = e.2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro τ hm hev e he
    rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
    · simp [trace] at he
    · simp [trace] at he
    · have hpe : p.length % 2 = 0 := by simp only [List.length_cons] at hev; omega
      have hpm : p ∈ insert [] (need o (b :: a :: p)) := by
        rcases self_mem_need o p hpe with h | h
        · rw [h]; exact mem_insert_self _ _
        · simp only [need, mem_insert, mem_union]; tauto
      have hself : b :: a :: p ∈ insert [] (need o (b :: a :: p)) :=
        mem_insert_of_mem (by rw [need_cons_cons]; exact mem_insert_self _ _)
      simp only [trace, List.mem_cons] at he
      rcases he with rfl | he
      · refine ⟨?_, b :: a :: p, hself, rfl⟩
        by_cases ha : a = o
        · exact ⟨p, hpm, by rw [ha, Equiv.symm_apply_apply]⟩
        · by_cases hb : b = o
          · exact ⟨b :: a :: p, hself, by rw [hb]; rfl⟩
          · exact ⟨o :: a :: p, by simp [need, ha, hb], rfl⟩
      · obtain ⟨⟨v, hv, h1⟩, w, hw, h2⟩ := ih p.length (by rw [← hm]; simp) p rfl hpe e he
        have hsub : insert [] (need o p) ⊆ insert [] (need o (b :: a :: p)) := by
          intro x hx
          simp only [need, mem_insert, mem_union] at hx ⊢
          tauto
        exact ⟨⟨v, hsub hv, h1⟩, w, hsub hw, h2⟩

omit [DecidableEq I] in
/-- A word of even length is determined by its trace. -/
theorem trace_injective (hinj : ∀ c i j, ρ i c = ρ j c → i = j)
    (hinj' : ∀ w i j, (ρ i).symm w = (ρ j).symm w → i = j) :
    ∀ (m : ℕ) (τ τ' : List I), τ.length = m → τ.length % 2 = 0 → τ'.length % 2 = 0 →
      trace ρ o u τ = trace ρ o u τ' → τ = τ' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro τ τ' hm hev hev' h
    rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
    · rcases τ' with _ | ⟨b', _ | ⟨a', p'⟩⟩
      · rfl
      · simp at hev'
      · simp [trace] at h
    · simp at hev
    · rcases τ' with _ | ⟨b', _ | ⟨a', p'⟩⟩
      · simp [trace] at h
      · simp at hev'
      · simp only [trace, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have hp : p = p' := ih p.length (by rw [← hm]; simp) p p' rfl
          (by simp only [List.length_cons] at hev; omega)
          (by simp only [List.length_cons] at hev'; omega) h3
        subst hp
        have ha : a = a' := hinj _ _ _ ((ρ o).symm.injective h1)
        subst ha
        have hb : b = b' := hinj' _ _ _ h2
        rw [hb]

/-- A list of pairs of values of `c` is the image of a list of pairs. -/
theorem exists_map_eq {K : Type*} (c : K → C) : ∀ L : List (C × C),
    (∀ e ∈ L, (∃ a, c a = e.1) ∧ ∃ b, c b = e.2) →
    ∃ l : List (K × K), l.map (Prod.map c c) = L ∧ l.length = L.length
  | [], _ => ⟨[], rfl, rfl⟩
  | e :: L, h => by
    obtain ⟨l, hl, hlen⟩ := exists_map_eq c L fun e he ↦ h e (List.mem_cons_of_mem _ he)
    obtain ⟨⟨a, ha⟩, b, hb⟩ := h e List.mem_cons_self
    exact ⟨(a, b) :: l, by simp [hl, ha, hb], by simp [hlen]⟩

end words

section latin

variable {n : ℕ}

/-- **Lemma "patterns"**: two words at the same column give a copy of a pattern on the columns
of the required words, and their traces lie on the copy. -/
theorem exists_copy (X : Rect n n) (k u : Fin n) {τ τ' : List (Fin (n - k))}
    (hτ : Red τ) (hτ' : Red τ') (hev : τ.length % 2 = 0) (hev' : τ'.length % 2 = 0)
    (hne : τ ≠ τ')
    (hcoll : posC (latinColouring X k).ρ u τ = posC (latinColouring X k).ρ u τ')
    (K : ℕ)
    (hK : ((insert [] (need (rowZero k) τ ∪ need (rowZero k) τ')).image
      (posC (latinColouring X k).ρ u)).card = K) :
    ∃ (P : Pattern K) (c : Fin K → Fin n) (u0 : Fin K) (l l' : List (Fin K × Fin K)),
      c ∈ copies P X k ∧
      P.T.card ≤ (need (rowZero k) τ ∪ need (rowZero k) τ').card - 1 ∧
      c u0 = u ∧
      l.map (Prod.map c c) = trace (latinColouring X k).ρ (rowZero k) u τ ∧
      l'.map (Prod.map c c) = trace (latinColouring X k).ρ (rowZero k) u τ' ∧
      2 * l.length ≤ τ.length ∧ 2 * l'.length ≤ τ'.length := by
  classical
  set ρ := (latinColouring X k).ρ with hρ
  set o := rowZero k with ho
  set A := insert [] (need o τ ∪ need o τ') with hAdef
  have hinj : ∀ c i j, ρ i c = ρ j c → i = j := (latinColouring X k).inj
  have hinj' : ∀ w i j, (ρ i).symm w = (ρ j).symm w → i = j :=
    fun w i j h ↦ (latinColouring X k).inj' w i j h
  have hsub1 : insert [] (need o τ) ⊆ A := by
    intro x hx; simp only [hAdef, mem_insert, mem_union] at hx ⊢; tauto
  have hsub2 : insert [] (need o τ') ⊆ A := by
    intro x hx; simp only [hAdef, mem_insert, mem_union] at hx ⊢; tauto
  have hA : Closed o A := by
    refine ⟨mem_insert_self _ _, fun v hv hv0 ↦ ?_⟩
    rcases mem_insert.1 hv with h | h
    · exact absurd h hv0
    · rcases mem_union.1 h with h | h
      · obtain ⟨b, a, p, e, hr, hp⟩ := need_closed o _ τ rfl hev hτ v h
        exact ⟨b, a, p, e, hr, hsub1 hp⟩
      · obtain ⟨b, a, p, e, hr, hp⟩ := need_closed o _ τ' rfl hev' hτ' v h
        exact ⟨b, a, p, e, hr, hsub2 hp⟩
  have hτA : τ ∈ A := hsub1 (by
    rcases self_mem_need o τ hev with h | h
    · rw [h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem h)
  have hτ'A : τ' ∈ A := hsub2 (by
    rcases self_mem_need o τ' hev' with h | h
    · rw [h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem h)
  have hni : ¬ Set.InjOn (posC ρ u) A := fun h ↦ hne (h (mem_coe.2 hτA) (mem_coe.2 hτ'A) hcoll)
  obtain ⟨v, hvA, hv0, hreach⟩ := exists_extra (ρ := ρ) (o := o) (u := u) hinj hinj' _ A rfl hA hni
  set V := A.image (posC ρ u) with hV
  subst hK
  let c : Fin V.card → Fin n := fun i ↦ (V.equivFin.symm i).1
  have hc : Function.Injective c := fun i j h ↦ V.equivFin.symm.injective (Subtype.ext h)
  have hcV : ∀ x ∈ V, ∃ a, c a = x := fun x hx ↦
    ⟨V.equivFin ⟨x, hx⟩, by simp [c]⟩
  have hcA : ∀ w ∈ A, ∃ a, c a = posC ρ u w := fun w hw ↦ hcV _ (mem_image_of_mem _ hw)
  have hw : ∀ e ∈ wedges ρ o u A, k < rowOf X e.1 (X.1 k e.2) ∧
      (∃ a, c a = e.1) ∧ ∃ b, c b = e.2 := by
    intro e he
    obtain ⟨w, hwA, rfl⟩ := mem_image.1 he
    obtain ⟨hw0, hwA⟩ := mem_erase.1 hwA
    obtain ⟨b, a, p, rfl, hr, hp⟩ := hA.2 w hwA hw0
    constructor
    · obtain ⟨j, hj, h⟩ := wedge_late ρ o u hr
      have h' : X.1 (lateRow k j) (wedge ρ o u (b :: a :: p)).1
          = X.1 k (wedge ρ o u (b :: a :: p)).2 := by
        have := h
        simp only [hρ, ho, latinColouring, rowEquiv_apply, lateRow_rowZero] at this
        exact this
      rw [(rowOf_eq_iff X _ _ _).2 h']
      have : (j : ℕ) ≠ 0 := fun e ↦ hj (Fin.ext e)
      show (k : ℕ) < k + j
      omega
    · rcases wedge_eq ρ o u (b :: a :: p) with h | h <;> rw [h]
      · exact ⟨hcA _ hp, hcA _ hwA⟩
      · exact ⟨hcA _ hwA, hcA _ hp⟩
  have hfmem : wedge ρ o u v ∈ wedges ρ o u A :=
    mem_image_of_mem _ (mem_erase.2 ⟨hv0, hvA⟩)
  obtain ⟨u0, hu0⟩ := hcA [] hA.1
  have hu0' : c u0 = u := hu0
  obtain ⟨P, hP, hcop⟩ := exists_pattern X k c hc ((wedges ρ o u A).erase (wedge ρ o u v))
    (wedge ρ o u v) u0
    (fun e he ↦ (hw e (by
      rcases mem_insert.1 he with rfl | h
      · exact hfmem
      · exact (mem_erase.1 h).2)).1)
    (fun e he ↦ (hw e (by
      rcases mem_insert.1 he with rfl | h
      · exact hfmem
      · exact (mem_erase.1 h).2)).2)
    (notMem_erase _ _)
    (fun i ↦ by
      obtain ⟨w, hwA, hwi⟩ := mem_image.1 (V.equivFin.symm i).2
      rw [hu0']
      have : c i = posC ρ u w := hwi.symm
      rw [this]
      exact hreach w hwA)
  obtain ⟨l, hl, hll⟩ := exists_map_eq c (trace ρ o u τ) fun e he ↦ by
    obtain ⟨⟨v, hv, h1⟩, w, hw', h2⟩ := trace_mem ρ o u _ τ rfl hev e he
    exact ⟨h1 ▸ hcA v (hsub1 hv), h2 ▸ hcA w (hsub1 hw')⟩
  obtain ⟨l', hl', hll'⟩ := exists_map_eq c (trace ρ o u τ') fun e he ↦ by
    obtain ⟨⟨v, hv, h1⟩, w, hw', h2⟩ := trace_mem ρ o u _ τ' rfl hev' e he
    exact ⟨h1 ▸ hcA v (hsub2 hv), h2 ▸ hcA w (hsub2 hw')⟩
  refine ⟨P, c, u0, l, l', hcop, ?_, hu0', hl, hl', ?_, ?_⟩
  · have h1 : ((wedges ρ o u A).erase (wedge ρ o u v)).card = (wedges ρ o u A).card - 1 :=
      card_erase_of_mem hfmem
    have h2 : (wedges ρ o u A).card ≤ (A.erase []).card := card_image_le
    have h3 : (A.erase []).card = A.card - 1 := card_erase_of_mem hA.1
    have h4 : A.card ≤ (need o τ ∪ need o τ').card + 1 := card_insert_le _ _
    omega
  · rw [hll]; exact length_trace ρ o u _ τ rfl
  · rw [hll']; exact length_trace ρ o u _ τ' rfl

end latin

end LatinAsymptotics
