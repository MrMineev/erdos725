import LatinAsymptotics.Switching.SymSwapAct

/-!
# A link with the two symbols of a switch in a third column

For a link `Link R c c' s h` and two further free symbols `a`, `b`, the difference of the counts
of the link with `a` and with `b` in a third column `v` is the difference of the counts of two
small events `SwBad`: the switch of `a`, `b` along the chain of `v` breaks the link. These
events are compared for a matched and a free column `v`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- The column `v` contains `a` but not `b`, the link holds, and the switch of `a`, `b` along
the chain of `v` breaks it. -/
def SwBad (c c' s h a b v : Fin n) (R : PRect m n) : Prop :=
  Occ v a R ∧ ¬ Occ v b R ∧ Link R c c' s h ∧ ¬ Link (symSwap a b v R) c c' s h

/-- The bijection given by the switch of two symbols. -/
theorem cnt_symSwap_bij {J : ℕ} {a b v : Fin n} (ha : J ≤ a.val) (hb : J ≤ b.val)
    (P Q : PRect m n → Prop) :
    cnt J (fun R ↦ Occ v a R ∧ ¬ Occ v b R ∧ P R ∧ Q (symSwap a b v R))
      = cnt J (fun R ↦ Occ v b R ∧ ¬ Occ v a R ∧ Q R ∧ P (symSwap b a v R)) := by
  classical
  rw [cnt_eq, cnt_eq]
  refine card_nbij' (symSwap a b v) (symSwap b a v) ?_ ?_ ?_ ?_
  · intro R hR
    rw [mem_coe, mem_filter] at hR ⊢
    obtain ⟨hR, h1, h2, hP, hQ⟩ := hR
    obtain ⟨s1, s2, s3, s4⟩ := symSwap_spec hR ha hb h1 h2
    exact ⟨s1, s2, s3, hQ, by rw [s4]; exact hP⟩
  · intro R hR
    rw [mem_coe, mem_filter] at hR ⊢
    obtain ⟨hR, h1, h2, hQ, hP⟩ := hR
    obtain ⟨s1, s2, s3, s4⟩ := symSwap_spec hR hb ha h1 h2
    exact ⟨s1, s2, s3, hP, by rw [s4]; exact hQ⟩
  · intro R hR
    rw [mem_coe, mem_filter] at hR
    exact (symSwap_spec hR.1 ha hb hR.2.1 hR.2.2.1).2.2.2
  · intro R hR
    rw [mem_coe, mem_filter] at hR
    exact (symSwap_spec hR.1 hb ha hR.2.1 hR.2.2.1).2.2.2

/-- **The difference of the counts with `a` and with `b` in the column `v`.** -/
theorem cnt_link_occ_sub {J : ℕ} {c c' s h a b v : Fin n} (ha : J ≤ a.val) (hb : J ≤ b.val) :
    cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v a R) + cnt (m := m) J (SwBad c c' s h b a v)
      = cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v b R) + cnt (m := m) J (SwBad c c' s h a b v) := by
  have e1 := cnt_split (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v a R) (Occ v b)
  have e2 := cnt_split (m := m) J (fun R ↦ Link R c c' s h ∧ Occ v b R) (Occ v a)
  have e3 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ v a R) ∧ Occ v b R)
      = cnt J (fun R ↦ (Link R c c' s h ∧ Occ v b R) ∧ Occ v a R) :=
    cnt_congr fun R _ ↦ by tauto
  have e4 := cnt_split (m := m) J (fun R ↦ Occ v a R ∧ ¬ Occ v b R ∧ Link R c c' s h)
    (fun R ↦ Link (symSwap a b v R) c c' s h)
  have e5 := cnt_split (m := m) J (fun R ↦ Occ v b R ∧ ¬ Occ v a R ∧ Link R c c' s h)
    (fun R ↦ Link (symSwap b a v R) c c' s h)
  have e6 := cnt_symSwap_bij (m := m) (v := v) ha hb (fun R ↦ Link R c c' s h)
    (fun R ↦ Link R c c' s h)
  have f1 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ v a R) ∧ ¬ Occ v b R)
      = cnt J (fun R ↦ Occ v a R ∧ ¬ Occ v b R ∧ Link R c c' s h) :=
    cnt_congr fun R _ ↦ by tauto
  have f2 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ v b R) ∧ ¬ Occ v a R)
      = cnt J (fun R ↦ Occ v b R ∧ ¬ Occ v a R ∧ Link R c c' s h) :=
    cnt_congr fun R _ ↦ by tauto
  have f3 : cnt (m := m) J (fun R ↦ (Occ v a R ∧ ¬ Occ v b R ∧ Link R c c' s h) ∧
      Link (symSwap a b v R) c c' s h)
      = cnt J (fun R ↦ Occ v a R ∧ ¬ Occ v b R ∧ Link R c c' s h ∧
          Link (symSwap a b v R) c c' s h) :=
    cnt_congr fun R _ ↦ by tauto
  have f4 : cnt (m := m) J (fun R ↦ (Occ v b R ∧ ¬ Occ v a R ∧ Link R c c' s h) ∧
      Link (symSwap b a v R) c c' s h)
      = cnt J (fun R ↦ Occ v b R ∧ ¬ Occ v a R ∧ Link R c c' s h ∧
          Link (symSwap b a v R) c c' s h) :=
    cnt_congr fun R _ ↦ by tauto
  have f5 : cnt (m := m) J (fun R ↦ (Occ v a R ∧ ¬ Occ v b R ∧ Link R c c' s h) ∧
      ¬ Link (symSwap a b v R) c c' s h) = cnt J (SwBad c c' s h a b v) :=
    cnt_congr fun R _ ↦ by simp only [SwBad]; tauto
  have f6 : cnt (m := m) J (fun R ↦ (Occ v b R ∧ ¬ Occ v a R ∧ Link R c c' s h) ∧
      ¬ Link (symSwap b a v R) c c' s h) = cnt J (SwBad c c' s h b a v) :=
    cnt_congr fun R _ ↦ by simp only [SwBad]; tauto
  omega

/-- The bad event forces the chain of `v` to touch a column of the link. -/
theorem cnt_swBad_le {J : ℕ} {c c' s h a b v : Fin n} (ha : J ≤ a.val) (hb : J ≤ b.val) :
    cnt (m := m) J (SwBad c c' s h a b v)
      ≤ cnt (m := m) J (fun R ↦ Link R c c' s h ∧ TouchPair a b c c' v R) := by
  refine cnt_le fun R hR ⟨h1, h2, hl, hn⟩ ↦ ⟨hl, ?_⟩
  by_contra hT
  exact hn ((link_symSwap hR ha hb h1 h2 (fun e ↦ hT (Or.inl e)) (fun e ↦ hT (Or.inr e))
    s h).mpr hl)

end LatinAsymptotics.Switching
