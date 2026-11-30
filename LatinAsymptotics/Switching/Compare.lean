import LatinAsymptotics.Switching.LinkLevel

/-!
# Comparison by a path switch

If an event is unchanged by the switch of the path of `g`, the counts of the event with `g` in
column `c` only and with `g` in column `c'` only agree. In general they differ by at most the
number of rectangles where the switch changes the event.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- One direction of the comparison of an event on `g ∈ c ∖ c'` and on `g ∈ c' ∖ c`. -/
theorem cnt_switch_le {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) (g : Fin n)
    (Z : PRect m n → Prop) :
    cnt J (fun R ↦ Z R ∧ Occ c g R ∧ ¬ Occ c' g R)
      ≤ cnt J (fun R ↦ Z R ∧ Occ c' g R ∧ ¬ Occ c g R)
        + cnt J (fun R ↦ (Z R ∧ Occ c g R ∧ ¬ Occ c' g R) ∧ ¬ Z (pathSwap c c' g R)) := by
  classical
  rw [cnt_split J (fun R ↦ Z R ∧ Occ c g R ∧ ¬ Occ c' g R) (fun R ↦ Z (pathSwap c c' g R))]
  refine Nat.add_le_add_right ?_ _
  simp only [cnt_eq]
  refine card_le_card_of_injOn (pathSwap c c' g) ?_ ?_
  · intro R hR
    rw [mem_coe, mem_filter] at hR ⊢
    obtain ⟨hR, ⟨-, h1, h2⟩, h3⟩ := hR
    obtain ⟨h4, h5, h6, -⟩ := pathSwap_spec hR hc hc' h1 h2
    exact ⟨h4, h3, h5, h6⟩
  · intro R hR R' hR' he
    rw [mem_coe, mem_filter] at hR hR'
    obtain ⟨hR, ⟨-, h1, h2⟩, -⟩ := hR
    obtain ⟨hR', ⟨-, h1', h2'⟩, -⟩ := hR'
    rw [← (pathSwap_spec hR hc hc' h1 h2).2.2.2, ← (pathSwap_spec hR' hc hc' h1' h2').2.2.2, he]

/-- Comparison of an event on the two columns, with the both-occupied part included. -/
theorem cnt_occ_switch_le {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) (g : Fin n)
    (Z : PRect m n → Prop) :
    cnt J (fun R ↦ Z R ∧ Occ c g R)
      ≤ cnt J (fun R ↦ Z R ∧ Occ c' g R)
        + cnt J (fun R ↦ (Z R ∧ Occ c g R ∧ ¬ Occ c' g R) ∧ ¬ Z (pathSwap c c' g R)) := by
  have h1 := cnt_split (m := m) J (fun R ↦ Z R ∧ Occ c g R) (Occ c' g)
  have h2 := cnt_split (m := m) J (fun R ↦ Z R ∧ Occ c' g R) (Occ c g)
  have h3 : cnt (m := m) J (fun R ↦ (Z R ∧ Occ c g R) ∧ Occ c' g R)
      = cnt (m := m) J (fun R ↦ (Z R ∧ Occ c' g R) ∧ Occ c g R) :=
    cnt_congr fun R _ ↦ by tauto
  have h4 : cnt (m := m) J (fun R ↦ (Z R ∧ Occ c g R) ∧ ¬ Occ c' g R)
      = cnt (m := m) J (fun R ↦ Z R ∧ Occ c g R ∧ ¬ Occ c' g R) :=
    cnt_congr fun R _ ↦ by tauto
  have h5 : cnt (m := m) J (fun R ↦ (Z R ∧ Occ c' g R) ∧ ¬ Occ c g R)
      = cnt (m := m) J (fun R ↦ Z R ∧ Occ c' g R ∧ ¬ Occ c g R) :=
    cnt_congr fun R _ ↦ by tauto
  have h6 := cnt_switch_le (m := m) hc hc' g Z
  omega

end LatinAsymptotics.Switching
