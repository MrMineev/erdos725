import LatinAsymptotics.Switching.LinkCount

/-!
# Links to a matched and to a free symbol

At level `J + 1` the symbol `J` is matched. The link counts of a free symbol `s` to the symbol
`J` and to a free symbol `h` differ by a difference of two counts at level `J`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

theorem link_act_symbol {R : PRect m n} (hR : IsLatin R) (π' : Equiv.Perm (Fin n))
    (c c' s g : Fin n) : Link (act 1 π' R) c c' (π' s) (π' g) ↔ Link R c c' s g := by
  have := link_act (π := 1) (π' := π') hR (c := c) (c' := c') (s := s) (g := g)
  simpa only [Equiv.Perm.one_apply] using this

/-- Comparison of the links to the matched symbol `J` and to a free symbol `h`. -/
theorem cnt_link_matched_eq (J : ℕ) (hJ : J < n) {c c' s h : Fin n} (hs : J + 1 ≤ s.val)
    (hh : J + 1 ≤ h.val) (hsh : s ≠ h) :
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s ⟨J, hJ⟩)
        + cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      = cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h)
        + cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ Occ ⟨J, hJ⟩ h R) := by
  have hv : (⟨J, hJ⟩ : Fin n).val = J := rfl
  have hsy : s ≠ ⟨J, hJ⟩ := by rintro rfl; omega
  have hyh : (⟨J, hJ⟩ : Fin n) ≠ h := by rintro rfl; omega
  have h1 := cnt_succ (m := m) J hJ (fun R ↦ Link R c c' s ⟨J, hJ⟩)
  have h2 := cnt_succ (m := m) J hJ (fun R ↦ Link R c c' s h)
  have hcomp : Compat J (1 : Equiv.Perm (Fin n)) (Equiv.swap ⟨J, hJ⟩ h) :=
    compat_of_fix (fun _ _ ↦ rfl) (swap_fix (Nat.le_refl J) (by omega))
  have hsw : Equiv.swap (⟨J, hJ⟩ : Fin n) h s = s :=
    Equiv.swap_apply_of_ne_of_ne hsy hsh
  have h3 : cnt (m := m) J (fun R ↦ Link R c c' s h)
      = cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩) := by
    rw [← cnt_act hcomp (fun R ↦ Link R c c' s h)]
    refine cnt_congr fun R hR ↦ ?_
    have := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap ⟨J, hJ⟩ h) c c' s ⟨J, hJ⟩
    rwa [hsw, Equiv.swap_apply_left] at this
  have h4 : cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)
      = cnt (m := m) J (fun R ↦ Link R c c' s ⟨J, hJ⟩ ∧ Occ ⟨J, hJ⟩ h R) := by
    rw [← cnt_act hcomp (fun R ↦ Link R c c' s h ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R)]
    refine cnt_congr fun R hR ↦ ?_
    have := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap ⟨J, hJ⟩ h) c c' s ⟨J, hJ⟩
    rw [hsw, Equiv.swap_apply_left] at this
    rw [this, occ_act]
    simp
  omega

end LatinAsymptotics.Switching
