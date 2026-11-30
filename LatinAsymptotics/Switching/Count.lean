import LatinAsymptotics.Switching.Transport

/-!
# Counting rectangles with a property

`cnt J P` is the number of rectangles of `Om m n J` with the property `P`. The basic
identities are restated for `cnt`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

open scoped Classical in
/-- The number of rectangles of `Om m n J` with the property `P`. -/
noncomputable def cnt (J : ℕ) (P : PRect m n → Prop) : ℕ := ((Om m n J).filter P).card

theorem cnt_eq (J : ℕ) (P : PRect m n → Prop) [DecidablePred P] :
    cnt J P = ((Om m n J).filter P).card := by
  unfold cnt
  congr

theorem cnt_congr {J : ℕ} {P Q : PRect m n → Prop} (h : ∀ R ∈ Om m n J, P R ↔ Q R) :
    cnt J P = cnt J Q := by
  classical
  simp only [cnt_eq]
  rw [filter_congr h]

theorem cnt_le {J : ℕ} {P Q : PRect m n → Prop} (h : ∀ R ∈ Om m n J, P R → Q R) :
    cnt J P ≤ cnt J Q := by
  classical
  simp only [cnt_eq]
  apply card_le_card
  intro R hR
  rw [mem_filter] at hR ⊢
  exact ⟨hR.1, h R hR.1 hR.2⟩

theorem cnt_true (J : ℕ) : cnt J (fun _ : PRect m n ↦ True) = (Om m n J).card := by
  simp [cnt]

theorem cnt_split (J : ℕ) (P Q : PRect m n → Prop) :
    cnt J P = cnt J (fun R ↦ P R ∧ Q R) + cnt J (fun R ↦ P R ∧ ¬ Q R) := by
  classical
  simp only [cnt_eq]
  exact card_filter_split _ _ _

theorem cnt_succ (J : ℕ) (hJ : J < n) (P : PRect m n → Prop) :
    cnt (J + 1) P + cnt J (fun R ↦ P R ∧ Occ ⟨J, hJ⟩ ⟨J, hJ⟩ R) = cnt J P := by
  classical
  rw [cnt_split J P (Occ ⟨J, hJ⟩ ⟨J, hJ⟩), add_comm]
  congr 1
  simp only [cnt_eq]
  rw [Om_succ_eq J hJ, filter_filter]
  congr 1
  ext R
  simp only [mem_filter]
  tauto

theorem cnt_act {J : ℕ} {π π' : Equiv.Perm (Fin n)} (h : Compat J π π')
    (Z : PRect m n → Prop) : cnt J (fun R ↦ Z (act π π' R)) = cnt J Z := by
  classical
  simp only [cnt_eq]
  exact card_filter_act h Z

theorem cnt_inv {J : ℕ} (Z : PRect m n → Prop) : cnt J (fun R ↦ Z (inv R)) = cnt J Z := by
  classical
  simp only [cnt_eq]
  exact card_filter_inv Z

/-- **Orbit computation**, see `card_orbit`. -/
theorem cnt_orbit {J : ℕ} {c c' : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val) {g y : Fin n}
    (hgy : g ≠ y) (Z : PRect m n → Prop) (hZ : ∀ T R, Z (swapOn T c c' R) ↔ Z R) :
    cnt J (fun R ↦ Z R ∧ Occ c' g R ∧ Occ c y R)
      = cnt J (fun R ↦ Z R ∧ Occ c g R ∧ Occ c y R) + cnt J (fun R ↦ Z R ∧ Link R c' c g y) := by
  classical
  simp only [cnt_eq]
  exact card_orbit hc hc' hgy Z hZ

end LatinAsymptotics.Switching
