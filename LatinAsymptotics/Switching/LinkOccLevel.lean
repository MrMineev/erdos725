import LatinAsymptotics.Switching.LinkOcc
import LatinAsymptotics.Switching.TouchLevel

/-!
# A link with the linked symbol in a matched or a free third column

At level `J + 1` the counts of `Link R c c' s h ∧ Occ v s R` for the matched column `v = J` and
for a free column `v = f` differ by a count of two simultaneous links at level `J`, which is at
most `1 / (n - J - 2)` times the link count.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- The start of a chain is determined by its end. -/
theorem link_start_unique {R : PRect m n} (hR : IsLatin R) {c c' y y' s : Fin n}
    (h1 : Link R c c' y s) (h2 : Link R c c' y' s) : y = y' := by
  obtain ⟨r0, rfl, h0, e0⟩ := h1
  obtain ⟨r1, rfl, h1, e1⟩ := h2
  have he : endRow R c c' r0 = endRow R c c' r1 := hR c' (e0.trans e1.symm)
  have hm := endRow_mem_chainRows (R := R) (c := c) (c' := c') r1
  rw [← he] at hm
  rw [eq_of_mem_chainRows hR h0 h1 (endRow_mem_chainRows r0) hm]

/-- A link in two columns depends only on these columns; this form of the statement holds for
all arrays, Latin or not. -/
def LinkCol (c c' s h : Fin n) (R : PRect m n) : Prop :=
  ∀ R' : PRect m n, IsLatin R' → (∀ r, R' r c = R r c) → (∀ r, R' r c' = R r c') →
    Link R' c c' s h

theorem linkCol_iff {R : PRect m n} (hR : IsLatin R) (c c' s h : Fin n) :
    LinkCol c c' s h R ↔ Link R c c' s h :=
  ⟨fun H ↦ H R hR (fun _ ↦ rfl) (fun _ ↦ rfl),
    fun H _ hR' e1 e2 ↦ (link_congr hR' e1 e2 s h).mpr H⟩

/-- If an event does not involve a free symbol `y`, the count of the event together with a link
from `y` to a fixed symbol is small. -/
theorem cnt_and_link_le {J : ℕ} (Z : PRect m n → Prop) {a b y s h : Fin n} (hy : J ≤ y.val)
    (hys : y ≠ s)
    (hZ : ∀ w : Fin n, J ≤ w.val → w ≠ s → w ≠ h → ∀ R ∈ Om m n J,
      (Z (act 1 (Equiv.swap w y) R) ↔ Z R)) :
    (n - J - 2) * cnt J (fun R ↦ Z R ∧ Link R a b y s) ≤ cnt J Z := by
  classical
  set F := univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ≠ s ∧ w ≠ h with hF
  have h1 : ∑ w ∈ F, cnt J (fun R ↦ Z R ∧ Link R a b w s)
      = F.card * cnt J (fun R ↦ Z R ∧ Link R a b y s) := by
    rw [sum_congr rfl fun w hw ↦ ?_, sum_const, smul_eq_mul]
    rw [hF, mem_filter] at hw
    obtain ⟨-, hw, hws, hwh⟩ := hw
    have hcomp : Compat J (1 : Equiv.Perm (Fin n)) (Equiv.swap w y) :=
      compat_of_fix (fun _ _ ↦ rfl) (swap_fix hw hy)
    rw [← cnt_act hcomp (fun R ↦ Z R ∧ Link R a b y s)]
    refine cnt_congr fun R hR ↦ ?_
    have l := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap w y) a b w s
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hws.symm hys.symm] at l
    rw [hZ w hw hws hwh R hR, l]
  have h2 : ∑ w ∈ F, cnt J (fun R ↦ Z R ∧ Link R a b w s)
      ≤ ∑ w, cnt J (fun R ↦ Z R ∧ Link R a b w s) :=
    sum_le_sum_of_subset (subset_univ _)
  have h3 := sum_cnt_le (m := m) (J := J) Z (fun w R ↦ Link R a b w s) 1
    (fun R hR ↦ card_le_one.mpr fun w hw w' hw' ↦
      link_start_unique (mem_Om.mp hR).1 (mem_filter.mp hw).2 (mem_filter.mp hw').2)
  have h4 := card_free_ge J s h
  rw [← hF] at h4
  calc (n - J - 2) * cnt J (fun R ↦ Z R ∧ Link R a b y s)
      ≤ F.card * cnt J (fun R ↦ Z R ∧ Link R a b y s) := Nat.mul_le_mul_right _ h4
    _ ≤ 1 * cnt J Z := (h1.symm.le.trans h2).trans h3
    _ = cnt J Z := one_mul _

/-- **Matched versus free third column.** -/
theorem cnt_link_occ_level (J : ℕ) (hJ : J < n) {c c' f s h : Fin n} (hc : J + 1 ≤ c.val)
    (hc' : J + 1 ≤ c'.val) (hf : J + 1 ≤ f.val) (hfc : f ≠ c) (hfc' : f ≠ c')
    (hs : J + 1 ≤ s.val) (hh : J + 1 ≤ h.val) :
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ ⟨J, hJ⟩ s R)
        = cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ f s R)
          + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ s) ∧
    (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ s)
        ≤ cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  have hxc : (⟨J, hJ⟩ : Fin n) ≠ c := by rintro rfl; simp at hc
  have hxc' : (⟨J, hJ⟩ : Fin n) ≠ c' := by rintro rfl; simp at hc'
  have hxs : (⟨J, hJ⟩ : Fin n) ≠ s := by rintro rfl; simp at hs
  have hxh : (⟨J, hJ⟩ : Fin n) ≠ h := by rintro rfl; simp at hh
  constructor
  · have key := cnt_matched_eq_of_inv (m := m) J hJ hf hs (LinkCol c c' s h)
      (fun T R ↦ by
        simp only [LinkCol, swapOn_of_ne hxc.symm hfc.symm, swapOn_of_ne hxc'.symm hfc'.symm])
      (fun R ↦ by
        have e1 : ∀ r, act (Equiv.swap ⟨J, hJ⟩ f) 1 R r c = R r c := fun r ↦ by
          have := act_apply (Equiv.swap ⟨J, hJ⟩ f) 1 R r c
          rwa [Equiv.swap_apply_of_ne_of_ne hxc.symm hfc.symm] at this
        have e2 : ∀ r, act (Equiv.swap ⟨J, hJ⟩ f) 1 R r c' = R r c' := fun r ↦ by
          have := act_apply (Equiv.swap ⟨J, hJ⟩ f) 1 R r c'
          rwa [Equiv.swap_apply_of_ne_of_ne hxc'.symm hfc'.symm] at this
        simp only [LinkCol, e1, e2])
    have e : ∀ (K : ℕ) (P : PRect m n → Prop),
        cnt K (fun R ↦ LinkCol c c' s h R ∧ P R) = cnt K (fun R ↦ Link R c c' s h ∧ P R) :=
      fun K P ↦ cnt_congr fun R hR ↦ by rw [linkCol_iff (mem_Om.mp hR).1]
    rwa [e, e, e] at key
  · refine cnt_and_link_le (h := h) (fun R ↦ Link R c c' s h) (Nat.le_refl J) hxs
      fun w _ hws hwh R hR ↦ ?_
    have l := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap w ⟨J, hJ⟩) c c' s h
    rwa [Equiv.swap_apply_of_ne_of_ne hws.symm hxs.symm,
      Equiv.swap_apply_of_ne_of_ne hwh.symm hxh.symm] at l

/-- **Matched versus free third column**, for the end symbol of the link. -/
theorem cnt_link_occ_level_end (J : ℕ) (hJ : J < n) {c c' f s h : Fin n} (hc : J + 1 ≤ c.val)
    (hc' : J + 1 ≤ c'.val) (hf : J + 1 ≤ f.val) (hfc : f ≠ c) (hfc' : f ≠ c')
    (hs : J + 1 ≤ s.val) (hh : J + 1 ≤ h.val) :
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ ⟨J, hJ⟩ h R)
        = cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ f h R)
          + cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ h) ∧
    (n - J - 2) * cnt (m := m) J (fun R ↦ Link R c c' s h ∧ Link R f ⟨J, hJ⟩ ⟨J, hJ⟩ h)
        ≤ cnt (m := m) J (fun R ↦ Link R c c' s h) := by
  have hxc : (⟨J, hJ⟩ : Fin n) ≠ c := by rintro rfl; simp at hc
  have hxc' : (⟨J, hJ⟩ : Fin n) ≠ c' := by rintro rfl; simp at hc'
  have hxs : (⟨J, hJ⟩ : Fin n) ≠ s := by rintro rfl; simp at hs
  have hxh : (⟨J, hJ⟩ : Fin n) ≠ h := by rintro rfl; simp at hh
  constructor
  · have key := cnt_matched_eq_of_inv (m := m) J hJ hf hh (LinkCol c c' s h)
      (fun T R ↦ by
        simp only [LinkCol, swapOn_of_ne hxc.symm hfc.symm, swapOn_of_ne hxc'.symm hfc'.symm])
      (fun R ↦ by
        have e1 : ∀ r, act (Equiv.swap ⟨J, hJ⟩ f) 1 R r c = R r c := fun r ↦ by
          have := act_apply (Equiv.swap ⟨J, hJ⟩ f) 1 R r c
          rwa [Equiv.swap_apply_of_ne_of_ne hxc.symm hfc.symm] at this
        have e2 : ∀ r, act (Equiv.swap ⟨J, hJ⟩ f) 1 R r c' = R r c' := fun r ↦ by
          have := act_apply (Equiv.swap ⟨J, hJ⟩ f) 1 R r c'
          rwa [Equiv.swap_apply_of_ne_of_ne hxc'.symm hfc'.symm] at this
        simp only [LinkCol, e1, e2])
    have e : ∀ (K : ℕ) (P : PRect m n → Prop),
        cnt K (fun R ↦ LinkCol c c' s h R ∧ P R) = cnt K (fun R ↦ Link R c c' s h ∧ P R) :=
      fun K P ↦ cnt_congr fun R hR ↦ by rw [linkCol_iff (mem_Om.mp hR).1]
    rwa [e, e, e] at key
  · refine cnt_and_link_le (h := s) (fun R ↦ Link R c c' s h) (Nat.le_refl J) hxh
      fun w _ hwh hws R hR ↦ ?_
    have l := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap w ⟨J, hJ⟩) c c' s h
    rwa [Equiv.swap_apply_of_ne_of_ne hws.symm hxs.symm,
      Equiv.swap_apply_of_ne_of_ne hwh.symm hxh.symm] at l

end LatinAsymptotics.Switching
