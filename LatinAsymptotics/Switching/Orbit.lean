import LatinAsymptotics.Switching.Link

/-!
# Links and the orbit computation

`Link R c c' s g`: the chain of the symbol `s`, which is in column `c` only, ends at the symbol
`g`, which is in column `c'` only. The main result `card_orbit` compares the number of
rectangles with a symbol in one or the other of two free columns.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ} {R : PRect m n} {c c' : Fin n}

/-- The chain of `s` from column `c` to column `c'` ends at `g`. -/
def Link (R : PRect m n) (c c' s g : Fin n) : Prop :=
  ∃ r0, R r0 c = s ∧ IsStart R c c' r0 ∧ R (endRow R c c' r0) c' = g

open scoped Classical in
/-- Switch the chain of the symbol `g` of column `c`. -/
noncomputable def pathSwap (c c' g : Fin n) (R : PRect m n) : PRect m n :=
  if h : ∃ r, R r c = g then swapOn (chainRows R c c' h.choose) c c' R else R

theorem pathSwap_eq (hR : IsLatin R) {r : Fin m} {g : Fin n} (hr : R r c = g) :
    pathSwap c c' g R = swapOn (chainRows R c c' r) c c' R := by
  have h : ∃ r, R r c = g := ⟨r, hr⟩
  have h1 : h.choose = r := hR c (h.choose_spec.trans hr.symm)
  simp only [pathSwap, dif_pos h, h1]

theorem pathSwap_inv (Z : PRect m n → Prop) (hZ : ∀ T R, Z (swapOn T c c' R) ↔ Z R)
    (g : Fin n) (R : PRect m n) : Z (pathSwap c c' g R) ↔ Z R := by
  unfold pathSwap
  split_ifs
  · exact hZ _ _
  · exact Iff.rfl

theorem isStart_of_not_occ {r0 : Fin m} (h : ¬ Occ c' (R r0 c) R) : IsStart R c c' r0 :=
  fun ⟨r', hr'⟩ ↦ h ⟨r', hr'⟩

theorem Link.occ_left {s g : Fin n} (h : Link R c c' s g) : Occ c s R :=
  h.imp fun _ h ↦ h.1

theorem Link.not_occ {s g : Fin n} (h : Link R c c' s g) : ¬ Occ c' s R := by
  obtain ⟨r0, rfl, h2, -⟩ := h
  exact fun ⟨r', hr'⟩ ↦ h2 ⟨r', hr'⟩

theorem Link.occ_right {s g : Fin n} (h : Link R c c' s g) : Occ c' g R := by
  obtain ⟨r0, -, -, h3⟩ := h
  exact ⟨_, h3⟩

section

variable {J : ℕ} {g : Fin n}

theorem pathSwap_spec (hR : R ∈ Om m n J) (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (h1 : Occ c g R) (h2 : ¬ Occ c' g R) :
    pathSwap c c' g R ∈ Om m n J ∧ Occ c' g (pathSwap c c' g R) ∧
      ¬ Occ c g (pathSwap c c' g R) ∧ pathSwap c' c g (pathSwap c c' g R) = R := by
  obtain ⟨r0, rfl⟩ := h1
  have hL := (mem_Om.mp hR).1
  have h0 : IsStart R c c' r0 := isStart_of_not_occ h2
  have hT := closed_chainRows hL h0
  rw [pathSwap_eq hL rfl]
  refine ⟨swapOn_mem_Om hR hT hc hc', ⟨r0, swapOn_right (self_mem_chainRows r0)⟩,
    not_occ_swapOn_chain hL h0, ?_⟩
  rw [pathSwap_eq (isLatin_swapOn hL hT) (swapOn_right (self_mem_chainRows r0))]
  exact swapOn_swapOn_chain hL h0

theorem occ_pathSwap_left (hL : IsLatin R) (h1 : Occ c g R) (h2 : ¬ Occ c' g R) {y : Fin n}
    (hy : Occ c y R) (hne : y ≠ g) : Occ c y (pathSwap c c' g R) := by
  obtain ⟨r0, rfl⟩ := h1
  rw [pathSwap_eq hL rfl]
  exact occ_swapOn_chain hL (isStart_of_not_occ h2) hy hne

theorem not_link_pathSwap (hL : IsLatin R) (h1 : Occ c g R) (h2 : ¬ Occ c' g R) {y : Fin n}
    (hy : Occ c y R) : ¬ Link (pathSwap c c' g R) c' c g y := by
  obtain ⟨r0, rfl⟩ := h1
  have h0 : IsStart R c c' r0 := isStart_of_not_occ h2
  have hT := closed_chainRows hL h0
  have hL' := isLatin_swapOn hL hT
  rw [pathSwap_eq hL rfl]
  rintro ⟨r1, hr1, hs1, he⟩
  have hr : r1 = r0 := hL' c' (hr1.trans (swapOn_right (self_mem_chainRows r0)).symm)
  subst hr
  have hmem : endRow (swapOn (chainRows R c c' r1) c c' R) c' c r1 ∈ chainRows R c c' r1 := by
    have := endRow_mem_chainRows (R := swapOn (chainRows R c c' r1) c c' R) (c := c') (c' := c) r1
    rwa [chainRows_swapOn_chain hL h0] at this
  have hend := isEnd_endRow hL' hs1
  rw [swapOn_left hmem] at he
  obtain ⟨ry, hry⟩ := hy
  by_cases h : ry ∈ chainRows R c c' r1
  · apply hend
    refine ⟨ry, ?_⟩
    rw [swapOn_right h, swapOn_left hmem, he, hry]
  · exact (hT _ hmem ry h).2 (he.trans hry.symm)

theorem occ_pathSwap_right (hL : IsLatin R) (h1 : Occ c g R) (h2 : ¬ Occ c' g R) {y : Fin n}
    (hy : Occ c' y R) (hl : ¬ Link R c c' g y) : Occ c' y (pathSwap c c' g R) := by
  obtain ⟨r0, rfl⟩ := h1
  have h0 : IsStart R c c' r0 := isStart_of_not_occ h2
  have hT := closed_chainRows hL h0
  rw [pathSwap_eq hL rfl]
  obtain ⟨ry, rfl⟩ := hy
  by_cases h : ry ∈ chainRows R c c' r0
  · by_cases he : IsEnd R c c' ry
    · exact absurd ⟨r0, rfl, h0, by rw [← eq_endRow_of_isEnd hL h0 h he]⟩ hl
    · obtain ⟨r', hr'⟩ := not_not.mp he
      have h' : r' ∈ chainRows R c c' r0 := by
        by_contra hn
        exact (hT ry h r' hn).2 hr'.symm
      exact ⟨r', by rw [swapOn_right h', hr']⟩
  · exact ⟨ry, by rw [swapOn_of_not_mem h]⟩

end

theorem card_filter_split {α : Type*} (s : Finset α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred fun a ↦ p a ∧ q a] [DecidablePred fun a ↦ p a ∧ ¬ q a] :
    (s.filter p).card = (s.filter fun a ↦ p a ∧ q a).card
      + (s.filter fun a ↦ p a ∧ ¬ q a).card := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_filter, mem_union]
    tauto
  · rw [disjoint_left]
    intro a ha hb
    simp only [mem_filter] at ha hb
    exact hb.2.2 ha.2.2

open scoped Classical in
/-- **Orbit computation.** For free columns `c`, `c'` and symbols `g ≠ y`, the rectangles with
`g` in column `c'` and `y` in column `c` exceed those with `g` and `y` in column `c` by the
number of rectangles in which `g` is linked to `y`. -/
theorem card_orbit {J : ℕ} (hc : J ≤ c.val) (hc' : J ≤ c'.val) {g y : Fin n} (hgy : g ≠ y)
    (Z : PRect m n → Prop) (hZ : ∀ T R, Z (swapOn T c c' R) ↔ Z R) :
    ((Om m n J).filter fun R ↦ Z R ∧ Occ c' g R ∧ Occ c y R).card
      = ((Om m n J).filter fun R ↦ Z R ∧ Occ c g R ∧ Occ c y R).card
        + ((Om m n J).filter fun R ↦ Z R ∧ Link R c' c g y).card := by
  have hZ' : ∀ T R, Z (swapOn T c' c R) ↔ Z R := fun T R ↦ by rw [swapOn_comm]; exact hZ T R
  rw [card_filter_split _ (fun R ↦ Z R ∧ Occ c' g R ∧ Occ c y R) (fun R ↦ Occ c g R),
    card_filter_split _ (fun R ↦ Z R ∧ Occ c g R ∧ Occ c y R) (fun R ↦ Occ c' g R),
    card_filter_split _ (fun R ↦ (Z R ∧ Occ c' g R ∧ Occ c y R) ∧ ¬ Occ c g R)
      (fun R ↦ Link R c' c g y)]
  have e1 : ((Om m n J).filter fun R ↦ (Z R ∧ Occ c' g R ∧ Occ c y R) ∧ Occ c g R)
      = (Om m n J).filter fun R ↦ (Z R ∧ Occ c g R ∧ Occ c y R) ∧ Occ c' g R :=
    filter_congr fun R _ ↦ by tauto
  have e2 : ((Om m n J).filter fun R ↦
        ((Z R ∧ Occ c' g R ∧ Occ c y R) ∧ ¬ Occ c g R) ∧ Link R c' c g y)
      = (Om m n J).filter fun R ↦ Z R ∧ Link R c' c g y :=
    filter_congr fun R _ ↦
      ⟨fun h ↦ ⟨h.1.1.1, h.2⟩, fun h ↦ ⟨⟨⟨h.1, h.2.occ_left, h.2.occ_right⟩, h.2.not_occ⟩, h.2⟩⟩
  have e3 : ((Om m n J).filter fun R ↦ (Z R ∧ Occ c g R ∧ Occ c y R) ∧ ¬ Occ c' g R).card
      = ((Om m n J).filter fun R ↦
        ((Z R ∧ Occ c' g R ∧ Occ c y R) ∧ ¬ Occ c g R) ∧ ¬ Link R c' c g y).card := by
    apply card_nbij' (pathSwap c c' g) (pathSwap c' c g)
    · intro R hR
      simp only [mem_coe, mem_filter] at hR ⊢
      obtain ⟨hO, ⟨hz, h1, hy⟩, h2⟩ := hR
      have hL := (mem_Om.mp hO).1
      obtain ⟨s1, s2, s3, -⟩ := pathSwap_spec hO hc hc' h1 h2
      exact ⟨s1, ⟨⟨(pathSwap_inv Z hZ g R).mpr hz, s2,
        occ_pathSwap_left hL h1 h2 hy hgy.symm⟩, s3⟩, not_link_pathSwap hL h1 h2 hy⟩
    · intro R hR
      simp only [mem_coe, mem_filter] at hR ⊢
      obtain ⟨hO, ⟨⟨hz, h1, hy⟩, h2⟩, hl⟩ := hR
      have hL := (mem_Om.mp hO).1
      obtain ⟨s1, s2, s3, -⟩ := pathSwap_spec hO hc' hc h1 h2
      exact ⟨s1, ⟨(pathSwap_inv Z hZ' g R).mpr hz, s2, occ_pathSwap_right hL h1 h2 hy hl⟩, s3⟩
    · intro R hR
      simp only [mem_coe, mem_filter] at hR
      exact (pathSwap_spec hR.1 hc hc' hR.2.1.2.1 hR.2.2).2.2.2
    · intro R hR
      simp only [mem_coe, mem_filter] at hR
      exact (pathSwap_spec hR.1 hc' hc hR.2.1.1.2.1 hR.2.1.2).2.2.2
  rw [e1, e2, e3]
  ring

end LatinAsymptotics.Switching
