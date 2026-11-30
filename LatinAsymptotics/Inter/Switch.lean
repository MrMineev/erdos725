import LatinAsymptotics.Inter.PermSwap
import LatinAsymptotics.RowExtension

/-!
# The switching argument for intercalates through a fixed row

For a Latin rectangle `Q` with rows `0, …, k`, `Tn Q` is twice the number of intercalates that
use the row `0`.  Swapping two entries of another row is an involution on the pairs
(rectangle, admissible swap); comparing `2 ^ Tn` before and after gives an exponential moment
bound for `Tn` over all `(k + 1) × n` Latin rectangles when `4 (k + 1) ≤ n`.
-/

open Finset

namespace LatinAsymptotics

variable {k n : ℕ}

/-- Twice the number of intercalates through the row `0`. -/
def Tn (Q : Fin (k + 1) → Fin n → Fin n) : ℕ :=
  ∑ i ∈ univ.erase (0 : Fin (k + 1)), (Pp (Q 0) (Q i)).card

/-- Swap the entries in the columns `x`, `y` of the row `i`. -/
def sw (S : Fin (k + 1) × Fin n × Fin n) (Q : Fin (k + 1) → Fin n → Fin n) :
    Fin (k + 1) → Fin n → Fin n :=
  Function.update Q S.1 (Q S.1 ∘ Equiv.swap S.2.1 S.2.2)

theorem sw_same (S : Fin (k + 1) × Fin n × Fin n) (Q : Fin (k + 1) → Fin n → Fin n) :
    sw S Q S.1 = Q S.1 ∘ Equiv.swap S.2.1 S.2.2 := by
  simp [sw]

theorem sw_ne (S : Fin (k + 1) × Fin n × Fin n) (Q : Fin (k + 1) → Fin n → Fin n)
    {j : Fin (k + 1)} (h : j ≠ S.1) : sw S Q j = Q j := by
  simp [sw, h]

theorem sw_sw (S : Fin (k + 1) × Fin n × Fin n) : Function.Involutive (sw S) := by
  intro Q
  funext j
  by_cases h : j = S.1
  · subst h
    rw [sw_same, sw_same]
    funext c
    simp
  · rw [sw_ne _ _ h, sw_ne _ _ h]

/-- The weight `2 ^ Tn`. -/
noncomputable def swWt (Q : Fin (k + 1) → Fin n → Fin n) : ℝ := (2 : ℝ) ^ Tn Q

theorem wt_pos (Q : Fin (k + 1) → Fin n → Fin n) : 0 < swWt Q := by unfold swWt; positivity

open Classical in
/-- The contribution of the swap `S` at `Q`. -/
noncomputable def swv (S : Fin (k + 1) × Fin n × Fin n) (Q : Fin (k + 1) → Fin n → Fin n) : ℝ :=
  if Erdos725.IsLatinRectangle Q ∧ Erdos725.IsLatinRectangle (sw S Q) then swWt Q - swWt (sw S Q)
  else 0

theorem sum_swv (S : Fin (k + 1) × Fin n × Fin n) :
    ∑ Q : Fin (k + 1) → Fin n → Fin n, swv S Q = 0 := by
  classical
  let F : (Fin (k + 1) → Fin n → Fin n) → ℝ := fun Q ↦
    if Erdos725.IsLatinRectangle Q ∧ Erdos725.IsLatinRectangle (sw S Q) then swWt Q else 0
  have e := Equiv.sum_comp (Function.Involutive.toPerm (sw S) (sw_sw S)) F
  have h : ∀ Q, swv S Q = F Q - F (sw S Q) := by
    intro Q
    show (if _ then _ else _) = (if _ then _ else _) - (if _ then _ else _)
    rw [sw_sw S Q]
    by_cases hc : Erdos725.IsLatinRectangle Q ∧ Erdos725.IsLatinRectangle (sw S Q)
    · rw [if_pos hc, if_pos hc, if_pos hc.symm]
    · rw [if_neg hc, if_neg hc, if_neg (fun h ↦ hc h.symm), sub_zero]
  simp only [h, sum_sub_distrib]
  have : ∑ Q, F (sw S Q) = ∑ Q, F Q := e
  rw [this, sub_self]

theorem sum_rect_swv (S : Fin (k + 1) × Fin n × Fin n) :
    ∑ Q : Rect (k + 1) n, swv S Q.1 = 0 := by
  classical
  rw [← sum_swv S]
  have h := Finset.sum_subtype (univ.filter fun Q : Fin (k + 1) → Fin n → Fin n ↦
    Erdos725.IsLatinRectangle Q) (p := fun Q ↦ Erdos725.IsLatinRectangle Q) (F := inferInstance) (by simp) (swv S)
  rw [sum_filter] at h
  rw [← h]
  refine sum_congr rfl fun Q _ ↦ ?_
  by_cases hQ : Erdos725.IsLatinRectangle Q
  · rw [if_pos hQ]
  · rw [if_neg hQ, swv, if_neg (fun h ↦ hQ h.1)]

/- ### One rectangle -/

section one

variable (Q : Rect (k + 1) n)

/-- The rows as permutations. -/
noncomputable def rowP (i : Fin (k + 1)) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (Q.1 i) (Finite.injective_iff_bijective.1 (Q.2.1 i))

theorem rowP_coe (i : Fin (k + 1)) : ⇑(rowP Q i) = Q.1 i := rfl

/-- `τ_i = ρ_0⁻¹ ρ_i`. -/
noncomputable def tau (i : Fin (k + 1)) : Equiv.Perm (Fin n) := (rowP Q 0)⁻¹ * rowP Q i

theorem tau_eq_iff (i : Fin (k + 1)) (c d : Fin n) : tau Q i c = d ↔ Q.1 i c = Q.1 0 d := by
  rw [tau, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rfl

theorem Pp_row (i : Fin (k + 1)) : Pp (Q.1 0) (Q.1 i) = Pt (tau Q i) :=
  Pp_eq_Pt (rowP Q 0) (rowP Q i)

theorem Pp_row_swap (i : Fin (k + 1)) (x y : Fin n) :
    Pp (Q.1 0) (Q.1 i ∘ Equiv.swap x y) = Pt (tau Q i * Equiv.swap x y) := by
  have := Pp_eq_Pt (rowP Q 0) (rowP Q i * Equiv.swap x y)
  rw [← mul_assoc] at this
  exact this

theorem tau_ne (i : Fin (k + 1)) (hi : i ≠ 0) (c : Fin n) : tau Q i c ≠ c := by
  rw [Ne, tau_eq_iff]
  exact fun h ↦ hi (Q.2.2 c h)

theorem Tn_sw (S : Fin (k + 1) × Fin n × Fin n) (hi : S.1 ≠ 0) :
    Tn (sw S Q.1) + (Pt (tau Q S.1)).card
      = Tn Q.1 + (Pt (tau Q S.1 * Equiv.swap S.2.1 S.2.2)).card := by
  have hm : S.1 ∈ univ.erase (0 : Fin (k + 1)) := mem_erase.2 ⟨hi, mem_univ _⟩
  unfold Tn
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ _ hm, sw_ne S Q.1 (Ne.symm hi), sw_same,
    Pp_row, Pp_row_swap]
  have : ∑ j ∈ (univ.erase (0 : Fin (k + 1))).erase S.1, (Pp (Q.1 0) (sw S Q.1 j)).card
      = ∑ j ∈ (univ.erase (0 : Fin (k + 1))).erase S.1, (Pp (Q.1 0) (Q.1 j)).card :=
    sum_congr rfl fun j hj ↦ by rw [sw_ne S Q.1 (mem_erase.1 hj).1]
  rw [this]
  ring

theorem tau_swap_ne (S : Fin (k + 1) × Fin n × Fin n) (hi : S.1 ≠ 0)
    (hv : Erdos725.IsLatinRectangle (sw S Q.1)) :
    tau Q S.1 S.2.2 ≠ S.2.1 ∧ tau Q S.1 S.2.1 ≠ S.2.2 := by
  constructor
  · rw [Ne, tau_eq_iff]
    intro h
    refine hi (hv.2 S.2.1 (?_ : sw S Q.1 S.1 S.2.1 = sw S Q.1 0 S.2.1))
    rw [sw_same, sw_ne S Q.1 (Ne.symm hi)]
    simpa using h
  · rw [Ne, tau_eq_iff]
    intro h
    refine hi (hv.2 S.2.2 (?_ : sw S Q.1 S.1 S.2.2 = sw S Q.1 0 S.2.2))
    rw [sw_same, sw_ne S Q.1 (Ne.symm hi)]
    simpa using h

open Classical in
/-- Destroying swaps. -/
noncomputable def Dset : Finset (Fin (k + 1) × Fin n × Fin n) :=
  univ.filter fun S ↦ S.1 ≠ 0 ∧ Erdos725.IsLatinRectangle (sw S Q.1) ∧
    S.2.1 ∈ Pt (tau Q S.1) ∧ S.2.1 ≠ S.2.2

open Classical in
/-- Creating swaps. -/
noncomputable def Cset : Finset (Fin (k + 1) × Fin n × Fin n) :=
  univ.filter fun S ↦ S.1 ≠ 0 ∧
    (tau Q S.1 (tau Q S.1 S.2.2) = S.2.1 ∨ tau Q S.1 (tau Q S.1 S.2.1) = S.2.2)

theorem mem_Dset {S : Fin (k + 1) × Fin n × Fin n} : S ∈ Dset Q ↔
    S.1 ≠ 0 ∧ Erdos725.IsLatinRectangle (sw S Q.1) ∧ S.2.1 ∈ Pt (tau Q S.1) ∧ S.2.1 ≠ S.2.2 := by
  unfold Dset; rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

theorem mem_Cset {S : Fin (k + 1) × Fin n × Fin n} : S ∈ Cset Q ↔ S.1 ≠ 0 ∧
    (tau Q S.1 (tau Q S.1 S.2.2) = S.2.1 ∨ tau Q S.1 (tau Q S.1 S.2.1) = S.2.2) := by
  unfold Cset; rw [mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩

theorem swv_ge (S : Fin (k + 1) × Fin n × Fin n) (hi : S.1 ≠ 0) :
    swWt Q.1 * ((if S ∈ Dset Q then 1 / 2 else 0) - (if S ∈ Cset Q then 15 else 0))
      ≤ swv S Q.1 := by
  classical
  have hw := wt_pos Q.1
  by_cases hv : Erdos725.IsLatinRectangle (sw S Q.1)
  swap
  · have hD : S ∉ Dset Q := fun h ↦ hv ((mem_Dset Q).1 h).2.1
    have hsw : swv S Q.1 = 0 := by
      rw [swv, if_neg (fun h : Erdos725.IsLatinRectangle Q.1 ∧
        Erdos725.IsLatinRectangle (sw S Q.1) ↦ hv h.2)]
    rw [hsw, if_neg hD]
    split_ifs <;> nlinarith
  have hsw : swv S Q.1 = swWt Q.1 - swWt (sw S Q.1) := by rw [swv, if_pos ⟨Q.2, hv⟩]
  rw [hsw]
  have hT := Tn_sw Q S hi
  have h4 := card_Pt_swap_le (tau Q S.1) S.2.1 S.2.2
  obtain ⟨hx, hy⟩ := tau_swap_ne Q S hi hv
  have hsub := fun h1 h2 ↦ Pt_swap_subset (tau Q S.1) (tau_ne Q S.1 hi) hx hy h1 h2
  have h16 : swWt (sw S Q.1) ≤ 16 * swWt Q.1 := by
    unfold swWt
    calc (2 : ℝ) ^ Tn (sw S Q.1) ≤ 2 ^ (Tn Q.1 + 4) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 16 * 2 ^ Tn Q.1 := by rw [pow_add]; norm_num; ring
  by_cases hD : S ∈ Dset Q
  · obtain ⟨-, -, hP, hxy⟩ := (mem_Dset Q).1 hD
    obtain ⟨c1, c2⟩ := Pt_not_creating (tau Q S.1) hP hxy
    have hC : S ∉ Cset Q := fun h ↦ ((mem_Cset Q).1 h).2.elim c1 c2
    have hc := card_le_card (hsub c1 c2)
    rw [card_erase_of_mem hP] at hc
    have hpos : 0 < (Pt (tau Q S.1)).card := card_pos.2 ⟨_, hP⟩
    have : swWt (sw S Q.1) * 2 ≤ swWt Q.1 := by
      unfold swWt
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [if_pos hD, if_neg hC]
    linarith
  · rw [if_neg hD]
    by_cases hC : S ∈ Cset Q
    · rw [if_pos hC]; linarith
    · rw [if_neg hC]
      have hC' : ¬ (tau Q S.1 (tau Q S.1 S.2.2) = S.2.1 ∨
          tau Q S.1 (tau Q S.1 S.2.1) = S.2.2) := fun h ↦ hC ((mem_Cset Q).2 ⟨hi, h⟩)
      rw [not_or] at hC'
      have hc := card_le_card (hsub hC'.1 hC'.2)
      have h5 := card_erase_le (s := Pt (tau Q S.1)) (a := S.2.1)
      have : swWt (sw S Q.1) ≤ swWt Q.1 := by
        unfold swWt
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith

theorem card_Cset_le : (Cset Q).card ≤ 2 * (k * n) := by
  classical
  set A : Finset (Fin (k + 1) × Fin n) := (univ.erase (0 : Fin (k + 1))) ×ˢ univ
  have hA : A.card = k * n := by
    rw [card_product, card_erase_of_mem (mem_univ _)]; simp
  have hsub : Cset Q ⊆
      A.image (fun p ↦ (p.1, p.2, (tau Q p.1).symm ((tau Q p.1).symm p.2))) ∪
      A.image (fun p ↦ (p.1, p.2, tau Q p.1 (tau Q p.1 p.2))) := by
    rintro ⟨i, x, y⟩ hS
    obtain ⟨hi, h⟩ := (mem_Cset Q).1 hS
    have hm : (i, x) ∈ A := mem_product.2 ⟨mem_erase.2 ⟨hi, mem_univ _⟩, mem_univ _⟩
    rw [mem_union, mem_image, mem_image]
    rcases h with h | h
    · left
      refine ⟨(i, x), hm, ?_⟩
      simp only [Prod.mk.injEq, true_and]
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]; exact h.symm
    · right
      exact ⟨(i, x), hm, by simp only [Prod.mk.injEq, true_and]; exact h⟩
  calc (Cset Q).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ A.card + A.card := Nat.add_le_add card_image_le card_image_le
    _ = 2 * (k * n) := by rw [hA]; ring

theorem valid_of (i : Fin (k + 1)) (x y : Fin n)
    (h1 : ∀ j, j ≠ i → Q.1 i y ≠ Q.1 j x) (h2 : ∀ j, j ≠ i → Q.1 j y ≠ Q.1 i x) :
    Erdos725.IsLatinRectangle (sw (i, x, y) Q.1) := by
  have key : ∀ j, j ≠ i → ∀ c, Q.1 i (Equiv.swap x y c) ≠ Q.1 j c := by
    intro j hj c
    by_cases c1 : c = x
    · subst c1; rw [Equiv.swap_apply_left]; exact h1 j hj
    by_cases c2 : c = y
    · subst c2; rw [Equiv.swap_apply_right]; exact fun h ↦ h2 j hj h.symm
    rw [Equiv.swap_apply_of_ne_of_ne c1 c2]
    exact fun h ↦ hj (Q.2.2 c h).symm
  constructor
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [sw_same]
      exact (Q.2.1 j).comp (Equiv.injective _)
    · rw [sw_ne _ _ hj]; exact Q.2.1 j
  · intro c a b hab
    simp only at hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · subst ha
      rw [sw_same (a, x, y), sw_ne (a, x, y) _ hb] at hab
      exact absurd hab (key b hb c)
    · subst hb
      rw [sw_same (b, x, y), sw_ne (b, x, y) _ ha] at hab
      exact absurd hab.symm (key a ha c)
    · rw [sw_ne (i, x, y) _ ha, sw_ne (i, x, y) _ hb] at hab
      exact Q.2.2 c hab

open Classical in
theorem card_valid_ge (i : Fin (k + 1)) (x : Fin n) :
    n ≤ (univ.filter fun y ↦ Erdos725.IsLatinRectangle (sw (i, x, y) Q.1) ∧ x ≠ y).card
      + (1 + 2 * k) := by
  set B : Finset (Fin n) := {x} ∪
    ((univ.erase i).image fun j ↦ (rowP Q i).symm (Q.1 j x)) ∪
    ((univ.erase i).image fun j ↦ (rowP Q j).symm (Q.1 i x))
  have hk : (univ.erase i).card = k := by rw [card_erase_of_mem (mem_univ _)]; simp
  have hB : B.card ≤ 1 + 2 * k := by
    calc B.card ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 1 + k + k := by
          refine Nat.add_le_add (Nat.add_le_add (by simp) ?_) ?_
          · exact card_image_le.trans hk.le
          · exact card_image_le.trans hk.le
      _ = 1 + 2 * k := by ring
  have hcov : (univ : Finset (Fin n)) ⊆
      (univ.filter fun y ↦ Erdos725.IsLatinRectangle (sw (i, x, y) Q.1) ∧ x ≠ y) ∪ B := by
    intro y _
    by_cases hy : y ∈ B
    · exact mem_union_right _ hy
    refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
    · refine valid_of Q i x y (fun j hj h ↦ hy ?_) (fun j hj h ↦ hy ?_)
      · refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, ?_⟩))
        rw [Equiv.symm_apply_eq]; exact h.symm
      · refine mem_union_right _ (mem_image.2 ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩, ?_⟩)
        rw [Equiv.symm_apply_eq]; exact h.symm
    · exact fun h ↦ hy (mem_union_left _ (mem_union_left _ (by simp [h])))
  calc n = (univ : Finset (Fin n)).card := by simp
    _ ≤ _ := card_le_card hcov
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left hB _

theorem card_Dset_ge : Tn Q.1 * (n - (1 + 2 * k)) ≤ (Dset Q).card := by
  classical
  have e : (Dset Q).card = ∑ i : Fin (k + 1), ∑ x : Fin n, ∑ y : Fin n,
      if (i, x, y) ∈ Dset Q then 1 else 0 := by
    have e0 : (Dset Q).card = ∑ S : Fin (k + 1) × Fin n × Fin n,
        if S ∈ Dset Q then 1 else 0 := by
      rw [sum_ite_mem, univ_inter, card_eq_sum_ones]
    rw [e0, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ ↦ by rw [Fintype.sum_prod_type]
  rw [e, Tn, sum_mul]
  refine (sum_le_sum fun i hi ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _)
  have hi0 : i ≠ 0 := (mem_erase.1 hi).1
  rw [Pp_row, card_eq_sum_ones, sum_mul]
  refine (sum_le_sum fun x hx ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _)
  have h := card_valid_ge Q i x
  rw [one_mul]
  have e2 : ∑ y : Fin n, (if (i, x, y) ∈ Dset Q then 1 else 0)
      = (univ.filter fun y ↦ Erdos725.IsLatinRectangle (sw (i, x, y) Q.1) ∧ x ≠ y).card := by
    rw [card_filter]
    refine sum_congr rfl fun y _ ↦ ?_
    have : (i, x, y) ∈ Dset Q ↔ Erdos725.IsLatinRectangle (sw (i, x, y) Q.1) ∧ x ≠ y := by
      rw [mem_Dset]
      simp [hi0, hx]
    rw [if_congr this rfl rfl]
  rw [e2]
  omega

/-- The switching inequality for one rectangle. -/
theorem perQ :
    swWt Q.1 * ((Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) / 2 - 30 * k * n)
      ≤ ∑ S ∈ univ.filter (fun S : Fin (k + 1) × Fin n × Fin n ↦ S.1 ≠ 0), swv S Q.1 := by
  classical
  have hw := wt_pos Q.1
  have hsubD : Dset Q ⊆ univ.filter (fun S : Fin (k + 1) × Fin n × Fin n ↦ S.1 ≠ 0) :=
    fun S hS ↦ mem_filter.2 ⟨mem_univ _, ((mem_Dset Q).1 hS).1⟩
  have hsubC : Cset Q ⊆ univ.filter (fun S : Fin (k + 1) × Fin n × Fin n ↦ S.1 ≠ 0) :=
    fun S hS ↦ mem_filter.2 ⟨mem_univ _, ((mem_Cset Q).1 hS).1⟩
  have h1 : (Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) ≤ (Dset Q).card := by
    exact_mod_cast card_Dset_ge Q
  have h2 : ((Cset Q).card : ℝ) ≤ 2 * (k * n) := by exact_mod_cast card_Cset_le Q
  calc swWt Q.1 * ((Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) / 2 - 30 * k * n)
      ≤ swWt Q.1 * ((Dset Q).card * (1 / 2) - (Cset Q).card * 15) := by
        apply mul_le_mul_of_nonneg_left _ hw.le
        linarith
    _ = ∑ S ∈ univ.filter (fun S : Fin (k + 1) × Fin n × Fin n ↦ S.1 ≠ 0),
          swWt Q.1 * ((if S ∈ Dset Q then 1 / 2 else 0) - (if S ∈ Cset Q then 15 else 0)) := by
        rw [← mul_sum, sum_sub_distrib, sum_ite_mem, sum_ite_mem,
          inter_eq_right.2 hsubD, inter_eq_right.2 hsubC, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun S hS ↦ swv_ge Q S (mem_filter.1 hS).2

end one

/-- The switching inequality, summed over all rectangles. -/
theorem switch_ineq :
    ∑ Q : Rect (k + 1) n,
      swWt Q.1 * ((Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) / 2 - 30 * k * n) ≤ 0 := by
  calc _ ≤ ∑ Q : Rect (k + 1) n,
        ∑ S ∈ univ.filter (fun S : Fin (k + 1) × Fin n × Fin n ↦ S.1 ≠ 0), swv S Q.1 :=
        sum_le_sum fun Q _ ↦ perQ Q
    _ = 0 := by
        rw [sum_comm]
        exact sum_eq_zero fun S _ ↦ sum_rect_swv S

/-- **Exponential moment of the number of intercalates through one row.** -/
theorem switch_exp (hn : 4 * (k + 1) ≤ n) :
    ∑ Q : Rect (k + 1) n, (2 : ℝ) ^ Tn Q.1
      ≤ (120 * k + 1) * 2 ^ (120 * k) * (Erdos725.L (k + 1) n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnr : (4 : ℝ) * (k + 1) ≤ n := by exact_mod_cast hn
  have hm : ((n - (1 + 2 * k) : ℕ) : ℝ) = n - (1 + 2 * k) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hL : (Erdos725.L (k + 1) n : ℝ) = ∑ _Q : Rect (k + 1) n, (1 : ℝ) := by
    unfold Erdos725.L
    rw [Nat.card_eq_fintype_card]
    simp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpt : ∀ Q : Rect (k + 1) n, (2 : ℝ) ^ Tn Q.1 ≤
      4 / n * (swWt Q.1 * ((Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) / 2 - 30 * k * n))
        + (120 * k + 1) * 2 ^ (120 * k) := by
    intro Q
    have hw := wt_pos Q.1
    have hT0 : (0 : ℝ) ≤ Tn Q.1 := Nat.cast_nonneg _
    have e : 4 / (n : ℝ) * (swWt Q.1 * ((Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) / 2
        - 30 * k * n)) = swWt Q.1 * ((Tn Q.1 : ℝ) * (2 * (n - (1 + 2 * k)) / n) - 120 * k) := by
      rw [hm]; field_simp; ring
    have h2 : (1 : ℝ) ≤ 2 * (n - (1 + 2 * k)) / n := by
      rw [le_div_iff₀ hn0]; linarith
    have h3 : swWt Q.1 * ((Tn Q.1 : ℝ) - 120 * k)
        ≤ swWt Q.1 * ((Tn Q.1 : ℝ) * (2 * (n - (1 + 2 * k)) / n) - 120 * k) := by
      apply mul_le_mul_of_nonneg_left _ hw.le
      nlinarith
    rw [e]
    refine le_trans ?_ (add_le_add_left h3 _)
    change swWt Q.1 ≤ _
    by_cases hT : 120 * k + 1 ≤ Tn Q.1
    · have : (120 : ℝ) * k + 1 ≤ Tn Q.1 := by exact_mod_cast hT
      have hp : (0 : ℝ) ≤ (120 * k + 1) * 2 ^ (120 * k) := by positivity
      nlinarith
    · have hT' : Tn Q.1 ≤ 120 * k := by omega
      have hw2 : swWt Q.1 ≤ 2 ^ (120 * k) := by
        unfold swWt; exact pow_le_pow_right₀ (by norm_num) hT'
      have hTr : (Tn Q.1 : ℝ) ≤ 120 * k := by exact_mod_cast hT'
      have h4 : swWt Q.1 * (1 - (Tn Q.1 : ℝ) + 120 * k) ≤ 2 ^ (120 * k) * (120 * k + 1) :=
        mul_le_mul hw2 (by linarith) (by linarith) (by positivity)
      linarith
  calc ∑ Q : Rect (k + 1) n, (2 : ℝ) ^ Tn Q.1
      ≤ ∑ Q : Rect (k + 1) n,
          (4 / n * (swWt Q.1 * ((Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) / 2 - 30 * k * n))
            + (120 * k + 1) * 2 ^ (120 * k)) := sum_le_sum fun Q _ ↦ hpt Q
    _ = 4 / n * ∑ Q : Rect (k + 1) n,
          swWt Q.1 * ((Tn Q.1 : ℝ) * ((n - (1 + 2 * k) : ℕ) : ℝ) / 2 - 30 * k * n)
          + (120 * k + 1) * 2 ^ (120 * k) * (Erdos725.L (k + 1) n : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, hL, mul_sum, mul_sum]
        simp
    _ ≤ _ := by
        have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 4 / n)
          (switch_ineq (k := k) (n := n))
        linarith

end LatinAsymptotics
