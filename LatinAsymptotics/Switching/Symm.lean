import LatinAsymptotics.Switching.Basic

/-!
# Symmetries

Permuting columns by `π` and symbols by `π'` preserves `Om m n J` when `π` maps the first `J`
indices to themselves and `π'` agrees with `π` there. Inverting every row exchanges the roles
of columns and symbols.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- Permute columns by `π` and symbols by `π'`. -/
def act (π π' : Equiv.Perm (Fin n)) (R : PRect m n) : PRect m n := fun r ↦ π' * R r * π⁻¹

/-- `π` maps the first `J` indices to themselves and `π'` agrees with `π` there. -/
def Compat (J : ℕ) (π π' : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, i.val < J → (π i).val < J ∧ π' i = π i

theorem Compat.symm_lt {J : ℕ} {π π' : Equiv.Perm (Fin n)} (h : Compat J π π') (i : Fin n)
    (hi : i.val < J) : (π⁻¹ i).val < J := by
  classical
  set S := univ.filter fun x : Fin n ↦ x.val < J with hS
  have hsub : S.image π ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [hS, mem_filter, mem_univ, true_and] at hx ⊢
    exact (h x hx).1
  have heq : S.image π = S :=
    eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ π.injective])
  have hi' : i ∈ S.image π := by rw [heq]; simp [hS, hi]
  obtain ⟨x, hx, hxi⟩ := mem_image.mp hi'
  have : π⁻¹ i = x := by rw [← hxi]; simp
  rw [this]
  simpa [hS] using hx

theorem Compat.inv {J : ℕ} {π π' : Equiv.Perm (Fin n)} (h : Compat J π π') :
    Compat J π⁻¹ π'⁻¹ := by
  intro i hi
  refine ⟨h.symm_lt i hi, ?_⟩
  have := (h (π⁻¹ i) (h.symm_lt i hi)).2
  rw [Equiv.Perm.inv_eq_iff_eq, this]
  simp

theorem act_act (π π' σ σ' : Equiv.Perm (Fin n)) (R : PRect m n) :
    act π π' (act σ σ' R) = act (π * σ) (π' * σ') R := by
  funext r; simp [act, mul_assoc]

theorem act_one (R : PRect m n) : act 1 1 R = R := by
  funext r; simp [act]

theorem occ_act (π π' : Equiv.Perm (Fin n)) (R : PRect m n) (c s : Fin n) :
    Occ c s (act π π' R) ↔ Occ (π⁻¹ c) (π'⁻¹ s) R := by
  simp only [Occ, act, Equiv.Perm.coe_mul, Function.comp_apply]
  refine exists_congr fun r ↦ ?_
  rw [Equiv.Perm.eq_inv_iff_eq]

theorem act_mem_Om {J : ℕ} {π π' : Equiv.Perm (Fin n)} (h : Compat J π π') {R : PRect m n}
    (hR : R ∈ Om m n J) : act π π' R ∈ Om m n J := by
  rw [mem_Om] at hR ⊢
  refine ⟨fun c a b hab ↦ hR.1 (π⁻¹ c) (by simpa [act] using hab), fun r i hi hfix ↦ ?_⟩
  have h1 := h.symm_lt i hi
  apply hR.2 r (π⁻¹ i) h1
  have h2 : π' (R r (π⁻¹ i)) = i := by simpa [act] using hfix
  have h3 : π' (π⁻¹ i) = i := by rw [(h _ h1).2]; simp
  exact π'.injective (h2.trans h3.symm)

open scoped Classical in
/-- Invariance of counts under a symmetry. -/
theorem card_filter_act {J : ℕ} {π π' : Equiv.Perm (Fin n)} (h : Compat J π π')
    (Z : PRect m n → Prop) :
    ((Om m n J).filter fun R ↦ Z (act π π' R)).card = ((Om m n J).filter Z).card := by
  apply card_bij (fun R _ ↦ act π π' R)
  · intro R hR
    rw [mem_filter] at hR ⊢
    exact ⟨act_mem_Om h hR.1, hR.2⟩
  · intro R _ R' _ hRR
    have := congrArg (act π⁻¹ π'⁻¹) hRR
    simpa [act_act, act_one] using this
  · intro R hR
    rw [mem_filter] at hR
    refine ⟨act π⁻¹ π'⁻¹ R, ?_, by simp [act_act, act_one]⟩
    rw [mem_filter]
    exact ⟨act_mem_Om h.inv hR.1, by simpa [act_act, act_one] using hR.2⟩

/-- Invert every row: exchanges columns and symbols. -/
def inv (R : PRect m n) : PRect m n := fun r ↦ (R r)⁻¹

theorem inv_inv (R : PRect m n) : inv (inv R) = R := by
  funext r; simp [inv]

theorem occ_inv (R : PRect m n) (c s : Fin n) : Occ c s (inv R) ↔ Occ s c R := by
  simp only [Occ, inv]
  exact exists_congr fun r ↦ by rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]

theorem inv_mem_Om {J : ℕ} {R : PRect m n} (hR : R ∈ Om m n J) : inv R ∈ Om m n J := by
  rw [mem_Om] at hR ⊢
  refine ⟨fun c a b hab ↦ ?_, fun r i hi hfix ↦ hR.2 r i hi ?_⟩
  · by_contra hne
    have h1 : (R a)⁻¹ c = (R b)⁻¹ c := hab
    have h2 : R a ((R a)⁻¹ c) = R b ((R a)⁻¹ c) := by
      rw [show R b ((R a)⁻¹ c) = R b ((R b)⁻¹ c) from by rw [h1]]; simp
    exact hne (hR.1 _ h2)
  · have : (R r)⁻¹ i = i := hfix
    rw [Equiv.Perm.inv_eq_iff_eq] at this
    exact this.symm

open scoped Classical in
theorem card_filter_inv {J : ℕ} (Z : PRect m n → Prop) :
    ((Om m n J).filter fun R ↦ Z (inv R)).card = ((Om m n J).filter Z).card := by
  apply card_bij (fun R _ ↦ inv R)
  · intro R hR
    rw [mem_filter] at hR ⊢
    exact ⟨inv_mem_Om hR.1, hR.2⟩
  · intro R _ R' _ hRR
    simpa [inv_inv] using congrArg inv hRR
  · intro R hR
    rw [mem_filter] at hR
    exact ⟨inv R, by rw [mem_filter]; exact ⟨inv_mem_Om hR.1, by simpa [inv_inv] using hR.2⟩,
      inv_inv R⟩

end LatinAsymptotics.Switching
