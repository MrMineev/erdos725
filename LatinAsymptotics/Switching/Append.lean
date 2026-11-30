import LatinAsymptotics.Switching.Basic

/-!
# Appending a row

`n! * |Om m n n| = L(m+1, n)`: a rectangle with an appended row `π` corresponds, after
relabelling the symbols by `π⁻¹`, to a rectangle to which the identity row can be appended.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- Relabel the symbols by `π`. -/
def relabel (π : Equiv.Perm (Fin n)) (R : PRect m n) : PRect m n := fun r ↦ π * R r

theorem isLatin_relabel (π : Equiv.Perm (Fin n)) {R : PRect m n} (h : IsLatin R) :
    IsLatin (relabel π R) := fun c _ _ hab ↦ h c (π.injective hab)

/-- Rows that can be appended, as permutations. -/
noncomputable def extEquiv (R : PRect m n) :
    Ext (fun r c ↦ R r c) ≃ {π : Equiv.Perm (Fin n) // ∀ r c, π c ≠ R r c} where
  toFun e := ⟨Equiv.ofBijective e.1 (Finite.injective_iff_bijective.mp e.2.1),
    fun r c ↦ e.2.2 r c⟩
  invFun π := ⟨fun c ↦ π.1 c, π.1.injective, fun r c ↦ π.2 r c⟩
  left_inv e := by apply Subtype.ext; rfl
  right_inv π := by apply Subtype.ext; ext c; rfl

theorem relabel_mem_Om_iff (π : Equiv.Perm (Fin n)) (R : PRect m n) :
    relabel π⁻¹ R ∈ Om m n n ↔ IsLatin R ∧ ∀ r c, π c ≠ R r c := by
  rw [mem_Om]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun c a b hab ↦ h1 c (by simpa [relabel] using hab), fun r c hc ↦ ?_⟩
    apply h2 r c c.isLt
    simp [relabel, ← hc]
  · rintro ⟨h1, h2⟩
    refine ⟨isLatin_relabel _ h1, fun r i _ hi ↦ h2 r i ?_⟩
    have : π (π⁻¹ (R r i)) = π i := by simpa [relabel] using congrArg π hi
    simpa using this.symm

theorem factorial_mul_card_Om : n.factorial * (Om m n n).card = Erdos725.L (m + 1) n := by
  classical
  rw [L_succ_eq_sum, ← Fintype.sum_equiv rectEquiv
    (fun R : {R : PRect m n // IsLatin R} ↦
      Fintype.card {π : Equiv.Perm (Fin n) // ∀ r c, π c ≠ R.1 r c})
    (fun M ↦ Nat.card (Ext M.1))
    (fun R ↦ by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_congr (extEquiv R.1)).symm)]
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (univ.filter fun R : PRect m n ↦ IsLatin R ∧ ∀ r c, π c ≠ R r c).card
        = (Om m n n).card := by
    intro π
    apply card_bij (fun R _ ↦ relabel π⁻¹ R)
    · intro R hR
      exact (relabel_mem_Om_iff π R).mpr (by simpa using hR)
    · intro R _ R' _ h
      funext r
      have := congrFun h r
      simpa [relabel] using this
    · intro R hR
      refine ⟨relabel π R, ?_, ?_⟩
      · have : relabel π⁻¹ (relabel π R) = R := by funext r; simp [relabel]
        have h := (relabel_mem_Om_iff π (relabel π R)).mp (by rw [this]; exact hR)
        simpa using h
      · funext r; simp [relabel]
  have h2 : ∑ R : {R : PRect m n // IsLatin R},
      Fintype.card {π : Equiv.Perm (Fin n) // ∀ r c, π c ≠ R.1 r c}
      = ∑ π : Equiv.Perm (Fin n),
        (univ.filter fun R : PRect m n ↦ IsLatin R ∧ ∀ r c, π c ≠ R r c).card := by
    simp_rw [Fintype.card_subtype, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [← sum_subtype (univ.filter fun R : PRect m n ↦ IsLatin R) (by simp)
      (fun R ↦ if ∀ r c, π c ≠ R r c then 1 else 0), sum_filter]
    refine sum_congr rfl fun R _ ↦ ?_
    by_cases h : IsLatin R <;> simp [h]
  rw [h2, sum_congr rfl fun π _ ↦ h1 π]
  simp [Fintype.card_perm]

end LatinAsymptotics.Switching
