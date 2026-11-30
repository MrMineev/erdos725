import LatinAsymptotics.Statement
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# Extending a Latin rectangle by one row

The number of ways to add a row to a `k × n` Latin rectangle is the permanent of a `0`-`1`
matrix all of whose row and column sums are `n - k`.
-/

open Finset

namespace LatinAsymptotics

variable {k n : ℕ}

/-- The type of `k × n` Latin rectangles, as counted by `Erdos725.L`. -/
abbrev Rect (k n : ℕ) := {M : Fin k → Fin n → Fin n // Erdos725.IsLatinRectangle M}

/-- Rows that can be appended to `M`. -/
abbrev Ext (M : Fin k → Fin n → Fin n) :=
  {r : Fin n → Fin n // Function.Injective r ∧ ∀ i j, r j ≠ M i j}

/-- The availability matrix: entry `(s, j)` is `1` if symbol `s` does not occur in column `j`. -/
noncomputable def avail (M : Fin k → Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  fun s j ↦ if ∀ i, M i j ≠ s then 1 else 0

theorem card_filter_forall_ne (f : Fin k → Fin n) (hf : Function.Injective f) :
    (univ.filter fun s ↦ ∀ i, f i ≠ s).card = n - k := by
  have : (univ.filter fun s ↦ ∀ i, f i ≠ s) = (univ.image f)ᶜ := by
    ext s; simp
  rw [this, card_compl, card_image_of_injective _ hf]
  simp

/-- Append a row. -/
def snocRow (M : Fin k → Fin n → Fin n) (r : Fin n → Fin n) : Fin (k + 1) → Fin n → Fin n :=
  Fin.snoc (α := fun _ ↦ Fin n → Fin n) M r

theorem snocRow_castSucc (M : Fin k → Fin n → Fin n) (r : Fin n → Fin n) (i : Fin k) :
    snocRow M r i.castSucc = M i := by
  simp [snocRow]

theorem snocRow_last (M : Fin k → Fin n → Fin n) (r : Fin n → Fin n) :
    snocRow M r (Fin.last k) = r := by
  simp [snocRow]

theorem isLatinRectangle_snocRow {M : Fin k → Fin n → Fin n} (hM : Erdos725.IsLatinRectangle M)
    {r : Fin n → Fin n} (hr : Function.Injective r ∧ ∀ i j, r j ≠ M i j) :
    Erdos725.IsLatinRectangle (snocRow M r) := by
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => rw [snocRow_last]; exact hr.1
    | cast i => rw [snocRow_castSucc]; exact hM.1 i
  · intro j a b hab
    simp only at hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        rw [snocRow_last, snocRow_castSucc] at hab
        exact absurd hab (hr.2 b j)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        rw [snocRow_last, snocRow_castSucc] at hab
        exact absurd hab.symm (hr.2 a j)
      | cast b =>
        rw [snocRow_castSucc, snocRow_castSucc] at hab
        rw [hM.2 j hab]

/-- A `(k+1) × n` Latin rectangle is a `k × n` Latin rectangle together with an admissible row. -/
def rectSuccEquiv : Rect (k + 1) n ≃ Σ M : Rect k n, Ext M.1 where
  toFun M :=
    ⟨⟨fun i ↦ M.1 i.castSucc, fun i ↦ M.2.1 i.castSucc, fun j a b hab ↦
        Fin.castSucc_injective _ (M.2.2 j hab)⟩,
      ⟨M.1 (Fin.last k), M.2.1 _, fun i j h ↦
        (Fin.castSucc_lt_last i).ne (M.2.2 j h.symm)⟩⟩
  invFun P := ⟨snocRow P.1.1 P.2.1, isLatinRectangle_snocRow P.1.2 P.2.2⟩
  left_inv M := by
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last => simp [snocRow]
    | cast i => simp [snocRow]
  right_inv P := by
    obtain ⟨⟨M, hM⟩, ⟨r, hr⟩⟩ := P
    refine Sigma.ext (Subtype.ext (by funext i; simp [snocRow])) ?_
    exact (Subtype.heq_iff_coe_eq (by intro x; simp [snocRow])).2 (by simp [snocRow])

noncomputable instance : Fintype (Rect k n) := Fintype.ofFinite _

theorem L_succ_eq_sum : Erdos725.L (k + 1) n = ∑ M : Rect k n, Nat.card (Ext M.1) := by
  unfold Erdos725.L
  rw [Nat.card_congr rectSuccEquiv, Nat.card_sigma]

/-- Admissible rows are the permutations avoiding the symbols already used in each column. -/
noncomputable def extEquivPerm (M : Fin k → Fin n → Fin n) :
    Ext M ≃ {σ : Equiv.Perm (Fin n) // ∀ i j, σ j ≠ M i j} where
  toFun r := ⟨Equiv.ofBijective r.1 (Finite.injective_iff_bijective.1 r.2.1), r.2.2⟩
  invFun σ := ⟨σ.1, σ.1.injective, σ.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)

theorem permanent_avail (M : Fin k → Fin n → Fin n) :
    (avail M).permanent = Nat.card (Ext M) := by
  classical
  rw [Nat.card_congr (extEquivPerm M), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Matrix.permanent]
  have : ∀ σ : Equiv.Perm (Fin n),
      ∏ j, avail M (σ j) j = if ∀ i j, σ j ≠ M i j then (1 : ℝ) else 0 := by
    intro σ
    unfold avail
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, forall_const]
    congr 1
    apply propext
    constructor
    · intro h i j; exact (h j i).symm
    · intro h j i; exact (h i j).symm
  simp_rw [this]
  rw [Finset.sum_boole]

theorem avail_col_sum {M : Fin k → Fin n → Fin n} (hM : Erdos725.IsLatinRectangle M)
    (j : Fin n) : ∑ s, avail M s j = ((n - k : ℕ) : ℝ) := by
  unfold avail
  rw [Finset.sum_boole, card_filter_forall_ne (fun i ↦ M i j) (hM.2 j)]

theorem avail_col_card {M : Fin k → Fin n → Fin n} (hM : Erdos725.IsLatinRectangle M)
    (j : Fin n) : (univ.filter fun s ↦ avail M s j ≠ 0).card = n - k := by
  rw [← card_filter_forall_ne (fun i ↦ M i j) (hM.2 j)]
  congr 1
  ext s
  simp [avail]

theorem avail_row_sum {M : Fin k → Fin n → Fin n} (hM : Erdos725.IsLatinRectangle M)
    (s : Fin n) : ∑ j, avail M s j = ((n - k : ℕ) : ℝ) := by
  unfold avail
  rw [Finset.sum_boole]
  let e : Fin k → Fin n ≃ Fin n := fun i ↦
    Equiv.ofBijective (M i) (Finite.injective_iff_bijective.1 (hM.1 i))
  have he : ∀ i j, M i j = s ↔ (e i).symm s = j := by
    intro i j
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  have hinj : Function.Injective fun i ↦ (e i).symm s := by
    intro a b hab
    have h1 : M a ((e a).symm s) = s := (he a _).2 rfl
    have h2 : M b ((e a).symm s) = s := (he b _).2 hab.symm
    exact hM.2 _ (h1.trans h2.symm)
  rw [← card_filter_forall_ne _ hinj]
  congr 2
  ext j
  simp only [mem_filter, mem_univ, true_and, ne_eq]
  exact forall_congr' fun i ↦ not_congr (he i j)

end LatinAsymptotics
