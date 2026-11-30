import LatinAsymptotics.Gurvits.Stable
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# The product polynomial of a doubly stochastic matrix

`p_A = ∏ i, ∑ j, A i j * x_j` is H-stable with capacity `1`, and its coefficient of `x_1 ⋯ x_n`
is the permanent of `A`.
-/

open Finset MvPolynomial

namespace LatinAsymptotics

variable {n : ℕ}

/-- `p_A = ∏ i, ∑ j, A i j * x_j`. -/
noncomputable def prodPoly (A : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∏ i, ∑ j, C (A i j) * X j

theorem prodPoly_hom (A : Matrix (Fin n) (Fin n) ℝ) : (prodPoly A).IsHomogeneous n := by
  have := IsHomogeneous.prod univ (fun i ↦ ∑ j, C (A i j) * X j) (fun _ ↦ 1) (fun i _ ↦
    IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (A i j) j)
  simpa [prodPoly] using this

theorem coeff_nonneg_mul {σ : Type*} {p q : MvPolynomial σ ℝ} (hp : ∀ s, 0 ≤ p.coeff s)
    (hq : ∀ s, 0 ≤ q.coeff s) (s : σ →₀ ℕ) : 0 ≤ (p * q).coeff s := by
  classical
  rw [coeff_mul]
  exact sum_nonneg fun x _ ↦ mul_nonneg (hp _) (hq _)

theorem prodPoly_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (s : Fin n →₀ ℕ) :
    0 ≤ (prodPoly A).coeff s := by
  classical
  unfold prodPoly
  revert s
  refine Finset.prod_induction _ (fun p : MvPolynomial (Fin n) ℝ ↦ ∀ s, 0 ≤ p.coeff s)
    (fun p q hp hq ↦ coeff_nonneg_mul hp hq) ?_ ?_
  · intro s
    rw [coeff_one]
    split_ifs <;> norm_num
  · intro i _ s
    rw [coeff_sum]
    refine sum_nonneg fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · simpa using hA i j
    · simp

theorem aeval_prodPoly (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℂ) :
    aeval z (prodPoly A) = ∏ i, ∑ j, (A i j : ℂ) * z j := by
  simp [prodPoly, map_prod, map_sum]

theorem eval_prodPoly (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (prodPoly A) = ∏ i, ∑ j, A i j * x j := by
  simp [prodPoly, map_prod, map_sum]

theorem prodPoly_stable {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    HStable (prodPoly A) := by
  intro z hz
  rw [aeval_prodPoly, prod_ne_zero_iff]
  intro i _ h0
  have hre : (∑ j, (A i j : ℂ) * z j).re = ∑ j, A i j * (z j).re := by
    simp [Complex.re_sum]
  have hpos : 0 < ∑ j, A i j * (z j).re := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < A i j := by
      by_contra hne
      rw [not_exists] at hne
      have h1 := sum_row_of_mem_doublyStochastic hA i
      have : ∑ j, A i j ≤ 0 := sum_nonpos fun j _ ↦ not_lt.1 (hne j)
      linarith
    refine sum_pos' (fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hA) (hz j).le)
      ⟨j, mem_univ _, mul_pos hj (hz j)⟩
  rw [h0] at hre
  simp at hre
  linarith

theorem prodPoly_cap {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    CapGe (prodPoly A) 1 := by
  intro x hx
  rw [eval_prodPoly, one_mul]
  calc ∏ j, x j = ∏ j, x j ^ (∑ i, A i j) := by
        refine prod_congr rfl fun j _ ↦ ?_
        rw [sum_col_of_mem_doublyStochastic hA, Real.rpow_one]
    _ = ∏ j, ∏ i, x j ^ A i j := by
        refine prod_congr rfl fun j _ ↦ Real.rpow_sum_of_pos (hx j) _ _
    _ = ∏ i, ∏ j, x j ^ A i j := prod_comm
    _ ≤ ∏ i, ∑ j, A i j * x j := by
        refine prod_le_prod (fun i _ ↦ prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j).le _) ?_
        intro i _
        exact Real.geom_mean_le_arith_mean_weighted univ (fun j ↦ A i j) x
          (fun j _ ↦ nonneg_of_mem_doublyStochastic hA) (sum_row_of_mem_doublyStochastic hA i)
          (fun j _ ↦ (hx j).le)

theorem prodPoly_good {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    Good (prodPoly A) 1 :=
  ⟨prodPoly_hom A, prodPoly_nonneg fun _ _ ↦ nonneg_of_mem_doublyStochastic hA,
    prodPoly_stable hA, prodPoly_cap hA⟩

theorem degreeOf_linear_le (a : Fin n → ℝ) (j : Fin n) :
    degreeOf j (∑ j', C (a j') * X j') ≤ if a j ≠ 0 then 1 else 0 := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, coeff_sum] at hm
  obtain ⟨j', -, hj'⟩ := exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_C_mul, coeff_X] at hj'
  by_cases hmj : Finsupp.single j' 1 = m
  · subst hmj
    by_cases hjj : j' = j
    · subst hjj
      have : a j' ≠ 0 := by
        intro h0
        simp [h0] at hj'
      simp [this]
    · simp [Finsupp.single_eq_of_ne' hjj]
  · simp [hmj] at hj'

theorem degreeOf_prodPoly_le (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    degreeOf j (prodPoly A) ≤ (univ.filter fun i ↦ A i j ≠ 0).card := by
  classical
  refine (degreeOf_prod_le j univ _).trans ?_
  refine (sum_le_sum fun i _ ↦ degreeOf_linear_le (A i) j).trans ?_
  rw [card_filter]

theorem sum_single_eq_ones_iff (f : Fin n → Fin n) :
    ∑ i, Finsupp.single (f i) 1 = ones n ↔ Function.Bijective f := by
  classical
  have key : ∀ j, (∑ i, Finsupp.single (f i) (1 : ℕ)) j = (univ.filter fun i ↦ f i = j).card := by
    intro j
    rw [Finsupp.finsetSum_apply, card_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.single_apply]
  constructor
  · intro h
    rw [← Finite.surjective_iff_bijective]
    intro j
    have := key j
    rw [h] at this
    have h1 : (univ.filter fun i ↦ f i = j).card = 1 := by simpa [ones] using this.symm
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (univ.filter fun i ↦ f i = j).card)
    exact ⟨i, (mem_filter.1 hi).2⟩
  · intro h
    ext j
    rw [key]
    obtain ⟨i, rfl⟩ := h.2 j
    have : (univ.filter fun i' ↦ f i' = f i) = {i} := by
      ext i'
      simp [h.1.eq_iff]
    simp [this, ones]

theorem coeff_ones_prodPoly (A : Matrix (Fin n) (Fin n) ℝ) :
    (prodPoly A).coeff (ones n) = A.permanent := by
  classical
  have e : prodPoly A = ∑ f : Fin n → Fin n,
      monomial (∑ i, Finsupp.single (f i) 1) (∏ i, A i (f i)) := by
    unfold prodPoly
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine sum_congr rfl fun f _ ↦ ?_
    have hX : ∏ i, (X (f i) : MvPolynomial (Fin n) ℝ)
        = monomial (∑ i, Finsupp.single (f i) 1) 1 := by
      rw [monomial_sum_one]
      rfl
    rw [prod_mul_distrib, ← map_prod, hX, C_mul_monomial, mul_one]
  rw [e, coeff_sum]
  simp only [coeff_monomial, sum_single_eq_ones_iff]
  rw [← Matrix.permanent_transpose, Matrix.permanent, ← sum_filter]
  refine (sum_bij (fun (σ : Equiv.Perm (Fin n)) _ ↦ (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_).symm
  · intro σ _
    exact mem_filter.2 ⟨mem_univ _, σ.bijective⟩
  · intro σ _ τ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    exact ⟨Equiv.ofBijective f (mem_filter.1 hf).2, mem_univ _, rfl⟩
  · intro σ _
    simp [Matrix.transpose_apply]

/-- **Gurvits's inequality** in the form of Laurent–Schrijver. -/
theorem gurvits_permanent (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) (d : ℕ)
    (hd : ∀ j, (univ.filter fun i ↦ A i j ≠ 0).card ≤ d) :
    ∏ i : Fin n, gurvitsG (min (i.val + 1) d) ≤ A.permanent := by
  have := (prodPoly_good hA).coeff_ones_ge d one_pos
    (fun j ↦ (degreeOf_prodPoly_le A j).trans (hd j))
  rwa [one_mul, coeff_ones_prodPoly] at this

end LatinAsymptotics
