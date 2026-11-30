import Erdos725Proof.Identities

/-!
# Powers of a rank-one perturbation (paper, Section 7, proof of Lemma `lem:M`)

This file contains the linear algebra of the "Bound on `ρ_r`" step in the proof of
Lemma `lem:M`. Let `T = Y + lam • φ ψᵀ` be a real square matrix, where `Y` has `ℓ²` operator
norm at most `θ`, entries at most `α` in absolute value, and `φ`, `ψ` are vectors with
`∑ φ² ≤ 1`, `∑ ψ² ≤ 1`, `|φ|, |ψ| ≤ hm` and `|ψ · φ| ≤ g0`.

* `OpBound M c` says that `‖M x‖₂ ≤ c ‖x‖₂` for all `x` (written with squares).
* `abs_pow_apply_le_pow`: if `OpBound T q` then `|T ^ r [a, b]| ≤ q ^ r`.
* `abs_pow_apply_le_wSeq`: `|T ^ r [a, b]| ≤ wSeq … r` for `r ≥ 1`, where `wSeq` is an explicit
  sequence (the sum of the bounds of the words in `X = lam • φ ψᵀ` and `Y` of the paper,
  organised by the first occurrence of `X`).
* `sum_wSeq_le`: `∑_{1 ≤ r < n} wSeq r ≤ α + θ²/(1-θ) + |lam| H² / (1 - |lam| G)` with
  `H = hm + θ/(1-θ)` and `G = g0 + θ/(1-θ)`.
-/

open Finset Matrix

namespace Erdos725Proof.FixedSupport

variable {ι : Type*} [Fintype ι]

/-- `‖M x‖₂ ≤ c ‖x‖₂` for all `x`, i.e. (for `c ≥ 0`) the `ℓ²` operator norm of `M` is at
most `c`. -/
def OpBound (M : Matrix ι ι ℝ) (c : ℝ) : Prop :=
  ∀ x : ι → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ c ^ 2 * (x ⬝ᵥ x)

theorem OpBound.mul {M M' : Matrix ι ι ℝ} {c c' : ℝ} (h : OpBound M c) (h' : OpBound M' c') :
    OpBound (M * M') (c * c') := by
  intro x
  rw [← mulVec_mulVec]
  calc _ ≤ c ^ 2 * (M' *ᵥ x ⬝ᵥ M' *ᵥ x) := h _
    _ ≤ c ^ 2 * (c' ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (h' x) (sq_nonneg c)
    _ = _ := by ring

theorem OpBound.pow [DecidableEq ι] {M : Matrix ι ι ℝ} {c : ℝ} (h : OpBound M c) (r : ℕ) :
    OpBound (M ^ r) (c ^ r) := by
  induction r with
  | zero => intro x; simp
  | succ r ih => rw [pow_succ, pow_succ]; exact ih.mul h

omit [Fintype ι] in
theorem dotProduct_self_nonneg' [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- Cauchy–Schwarz with an operator bound. -/
theorem OpBound.abs_dotProduct_le {M : Matrix ι ι ℝ} {c : ℝ} (h : OpBound M c) (hc : 0 ≤ c)
    {x y : ι → ℝ} (hx : x ⬝ᵥ x ≤ 1) (hy : y ⬝ᵥ y ≤ 1) : |x ⬝ᵥ M *ᵥ y| ≤ c := by
  refine abs_le_of_sq_le_sq ?_ hc
  have h1 : (x ⬝ᵥ M *ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (M *ᵥ y ⬝ᵥ M *ᵥ y) := by
    simp only [dotProduct, ← pow_two]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 := h y
  have h3 : c ^ 2 * (y ⬝ᵥ y) ≤ c ^ 2 := by nlinarith [sq_nonneg c]
  have h4 := dotProduct_self_nonneg' (M *ᵥ y)
  nlinarith [dotProduct_self_nonneg' x]

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem single_dotProduct_self [DecidableEq ι] (a : ι) :
    (Pi.single a (1 : ℝ) : ι → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by
  simp

theorem apply_eq_dotProduct (M : Matrix ι ι ℝ) (a b : ι) :
    M a b = Pi.single a 1 ⬝ᵥ M *ᵥ Pi.single b 1 := by
  simp

/-- If `‖T‖ ≤ q` then `|T ^ r [a, b]| ≤ q ^ r`. -/
theorem abs_pow_apply_le_pow {T : Matrix ι ι ℝ} {q : ℝ} (h : OpBound T q) (hq : 0 ≤ q) (r : ℕ)
    (a b : ι) : |(T ^ r) a b| ≤ q ^ r := by
  rw [apply_eq_dotProduct (T ^ r) a b]
  exact (h.pow r).abs_dotProduct_le (pow_nonneg hq r) (single_dotProduct_self a).le
    (single_dotProduct_self b).le

/-- Expansion of `(Y + X) ^ r` by the first occurrence of `X`. -/
theorem add_pow_first (Y X : Matrix ι ι ℝ) (r : ℕ) :
    (Y + X) ^ r = Y ^ r + ∑ i ∈ range r, Y ^ i * X * (Y + X) ^ (r - 1 - i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    have : ∀ i ∈ range r, Y ^ (i + 1) * X * (Y + X) ^ (r + 1 - 1 - (i + 1))
        = Y * (Y ^ i * X * (Y + X) ^ (r - 1 - i)) := by
      intro i hi
      rw [pow_succ', show r + 1 - 1 - (i + 1) = r - 1 - i by omega]
      simp only [Matrix.mul_assoc]
    rw [sum_congr rfl this, ← mul_sum]
    nth_rewrite 1 [pow_succ']
    rw [Matrix.add_mul]
    nth_rewrite 1 [ih]
    simp only [pow_zero, Matrix.one_mul, Nat.add_sub_cancel, Nat.sub_zero, pow_succ']
    rw [Matrix.mul_add]
    abel

section seq

variable (θ hm g0 lam α : ℝ)

/-- Bound for `|ψᵀ Y ^ i [b]|` and `|Y ^ i φ [a]|`. -/
noncomputable def hSeq (i : ℕ) : ℝ := if i = 0 then hm else θ ^ i

/-- Bound for `|ψᵀ Y ^ i φ|`. -/
noncomputable def gSeq (i : ℕ) : ℝ := if i = 0 then g0 else θ ^ i

/-- Bound for `|ψᵀ T ^ l [b]|`. -/
noncomputable def vSeq : ℕ → ℝ
  | l => hSeq θ hm l + |lam| * ∑ i : Fin l, gSeq θ g0 i * vSeq (l - 1 - i)
decreasing_by
  have := i.isLt
  omega

/-- Bound for `|Y ^ r [a, b]|`, `r ≥ 1`. -/
noncomputable def ySeq (r : ℕ) : ℝ := if r = 1 then α else θ ^ r

/-- Bound for `|T ^ r [a, b]|`, `r ≥ 1`. -/
noncomputable def wSeq (r : ℕ) : ℝ :=
  ySeq θ α r + |lam| * ∑ i ∈ range r, hSeq θ hm i * vSeq θ hm g0 lam (r - 1 - i)

theorem vSeq_eq (l : ℕ) : vSeq θ hm g0 lam l
    = hSeq θ hm l + |lam| * ∑ i ∈ range l, gSeq θ g0 i * vSeq θ hm g0 lam (l - 1 - i) := by
  rw [vSeq, Fin.sum_univ_eq_sum_range (fun i ↦ gSeq θ g0 i * vSeq θ hm g0 lam (l - 1 - i))]

variable {θ hm g0 lam α}

theorem hSeq_nonneg (hθ : 0 ≤ θ) (hhm : 0 ≤ hm) (i : ℕ) : 0 ≤ hSeq θ hm i := by
  unfold hSeq; split_ifs <;> positivity

theorem gSeq_nonneg (hθ : 0 ≤ θ) (hg0 : 0 ≤ g0) (i : ℕ) : 0 ≤ gSeq θ g0 i := by
  unfold gSeq; split_ifs <;> positivity

theorem vSeq_nonneg (hθ : 0 ≤ θ) (hhm : 0 ≤ hm) (hg0 : 0 ≤ g0) (l : ℕ) :
    0 ≤ vSeq θ hm g0 lam l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rw [vSeq_eq]
    refine add_nonneg (hSeq_nonneg hθ hhm l) (mul_nonneg (abs_nonneg _) (sum_nonneg ?_))
    intro i hi
    exact mul_nonneg (gSeq_nonneg hθ hg0 i) (ih _ (by have := mem_range.mp hi; omega))

/-- A convolution sum is at most the product of the sums. -/
theorem conv_sum_le {f g : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (n : ℕ) :
    ∑ l ∈ range n, ∑ i ∈ range l, f i * g (l - 1 - i)
      ≤ (∑ i ∈ range n, f i) * ∑ m ∈ range n, g m := by
  rw [sum_mul_sum, ← sum_product', sum_sigma']
  have hinj : Set.InjOn (fun x : (_ : ℕ) × ℕ ↦ (x.2, x.1 - 1 - x.2))
      ((range n).sigma fun l ↦ range l : Finset ((_ : ℕ) × ℕ)) := by
    rintro ⟨l, i⟩ h ⟨l', i'⟩ h' e
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_range] at h h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, e2⟩ := e
    have : l = l' := by omega
    subst this
    rfl
  rw [← sum_image (f := fun p : ℕ × ℕ ↦ f p.1 * g p.2) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ mul_nonneg (hf _) (hg _)
  intro p hp
  simp only [mem_image, mem_sigma, mem_range] at hp
  obtain ⟨⟨l, i⟩, ⟨h1, h2⟩, rfl⟩ := hp
  simp only [mem_product, mem_range]
  simp only at h1 h2
  omega

theorem geom_le (hθ : 0 ≤ θ) (hθ1 : θ < 1) (n : ℕ) : ∑ i ∈ range n, θ ^ i ≤ 1 / (1 - θ) := by
  rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
  linarith [pow_nonneg hθ n]

theorem sum_hSeq_le (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hhm : 0 ≤ hm) (n : ℕ) :
    ∑ i ∈ range n, hSeq θ hm i ≤ hm + θ / (1 - θ) := by
  rcases n with _ | n
  · have : 0 ≤ θ / (1 - θ) := div_nonneg hθ (by linarith)
    simp only [range_zero, sum_empty]
    linarith
  · rw [sum_range_succ']
    have : ∀ i ∈ range n, hSeq θ hm (i + 1) = θ * θ ^ i := fun i _ ↦ by
      simp [hSeq, pow_succ']
    rw [sum_congr rfl this, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (geom_le hθ hθ1 n) hθ
    simp only [hSeq, if_true]
    rw [mul_one_div] at this
    linarith

theorem sum_gSeq_le (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hg0 : 0 ≤ g0) (n : ℕ) :
    ∑ i ∈ range n, gSeq θ g0 i ≤ g0 + θ / (1 - θ) :=
  sum_hSeq_le (hm := g0) hθ hθ1 hg0 n

/-- `∑_{l < n} v_l ≤ H / (1 - |lam| G)`. -/
theorem sum_vSeq_le (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hhm : 0 ≤ hm) (hg0 : 0 ≤ g0)
    (hG : |lam| * (g0 + θ / (1 - θ)) < 1) (n : ℕ) :
    ∑ l ∈ range n, vSeq θ hm g0 lam l
      ≤ (hm + θ / (1 - θ)) / (1 - |lam| * (g0 + θ / (1 - θ))) := by
  set V := ∑ l ∈ range n, vSeq θ hm g0 lam l with hV
  have hV0 : 0 ≤ V := sum_nonneg fun l _ ↦ vSeq_nonneg hθ hhm hg0 l
  have h1 : V = ∑ l ∈ range n, hSeq θ hm l
      + |lam| * ∑ l ∈ range n, ∑ i ∈ range l, gSeq θ g0 i * vSeq θ hm g0 lam (l - 1 - i) := by
    rw [hV, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun l _ ↦ vSeq_eq θ hm g0 lam l
  have h2 := conv_sum_le (gSeq_nonneg hθ hg0) (vSeq_nonneg (lam := lam) hθ hhm hg0) n
  have h3 := mul_le_mul_of_nonneg_right (sum_gSeq_le hθ hθ1 hg0 n) hV0
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg lam)
  have h5 := sum_hSeq_le hθ hθ1 hhm n
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem sum_ySeq_le (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hα : 0 ≤ α) (n : ℕ) :
    ∑ r ∈ Ico 1 n, ySeq θ α r ≤ α + θ ^ 2 / (1 - θ) := by
  have h0 : 0 ≤ θ ^ 2 / (1 - θ) := div_nonneg (sq_nonneg θ) (by linarith)
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [Ico_eq_empty (by omega), sum_empty]
    linarith
  · rw [sum_eq_sum_Ico_succ_bot (by omega), sum_Ico_eq_sum_range]
    have : ∀ k ∈ range (n - (1 + 1)), ySeq θ α (1 + 1 + k) = θ ^ 2 * θ ^ k := fun k _ ↦ by
      rw [ySeq, if_neg (by omega), pow_add]
    rw [sum_congr rfl this, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (geom_le hθ hθ1 (n - (1 + 1))) (sq_nonneg θ)
    rw [mul_one_div] at this
    simp only [ySeq, if_true]
    linarith

/-- `∑_{1 ≤ r < n} w_r ≤ α + θ²/(1-θ) + |lam| H² / (1 - |lam| G)`, where
`H = hm + θ/(1-θ)` and `G = g0 + θ/(1-θ)`. -/
theorem sum_wSeq_le (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hhm : 0 ≤ hm) (hg0 : 0 ≤ g0) (hα : 0 ≤ α)
    (hG : |lam| * (g0 + θ / (1 - θ)) < 1) (n : ℕ) :
    ∑ r ∈ Ico 1 n, wSeq θ hm g0 lam α r
      ≤ α + θ ^ 2 / (1 - θ)
        + |lam| * (hm + θ / (1 - θ)) ^ 2 / (1 - |lam| * (g0 + θ / (1 - θ))) := by
  have hH : 0 ≤ hm + θ / (1 - θ) := add_nonneg hhm (div_nonneg hθ (by linarith))
  have hv := vSeq_nonneg (lam := lam) hθ hhm hg0
  have h1 : ∑ r ∈ Ico 1 n, ∑ i ∈ range r, hSeq θ hm i * vSeq θ hm g0 lam (r - 1 - i)
      ≤ ∑ r ∈ range n, ∑ i ∈ range r, hSeq θ hm i * vSeq θ hm g0 lam (r - 1 - i) :=
    sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
      simp only [mem_Ico, mem_range] at hr ⊢; omega)
      fun r _ _ ↦ sum_nonneg fun i _ ↦ mul_nonneg (hSeq_nonneg hθ hhm i) (hv _)
  have h2 := conv_sum_le (hSeq_nonneg hθ hhm) hv n
  have h3 : (∑ i ∈ range n, hSeq θ hm i) * ∑ m ∈ range n, vSeq θ hm g0 lam m
      ≤ (hm + θ / (1 - θ))
        * ((hm + θ / (1 - θ)) / (1 - |lam| * (g0 + θ / (1 - θ)))) :=
    mul_le_mul (sum_hSeq_le hθ hθ1 hhm n) (sum_vSeq_le hθ hθ1 hhm hg0 hG n)
      (sum_nonneg fun l _ ↦ hv l) hH
  have h4 := mul_le_mul_of_nonneg_left ((h1.trans h2).trans h3) (abs_nonneg lam)
  have h5 := sum_ySeq_le hθ hθ1 hα n
  simp only [wSeq, sum_add_distrib, ← mul_sum]
  have : |lam| * (hm + θ / (1 - θ)) ^ 2 / (1 - |lam| * (g0 + θ / (1 - θ)))
      = |lam| * ((hm + θ / (1 - θ))
        * ((hm + θ / (1 - θ)) / (1 - |lam| * (g0 + θ / (1 - θ))))) := by ring
  rw [this]
  linarith

end seq

section main

variable {Y : Matrix ι ι ℝ} {φ ψ : ι → ℝ} {θ hm g0 lam α : ℝ}

theorem abs_vecMul_pow_le (hY : OpBound Y θ) (hθ : 0 ≤ θ) (hψ1 : ψ ⬝ᵥ ψ ≤ 1)
    (hψm : ∀ a, |ψ a| ≤ hm) (i : ℕ) (b : ι) : |(ψ ᵥ* Y ^ i) b| ≤ hSeq θ hm i := by
  unfold hSeq
  split_ifs with h
  · subst h; simpa using hψm b
  · have : (ψ ᵥ* Y ^ i) b = ψ ⬝ᵥ Y ^ i *ᵥ Pi.single b 1 := by
      rw [mulVec_single_one]; rfl
    rw [this]
    exact (hY.pow i).abs_dotProduct_le (pow_nonneg hθ i) hψ1 (single_dotProduct_self b).le

theorem abs_pow_mulVec_le (hY : OpBound Y θ) (hθ : 0 ≤ θ) (hφ1 : φ ⬝ᵥ φ ≤ 1)
    (hφm : ∀ a, |φ a| ≤ hm) (i : ℕ) (a : ι) : |(Y ^ i *ᵥ φ) a| ≤ hSeq θ hm i := by
  unfold hSeq
  split_ifs with h
  · subst h; simpa using hφm a
  · have : (Y ^ i *ᵥ φ) a = Pi.single a 1 ⬝ᵥ Y ^ i *ᵥ φ := by simp
    rw [this]
    exact (hY.pow i).abs_dotProduct_le (pow_nonneg hθ i) (single_dotProduct_self a).le hφ1

theorem abs_dot_pow_le (hY : OpBound Y θ) (hθ : 0 ≤ θ) (hφ1 : φ ⬝ᵥ φ ≤ 1) (hψ1 : ψ ⬝ᵥ ψ ≤ 1)
    (hg : |ψ ⬝ᵥ φ| ≤ g0) (i : ℕ) : |ψ ⬝ᵥ Y ^ i *ᵥ φ| ≤ gSeq θ g0 i := by
  unfold gSeq
  split_ifs with h
  · subst h; simpa using hg
  · exact (hY.pow i).abs_dotProduct_le (pow_nonneg hθ i) hψ1 hφ1

theorem pow_apply_expand (Y : Matrix ι ι ℝ) (φ ψ : ι → ℝ) (lam : ℝ) (r : ℕ) (a b : ι) :
    ((Y + lam • vecMulVec φ ψ) ^ r) a b = (Y ^ r) a b + ∑ i ∈ range r,
      lam * (Y ^ i *ᵥ φ) a * (ψ ᵥ* (Y + lam • vecMulVec φ ψ) ^ (r - 1 - i)) b := by
  nth_rewrite 1 [add_pow_first]
  rw [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, mul_assoc]

theorem vecMul_pow_expand (Y : Matrix ι ι ℝ) (φ ψ : ι → ℝ) (lam : ℝ) (l : ℕ) (b : ι) :
    (ψ ᵥ* (Y + lam • vecMulVec φ ψ) ^ l) b = (ψ ᵥ* Y ^ l) b + ∑ i ∈ range l,
      lam * (ψ ⬝ᵥ Y ^ i *ᵥ φ) * (ψ ᵥ* (Y + lam • vecMulVec φ ψ) ^ (l - 1 - i)) b := by
  have : ∀ M : Matrix ι ι ℝ, (ψ ᵥ* M) b = ∑ a, ψ a * M a b := fun M ↦ rfl
  rw [this, this]
  simp only [pow_apply_expand Y φ ψ lam l, mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [dotProduct, sum_mul, mul_sum]
  exact sum_congr rfl fun a _ ↦ by ring

theorem abs_vecMul_pow_le_vSeq (hY : OpBound Y θ) (hθ : 0 ≤ θ) (hφ1 : φ ⬝ᵥ φ ≤ 1)
    (hψ1 : ψ ⬝ᵥ ψ ≤ 1) (hψm : ∀ a, |ψ a| ≤ hm) (hg : |ψ ⬝ᵥ φ| ≤ g0) (l : ℕ) (b : ι) :
    |(ψ ᵥ* (Y + lam • vecMulVec φ ψ) ^ l) b| ≤ vSeq θ hm g0 lam l := by
  have hg0 : 0 ≤ g0 := (abs_nonneg _).trans hg
  induction l using Nat.strong_induction_on generalizing b with
  | _ l ih =>
    rw [vecMul_pow_expand, vSeq_eq, mul_sum]
    refine (abs_add_le _ _).trans (add_le_add (abs_vecMul_pow_le hY hθ hψ1 hψm l b) ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_dot_pow_le hY hθ hφ1 hψ1 hg i)
      (ih _ (by have := mem_range.mp hi; omega) b) (abs_nonneg _) (gSeq_nonneg hθ hg0 i))
      (abs_nonneg _)

/-- **Entries of the powers of a rank-one perturbation.** If `‖Y‖ ≤ θ`, `|Y[a, b]| ≤ α`,
`∑ φ² ≤ 1`, `∑ ψ² ≤ 1`, `|φ|, |ψ| ≤ hm` and `|ψ · φ| ≤ g0`, then
`|(Y + lam • φ ψᵀ) ^ r [a, b]| ≤ wSeq θ hm g0 lam α r` for `r ≥ 1`. -/
theorem abs_pow_apply_le_wSeq (hY : OpBound Y θ) (hθ : 0 ≤ θ) (hα : ∀ a b, |Y a b| ≤ α)
    (hφ1 : φ ⬝ᵥ φ ≤ 1) (hψ1 : ψ ⬝ᵥ ψ ≤ 1) (hφm : ∀ a, |φ a| ≤ hm) (hψm : ∀ a, |ψ a| ≤ hm)
    (hg : |ψ ⬝ᵥ φ| ≤ g0) {r : ℕ} (hr : 1 ≤ r) (a b : ι) :
    |((Y + lam • vecMulVec φ ψ) ^ r) a b| ≤ wSeq θ hm g0 lam α r := by
  have hg0 : 0 ≤ g0 := (abs_nonneg _).trans hg
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a₀⟩⟩
  · exact (hι.false a).elim
  have hhm : 0 ≤ hm := (abs_nonneg _).trans (hφm a₀)
  rw [pow_apply_expand, wSeq, mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold ySeq
    split_ifs with h
    · subst h; simpa using hα a b
    · rw [apply_eq_dotProduct (Y ^ r) a b]
      exact (hY.pow r).abs_dotProduct_le (pow_nonneg hθ r) (single_dotProduct_self a).le
        (single_dotProduct_self b).le
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_pow_mulVec_le hY hθ hφ1 hφm i a)
      (abs_vecMul_pow_le_vSeq hY hθ hφ1 hψ1 hψm hg _ b) (abs_nonneg _)
      (hSeq_nonneg hθ hhm i)) (abs_nonneg _)

end main

end Erdos725Proof.FixedSupport
