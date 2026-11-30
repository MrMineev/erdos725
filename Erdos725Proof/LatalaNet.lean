import Mathlib

/-!
# Nets of the Euclidean unit ball and the operator norm

Deterministic part of the bound on the operator norm of a random matrix (input `in:latala` of
the paper, see `Erdos725Proof/Latala.lean`).

* `exists_half_net`: the closed unit ball of a finite-dimensional real normed space `E` contains
  a finite set `N` with at most `5 ^ dim E` points such that every point of the ball is at
  distance at most `1/2` from `N`.
* `norm_le_of_net`: if `⟪c, y⟫ ≤ M` for all points `c` of such a net then `‖y‖ ≤ 2 M`.
* `opNorm_le_of_net`: if `⟪v, T u⟫ ≤ M` for all `u`, `v` in such nets then `‖T‖ ≤ 4 M`.
* `net n`: a fixed such net in `EuclideanSpace ℝ n`, and `l2_opNorm_le_of_net`: for a real
  matrix `A`, if `∑ i, ∑ j, v i * A i j * u j ≤ M` for all `v ∈ net m`, `u ∈ net n`, then the
  `ℓ²` operator norm of `A` is at most `4 M`.
-/

namespace Erdos725Proof.Latala

open Finset Module

open scoped RealInnerProductSpace

/-- A finite-dimensional real normed space has a `1/2`-net of its closed unit ball with at most
`5 ^ dim` points, all in the ball. -/
theorem exists_half_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ N : Finset E, N.card ≤ 5 ^ finrank ℝ E ∧ (∀ c ∈ N, ‖c‖ ≤ 1) ∧
      ∀ u : E, ‖u‖ ≤ 1 → ∃ c ∈ N, ‖u - c‖ ≤ 1 / 2 := by
  classical
  let P : Finset E → Prop := fun s =>
    (∀ c ∈ s, ‖c‖ ≤ 2) ∧ ∀ c ∈ s, ∀ d ∈ s, c ≠ d → 1 ≤ ‖c - d‖
  have hbd : ∀ s, P s → s.card ≤ 5 ^ finrank ℝ E := fun s hs =>
    Besicovitch.card_le_of_separated s hs.1 hs.2
  let Q : ℕ → Prop := fun k => ∃ s, P s ∧ s.card = k
  have hQ0 : Q 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨s, hs, hcard⟩ : Q (Nat.findGreatest Q (5 ^ finrank ℝ E)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hQ0
  have hmax : ∀ t, P t → t.card ≤ s.card := fun t ht => by
    rw [hcard]
    exact Nat.le_findGreatest (hbd t ht) ⟨t, ht, rfl⟩
  have hnet : ∀ x : E, ‖x‖ ≤ 2 → ∃ c ∈ s, ‖x - c‖ < 1 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxs : x ∉ s := fun h => by
      have := hcon x h
      simp at this
      linarith
    have hP : P (insert x s) := by
      refine ⟨fun c hc => ?_, fun c hc d hd hcd => ?_⟩
      · rcases Finset.mem_insert.1 hc with h | h
        · rw [h]
          exact hx
        · exact hs.1 c h
      · rcases Finset.mem_insert.1 hc with h | h <;> rcases Finset.mem_insert.1 hd with h' | h'
        · exact absurd (h.trans h'.symm) hcd
        · rw [h]
          exact hcon d h'
        · rw [h', norm_sub_rev]
          exact hcon c h
        · exact hs.2 c h d h' hcd
    have := hmax _ hP
    rw [Finset.card_insert_of_notMem hxs] at this
    omega
  refine ⟨s.image fun c => (1 / 2 : ℝ) • c, (Finset.card_image_le).trans (hbd s hs),
    fun c hc => ?_, fun u hu => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hs.1 d hd]
  · have h2 : ‖(2 : ℝ) • u‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    obtain ⟨c, hc, hlt⟩ := hnet _ h2
    refine ⟨(1 / 2 : ℝ) • c, Finset.mem_image_of_mem _ hc, ?_⟩
    have e : u - (1 / 2 : ℝ) • c = (1 / 2 : ℝ) • ((2 : ℝ) • u - c) := by
      rw [smul_sub, smul_smul]
      norm_num
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith

section inner

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If `N` is a `1/2`-net of the unit ball and `⟪c, y⟫ ≤ M` for all `c ∈ N`, then `‖y‖ ≤ 2 M`. -/
theorem norm_le_of_net {N : Finset E} (hN : ∀ u : E, ‖u‖ ≤ 1 → ∃ c ∈ N, ‖u - c‖ ≤ 1 / 2)
    {y : E} {M : ℝ} (h : ∀ c ∈ N, ⟪c, y⟫ ≤ M) : ‖y‖ ≤ 2 * M := by
  have hw : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  obtain ⟨c, hc, hd⟩ := hN _ hw
  have h1 : ⟪‖y‖⁻¹ • y, y⟫ = ‖y‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖y‖ 0 with h0 | h0
    · simp [h0]
    · field_simp
  have h2 : ⟪‖y‖⁻¹ • y, y⟫ = ⟪c, y⟫ + ⟪‖y‖⁻¹ • y - c, y⟫ := by
    rw [← inner_add_left]
    congr 1
    abel
  have h3 : ⟪‖y‖⁻¹ • y - c, y⟫ ≤ 1 / 2 * ‖y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg y))
  linarith [h c hc]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- If `NE`, `NF` are `1/2`-nets of the unit balls of `E`, `F` and `⟪v, T u⟫ ≤ M` for all
`u ∈ NE`, `v ∈ NF`, then `‖T‖ ≤ 4 M`. -/
theorem opNorm_le_of_net {NE : Finset E} {NF : Finset F}
    (hNE : ∀ u : E, ‖u‖ ≤ 1 → ∃ c ∈ NE, ‖u - c‖ ≤ 1 / 2)
    (hNF : ∀ u : F, ‖u‖ ≤ 1 → ∃ c ∈ NF, ‖u - c‖ ≤ 1 / 2)
    (T : E →L[ℝ] F) {M : ℝ} (h : ∀ v ∈ NF, ∀ u ∈ NE, ⟪v, T u⟫ ≤ M) : ‖T‖ ≤ 4 * M := by
  have h1 : ∀ v ∈ NF, ‖ContinuousLinearMap.adjoint T v‖ ≤ 2 * M := fun v hv =>
    norm_le_of_net hNE fun c hc => by
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
      exact h v hv c hc
  have hM : 0 ≤ M := by
    obtain ⟨v, hv, -⟩ := hNF 0 (by simp)
    linarith [h1 v hv, norm_nonneg (ContinuousLinearMap.adjoint T v)]
  refine T.opNorm_le_bound (by linarith) fun u => ?_
  have h2 : ‖T u‖ ≤ 2 * (2 * M * ‖u‖) := norm_le_of_net hNF fun c hc => by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h1 c hc) (norm_nonneg u))
  linarith

end inner

section matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A fixed `1/2`-net of the unit ball of `EuclideanSpace ℝ n` with at most `5 ^ |n|` points. -/
noncomputable def net (n : Type*) [Fintype n] : Finset (EuclideanSpace ℝ n) :=
  (exists_half_net (EuclideanSpace ℝ n)).choose

theorem card_net_le (n : Type*) [Fintype n] : (net n).card ≤ 5 ^ Fintype.card n := by
  exact (exists_half_net (EuclideanSpace ℝ n)).choose_spec.1.trans_eq
    (by rw [finrank_euclideanSpace])

theorem norm_le_one_of_mem_net {c : EuclideanSpace ℝ n} (hc : c ∈ net n) : ‖c‖ ≤ 1 :=
  (exists_half_net (EuclideanSpace ℝ n)).choose_spec.2.1 c hc

theorem sum_sq_le_one_of_mem_net {c : EuclideanSpace ℝ n} (hc : c ∈ net n) :
    ∑ i, c i ^ 2 ≤ 1 := by
  have h := norm_le_one_of_mem_net hc
  rw [EuclideanSpace.norm_eq] at h
  have h' : ∑ i, c i ^ 2 = ∑ i, ‖c i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [h']
  have h0 : 0 ≤ ∑ i, ‖c i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (∑ i, ‖c i‖ ^ 2)]

theorem exists_mem_net_norm_sub_le {u : EuclideanSpace ℝ n} (hu : ‖u‖ ≤ 1) :
    ∃ c ∈ net n, ‖u - c‖ ≤ 1 / 2 :=
  (exists_half_net (EuclideanSpace ℝ n)).choose_spec.2.2 u hu

open scoped Matrix.Norms.L2Operator in
/-- If `∑ i, ∑ j, v i * A i j * u j ≤ M` for all `v ∈ net m` and `u ∈ net n`, then the `ℓ²`
operator norm of the real matrix `A` is at most `4 M`. -/
theorem l2_opNorm_le_of_net [DecidableEq n] (A : Matrix m n ℝ) {M : ℝ}
    (h : ∀ v ∈ net m, ∀ u ∈ net n, ∑ i, ∑ j, v i * A i j * u j ≤ M) : ‖A‖ ≤ 4 * M := by
  rw [Matrix.l2_opNorm_def]
  refine opNorm_le_of_net (fun u hu => exists_mem_net_norm_sub_le hu)
    (fun u hu => exists_mem_net_norm_sub_le hu) _ fun v hv u hu => ?_
  refine le_of_eq_of_le ?_ (h v hv u hu)
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end matrix

end Erdos725Proof.Latala
