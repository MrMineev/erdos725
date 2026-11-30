import Erdos725Proof.FixedSupportOrth
import Erdos725Proof.Matchings

/-!
# The dummy-vertex matrix (paper, Section 7, proof of Lemma `lem:M`)

Let `G` be a `d`-regular bipartite graph on `n + n` (columns and symbols) and `1 ≤ u ≤ n`,
`j = n - u`. Following the proof of Lemma `lem:M` we add `u` dummy symbols and `u` dummy
columns and consider the `(n + u) × (n + u)` matrix `dummyS G d u`
`S = [[α₀ A, 1/n], [1/n, 0]]`, `α₀ = j/(nd)`, indexed by `Fin n ⊕ Fin u` (rows: real columns,
then dummy columns; columns: real symbols, then dummy symbols).

* `dummyS_row_sum`, `dummyS_col_sum`: `S` is doubly stochastic.
* `dummyS_sub_const`: `S - J/N = E + λ₀ φ φᵀ` (the paper's "spectral structure").
* `dummy_pow_bound`: if `‖A - (d/n) J‖ ≤ σ` then for every permutation `π` of nonzero weight
  and every `r ≥ 1`, `|Q_π ^ r [a, b] - 1/N| ≤ dummyRho … r`, where `dummyRho` is the minimum of
  `max(u/n, α₀σ) ^ r` (step (a) of the paper) and of the explicit sequence `wSeq` of
  `FixedSupportSpectral.lean` (step (b) of the paper).
-/

open Finset Matrix

namespace Erdos725Proof.FixedSupport

variable {n u : ℕ}

/-- `α₀ = j/(nd)` with `j = n - u`. -/
noncomputable def alpha0 (n d u : ℕ) : ℝ := ((n : ℝ) - u) / (n * d)

/-- The doubly stochastic matrix `S` of the proof of Lemma `lem:M`. -/
noncomputable def dummyS (G : Graph n) (d u : ℕ) : Matrix (Fin n ⊕ Fin u) (Fin n ⊕ Fin u) ℝ
  | .inl c, .inl s => alpha0 n d u * adj G s c
  | .inl _, .inr _ => 1 / n
  | .inr _, .inl _ => 1 / n
  | .inr _, .inr _ => 0

/-- The matrix `E`: `α₀ (A - (d/n) J)` on the real block and `0` elsewhere. -/
noncomputable def dummyE (G : Graph n) (d u : ℕ) : Matrix (Fin n ⊕ Fin u) (Fin n ⊕ Fin u) ℝ
  | .inl c, .inl s => alpha0 n d u * (adj G s c - d / n)
  | _, _ => 0

/-- The vector `v`: `-u/n` on the real indices and `1` on the dummy indices. -/
noncomputable def dummyV (n u : ℕ) : Fin n ⊕ Fin u → ℝ
  | .inl _ => -(u / n)
  | .inr _ => 1

/-- `‖v‖ = √(u (n + u) / n)`. -/
noncomputable def dummyNorm (n u : ℕ) : ℝ := Real.sqrt (u * (n + u) / n)

/-- The unit vector `φ = v / ‖v‖`. -/
noncomputable def dummyPhi (n u : ℕ) : Fin n ⊕ Fin u → ℝ := fun a ↦ dummyV n u a / dummyNorm n u

theorem adj_nonneg (G : Graph n) (s c : Fin n) : 0 ≤ adj G s c := by
  unfold adj; split_ifs <;> norm_num

theorem adj_le_one (G : Graph n) (s c : Fin n) : adj G s c ≤ 1 := by
  unfold adj; split_ifs <;> norm_num

theorem alpha0_nonneg {d : ℕ} (hun : u ≤ n) : 0 ≤ alpha0 n d u := by
  have : (u : ℝ) ≤ n := by exact_mod_cast hun
  exact div_nonneg (by linarith) (by positivity)

theorem dummyS_nonneg (G : Graph n) {d : ℕ} (hun : u ≤ n) (a b : Fin n ⊕ Fin u) :
    0 ≤ dummyS G d u a b := by
  rcases a with c | c <;> rcases b with s | s <;> simp only [dummyS]
  · exact mul_nonneg (alpha0_nonneg hun) (adj_nonneg G s c)
  · positivity
  · positivity
  · exact le_rfl

theorem alpha0_mul_d {d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    alpha0 n d u * d + u / n = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  have : (d : ℝ) ≠ 0 := by positivity
  unfold alpha0
  field_simp
  ring

theorem dummyS_row_sum {G : Graph n} {d : ℕ} (hG : IsRegular d G) (hn : 0 < n) (hd : 0 < d)
    (a : Fin n ⊕ Fin u) : ∑ b, dummyS G d u a b = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rcases a with c | c
  · simp only [Fintype.sum_sum_type, dummyS, ← mul_sum, adj_col_sum, hG.1 c, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div]
    exact alpha0_mul_d hn hd
  · simp only [Fintype.sum_sum_type, dummyS, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    simp

theorem dummyS_col_sum {G : Graph n} {d : ℕ} (hG : IsRegular d G) (hn : 0 < n) (hd : 0 < d)
    (b : Fin n ⊕ Fin u) : ∑ a, dummyS G d u a b = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rcases b with s | s
  · simp only [Fintype.sum_sum_type, dummyS, ← mul_sum, adj_row_sum, hG.2 s, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div]
    exact alpha0_mul_d hn hd
  · simp only [Fintype.sum_sum_type, dummyS, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    simp

theorem dummyNorm_sq (hn : 0 < n) : dummyNorm n u * dummyNorm n u = u * (n + u) / n := by
  unfold dummyNorm
  exact Real.mul_self_sqrt (by positivity)

theorem dummyNorm_pos (hn : 0 < n) (hu : 0 < u) : 0 < dummyNorm n u := by
  unfold dummyNorm
  exact Real.sqrt_pos.mpr (by positivity)

theorem dummyPhi_dot (hn : 0 < n) (hu : 0 < u) : dummyPhi n u ⬝ᵥ dummyPhi n u = 1 := by
  have hs := dummyNorm_sq (u := u) hn
  have hs0 := (dummyNorm_pos hn hu).ne'
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hu' : (u : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, dummyPhi, Fintype.sum_sum_type, dummyV, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : ∀ x : ℝ, x / dummyNorm n u * (x / dummyNorm n u) = x * x * (n / (u * (n + u))) := by
    intro x
    rw [div_mul_div_comm, hs]
    field_simp
  rw [this, this]
  field_simp
  ring

/-- The spectral structure: `S - J/N = E + λ₀ φ φᵀ` with `λ₀ = -u/n`. -/
theorem dummyS_sub_const (G : Graph n) {d : ℕ} (hn : 0 < n) (hd : 0 < d) (hu : 0 < u) :
    dummyS G d u - constMat _ (1 / (Fintype.card (Fin n ⊕ Fin u) : ℝ))
      = dummyE G d u + (-(u / n : ℝ)) • vecMulVec (dummyPhi n u) (dummyPhi n u) := by
  have hs := dummyNorm_sq (u := u) hn
  have hs0 := (dummyNorm_pos hn hu).ne'
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hu' : (u : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hnu : (n : ℝ) + u ≠ 0 := by positivity
  have key : ∀ x y : ℝ, -(u / n : ℝ) * (x / dummyNorm n u * (y / dummyNorm n u))
      = -(x * y) / (n + u) := by
    intro x y
    rw [div_mul_div_comm, hs]
    field_simp
  ext a b
  simp only [Matrix.sub_apply, constMat_apply, Matrix.add_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, dummyPhi, key, Fintype.card_sum, Fintype.card_fin,
    Nat.cast_add]
  rcases a with c | c <;> rcases b with s | s <;> simp only [dummyS, dummyE, dummyV, alpha0]
  all_goals field_simp
  all_goals ring

theorem dummyE_mulVec {G : Graph n} {d : ℕ} (hG : IsRegular d G) (hn : 0 < n) :
    dummyE G d u *ᵥ dummyPhi n u = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  ext a
  rcases a with c | c
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, dummyE, dummyPhi, dummyV, zero_mul,
      sum_const_zero, add_zero, Pi.zero_apply, ← sum_mul, ← mul_sum, sum_sub_distrib,
      adj_col_sum, hG.1 c, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    simp
  · simp [mulVec, dotProduct, dummyE]

theorem dummyE_vecMul {G : Graph n} {d : ℕ} (hG : IsRegular d G) (hn : 0 < n) :
    dummyPhi n u ᵥ* dummyE G d u = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  ext b
  rcases b with s | s
  · have : ∑ c, (adj G s c - (d : ℝ) / n) = 0 := by
      rw [sum_sub_distrib, adj_row_sum, hG.2 s, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
      simp
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, dummyE, dummyPhi, dummyV, mul_zero,
      sum_const_zero, add_zero, Pi.zero_apply]
    rw [← mul_sum, ← mul_sum, this]
    simp
  · simp [vecMul, dotProduct, dummyE]

/-- `‖E‖ ≤ α₀ σ` if `‖A - (d/n) J‖ ≤ σ`. -/
theorem dummyE_opBound {G : Graph n} {d : ℕ} {σ : ℝ}
    (hσ : OpBound ((adj G)ᵀ - constMat (Fin n) (d / n)) σ) :
    OpBound (dummyE G d u) (alpha0 n d u * σ) := by
  intro x
  have h1 : ∀ c : Fin n, (dummyE G d u *ᵥ x) (.inl c)
      = alpha0 n d u * (((adj G)ᵀ - constMat (Fin n) (d / n)) *ᵥ (x ∘ Sum.inl)) c := by
    intro c
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, dummyE, zero_mul, sum_const_zero,
      add_zero, mul_sum, Matrix.sub_apply, Matrix.transpose_apply, constMat_apply,
      Function.comp, mul_assoc]
  have h2 : ∀ c : Fin u, (dummyE G d u *ᵥ x) (.inr c) = 0 := by
    intro c
    simp [mulVec, dotProduct, dummyE]
  have h3 := hσ (x ∘ Sum.inl)
  have h4 : (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) ≤ x ⬝ᵥ x := by
    simp only [dotProduct, Fintype.sum_sum_type, Function.comp]
    linarith [sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin u))) ↦
      mul_self_nonneg (x (Sum.inr i))]
  have h5 : dummyE G d u *ᵥ x ⬝ᵥ dummyE G d u *ᵥ x = alpha0 n d u ^ 2 *
      (((adj G)ᵀ - constMat (Fin n) (d / n)) *ᵥ (x ∘ Sum.inl)
        ⬝ᵥ ((adj G)ᵀ - constMat (Fin n) (d / n)) *ᵥ (x ∘ Sum.inl)) := by
    simp only [dotProduct, Fintype.sum_sum_type, h1, h2, mul_zero, sum_const_zero, add_zero,
      mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  rw [h5, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg σ)))
    (sq_nonneg _)

theorem abs_dummyE_le (G : Graph n) {d : ℕ} (hun : u ≤ n) (hdn : d ≤ n)
    (a b : Fin n ⊕ Fin u) : |dummyE G d u a b| ≤ alpha0 n d u := by
  have hα := alpha0_nonneg (d := d) hun
  rcases a with c | c <;> rcases b with s | s <;> simp only [dummyE, abs_zero, hα]
  rw [abs_mul, abs_of_nonneg hα]
  refine mul_le_of_le_one_right hα (abs_le.mpr ?_)
  have h1 := adj_nonneg G s c
  have h2 := adj_le_one G s c
  have h3 : (d : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hdn) (by positivity)
  have h4 : (0 : ℝ) ≤ d / n := by positivity
  constructor <;> linarith

theorem abs_dummyPhi_le (hn : 0 < n) (hu : 0 < u) (hun : u ≤ n) (a : Fin n ⊕ Fin u) :
    |dummyPhi n u a| ≤ 1 / dummyNorm n u := by
  have hs := dummyNorm_pos hn hu
  rw [dummyPhi, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ?_ hs.le
  rcases a with c | c <;> simp only [dummyV, abs_neg, abs_one, le_refl]
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast hun) (by positivity)

/-- `φ_π · φ = -u/n` for every permutation `π` of nonzero weight. -/
theorem dummyPhi_perm_dot {G : Graph n} {d : ℕ} (hn : 0 < n) (hu : 0 < u)
    {π : Equiv.Perm (Fin n ⊕ Fin u)} (hπ : permWeight (dummyS G d u) π ≠ 0) :
    (dummyPhi n u ∘ π) ⬝ᵥ dummyPhi n u = -(u / n : ℝ) := by
  have hs := dummyNorm_sq (u := u) hn
  have hs0 := (dummyNorm_pos hn hu).ne'
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hu' : (u : ℝ) ≠ 0 := by positivity
  have hnu : (n : ℝ) + u ≠ 0 := by positivity
  set D : Fin n ⊕ Fin u → ℝ := fun a ↦ if a.isRight then 1 else 0 with hD
  set r : ℝ := -(u / n) with hr
  have hne : ∀ a, dummyS G d u a (π a) ≠ 0 := fun a ↦
    (Finset.prod_ne_zero_iff.mp hπ) a (mem_univ a)
  have hpt : ∀ a, dummyV n u (π a) * dummyV n u a = r ^ 2 + (r - r ^ 2) * (D (π a) + D a) := by
    intro a
    have := hne a
    rcases a with c | c <;> rcases h : π _ with s | s <;> rw [h] at this <;>
      simp [dummyV, hD, dummyS] at this ⊢ <;> ring
  have hDsum : ∑ a, D a = u := by
    rw [Fintype.sum_sum_type]
    simp [hD]
  have hDsum' : ∑ a, D (π a) = u := (Equiv.sum_comp π D).trans hDsum
  have hv : ∑ a, dummyV n u (π a) * dummyV n u a = (n + u) * r ^ 2 + (r - r ^ 2) * (2 * u) := by
    simp only [hpt, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_sum,
      Fintype.card_fin, nsmul_eq_mul, hDsum, hDsum', Nat.cast_add]
    ring
  have : (dummyPhi n u ∘ π) ⬝ᵥ dummyPhi n u
      = (∑ a, dummyV n u (π a) * dummyV n u a) * (n / (u * (n + u))) := by
    simp only [dotProduct, Function.comp, dummyPhi, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [div_mul_div_comm, hs]
    field_simp
  rw [this, hv, hr]
  field_simp
  ring

theorem isRegular_le {G : Graph n} {d : ℕ} (hG : IsRegular d G) (hn : 0 < n) :
    d ≤ n := by
  have h := adj_col_sum G ⟨0, hn⟩
  rw [hG.1] at h
  have h2 : ∑ s : Fin n, adj G s ⟨0, hn⟩ ≤ ∑ _s : Fin n, (1 : ℝ) :=
    sum_le_sum fun s _ ↦ adj_le_one G s _
  rw [h] at h2
  simpa using h2

/-- The sequence `ρ_r` of the proof of Lemma `lem:M`: the minimum of the bound (a),
`max(u/n, α₀σ) ^ r`, and of the bound (b), the explicit sequence `wSeq`. -/
noncomputable def dummyRho (n d u : ℕ) (σ : ℝ) (r : ℕ) : ℝ :=
  min (max (u / n : ℝ) (alpha0 n d u * σ) ^ r)
    (wSeq (alpha0 n d u * σ) (1 / dummyNorm n u) (u / n) (-(u / n)) (alpha0 n d u) r)

/-- **Bound on `ρ_r`** (proof of Lemma `lem:M`). Let `G` be `d`-regular, `1 ≤ u ≤ n`, and
`‖A - (d/n) J‖ ≤ σ`. Then for every permutation `π` of `Fin n ⊕ Fin u` of nonzero weight
(i.e. every perfect matching of `B⁺`), every `r ≥ 1` and all `a`, `b`,
`|Q_π ^ r [a, b] - 1/N| ≤ dummyRho n d u σ r`, `N = n + u`. -/
theorem dummy_pow_bound {G : Graph n} {d : ℕ} (hG : IsRegular d G) (hn : 0 < n) (hd : 0 < d)
    (hu : 0 < u) (hun : u ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : OpBound ((adj G)ᵀ - constMat (Fin n) (d / n)) σ)
    {π : Equiv.Perm (Fin n ⊕ Fin u)} (hπ : permWeight (dummyS G d u) π ≠ 0) {r : ℕ}
    (hr : 1 ≤ r) (a b : Fin n ⊕ Fin u) :
    |(permQ (dummyS G d u) π ^ r) a b - 1 / (Fintype.card (Fin n ⊕ Fin u) : ℝ)|
      ≤ dummyRho n d u σ r := by
  have hα := alpha0_nonneg (d := d) hun
  have hθ : 0 ≤ alpha0 n d u * σ := mul_nonneg hα hσ0
  have hun0 : (0 : ℝ) ≤ u / n := by positivity
  set J := constMat (Fin n ⊕ Fin u) (1 / (Fintype.card (Fin n ⊕ Fin u) : ℝ)) with hJ
  have hrow : ∀ a, ∑ b, permQ (dummyS G d u) π a b = 1 := fun a ↦
    (Equiv.sum_comp π (fun b ↦ dummyS G d u a b)).trans (dummyS_row_sum hG hn hd a)
  have hcol : ∀ b, ∑ a, permQ (dummyS G d u) π a b = 1 := fun b ↦
    dummyS_col_sum hG hn hd (π b)
  have h1 : (permQ (dummyS G d u) π ^ r) a b - 1 / (Fintype.card (Fin n ⊕ Fin u) : ℝ)
      = ((permQ (dummyS G d u) π - J) ^ r) a b := by
    rw [hJ, sub_const_pow hrow hcol hr]; rfl
  have hdec := dummyS_sub_const G hn hd hu
  rw [← hJ] at hdec
  have h2 : permQ (dummyS G d u) π - J = permQ (dummyE G d u) π
      + (-(u / n : ℝ)) • vecMulVec (dummyPhi n u) (dummyPhi n u ∘ π) := by
    ext a b
    exact congrFun (congrFun hdec a) (π b)
  have h3 : permQ (dummyS G d u) π - J = permQ (dummyS G d u - J) π := by
    ext a b; rfl
  have hE := dummyE_opBound (u := u) hσ
  have hφ := dummyPhi_dot (u := u) hn hu
  have hφπ : (dummyPhi n u ∘ π) ⬝ᵥ (dummyPhi n u ∘ π) = 1 :=
    (Equiv.sum_comp π (fun b ↦ dummyPhi n u b * dummyPhi n u b)).trans hφ
  rw [h1]
  refine le_min ?_ ?_
  · have hop : OpBound (dummyS G d u - J) (max (u / n : ℝ) (alpha0 n d u * σ)) := by
      rw [hdec]
      have := hE.add_rankOne hθ hφ (dummyE_mulVec hG hn) (dummyE_vecMul hG hn) (-(u / n : ℝ))
      rwa [abs_neg, abs_of_nonneg hun0] at this
    rw [h3]
    exact abs_pow_apply_le_pow (hop.comp_perm π) (hun0.trans (le_max_left _ _)) r a b
  · rw [h2]
    refine abs_pow_apply_le_wSeq (hE.comp_perm π) hθ
      (fun a b ↦ abs_dummyE_le G hun (isRegular_le hG hn) a (π b)) hφ.le hφπ.le
      (abs_dummyPhi_le hn hu hun) (fun a ↦ abs_dummyPhi_le hn hu hun (π a)) ?_ hr a b
    rw [dummyPhi_perm_dot hn hu hπ, abs_neg, abs_of_nonneg hun0]

end Erdos725Proof.FixedSupport
