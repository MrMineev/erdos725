import Erdos725Proof.TalagrandDistance

/-!
# Talagrand's concentration inequality for convex Lipschitz functions

Input `in:talagrand` of the paper, for product measures of finitely supported distributions.

Setting: `ι` is a finite index type; for each `i`, `α i` is a finite type with probability
weights `p i : α i → ℝ`, and `X i : α i → ℝ` takes values in `[0, 1]`. So `X i` is a random
variable with a finitely supported distribution on `[0, 1]`, the `X i` are independent under the
product weight, and `prob p` (see `TalagrandDistance.lean`) is the probability on the product
space, a finite sum. The function `g : (ι → ℝ) → ℝ` is convex on the cube `[0, 1]^ι` and
`1`-Lipschitz there for the Euclidean norm.

Main results:

* `prob_le_mul_prob_ge_le`: `P(g(X) ≤ c) · P(g(X) ≥ c + t) ≤ exp(-t² / 4)` for `t ≥ 0`;
* `prob_ge_median_add_le`, `prob_le_median_sub_le`: the two one-sided tails `≤ 2 exp(-t² / 4)`
  around a median;
* `talagrand_convex_lipschitz`: `P(|g(X) - M| ≥ t) ≤ 4 exp(-t² / 4)` for a median `M` of `g(X)`.

The paper applies the input only to the `n²` independent Bernoulli entries of a random `0`–`1`
matrix (`α i = Bool`), so the finitely supported version covers its use.
-/

set_option linter.unusedSectionVars false

namespace Erdos725Proof.Talagrand

open Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The point `(X i (ω i))_i` of `ℝ^ι`. -/
def eval (X : ∀ i, α i → ℝ) (ω : ∀ i, α i) : ι → ℝ := fun i => X i (ω i)

variable {X : ∀ i, α i → ℝ} {g : (ι → ℝ) → ℝ}

/-- If `g` is convex and `1`-Lipschitz on the cube, then `g(X(ω)) ≤ c + |v|` for every `v` in
the convex hull of `U {g ∘ X ≤ c} ω`. -/
theorem g_le_add_sqrt_sqNorm (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) g)
    (hlip : ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, ∀ v ∈ Set.Icc (0 : ι → ℝ) 1,
      |g u - g v| ≤ Real.sqrt (∑ i, (u i - v i) ^ 2))
    (c : ℝ) (ω : ∀ i, α i) {v : ι → ℝ}
    (hv : v ∈ convexHull ℝ (U {ω' | g (eval X ω') ≤ c} ω)) :
    g (eval X ω) ≤ c + Real.sqrt (sqNorm v) := by
  have hcube : ∀ ω', eval X ω' ∈ Set.Icc (0 : ι → ℝ) 1 := fun ω' =>
    ⟨fun i => (hX i (ω' i)).1, fun i => (hX i (ω' i)).2⟩
  let S : Set (ι → ℝ) := {v | ∃ y ∈ Set.Icc (0 : ι → ℝ) 1, g y ≤ c ∧ ∀ i, |eval X ω i - y i| ≤ v i}
  have hsub : U {ω' | g (eval X ω') ≤ c} ω ⊆ S := by
    rintro s ⟨y, hy, hs⟩
    refine ⟨eval X y, hcube y, hy, fun i => ?_⟩
    rcases hs i with h | ⟨-, heq⟩
    · rw [h, abs_le]
      have h1 := hX i (ω i)
      have h2 := hX i (y i)
      exact ⟨by simp only [eval]; linarith [h1.1, h2.2], by simp only [eval]; linarith [h1.2, h2.1]⟩
    · have : eval X ω i - eval X y i = 0 := by simp [eval, heq]
      rw [this, abs_zero]
      rcases hs i with h | ⟨h, -⟩ <;> simp [h]
  have hS : Convex ℝ S := by
    rintro v1 ⟨y1, hy1, hg1, h1⟩ v2 ⟨y2, hy2, hg2, h2⟩ θ1 θ2 hθ1 hθ2 hθ
    refine ⟨θ1 • y1 + θ2 • y2, convex_Icc _ _ hy1 hy2 hθ1 hθ2 hθ, ?_, fun i => ?_⟩
    · have := hconv.2 hy1 hy2 hθ1 hθ2 hθ
      simp only [smul_eq_mul] at this
      have e : θ1 * c + θ2 * c = c := by rw [← add_mul, hθ, one_mul]
      linarith [mul_le_mul_of_nonneg_left hg1 hθ1, mul_le_mul_of_nonneg_left hg2 hθ2]
    · have e : eval X ω i - (θ1 • y1 + θ2 • y2) i
          = θ1 * (eval X ω i - y1 i) + θ2 * (eval X ω i - y2 i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (-(eval X ω i)) * hθ
      have a1 := abs_le.1 (h1 i)
      have a2 := abs_le.1 (h2 i)
      rw [e, abs_le]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
  obtain ⟨y, hy, hgy, hd⟩ := convexHull_min hsub hS hv
  have h1 := (abs_le.1 (hlip _ (hcube ω) y hy)).2
  have h2 : Real.sqrt (∑ i, (eval X ω i - y i) ^ 2) ≤ Real.sqrt (sqNorm v) := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  linarith

variable {p : ∀ i, α i → ℝ}

/-- **Talagrand's inequality, two-level form** (from the convex distance inequality): for `g`
convex and `1`-Lipschitz on `[0, 1]^ι` and independent `X i` with values in `[0, 1]`,
`P(g(X) ≤ c) · P(g(X) ≥ c + t) ≤ exp(-t² / 4)` for all `c` and `t ≥ 0`. -/
theorem prob_le_mul_prob_ge_le (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) g)
    (hlip : ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, ∀ v ∈ Set.Icc (0 : ι → ℝ) 1,
      |g u - g v| ≤ Real.sqrt (∑ i, (u i - v i) ^ 2))
    (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    prob p {ω | g (eval X ω) ≤ c} * prob p {ω | c + t ≤ g (eval X ω)}
      ≤ Real.exp (-t ^ 2 / 4) := by
  rcases Set.eq_empty_or_nonempty {ω | g (eval X ω) ≤ c} with h0 | hne
  · rw [h0, prob_empty, zero_mul]
    exact (Real.exp_pos _).le
  have hsub : {ω | c + t ≤ g (eval X ω)} ⊆ {ω | t ^ 2 ≤ convexDistSq {ω | g (eval X ω) ≤ c} ω} := by
    intro ω hω
    refine le_convexDistSq hne fun v hv => ?_
    have h := g_le_add_sqrt_sqNorm hX hconv hlip c ω hv
    have hω' : c + t ≤ g (eval X ω) := hω
    exact (Real.le_sqrt ht (sqNorm_nonneg v)).1 (by linarith)
  exact (mul_le_mul_of_nonneg_left (prob_mono hp0 hsub) (prob_nonneg hp0 _)).trans
    (prob_mul_prob_convexDistSq_le hp0 hp1 _ t)

/-- Upper tail: if `P(g(X) ≤ M) ≥ 1/2` then `P(g(X) ≥ M + t) ≤ 2 exp(-t² / 4)`. -/
theorem prob_ge_median_add_le (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) g)
    (hlip : ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, ∀ v ∈ Set.Icc (0 : ι → ℝ) 1,
      |g u - g v| ≤ Real.sqrt (∑ i, (u i - v i) ^ 2))
    {M : ℝ} (hM : 1 / 2 ≤ prob p {ω | g (eval X ω) ≤ M}) {t : ℝ} (ht : 0 ≤ t) :
    prob p {ω | M + t ≤ g (eval X ω)} ≤ 2 * Real.exp (-t ^ 2 / 4) := by
  have h := prob_le_mul_prob_ge_le hp0 hp1 hX hconv hlip M ht
  have h' := mul_le_mul_of_nonneg_right hM (prob_nonneg hp0 {ω | M + t ≤ g (eval X ω)})
  linarith

/-- Lower tail: if `P(g(X) ≥ M) ≥ 1/2` then `P(g(X) ≤ M - t) ≤ 2 exp(-t² / 4)`. -/
theorem prob_le_median_sub_le (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) g)
    (hlip : ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, ∀ v ∈ Set.Icc (0 : ι → ℝ) 1,
      |g u - g v| ≤ Real.sqrt (∑ i, (u i - v i) ^ 2))
    {M : ℝ} (hM : 1 / 2 ≤ prob p {ω | M ≤ g (eval X ω)}) {t : ℝ} (ht : 0 ≤ t) :
    prob p {ω | g (eval X ω) ≤ M - t} ≤ 2 * Real.exp (-t ^ 2 / 4) := by
  have h := prob_le_mul_prob_ge_le hp0 hp1 hX hconv hlip (M - t) ht
  rw [sub_add_cancel] at h
  have h' := mul_le_mul_of_nonneg_left hM (prob_nonneg hp0 {ω | g (eval X ω) ≤ M - t})
  linarith

/-- **Talagrand's concentration inequality for convex Lipschitz functions** (paper, Input
`in:talagrand`), for product measures of finitely supported distributions: let `X i`
(`i : ι`) be independent random variables with values in `[0, 1]` (`X i` is defined on the
finite probability space `(α i, p i)`), let `g` be convex on `[0, 1]^ι` and `1`-Lipschitz for
the Euclidean norm there, and let `M` be a median of `g(X)`. Then
`P(|g(X) - M| ≥ t) ≤ 4 exp(-t² / 4)` for all `t ≥ 0`. -/
theorem talagrand_convex_lipschitz (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hX : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hconv : ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) g)
    (hlip : ∀ u ∈ Set.Icc (0 : ι → ℝ) 1, ∀ v ∈ Set.Icc (0 : ι → ℝ) 1,
      |g u - g v| ≤ Real.sqrt (∑ i, (u i - v i) ^ 2))
    {M : ℝ} (hM1 : 1 / 2 ≤ prob p {ω | g (eval X ω) ≤ M})
    (hM2 : 1 / 2 ≤ prob p {ω | M ≤ g (eval X ω)}) {t : ℝ} (ht : 0 ≤ t) :
    prob p {ω | t ≤ |g (eval X ω) - M|} ≤ 4 * Real.exp (-t ^ 2 / 4) := by
  have hsub : {ω | t ≤ |g (eval X ω) - M|}
      ⊆ {ω | M + t ≤ g (eval X ω)} ∪ {ω | g (eval X ω) ≤ M - t} := by
    intro ω hω
    have hω' : t ≤ |g (eval X ω) - M| := hω
    rcases le_abs.1 hω' with h | h
    · exact Or.inl (show M + t ≤ g (eval X ω) by linarith)
    · exact Or.inr (show g (eval X ω) ≤ M - t by linarith)
  have h1 := prob_ge_median_add_le hp0 hp1 hX hconv hlip hM1 ht
  have h2 := prob_le_median_sub_le hp0 hp1 hX hconv hlip hM2 ht
  have h3 := (prob_mono hp0 hsub).trans (prob_union_le hp0 _ _)
  linarith

end Erdos725Proof.Talagrand
