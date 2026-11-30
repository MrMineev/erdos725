import Mathlib

/-!
# Talagrand's convex distance inequality on finite product spaces

Let `α i` (`i : ι`, `ι` finite) be finite types and `p i : α i → ℝ` probability weights on `α i`.
The product space `Ω = ∀ i, α i` carries the product weight `weight p x = ∏ i, p i (x i)`, and
`prob p A = ∑ x ∈ A, weight p x` is the probability of `A ⊆ Ω`.

For `A ⊆ Ω` and `x ∈ Ω`, `U A x` is the set of `0`–`1` vectors `s` for which some `y ∈ A`
agrees with `x` on all coordinates where `s` vanishes, and
`convexDistSq A x = inf {|v|² : v ∈ conv (U A x)}` is the square of Talagrand's convex distance
from `x` to `A`.

Main results (input `in:talagrand` of the paper is derived from them in `Talagrand.lean`):

* `prob_mul_sum_exp_convexDistSq_le`: `P(A) · E exp(d_T(·, A)² / 4) ≤ 1`;
* `prob_mul_prob_convexDistSq_le`: `P(A) · P(d_T(·, A) ≥ t) ≤ exp(-t² / 4)`.

The proof is Talagrand's induction on the number of coordinates, organised as an induction on a
set `S` of coordinates such that `A` does not depend on the coordinates outside `S`.
-/

set_option linter.unusedSectionVars false

namespace Erdos725Proof.Talagrand

open Finset Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-! ### Product weights -/

/-- The product weight of a point of the product space. -/
def weight (p : ∀ i, α i → ℝ) (x : ∀ i, α i) : ℝ := ∏ i, p i (x i)

/-- The probability of a set under the product weight: `∑ x ∈ A, weight p x`. -/
noncomputable def prob (p : ∀ i, α i → ℝ) (A : Set (∀ i, α i)) : ℝ :=
  ∑ x, A.indicator (weight p) x

section weights

variable {p : ∀ i, α i → ℝ}

theorem weight_nonneg (hp0 : ∀ i ω, 0 ≤ p i ω) (x : ∀ i, α i) : 0 ≤ weight p x :=
  Finset.prod_nonneg fun i _ => hp0 i (x i)

theorem sum_weight (hp1 : ∀ i, ∑ ω, p i ω = 1) : ∑ x, weight p x = 1 := by
  have h := Finset.prod_univ_sum (fun (i : ι) => (Finset.univ : Finset (α i))) (fun i ω => p i ω)
  rw [Fintype.piFinset_univ] at h
  unfold weight
  rw [← h]
  exact Finset.prod_eq_one fun i _ => hp1 i

theorem prob_eq (p : ∀ i, α i → ℝ) (A : Set (∀ i, α i)) :
    prob p A = ∑ x, weight p x * A.indicator (fun _ => (1 : ℝ)) x := by
  unfold prob
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> simp [hx]

theorem prob_nonneg (hp0 : ∀ i ω, 0 ≤ p i ω) (A : Set (∀ i, α i)) : 0 ≤ prob p A :=
  Finset.sum_nonneg fun x _ => Set.indicator_nonneg (fun x _ => weight_nonneg hp0 x) x

theorem prob_mono (hp0 : ∀ i ω, 0 ≤ p i ω) {A B : Set (∀ i, α i)} (h : A ⊆ B) :
    prob p A ≤ prob p B :=
  Finset.sum_le_sum fun x _ =>
    Set.indicator_le_indicator_of_subset h (fun x => weight_nonneg hp0 x) x

theorem prob_union_le (hp0 : ∀ i ω, 0 ≤ p i ω) (A B : Set (∀ i, α i)) :
    prob p (A ∪ B) ≤ prob p A + prob p B := by
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := weight_nonneg hp0 x
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB, this]

@[simp] theorem prob_empty (p : ∀ i, α i → ℝ) : prob p (∅ : Set (∀ i, α i)) = 0 := by
  simp [prob]

theorem prob_univ (hp1 : ∀ i, ∑ ω, p i ω = 1) : prob p (Set.univ : Set (∀ i, α i)) = 1 := by
  simp [prob, sum_weight hp1]

theorem nonempty_of_prob_pos {A : Set (∀ i, α i)} (h : 0 < prob p A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty.1 hA, prob_empty] at h
  exact lt_irrefl _ h

theorem weight_update (p : ∀ i, α i → ℝ) (x : ∀ i, α i) (a : ι) (ω : α a) :
    weight p (update x a ω) * p a (x a) = weight p x * p a ω := by
  unfold weight
  rw [← Finset.mul_prod_erase univ (fun i => p i (update x a ω i)) (mem_univ a),
    ← Finset.mul_prod_erase univ (fun i => p i (x i)) (mem_univ a), update_self]
  have : ∏ i ∈ univ.erase a, p i (update x a ω i) = ∏ i ∈ univ.erase a, p i (x i) :=
    Finset.prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
  rw [this]
  ring

/-- Integrating out one coordinate. -/
theorem sum_weight_split (p : ∀ i, α i → ℝ) (a : ι) (hp1 : ∑ ω, p a ω = 1)
    (F : (∀ i, α i) → ℝ) :
    ∑ x, weight p x * F x = ∑ ω, p a ω * ∑ x, weight p x * F (update x a ω) := by
  let e : ((∀ i, α i) × α a) → ((∀ i, α i) × α a) := fun q => (update q.1 a q.2, q.1 a)
  have he : Function.Involutive e := by
    rintro ⟨x, ω⟩
    simp [e]
  have h1 : ∑ x, weight p x * F x
      = ∑ q : (∀ i, α i) × α a, weight p q.1 * p a q.2 * F q.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∑ y, weight p x * p a y * F x = weight p x * F x * ∑ y, p a y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact (this.trans (by rw [hp1, mul_one])).symm
  have h2 : ∑ ω, p a ω * ∑ x, weight p x * F (update x a ω)
      = ∑ q : (∀ i, α i) × α a, weight p (e q).1 * p a (e q).2 * F (e q).1 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = weight p (update x a ω) * p a (x a) * F (update x a ω)
    rw [weight_update]
    ring
  rw [h1, h2]
  exact (Equiv.sum_comp he.toPerm (fun q => weight p q.1 * p a q.2 * F q.1)).symm

end weights

/-! ### The convex distance -/

/-- Talagrand's set `U_A(x)`: the `0`–`1` vectors `s` such that some `y ∈ A` agrees with `x`
on every coordinate where `s` vanishes. -/
def U (A : Set (∀ i, α i)) (x : ∀ i, α i) : Set (ι → ℝ) :=
  {s | ∃ y ∈ A, ∀ i, s i = 1 ∨ (s i = 0 ∧ x i = y i)}

/-- The squared Euclidean norm of a vector. -/
def sqNorm (v : ι → ℝ) : ℝ := ∑ i, v i ^ 2

/-- The square of Talagrand's convex distance from `x` to `A`: the infimum of `|v|²` over the
convex hull of `U A x`. -/
noncomputable def convexDistSq (A : Set (∀ i, α i)) (x : ∀ i, α i) : ℝ :=
  sInf (sqNorm '' convexHull ℝ (U A x))

theorem sqNorm_nonneg (v : ι → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem convexDistSq_nonneg (A : Set (∀ i, α i)) (x : ∀ i, α i) : 0 ≤ convexDistSq A x := by
  apply Real.sInf_nonneg
  rintro _ ⟨v, -, rfl⟩
  exact sqNorm_nonneg v

theorem convexDistSq_le {A : Set (∀ i, α i)} {x : ∀ i, α i} {v : ι → ℝ}
    (hv : v ∈ convexHull ℝ (U A x)) : convexDistSq A x ≤ sqNorm v :=
  csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact sqNorm_nonneg v⟩ ⟨v, hv, rfl⟩

theorem hull_U_nonempty {A : Set (∀ i, α i)} (hA : A.Nonempty) (x : ∀ i, α i) :
    (convexHull ℝ (U A x)).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  exact ⟨fun _ => 1, subset_convexHull ℝ _ ⟨y, hy, fun _ => Or.inl rfl⟩⟩

theorem le_convexDistSq {A : Set (∀ i, α i)} (hA : A.Nonempty) {x : ∀ i, α i} {c : ℝ}
    (h : ∀ v ∈ convexHull ℝ (U A x), c ≤ sqNorm v) : c ≤ convexDistSq A x := by
  apply le_csInf ((hull_U_nonempty hA x).image _)
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

theorem exists_sqNorm_lt {A : Set (∀ i, α i)} (hA : A.Nonempty) (x : ∀ i, α i) {ε : ℝ}
    (hε : 0 < ε) : ∃ v ∈ convexHull ℝ (U A x), sqNorm v < convexDistSq A x + ε := by
  obtain ⟨_, ⟨v, hv, rfl⟩, h⟩ := Real.lt_sInf_add_pos ((hull_U_nonempty hA x).image sqNorm) hε
  exact ⟨v, hv, h⟩

theorem convexDistSq_univ (x : ∀ i, α i) : convexDistSq (Set.univ : Set (∀ i, α i)) x = 0 := by
  apply le_antisymm _ (convexDistSq_nonneg _ _)
  have h0 : (0 : ι → ℝ) ∈ convexHull ℝ (U (Set.univ : Set (∀ i, α i)) x) :=
    subset_convexHull ℝ _ ⟨x, Set.mem_univ _, fun _ => Or.inr ⟨rfl, rfl⟩⟩
  simpa [sqNorm] using convexDistSq_le h0

/-! ### Sections and projections -/

/-- The section of `A` at the value `ω` of coordinate `a` (as a set not depending on
coordinate `a`). -/
def sect (A : Set (∀ i, α i)) (a : ι) (ω : α a) : Set (∀ i, α i) := {x | update x a ω ∈ A}

/-- The projection of `A` along coordinate `a` (as a set not depending on coordinate `a`). -/
def proj (A : Set (∀ i, α i)) (a : ι) : Set (∀ i, α i) := {x | ∃ ω, update x a ω ∈ A}

theorem sect_subset_proj (A : Set (∀ i, α i)) (a : ι) (ω : α a) : sect A a ω ⊆ proj A a :=
  fun _ hx => ⟨ω, hx⟩

theorem update_mem_U_proj {A : Set (∀ i, α i)} {a : ι} {z : ∀ i, α i} {s : ι → ℝ}
    (hs : s ∈ U (proj A a) z) : update s a 1 ∈ U A z := by
  obtain ⟨y, ⟨ω, hy⟩, hs⟩ := hs
  refine ⟨update y a ω, hy, fun i => ?_⟩
  rcases eq_or_ne i a with rfl | h
  · exact Or.inl (update_self ..)
  · rw [update_of_ne h, update_of_ne h]
    exact hs i

theorem update_mem_U_sect {A : Set (∀ i, α i)} {a : ι} {z : ∀ i, α i} {t : ι → ℝ}
    (ht : t ∈ U (sect A a (z a)) z) : update t a 0 ∈ U A z := by
  obtain ⟨y, hy, ht⟩ := ht
  refine ⟨update y a (z a), hy, fun i => ?_⟩
  rcases eq_or_ne i a with rfl | h
  · exact Or.inr ⟨update_self .., (update_self ..).symm⟩
  · rw [update_of_ne h, update_of_ne h]
    exact ht i

theorem update_mem_convexHull {S T : Set (ι → ℝ)} (a : ι) (c : ℝ)
    (h : ∀ s ∈ S, update s a c ∈ T) {v : ι → ℝ} (hv : v ∈ convexHull ℝ S) :
    update v a c ∈ convexHull ℝ T := by
  have hconv : Convex ℝ {v : ι → ℝ | update v a c ∈ convexHull ℝ T} := by
    intro v1 h1 v2 h2 θ1 θ2 hθ1 hθ2 hθ
    have : update (θ1 • v1 + θ2 • v2) a c = θ1 • update v1 a c + θ2 • update v2 a c := by
      funext i
      rcases eq_or_ne i a with rfl | hi
      · simp [← add_mul, hθ]
      · simp [update_of_ne hi]
    change update (θ1 • v1 + θ2 • v2) a c ∈ convexHull ℝ T
    rw [this]
    exact convex_convexHull ℝ T h1 h2 hθ1 hθ2 hθ
  have hsub : S ⊆ {v : ι → ℝ | update v a c ∈ convexHull ℝ T} :=
    fun s hs => subset_convexHull ℝ T (h s hs)
  exact convexHull_min hsub hconv hv

theorem convexDistSq_step_aux {A : Set (∀ i, α i)} {a : ι} {z : ∀ i, α i} {t s : ι → ℝ}
    (ht : t ∈ convexHull ℝ (U (sect A a (z a)) z)) (hs : s ∈ convexHull ℝ (U (proj A a) z))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    convexDistSq A z ≤ l ^ 2 + (1 - l) * sqNorm t + l * sqNorm s := by
  have hv : (1 - l) • update t a 0 + l • update s a 1 ∈ convexHull ℝ (U A z) :=
    convex_convexHull ℝ _ (update_mem_convexHull a 0 (fun _ h => update_mem_U_sect h) ht)
      (update_mem_convexHull a 1 (fun _ h => update_mem_U_proj h) hs)
      (sub_nonneg.2 hl1) hl0 (by ring)
  refine (convexDistSq_le hv).trans ?_
  have hpt : ∀ i, ((1 - l) • update t a 0 + l • update s a 1) i ^ 2
      ≤ (if i = a then l ^ 2 else 0) + ((1 - l) * t i ^ 2 + l * s i ^ 2) := by
    intro i
    have hn : 0 ≤ (1 - l) * t i ^ 2 + l * s i ^ 2 :=
      add_nonneg (mul_nonneg (sub_nonneg.2 hl1) (sq_nonneg _)) (mul_nonneg hl0 (sq_nonneg _))
    rcases eq_or_ne i a with rfl | hi
    · simp only [Pi.add_apply, Pi.smul_apply, update_self, smul_eq_mul, mul_zero, zero_add,
        mul_one, if_true]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, update_of_ne hi, smul_eq_mul, if_neg hi, zero_add]
      nlinarith [mul_nonneg (mul_nonneg hl0 (sub_nonneg.2 hl1)) (sq_nonneg (t i - s i))]
  calc sqNorm ((1 - l) • update t a 0 + l • update s a 1)
      ≤ ∑ i, ((if i = a then l ^ 2 else 0) + ((1 - l) * t i ^ 2 + l * s i ^ 2)) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = l ^ 2 + (1 - l) * sqNorm t + l * sqNorm s := by
        simp only [sqNorm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.mul_sum]
        ring

/-- The recursive inequality for the convex distance:
`d(z, A)² ≤ λ² + (1 - λ) d(z, A_ω)² + λ d(z, B)²` where `ω = z a`, `A_ω` is the section and
`B` the projection. -/
theorem convexDistSq_step {A : Set (∀ i, α i)} {a : ι} {z : ∀ i, α i} {ω : α a} (hω : z a = ω)
    (hne : (sect A a ω).Nonempty) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    convexDistSq A z
      ≤ l ^ 2 + (1 - l) * convexDistSq (sect A a ω) z + l * convexDistSq (proj A a) z := by
  subst hω
  have hne' : (proj A a).Nonempty := hne.mono (sect_subset_proj A a _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := exists_sqNorm_lt hne z hε
  obtain ⟨s, hs, hs'⟩ := exists_sqNorm_lt hne' z hε
  refine (convexDistSq_step_aux ht hs hl0 hl1).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left ht'.le (sub_nonneg.2 hl1),
    mul_le_mul_of_nonneg_left hs'.le hl0]

/-- The recursive inequality with `λ = 1`: `d(z, A)² ≤ 1 + d(z, B)²`. -/
theorem convexDistSq_step_one {A : Set (∀ i, α i)} {a : ι} (z : ∀ i, α i)
    (hne : (proj A a).Nonempty) : convexDistSq A z ≤ 1 + convexDistSq (proj A a) z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := exists_sqNorm_lt hne z hε
  have hv := update_mem_convexHull (T := U A z) a 1 (fun _ h => update_mem_U_proj h) hs
  refine (convexDistSq_le hv).trans ?_
  have hpt : ∀ i, (update s a 1 i) ^ 2 ≤ (if i = a then 1 else 0) + s i ^ 2 := by
    intro i
    rcases eq_or_ne i a with rfl | hi
    · simp only [update_self, if_true]
      nlinarith [sq_nonneg (s i)]
    · simp [hi]
  have : sqNorm (update s a 1) ≤ 1 + sqNorm s := by
    calc sqNorm (update s a 1) ≤ ∑ i, ((if i = a then (1 : ℝ) else 0) + s i ^ 2) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = 1 + sqNorm s := by simp [sqNorm, Finset.sum_add_distrib]
  linarith

theorem U_update_subset {C : Set (∀ i, α i)} {a : ι}
    (hC : ∀ (x : ∀ i, α i) (ω : α a), x ∈ C → update x a ω ∈ C) (x : ∀ i, α i) (ω : α a) :
    U C (update x a ω) ⊆ U C x := by
  rintro s ⟨y, hy, h⟩
  refine ⟨update y a (x a), hC _ _ hy, fun i => ?_⟩
  rcases eq_or_ne i a with rfl | hi
  · rcases h i with h1 | ⟨h0, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h0, (update_self ..).symm⟩
  · have := h i
    rwa [update_of_ne hi] at this ⊢

/-- If `C` does not depend on coordinate `a`, neither does the convex distance to `C`. -/
theorem convexDistSq_update {C : Set (∀ i, α i)} {a : ι}
    (hC : ∀ (x : ∀ i, α i) (ω : α a), x ∈ C → update x a ω ∈ C) (x : ∀ i, α i) (ω : α a) :
    convexDistSq C (update x a ω) = convexDistSq C x := by
  have : U C (update x a ω) = U C x := by
    apply (U_update_subset hC x ω).antisymm
    have h := U_update_subset hC (update x a ω) (x a)
    rwa [update_idem, update_eq_self] at h
  unfold convexDistSq
  rw [this]

theorem sect_update {A : Set (∀ i, α i)} {a : ι} {ω : α a} (x : ∀ i, α i) (ω' : α a)
    (hx : x ∈ sect A a ω) : update x a ω' ∈ sect A a ω := by
  simpa [sect] using hx

theorem proj_update {A : Set (∀ i, α i)} {a : ι} (x : ∀ i, α i) (ω' : α a)
    (hx : x ∈ proj A a) : update x a ω' ∈ proj A a := by
  simpa [proj] using hx

theorem prob_sect (p : ∀ i, α i → ℝ) (a : ι) (hp1 : ∑ ω, p a ω = 1) (A : Set (∀ i, α i)) :
    prob p A = ∑ ω, p a ω * prob p (sect A a ω) := by
  rw [prob_eq, sum_weight_split p a hp1]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [prob_eq]
  rfl

/-! ### A one-variable inequality -/

/-- For `ℓ ≥ 0` there is `λ ∈ [0, 1]` with `exp(λ²/4 + (1 - λ) ℓ) ≤ 2 - exp(-ℓ)`; with
`r = exp(-ℓ)` this is `inf_λ r^(λ - 1) exp(λ²/4) ≤ 2 - r`. -/
theorem exists_lam (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ Real.exp (l ^ 2 / 4 + (1 - l) * ℓ) ≤ 2 - Real.exp (-ℓ) := by
  rcases le_or_gt ℓ (1 / 2) with h | h
  · refine ⟨2 * ℓ, by linarith, by linarith, ?_⟩
    have hE := Real.exp_bound (x := -ℓ) (by rw [abs_neg, abs_of_nonneg hℓ]; linarith)
      (n := 4) (by norm_num)
    have hF := Real.exp_bound (x := -ℓ ^ 2) (by rw [abs_neg, abs_of_nonneg (sq_nonneg ℓ)]; nlinarith)
      (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg] at hE hF
    norm_num at hE hF
    rw [abs_of_nonneg hℓ] at hE
    set E := Real.exp (-ℓ) with hEdef
    set F := Real.exp (-ℓ ^ 2) with hFdef
    have hE1 : E ≤ 1 := by rw [hEdef]; exact Real.exp_le_one_iff.2 (by linarith)
    have hEpos : 0 < E := Real.exp_pos _
    have hE' := (abs_le.1 hE).1
    have hF' := (abs_le.1 hF).2
    have hexp : Real.exp ((2 * ℓ) ^ 2 / 4 + (1 - 2 * ℓ) * ℓ) = F / E := by
      rw [hEdef, hFdef, ← Real.exp_sub]
      congr 1
      ring
    rw [hexp, div_le_iff₀ hEpos]
    -- `1 - E ≤ q ≤ ℓ (1 - 2ℓ/5)` and `F ≤ 1 - ℓ² + 3ℓ⁴/4`
    have hq : 1 - E ≤ ℓ * (1 - 2 * ℓ / 5) := by
      nlinarith [mul_nonneg hℓ hℓ, mul_nonneg (mul_nonneg hℓ hℓ) hℓ,
        mul_nonneg (mul_nonneg hℓ hℓ) (sub_nonneg.2 h), pow_nonneg hℓ 4,
        mul_nonneg (mul_nonneg (mul_nonneg hℓ hℓ) hℓ) (sub_nonneg.2 h)]
    have hq0 : 0 ≤ 1 - E := by linarith
    have hsq : (1 - E) ^ 2 ≤ (ℓ * (1 - 2 * ℓ / 5)) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    have hpoly : (ℓ * (1 - 2 * ℓ / 5)) ^ 2 ≤ ℓ ^ 2 - 3 / 4 * ℓ ^ 4 := by
      nlinarith [mul_nonneg (mul_nonneg hℓ hℓ) (mul_nonneg hℓ (sub_nonneg.2 h)),
        mul_nonneg hℓ hℓ, mul_nonneg (mul_nonneg hℓ hℓ) hℓ]
    have hF2 : F ≤ 1 - ℓ ^ 2 + 3 / 4 * ℓ ^ 4 := by
      nlinarith
    nlinarith
  · refine ⟨1, by norm_num, le_refl _, ?_⟩
    have h1 : Real.exp (1 ^ 2 / 4 + (1 - 1) * ℓ) = Real.exp (1 / 4) := by
      congr 1
      ring
    rw [h1]
    have h2 : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ)
      linarith
    have h3 : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    have h4 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h5 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h6 : Real.exp (-ℓ) ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith)
    have h7 := Real.exp_pos (1 / 4)
    have h8 := Real.exp_pos (-(1 / 2))
    nlinarith

theorem exp_quarter_le_two : Real.exp (1 / 4) ≤ 2 := by
  have h2 : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 4)) := by
    have := Real.add_one_le_exp (-(1 / 4) : ℝ)
    linarith
  have h4 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith [Real.exp_pos (1 / 4)]

/-! ### The induction -/

/-- A nonempty set that does not depend on any coordinate is everything. -/
theorem eq_univ_of_invariant {A : Set (∀ i, α i)} (hA : A.Nonempty)
    (h : ∀ i (x : ∀ i, α i) (ω : α i), x ∈ A → update x i ω ∈ A) : A = Set.univ := by
  obtain ⟨y, hy⟩ := hA
  refine Set.eq_univ_of_forall fun x => ?_
  have key : ∀ T : Finset ι, (fun i => if i ∈ T then x i else y i) ∈ A := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hy
    | insert b T hb ih =>
      have : (fun i => if i ∈ insert b T then x i else y i)
          = update (fun i => if i ∈ T then x i else y i) b (x b) := by
        funext i
        rcases eq_or_ne i b with rfl | hi
        · simp
        · simp [hi]
      rw [this]
      exact h _ _ _ ih
  simpa using key Finset.univ

/-- Talagrand's induction: the inequality for sets not depending on the coordinates outside
`S`, by induction on `S`. -/
theorem prob_mul_sum_exp_aux {p : ∀ i, α i → ℝ} (hp0 : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) (S : Finset ι) :
    ∀ A : Set (∀ i, α i), (∀ i ∉ S, ∀ (x : ∀ i, α i) (ω : α i), x ∈ A → update x i ω ∈ A) →
      prob p A * ∑ x, weight p x * Real.exp (convexDistSq A x / 4) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty =>
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · have := eq_univ_of_invariant hne (fun i => hA i (Finset.notMem_empty i))
      subst this
      simp [convexDistSq_univ, prob_univ hp1, sum_weight hp1]
  | insert a S ha ih =>
    intro A hA
    rcases (prob_nonneg hp0 A).eq_or_lt with h0 | hApos
    · rw [← h0, zero_mul]
      exact zero_le_one
    have hsect : ∀ ω, prob p (sect A a ω)
        * ∑ x, weight p x * Real.exp (convexDistSq (sect A a ω) x / 4) ≤ 1 := by
      intro ω
      apply ih
      intro i hi x ω' hx
      rcases eq_or_ne i a with rfl | hia
      · exact sect_update x ω' hx
      · change update (update x i ω') a ω ∈ A
        rw [update_comm hia]
        exact hA i (by simp [hia, hi]) _ _ hx
    have hproj : prob p (proj A a)
        * ∑ x, weight p x * Real.exp (convexDistSq (proj A a) x / 4) ≤ 1 := by
      apply ih
      intro i hi x ω' hx
      rcases eq_or_ne i a with rfl | hia
      · exact proj_update x ω' hx
      · obtain ⟨ω, hx⟩ := hx
        refine ⟨ω, ?_⟩
        rw [update_comm hia]
        exact hA i (by simp [hia, hi]) _ _ hx
    have hsplit := prob_sect p a (hp1 a) A
    obtain ⟨β, hβ⟩ : ∃ β, β = prob p (proj A a) := ⟨_, rfl⟩
    obtain ⟨EB, hEB⟩ : ∃ EB, EB = ∑ x, weight p x * Real.exp (convexDistSq (proj A a) x / 4) :=
      ⟨_, rfl⟩
    rw [← hβ, ← hEB] at hproj
    have hle : ∀ ω, prob p (sect A a ω) ≤ β := fun ω =>
      hβ ▸ prob_mono hp0 (sect_subset_proj A a ω)
    have hAβ : prob p A ≤ β := by
      rw [hsplit]
      calc ∑ ω, p a ω * prob p (sect A a ω) ≤ ∑ ω, p a ω * β :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (hp0 a ω)
        _ = β := by rw [← Finset.sum_mul, hp1 a, one_mul]
    have hβpos : 0 < β := hApos.trans_le hAβ
    have hBne : (proj A a).Nonempty := nonempty_of_prob_pos (hβ ▸ hβpos)
    have hEB0 : 0 ≤ EB := by
      rw [hEB]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (weight_nonneg hp0 x) (Real.exp_pos _).le
    have hEBle : EB ≤ 1 / β := by
      rw [le_div_iff₀ hβpos, mul_comm]
      exact hproj
    have key : ∀ ω, ∑ x, weight p x * Real.exp (convexDistSq A (update x a ω) / 4)
        ≤ (2 - prob p (sect A a ω) / β) / β := by
      intro ω
      rcases (prob_nonneg hp0 (sect A a ω)).eq_or_lt with h0 | hpos
      · rw [← h0, zero_div, sub_zero]
        calc ∑ x, weight p x * Real.exp (convexDistSq A (update x a ω) / 4)
            ≤ ∑ x, weight p x
                * (Real.exp (1 / 4) * Real.exp (convexDistSq (proj A a) x / 4)) := by
              refine Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp0 x)
              rw [← Real.exp_add]
              apply Real.exp_le_exp.2
              have h1 := convexDistSq_step_one (A := A) (a := a) (update x a ω) hBne
              rw [convexDistSq_update (fun x ω h => proj_update x ω h)] at h1
              linarith
          _ = Real.exp (1 / 4) * EB := by
              rw [hEB, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 2 * (1 / β) := mul_le_mul exp_quarter_le_two hEBle hEB0 (by norm_num)
          _ = 2 / β := by ring
      · have hne : (sect A a ω).Nonempty := nonempty_of_prob_pos hpos
        have hEAle := hsect ω
        obtain ⟨αω, hαω⟩ : ∃ αω, αω = prob p (sect A a ω) := ⟨_, rfl⟩
        obtain ⟨EA, hEA⟩ :
            ∃ EA, EA = ∑ x, weight p x * Real.exp (convexDistSq (sect A a ω) x / 4) := ⟨_, rfl⟩
        rw [← hαω, ← hEA] at hEAle
        rw [← hαω] at hpos ⊢
        have hαβ : αω ≤ β := hαω ▸ hle ω
        obtain ⟨l, hl0, hl1, hl⟩ := exists_lam (Real.log β - Real.log αω)
          (sub_nonneg.2 (Real.log_le_log hpos hαβ))
        obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(1 - l) * Real.log αω - l * Real.log β) :=
          ⟨_, rfl⟩
        have hcpos : 0 < c := hc ▸ Real.exp_pos _
        have hpt : ∀ x, Real.exp (convexDistSq A (update x a ω) / 4)
            ≤ Real.exp (l ^ 2 / 4) * c
              * ((1 - l) * (αω * Real.exp (convexDistSq (sect A a ω) x / 4))
                + l * (β * Real.exp (convexDistSq (proj A a) x / 4))) := by
          intro x
          have h1 := convexDistSq_step (A := A) (z := update x a ω) (update_self ..) hne hl0 hl1
          rw [convexDistSq_update (fun x ω h => proj_update x ω h),
            convexDistSq_update (fun x ω' h => sect_update x ω' h)] at h1
          generalize convexDistSq (sect A a ω) x = dA at h1 ⊢
          generalize convexDistSq (proj A a) x = dB at h1 ⊢
          have h2 : Real.exp ((1 - l) * (dA / 4 + Real.log αω) + l * (dB / 4 + Real.log β))
              ≤ (1 - l) * (αω * Real.exp (dA / 4)) + l * (β * Real.exp (dB / 4)) := by
            have h := convexOn_exp.2 (Set.mem_univ (dA / 4 + Real.log αω))
              (Set.mem_univ (dB / 4 + Real.log β)) (sub_nonneg.2 hl1) hl0 (by ring)
            simp only [smul_eq_mul] at h
            have e1 : Real.exp (dA / 4 + Real.log αω) = αω * Real.exp (dA / 4) := by
              rw [Real.exp_add, Real.exp_log hpos, mul_comm]
            have e2 : Real.exp (dB / 4 + Real.log β) = β * Real.exp (dB / 4) := by
              rw [Real.exp_add, Real.exp_log hβpos, mul_comm]
            rw [e1, e2] at h
            exact h
          calc Real.exp (convexDistSq A (update x a ω) / 4)
              ≤ Real.exp (l ^ 2 / 4 + (-(1 - l) * Real.log αω - l * Real.log β)
                  + ((1 - l) * (dA / 4 + Real.log αω) + l * (dB / 4 + Real.log β))) :=
                Real.exp_le_exp.2 (by linarith)
            _ = Real.exp (l ^ 2 / 4) * c
                  * Real.exp ((1 - l) * (dA / 4 + Real.log αω) + l * (dB / 4 + Real.log β)) := by
                rw [Real.exp_add, Real.exp_add, hc]
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le hcpos.le)
        calc ∑ x, weight p x * Real.exp (convexDistSq A (update x a ω) / 4)
            ≤ ∑ x, weight p x * (Real.exp (l ^ 2 / 4) * c
              * ((1 - l) * (αω * Real.exp (convexDistSq (sect A a ω) x / 4))
                + l * (β * Real.exp (convexDistSq (proj A a) x / 4)))) :=
              Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (hpt x) (weight_nonneg hp0 x)
          _ = Real.exp (l ^ 2 / 4) * c * ((1 - l) * (αω * EA) + l * (β * EB)) := by
              simp only [hEA, hEB, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ Real.exp (l ^ 2 / 4) * c * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le hcpos.le)
              nlinarith [mul_le_mul_of_nonneg_left hEAle (sub_nonneg.2 hl1),
                mul_le_mul_of_nonneg_left hproj hl0]
          _ = Real.exp (l ^ 2 / 4 + (1 - l) * (Real.log β - Real.log αω)) / β := by
              rw [hc, mul_one, ← Real.exp_add, eq_div_iff hβpos.ne']
              calc Real.exp (l ^ 2 / 4 + (-(1 - l) * Real.log αω - l * Real.log β)) * β
                  = Real.exp (l ^ 2 / 4 + (-(1 - l) * Real.log αω - l * Real.log β))
                      * Real.exp (Real.log β) := by rw [Real.exp_log hβpos]
                _ = Real.exp (l ^ 2 / 4 + (1 - l) * (Real.log β - Real.log αω)) := by
                    rw [← Real.exp_add]
                    congr 1
                    ring
          _ ≤ (2 - αω / β) / β := by
              apply div_le_div_of_nonneg_right _ hβpos.le
              have : Real.exp (-(Real.log β - Real.log αω)) = αω / β := by
                rw [neg_sub, Real.exp_sub, Real.exp_log hpos, Real.exp_log hβpos]
              rw [← this]
              exact hl
    have hsum : ∑ ω, p a ω * ∑ x, weight p x * Real.exp (convexDistSq A (update x a ω) / 4)
        ≤ (2 - prob p A / β) / β := by
      calc ∑ ω, p a ω * ∑ x, weight p x * Real.exp (convexDistSq A (update x a ω) / 4)
          ≤ ∑ ω, p a ω * ((2 - prob p (sect A a ω) / β) / β) :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (key ω) (hp0 a ω)
        _ = (2 * ∑ ω, p a ω - (∑ ω, p a ω * prob p (sect A a ω)) / β) / β := by
            simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (2 - prob p A / β) / β := by rw [hp1 a, ← hsplit, mul_one]
    rw [show ∑ x, weight p x * Real.exp (convexDistSq A x / 4)
        = ∑ ω, p a ω * ∑ x, weight p x * Real.exp (convexDistSq A (update x a ω) / 4) from
      sum_weight_split p a (hp1 a) (fun x => Real.exp (convexDistSq A x / 4))]
    calc prob p A * ∑ ω, p a ω * ∑ x, weight p x * Real.exp (convexDistSq A (update x a ω) / 4)
        ≤ prob p A * ((2 - prob p A / β) / β) := mul_le_mul_of_nonneg_left hsum hApos.le
      _ = 1 - (prob p A / β - 1) ^ 2 := by
          field_simp
          ring
      _ ≤ 1 := by linarith [sq_nonneg (prob p A / β - 1)]

/-- **Talagrand's convex distance inequality** (finite product spaces), exponential form:
`P(A) · E exp(d_T(X, A)² / 4) ≤ 1` for every set `A` of the product space. -/
theorem prob_mul_sum_exp_convexDistSq_le {p : ∀ i, α i → ℝ} (hp0 : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) (A : Set (∀ i, α i)) :
    prob p A * ∑ x, weight p x * Real.exp (convexDistSq A x / 4) ≤ 1 :=
  prob_mul_sum_exp_aux hp0 hp1 Finset.univ A fun i hi => absurd (Finset.mem_univ i) hi

/-- **Talagrand's convex distance inequality** (finite product spaces), tail form:
`P(A) · P(d_T(X, A) ≥ t) ≤ exp(-t² / 4)`. -/
theorem prob_mul_prob_convexDistSq_le {p : ∀ i, α i → ℝ} (hp0 : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) (A : Set (∀ i, α i)) (t : ℝ) :
    prob p A * prob p {x | t ^ 2 ≤ convexDistSq A x} ≤ Real.exp (-t ^ 2 / 4) := by
  have h := prob_mul_sum_exp_convexDistSq_le hp0 hp1 A
  have h2 : prob p {x | t ^ 2 ≤ convexDistSq A x}
      ≤ Real.exp (-t ^ 2 / 4) * ∑ x, weight p x * Real.exp (convexDistSq A x / 4) := by
    rw [prob_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp0 x)
    rw [← Real.exp_add]
    by_cases hx : t ^ 2 ≤ convexDistSq A x
    · rw [Set.indicator_of_mem (show x ∈ {x | t ^ 2 ≤ convexDistSq A x} from hx)]
      exact Real.one_le_exp (by linarith)
    · rw [Set.indicator_of_notMem (show x ∉ {x | t ^ 2 ≤ convexDistSq A x} from hx)]
      exact (Real.exp_pos _).le
  calc prob p A * prob p {x | t ^ 2 ≤ convexDistSq A x}
      ≤ prob p A * (Real.exp (-t ^ 2 / 4)
          * ∑ x, weight p x * Real.exp (convexDistSq A x / 4)) :=
        mul_le_mul_of_nonneg_left h2 (prob_nonneg hp0 A)
    _ = Real.exp (-t ^ 2 / 4)
          * (prob p A * ∑ x, weight p x * Real.exp (convexDistSq A x / 4)) := by ring
    _ ≤ Real.exp (-t ^ 2 / 4) * 1 := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2 / 4) := mul_one _

end Erdos725Proof.Talagrand
