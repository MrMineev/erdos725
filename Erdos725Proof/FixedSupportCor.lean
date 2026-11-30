import Erdos725Proof.FixedSupportNS

/-!
# Marginals of weighted permutations (paper, Section 7, Corollary `cor:W`)

Let `S ≥ 0` be a square matrix and let the permutations which agree with `τ` on `Z` be weighted
by `w(π) = ∏ i, S[i, π i]`. If the error term of Lemma `lem:NS` is at most `ε ≤ 1/3`, then the
weighted proportion `μ` of the permutations with `π x = s` satisfies
`(1 - 2ε - 2 S[x,s]) S[x,s] ≤ μ ≤ (1 + 3ε) S[x,s]` (`entry_weight_bounds`), and for `t ≤ 8`
vertex-disjoint entries the weighted proportion of the permutations containing all of them is
`∏ S(e_i) (1 ± 5t(ε + max S(e_i)))` (`entries_weight_bounds`).

Both statements are written without division, as inequalities between total weights, so that
they also hold when the total weight is zero. The hypothesis on the powers of `Q_π` is only
required for the permutations of nonzero weight. Double stochasticity of `S` is not needed.
-/

open Finset

namespace Erdos725Proof.FixedSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem nsEps_ge {N : ℝ} (hN : 0 ≤ N) {ρ : ℕ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r) (z L : ℕ) :
    N * ρ L ≤ nsEps N ρ z L := by
  unfold nsEps
  have h1 : 0 ≤ ∑ k ∈ Ico 1 L, ρ k := sum_nonneg fun k _ ↦ hρ0 k
  have h2 : 0 ≤ ∑ k ∈ Ico 1 L, ρ k * ρ (L - k) :=
    sum_nonneg fun k _ ↦ mul_nonneg (hρ0 _) (hρ0 _)
  have h3 : 0 ≤ (L : ℝ) / N := by positivity
  have h4 : (0 : ℝ) ≤ (L : ℝ) + z := by positivity
  have := mul_nonneg h4 (add_nonneg (add_nonneg h3 (mul_nonneg zero_le_two h1))
    (mul_nonneg hN h2))
  linarith

omit [DecidableEq ι] in
theorem permWeight_nonneg {S : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ S i j) (π : Equiv.Perm ι) :
    0 ≤ permWeight S π :=
  prod_nonneg fun _ _ ↦ hS _ _

/-- The arithmetic of Corollary `cor:W`. -/
theorem cor_arith {A B a ε X Y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 3) (e1 : (1 - ε) * A ≤ X) (e2 : X ≤ (1 + ε) * A) (e3 : (1 - ε) * B ≤ Y)
    (e4 : Y ≤ (1 + ε) * B) (e5 : X = a * Y) :
    (1 - 2 * ε - 2 * a) * a * (A + B) ≤ A ∧ A ≤ (1 + 3 * ε) * a * (A + B) := by
  have u1 : (1 - ε) * A ≤ a * ((1 + ε) * B) := by
    have := mul_le_mul_of_nonneg_left e4 ha
    linarith
  have u2 : a * ((1 - ε) * B) ≤ (1 + ε) * A := by
    have := mul_le_mul_of_nonneg_left e3 ha
    linarith
  have haB : 0 ≤ a * B := mul_nonneg ha hB
  have haA : 0 ≤ a * A := mul_nonneg ha hA
  have up : A ≤ (1 + 3 * ε) * (a * B) := by
    have h : (1 - ε) * A ≤ (1 - ε) * ((1 + 3 * ε) * (a * B)) := by
      have := mul_nonneg haB (mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 3 * ε))
      linarith
    exact le_of_mul_le_mul_left h (by linarith)
  have low : (1 - 2 * ε) * (a * B) ≤ A := by
    have h : (1 + ε) * ((1 - 2 * ε) * (a * B)) ≤ (1 + ε) * A := by
      have := mul_nonneg haB (mul_nonneg hε0 hε0)
      linarith
    exact le_of_mul_le_mul_left h (by linarith)
  constructor
  · by_cases h : 1 - 2 * ε - 2 * a ≤ 0
    · have := mul_nonneg (neg_nonneg.mpr h) (mul_nonneg ha (add_nonneg hA hB))
      linarith
    · push Not at h
      have t1 := mul_le_mul_of_nonneg_right low (by linarith : (0 : ℝ) ≤ 1 - a)
      have t2 := mul_nonneg (mul_nonneg ha haB) (by linarith : (0 : ℝ) ≤ 1 + 2 * ε)
      have t3 := mul_nonneg haA (by linarith : (0 : ℝ) ≤ 2 * ε + 2 * a)
      linarith
  · have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 3 * ε) haA
    linarith

/-- **Corollary `cor:W`, one entry.** Let `S ≥ 0`, `x ∉ Z`, `s` not an image of `Z` under `τ`,
`ℓ = m + 1 ≥ 2`, and let `|Q_π ^ r [u, v] - 1/N| ≤ ρ r` for all `r ≥ 1`, `u`, `v` and all `π` of
nonzero weight which agree with `τ` on `Z`. If the error terms `nsEps N ρ |Z| ℓ` and
`nsEps N ρ |Z| (ℓ - 1)` of Lemma `lem:NS` are at most `ε ≤ 1/3`, then the total weight `A` of
the permutations with `π x = s` and the total weight `T` of all permutations (agreeing with `τ`
on `Z`) satisfy `(1 - 2ε - 2 S[x,s]) S[x,s] T ≤ A ≤ (1 + 3ε) S[x,s] T`; that is,
`|μ(e)/S(e) - 1| ≤ 3ε + 2S(e)` for `μ(e) = A / T`. -/
theorem entry_weight_bounds {S : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ S i j) {Z : Finset ι}
    {τ : ι → ι} {x s : ι} (hx : x ∉ Z) (hs : ∀ z ∈ Z, τ z ≠ s) {m : ℕ} (hm : 1 ≤ m)
    {ρ : ℕ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : ∀ π ∈ agree Z τ, permWeight S π ≠ 0 → ∀ r, 1 ≤ r → ∀ u v,
      |(permQ S π ^ r) u v - 1 / (Fintype.card ι : ℝ)| ≤ ρ r)
    {ε : ℝ} (h1 : nsEps (Fintype.card ι) ρ Z.card (m + 1) ≤ ε)
    (h2 : nsEps (Fintype.card ι) ρ Z.card m ≤ ε) (hε : ε ≤ 1 / 3) :
    (1 - 2 * ε - 2 * S x s) * S x s * ∑ π ∈ agree Z τ, permWeight S π
        ≤ ∑ π ∈ (agree Z τ).filter (fun π ↦ π x = s), permWeight S π ∧
      ∑ π ∈ (agree Z τ).filter (fun π ↦ π x = s), permWeight S π
        ≤ (1 + 3 * ε) * S x s * ∑ π ∈ agree Z τ, permWeight S π := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hw := permWeight_nonneg hS
  have g1 := nsEps_ge hN0 hρ0 Z.card (m + 1)
  have g2 := nsEps_ge hN0 hρ0 Z.card m
  have hε0 : 0 ≤ ε := (mul_nonneg hN0 (hρ0 _)).trans (g1.trans h1)
  have hA : ∀ π ∈ (agree Z τ).filter (fun π ↦ π x = s),
      (1 - ε) * permWeight S π ≤ N * (permWeight S π * closedWalkSum S Z x m π) ∧
      N * (permWeight S π * closedWalkSum S Z x m π) ≤ (1 + ε) * permWeight S π := by
    intro π hπ
    by_cases h0 : permWeight S π = 0
    · simp [h0]
    · obtain ⟨l, u⟩ := closedWalkSum_bounds hS hx m π (hρ π (mem_filter.mp hπ).1 h0)
      have l' := mul_le_mul_of_nonneg_left (by linarith :
        1 - ε ≤ N * closedWalkSum S Z x m π) (hw π)
      have u' := mul_le_mul_of_nonneg_left (by linarith :
        N * closedWalkSum S Z x m π ≤ 1 + ε) (hw π)
      constructor <;> linarith
  have hB : ∀ π ∈ (agree Z τ).filter (fun π ↦ π x ≠ s),
      (1 - ε) * permWeight S π ≤ N * (permWeight S π * openWalkSum S Z x s m π) ∧
      N * (permWeight S π * openWalkSum S Z x s m π) ≤ (1 + ε) * permWeight S π := by
    intro π hπ
    by_cases h0 : permWeight S π = 0
    · simp [h0]
    · have hπ' := mem_filter.mp hπ
      obtain ⟨l, u⟩ := openWalkSum_bounds hS hx hm π hπ'.2
        (fun z hz ↦ by rw [mem_agree.mp hπ'.1 z hz]; exact hs z hz) (hρ π hπ'.1 h0)
      have l' := mul_le_mul_of_nonneg_left (by linarith :
        1 - ε ≤ N * openWalkSum S Z x s m π) (hw π)
      have u' := mul_le_mul_of_nonneg_left (by linarith :
        N * openWalkSum S Z x s m π ≤ 1 + ε) (hw π)
      constructor <;> linarith
  have key := switching_identity S Z τ x s hm
  have hT : ∑ π ∈ agree Z τ, permWeight S π
      = ∑ π ∈ (agree Z τ).filter (fun π ↦ π x = s), permWeight S π
        + ∑ π ∈ (agree Z τ).filter (fun π ↦ π x ≠ s), permWeight S π :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hT]
  refine cor_arith (sum_nonneg fun π _ ↦ hw π) (sum_nonneg fun π _ ↦ hw π) (hS x s) hε0 hε
    (X := N * ∑ π ∈ (agree Z τ).filter (fun π ↦ π x = s),
      permWeight S π * closedWalkSum S Z x m π)
    (Y := N * ∑ π ∈ (agree Z τ).filter (fun π ↦ π x ≠ s),
      permWeight S π * openWalkSum S Z x s m π) ?_ ?_ ?_ ?_ ?_
  · rw [mul_sum, mul_sum]; exact sum_le_sum fun π hπ ↦ (hA π hπ).1
  · rw [mul_sum, mul_sum]; exact sum_le_sum fun π hπ ↦ (hA π hπ).2
  · rw [mul_sum, mul_sum]; exact sum_le_sum fun π hπ ↦ (hB π hπ).1
  · rw [mul_sum, mul_sum]; exact sum_le_sum fun π hπ ↦ (hB π hπ).2
  · rw [key]; ring

/-- The permutations which contain the entries `e j` with `j < i`. -/
def containing {t : ℕ} (e : Fin t → ι × ι) (i : ℕ) : Finset (Equiv.Perm ι) :=
  univ.filter fun π ↦ ∀ j : Fin t, j.val < i → π (e j).1 = (e j).2

/-- One step of the product estimate of Corollary `cor:W`. -/
theorem containing_succ_bounds {S : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ S i j) {t : ℕ}
    (e : Fin t → ι × ι) (hrow : Function.Injective fun j ↦ (e j).1)
    (hcol : Function.Injective fun j ↦ (e j).2) {m : ℕ} (hm : 1 ≤ m)
    {ρ : ℕ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : ∀ π, permWeight S π ≠ 0 → ∀ r, 1 ≤ r → ∀ u v,
      |(permQ S π ^ r) u v - 1 / (Fintype.card ι : ℝ)| ≤ ρ r)
    {ε : ℝ} (h1 : ∀ z, z < t → nsEps (Fintype.card ι) ρ z (m + 1) ≤ ε)
    (h2 : ∀ z, z < t → nsEps (Fintype.card ι) ρ z m ≤ ε) (hε : ε ≤ 1 / 3) (j₀ : Fin t) :
    (1 - 2 * ε - 2 * S (e j₀).1 (e j₀).2) * S (e j₀).1 (e j₀).2
        * ∑ π ∈ containing e j₀.val, permWeight S π
        ≤ ∑ π ∈ containing e (j₀.val + 1), permWeight S π ∧
      ∑ π ∈ containing e (j₀.val + 1), permWeight S π
        ≤ (1 + 3 * ε) * S (e j₀).1 (e j₀).2 * ∑ π ∈ containing e j₀.val, permWeight S π := by
  classical
  set J : Finset (Fin t) := univ.filter fun j ↦ j.val < j₀.val with hJ
  set Z : Finset ι := J.image fun j ↦ (e j).1 with hZ
  set τ : ι → ι := fun a ↦ if h : ∃ j, (e j).1 = a then (e h.choose).2 else a with hτ
  have hτe : ∀ j, τ (e j).1 = (e j).2 := by
    intro j
    have h : ∃ j', (e j').1 = (e j).1 := ⟨j, rfl⟩
    simp only [hτ, dif_pos h]
    rw [hrow h.choose_spec]
  have hag : agree Z τ = containing e j₀.val := by
    ext π
    simp only [mem_agree, containing, mem_filter, mem_univ, true_and, hZ, mem_image, hJ]
    constructor
    · intro h j hj
      rw [h _ ⟨j, hj, rfl⟩, hτe]
    · rintro h z ⟨j, hj, rfl⟩
      rw [h j hj, hτe]
  have hag' : (agree Z τ).filter (fun π ↦ π (e j₀).1 = (e j₀).2)
      = containing e (j₀.val + 1) := by
    rw [hag]
    ext π
    simp only [containing, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, h'⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact h j hj
      · rw [Fin.ext hj]; exact h'
    · exact fun h ↦ ⟨fun j hj ↦ h j (by omega), h j₀ (by omega)⟩
  have hcard : Z.card < t := by
    have h3 : J.card ≤ (range j₀.val).card :=
      card_le_card_of_injOn (fun j ↦ j.val) (fun j hj ↦ by
        simpa [hJ] using hj) (fun a _ b _ h ↦ Fin.ext h)
    have h4 : Z.card ≤ J.card := card_image_le
    rw [card_range] at h3
    have := j₀.isLt
    omega
  have hx : (e j₀).1 ∉ Z := by
    simp only [hZ, mem_image, hJ, mem_filter, mem_univ, true_and, not_exists, not_and]
    intro j hj h
    rw [hrow h] at hj
    exact lt_irrefl _ hj
  have hs : ∀ z ∈ Z, τ z ≠ (e j₀).2 := by
    simp only [hZ, mem_image, hJ, mem_filter, mem_univ, true_and]
    rintro z ⟨j, hj, rfl⟩ h
    rw [hτe] at h
    rw [hcol h] at hj
    exact lt_irrefl _ hj
  have := entry_weight_bounds hS hx hs hm hρ0 (fun π _ ↦ hρ π) (h1 _ hcard) (h2 _ hcard) hε
  rw [hag', hag] at this
  exact this

/-- `(1 + 3 y) ^ t ≤ 1 + 5 t y` for `t ≤ 8` and `0 ≤ y ≤ 1/50`. -/
theorem one_add_pow_le {t : ℕ} (ht : t ≤ 8) {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 50) :
    (1 + 3 * y) ^ t ≤ 1 + 5 * t * y := by
  have ht' : (t : ℝ) ≤ 8 := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hz0 : 0 ≤ t * (3 * y) := by positivity
  have hz : t * (3 * y) ≤ 12 / 25 := by nlinarith
  calc (1 + 3 * y) ^ t ≤ Real.exp (3 * y) ^ t :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (3 * y)]) t
    _ = Real.exp (t * (3 * y)) := by rw [← Real.exp_nat_mul]
    _ ≤ 1 + t * (3 * y) + (t * (3 * y)) ^ 2 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := t * (3 * y))
          (by rw [abs_of_nonneg hz0]; linarith)
        have := (abs_le.mp this).2
        linarith
    _ ≤ 1 + 5 * t * y := by nlinarith [mul_nonneg ht0 hy0]

/-- **Corollary `cor:W`, several entries.** Let `e_1, …, e_t`, `t ≤ 8`, be entries with distinct
rows and distinct columns, let `S ≥ 0`, `S(e_i) ≤ M`, and let `ε` be at least the error terms
of Lemma `lem:NS` for all `|Z| < t`, with `ε + M ≤ 1/50`. Then the total weight `A` of the
permutations containing `e_1, …, e_t` and the total weight `T` of all permutations satisfy
`|A - ∏ S(e_i) T| ≤ 5t (ε + M) ∏ S(e_i) T`; that is,
`P(e_1, …, e_t ∈ π) = ∏ S(e_i) (1 ± 5t(ε + M))`. -/
theorem entries_weight_bounds {S : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ S i j) {t : ℕ}
    (e : Fin t → ι × ι) (hrow : Function.Injective fun j ↦ (e j).1)
    (hcol : Function.Injective fun j ↦ (e j).2) (ht : t ≤ 8) {m : ℕ} (hm : 1 ≤ m)
    {ρ : ℕ → ℝ} (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : ∀ π, permWeight S π ≠ 0 → ∀ r, 1 ≤ r → ∀ u v,
      |(permQ S π ^ r) u v - 1 / (Fintype.card ι : ℝ)| ≤ ρ r)
    {ε M : ℝ} (h1 : ∀ z, z < t → nsEps (Fintype.card ι) ρ z (m + 1) ≤ ε)
    (h2 : ∀ z, z < t → nsEps (Fintype.card ι) ρ z m ≤ ε)
    (hM : ∀ j, S (e j).1 (e j).2 ≤ M) (hεM : ε + M ≤ 1 / 50) :
    |∑ π ∈ univ.filter (fun π : Equiv.Perm ι ↦ ∀ j, π (e j).1 = (e j).2), permWeight S π
        - (∏ j, S (e j).1 (e j).2) * ∑ π, permWeight S π|
      ≤ 5 * t * (ε + M) * (∏ j, S (e j).1 (e j).2) * ∑ π, permWeight S π := by
  have hw := permWeight_nonneg hS
  have hT0 : 0 ≤ ∑ π : Equiv.Perm ι, permWeight S π := sum_nonneg fun π _ ↦ hw π
  have hc0 : containing e 0 = univ := by simp [containing]
  have hct : containing e t = univ.filter fun π : Equiv.Perm ι ↦ ∀ j, π (e j).1 = (e j).2 := by
    simp [containing]
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  have hN0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
  have hε0 : 0 ≤ ε :=
    (mul_nonneg hN0 (hρ0 _)).trans ((nsEps_ge hN0 hρ0 0 (m + 1)).trans (h1 0 htpos))
  have hM0 : 0 ≤ M := (hS _ _).trans (hM ⟨0, htpos⟩)
  set δ : ℝ := 2 * ε + 2 * M with hδ
  have hδ1 : 0 ≤ 1 - δ := by rw [hδ]; linarith
  set P : ℕ → ℝ := fun i ↦ ∏ j ∈ univ.filter (fun j : Fin t ↦ j.val < i), S (e j).1 (e j).2
    with hP
  have hP0 : ∀ i, 0 ≤ P i := fun i ↦ prod_nonneg fun _ _ ↦ hS _ _
  have hPs : ∀ j₀ : Fin t, P (j₀.val + 1) = S (e j₀).1 (e j₀).2 * P j₀.val := by
    intro j₀
    have : univ.filter (fun j : Fin t ↦ j.val < j₀.val + 1)
        = insert j₀ (univ.filter fun j : Fin t ↦ j.val < j₀.val) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    simp only [hP]
    rw [this, prod_insert (by simp)]
  have main : ∀ i, i ≤ t →
      (1 - δ) ^ i * P i * ∑ π, permWeight S π ≤ ∑ π ∈ containing e i, permWeight S π ∧
      ∑ π ∈ containing e i, permWeight S π ≤ (1 + 3 * ε) ^ i * P i * ∑ π, permWeight S π := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [hc0, hP]
    | succ i ih =>
      intro hi
      obtain ⟨l, u⟩ := ih (by omega)
      obtain ⟨l', u'⟩ := containing_succ_bounds hS e hrow hcol hm hρ0 hρ h1 h2 (by linarith)
        ⟨i, by omega⟩
      simp only at l' u'
      have hs0 := hS (e ⟨i, by omega⟩).1 (e ⟨i, by omega⟩).2
      have hsM := hM ⟨i, by omega⟩
      have hPi := hPs ⟨i, by omega⟩
      simp only at hPi
      rw [hPi, pow_succ, pow_succ]
      set a := S (e ⟨i, by omega⟩).1 (e ⟨i, by omega⟩).2
      set Ti := ∑ π ∈ containing e i, permWeight S π
      have hTi : 0 ≤ Ti := sum_nonneg fun π _ ↦ hw π
      constructor
      · refine le_trans ?_ l'
        have s1 : (1 - δ) * a * ((1 - δ) ^ i * P i * ∑ π, permWeight S π)
            ≤ (1 - δ) * a * Ti := mul_le_mul_of_nonneg_left l (mul_nonneg hδ1 hs0)
        have s2 : (1 - δ) * (a * Ti) ≤ (1 - 2 * ε - 2 * a) * (a * Ti) :=
          mul_le_mul_of_nonneg_right (by rw [hδ]; linarith) (mul_nonneg hs0 hTi)
        linarith
      · refine le_trans u' ?_
        have s1 : (1 + 3 * ε) * a * Ti
            ≤ (1 + 3 * ε) * a * ((1 + 3 * ε) ^ i * P i * ∑ π, permWeight S π) :=
          mul_le_mul_of_nonneg_left u (mul_nonneg (by linarith) hs0)
        linarith
  obtain ⟨l, u⟩ := main t le_rfl
  have hPt : P t = ∏ j, S (e j).1 (e j).2 := by
    simp only [hP]
    refine prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp
  rw [hct, hPt] at l u
  set Pt := ∏ j, S (e j).1 (e j).2 with hPt'
  have hPt0 : 0 ≤ Pt := prod_nonneg fun _ _ ↦ hS _ _
  have hPT : 0 ≤ Pt * ∑ π, permWeight S π := mul_nonneg hPt0 hT0
  have hup : (1 + 3 * ε) ^ t ≤ 1 + 5 * t * (ε + M) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) t).trans
      (one_add_pow_le ht (by linarith) hεM)
  have hlow : 1 - 5 * t * (ε + M) ≤ (1 - δ) ^ t := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -δ) t
    have h3 : (0 : ℝ) ≤ t * (ε + M) := by positivity
    rw [hδ] at this
    rw [sub_eq_add_neg 1 δ, hδ]
    linarith
  have a1 := mul_le_mul_of_nonneg_right hup hPT
  have a2 := mul_le_mul_of_nonneg_right hlow hPT
  rw [abs_le]
  constructor <;> linarith

end Erdos725Proof.FixedSupport
