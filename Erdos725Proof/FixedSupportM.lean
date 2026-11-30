import Erdos725Proof.FixedSupportMarg
import Erdos725Proof.FixedSupportRho

/-!
# Monomer–dimer marginals (paper, Section 7, Lemma `lem:M`)

`monomer_dimer_marginals`: there is `n₁` such that for `n ≥ n₁`, `d ≥ n^{0.55}`, every
`d`-regular graph `G` on `n + n` vertices with `‖A - (d/n) J‖ ≤ 4 √n ln n`, every `0 ≤ K ≤ n - 1`
and all sets `C` of at most `4` columns and `S` of at most `4` symbols, the number `X` of
`K`-matchings of `G` covering no vertex of `C ∪ S` satisfies
`(3/4) p⁰ m_K ≤ X ≤ (4/3) p⁰ m_K`, `p⁰ = (u)_a (u)_b / n^{a+b}`, `u = n - K`, `a = |C|`, `b = |S|`.

The proof follows the paper: `uncovered_small` is the case `K ≤ n/64` (Lemma `lem:few`), and
`uncovered_large` the case `K > n/64` (dummy vertices, Lemma `lem:NS`, Corollary `cor:W`).
-/

open Finset Matrix Filter

namespace Erdos725Proof.FixedSupport

variable {n : ℕ}

open scoped Classical in
/-- **Lemma `lem:M`, case `K ≤ n/64`.** -/
theorem uncovered_small {G : Graph n} {d : ℕ} (hG : IsRegular d G) {K : ℕ} (hn : 1000 ≤ n)
    (hK : 64 * K ≤ n) (C S : Finset (Fin n)) (hC : C.card ≤ 4) (hS : S.card ≤ 4) :
    3 / 4 * ((((n - K).descFactorial C.card * (n - K).descFactorial S.card : ℕ) : ℝ)
        * (1 / (n : ℝ)) ^ (C.card + S.card)) * (kMatchings G K).card
      ≤ (((kMatchings G K).filter fun H ↦
          (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s).card : ℝ) ∧
    (((kMatchings G K).filter fun H ↦
          (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s).card : ℝ)
      ≤ 4 / 3 * ((((n - K).descFactorial C.card * (n - K).descFactorial S.card : ℕ) : ℝ)
        * (1 / (n : ℝ)) ^ (C.card + S.card)) * (kMatchings G K).card := by
  set a := C.card with ha
  set b := S.card with hb
  set u := n - K with hu
  set X := ((kMatchings G K).filter fun H ↦
          (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s).card with hX
  set mK := (kMatchings G K).card with hmK
  have hn' : (0 : ℝ) < n := by positivity
  -- the proportion of matchings covering no vertex
  have hsub : kMatchings G K ⊆ ((kMatchings G K).filter fun H ↦
        (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s)
      ∪ ((C.biUnion fun c ↦ (kMatchings G K).filter fun H ↦ CoversCol H c)
        ∪ S.biUnion fun s ↦ (kMatchings G K).filter fun H ↦ CoversSym H s) := by
    intro H hH
    simp only [mem_union, mem_filter, mem_biUnion]
    by_cases h1 : ∃ c ∈ C, CoversCol H c
    · obtain ⟨c, hc, h⟩ := h1
      exact Or.inr (Or.inl ⟨c, hc, hH, h⟩)
    by_cases h2 : ∃ s ∈ S, CoversSym H s
    · obtain ⟨s, hs, h⟩ := h2
      exact Or.inr (Or.inr ⟨s, hs, hH, h⟩)
    push Not at h1 h2
    exact Or.inl ⟨hH, h1, h2⟩
  have h1 : mK ≤ X + ((∑ c ∈ C, ((kMatchings G K).filter fun H ↦ CoversCol H c).card)
      + ∑ s ∈ S, ((kMatchings G K).filter fun H ↦ CoversSym H s).card) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le)) _))
  have h2 : (∑ c ∈ C, ((kMatchings G K).filter fun H ↦ CoversCol H c).card) * (n - 2 * K)
      ≤ 4 * (K * mK) := by
    rw [sum_mul]
    refine (sum_le_sum fun c _ ↦ card_coversCol_mul_le hG K c).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hC
  have h3 : (∑ s ∈ S, ((kMatchings G K).filter fun H ↦ CoversSym H s).card) * (n - 2 * K)
      ≤ 4 * (K * mK) := by
    rw [sum_mul]
    refine (sum_le_sum fun s _ ↦ card_coversSym_mul_le hG K s).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hS
  have h4 : mK * (n - 2 * K) ≤ X * (n - 2 * K) + 8 * (K * mK) := by
    calc mK * (n - 2 * K) ≤ (X + ((∑ c ∈ C, ((kMatchings G K).filter fun H ↦ CoversCol H c).card)
            + ∑ s ∈ S, ((kMatchings G K).filter fun H ↦ CoversSym H s).card)) * (n - 2 * K) :=
          Nat.mul_le_mul_right _ h1
      _ ≤ X * (n - 2 * K) + 8 * (K * mK) := by rw [add_mul, add_mul]; omega
  have hXm : (X : ℝ) ≤ mK := by exact_mod_cast card_filter_le _ _
  have hK' : (64 : ℝ) * K ≤ n := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hm0 : (0 : ℝ) ≤ mK := Nat.cast_nonneg mK
  have h5 : (3 / 4 : ℝ) * mK ≤ X := by
    have h4' : (mK : ℝ) * ((n : ℝ) - 2 * K) ≤ X * ((n : ℝ) - 2 * K) + 8 * (K * mK) := by
      have : ((n - 2 * K : ℕ) : ℝ) = (n : ℝ) - 2 * K := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast h4
    have hw : (0 : ℝ) < (n : ℝ) - 2 * K := by linarith
    have h6 : 8 * (K * (mK : ℝ)) ≤ 1 / 4 * mK * ((n : ℝ) - 2 * K) := by nlinarith
    have h7 : (3 / 4 * (mK : ℝ)) * ((n : ℝ) - 2 * K) ≤ X * ((n : ℝ) - 2 * K) := by linarith
    exact le_of_mul_le_mul_right h7 hw
  -- the value of `p⁰`
  set D : ℝ := ((u.descFactorial a * u.descFactorial b : ℕ) : ℝ) with hD
  have hp1 : D * (1 / (n : ℝ)) ^ (a + b) ≤ 1 := by
    have : u.descFactorial a * u.descFactorial b ≤ n ^ (a + b) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        ((Nat.descFactorial_le_pow u a).trans (Nat.pow_le_pow_left (Nat.sub_le n K) a))
        ((Nat.descFactorial_le_pow u b).trans (Nat.pow_le_pow_left (Nat.sub_le n K) b))
    have h' : D ≤ (n : ℝ) ^ (a + b) := by rw [hD]; exact_mod_cast this
    rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact h'
  have hp2 : 3 / 4 ≤ D * (1 / (n : ℝ)) ^ (a + b) := by
    have : (u - 3) ^ (a + b) ≤ u.descFactorial a * u.descFactorial b := by
      rw [pow_add]
      exact Nat.mul_le_mul
        ((Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_sub_le_descFactorial u a))
        ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_sub_le_descFactorial u b))
    have h' : (((u - 3 : ℕ) : ℝ)) ^ (a + b) ≤ D := by rw [hD]; exact_mod_cast this
    have hu3 : (0.98 : ℝ) * n ≤ ((u - 3 : ℕ) : ℝ) := by
      have : ((u - 3 : ℕ) : ℝ) = (n : ℝ) - K - 3 := by
        rw [hu, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hn1 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
      rw [this]; linarith
    have h8 : ((0.98 : ℝ) * n) ^ (a + b) ≤ D :=
      (pow_le_pow_left₀ (by positivity) hu3 _).trans h'
    have h9 : (0.98 : ℝ) ^ (a + b) ≤ D * (1 / (n : ℝ)) ^ (a + b) := by
      have : (0.98 : ℝ) ^ (a + b) = ((0.98 : ℝ) * n) ^ (a + b) * (1 / (n : ℝ)) ^ (a + b) := by
        rw [← mul_pow, mul_assoc, mul_one_div_cancel hn'.ne', mul_one]
      rw [this]
      exact mul_le_mul_of_nonneg_right h8 (by positivity)
    have h10 : (0.98 : ℝ) ^ 8 ≤ (0.98 : ℝ) ^ (a + b) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h11 : (3 / 4 : ℝ) ≤ (0.98 : ℝ) ^ 8 := by norm_num
    linarith
  constructor
  · nlinarith
  · nlinarith

/-- The error term of Lemma `lem:NS` is at most `1/500` for walks of length
`384 ln N ≤ L ≤ 800 ℓ - 8`, when `ρ_r ≤ exp(-κ r)`, `κ ≥ 1/64`,
`∑ ρ_r ≤ y + 128 ℓ² y + 192 y` and `ℓ³ y ≤ 10⁻⁹`. -/
theorem nsEps_le_small {ρ : ℕ → ℝ} {N κ y ℓ nr : ℝ} (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : ∀ r, ρ r ≤ Real.exp (-κ * r))
    (hS : ∀ L, ∑ k ∈ Ico 1 L, ρ k ≤ y + 128 * (ℓ ^ 2 * y) + 192 * y) (hκ64 : 1 / 64 ≤ κ)
    (hn' : 0 < nr) (hNn : nr ≤ N) (hN1 : 1 ≤ N) (hF1 : 1 / nr ≤ y) (hℓ1 : 1 ≤ ℓ) (hy0 : 0 < y)
    (hq : ℓ ^ 3 * y ≤ 1 / 1000000000) {z L : ℕ} (hz : z < 8) (hL1 : 384 * Real.log N ≤ L)
    (hL2 : (L : ℝ) + 8 ≤ 800 * ℓ) : nsEps N ρ z L ≤ 1 / 500 := by
  have hNp : 0 < N := by linarith
  have hP3 : y ≤ ℓ ^ 3 * y := le_mul_of_one_le_left hy0.le (one_le_pow₀ hℓ1)
  have hP2 : ℓ ^ 2 * y ≤ ℓ ^ 3 * y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓ1 (by norm_num)) hy0.le
  have hP1 : ℓ * y ≤ ℓ ^ 3 * y :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hℓ1 (by norm_num)) hy0.le
  have hz' : (z : ℝ) ≤ 8 := by exact_mod_cast hz.le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hb := nsEps_le_of_exp (κ := κ) hNp.le hρ0 hρ hS z L
  set E : ℝ := Real.exp (-κ * L) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hNE : N * E ≤ y := by
    have e1 : E ≤ (N ^ 6)⁻¹ := by
      have : Real.exp (-(6 * Real.log N)) = (N ^ 6)⁻¹ := by
        rw [Real.exp_neg, show (6 : ℝ) * Real.log N = ((6 : ℕ) : ℝ) * Real.log N by norm_num,
          Real.exp_nat_mul, Real.exp_log hNp]
      rw [← this, hE]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_right hκ64 hL0]
    have e2 : N * (N ^ 6)⁻¹ = (N ^ 5)⁻¹ := by field_simp
    have e3 : (N ^ 5)⁻¹ ≤ N⁻¹ := inv_anti₀ hNp (le_self_pow₀ hN1 (by norm_num))
    have e4 : N⁻¹ ≤ nr⁻¹ := inv_anti₀ hn' hNn
    have e5 := mul_le_mul_of_nonneg_left e1 hNp.le
    rw [one_div] at hF1
    linarith
  have hT3 : (L : ℝ) / N ≤ 800 * (ℓ * y) := by
    have h1 : (L : ℝ) / N ≤ L / nr := div_le_div_of_nonneg_left hL0 hn' hNn
    have h2 : (L : ℝ) / nr = L * (1 / nr) := by ring
    have h3 : (L : ℝ) * (1 / nr) ≤ 800 * ℓ * y :=
      mul_le_mul (by linarith) hF1 (by positivity) (by positivity)
    linarith
  have hT5 : N * (L * E) ≤ 800 * (ℓ * y) := by
    have h1 : N * (L * E) = L * (N * E) := by ring
    have h3 : (L : ℝ) * (N * E) ≤ 800 * ℓ * y :=
      mul_le_mul (by linarith) hNE (by positivity) (by positivity)
    linarith
  have hB : (L : ℝ) / N + 2 * (y + 128 * (ℓ ^ 2 * y) + 192 * y) + N * (L * E)
      ≤ 1600 * (ℓ * y) + 386 * y + 256 * (ℓ ^ 2 * y) := by linarith
  have hB0 : 0 ≤ (L : ℝ) / N + 2 * (y + 128 * (ℓ ^ 2 * y) + 192 * y) + N * (L * E) := by
    positivity
  have hprod : ((L : ℝ) + z) * ((L : ℝ) / N + 2 * (y + 128 * (ℓ ^ 2 * y) + 192 * y)
      + N * (L * E)) ≤ 800 * ℓ * (1600 * (ℓ * y) + 386 * y + 256 * (ℓ ^ 2 * y)) :=
    mul_le_mul (by linarith) hB hB0 (by positivity)
  have e : 800 * ℓ * (1600 * (ℓ * y) + 386 * y + 256 * (ℓ ^ 2 * y))
      = 1280000 * (ℓ ^ 2 * y) + 308800 * (ℓ * y) + 204800 * (ℓ ^ 3 * y) := by ring
  linarith only [hb, hNE, hprod, e, hP1, hP2, hP3, hq]

set_option maxHeartbeats 1000000 in
-- a long proof with many local definitions
open scoped Classical in
/-- **Lemma `lem:M`, case `K > n/64`**, for `n` so large that `ln³ n ≤ 10⁻⁹ n^{1/10}`; here
`u = n - K` and the columns and symbols are given as injective tuples. -/
theorem uncovered_large {G : Graph n} {d u a b : ℕ} (hG : IsRegular d G) (hn : 3 ≤ n)
    (hsmall : Real.log n ^ 3 ≤ 1 / 1000000000 * (n : ℝ) ^ (1 / 10 : ℝ))
    (hd : (n : ℝ) ^ (11 / 20 : ℝ) ≤ d) (hu : 0 < u) (hun : u < n) (hK : n < 64 * (n - u))
    (hσ : OpBound ((adj G)ᵀ - constMat (Fin n) (d / n)) (4 * Real.sqrt n * Real.log n))
    {cc : Fin a → Fin n} {ss : Fin b → Fin n} (hcc : Function.Injective cc)
    (hss : Function.Injective ss) (ha : a ≤ 4) (hb : b ≤ 4) :
    |(((kMatchings G (n - u)).filter fun H ↦
          (∀ i, ¬ CoversCol H (cc i)) ∧ ∀ i, ¬ CoversSym H (ss i)).card : ℝ)
        - (u.descFactorial a * u.descFactorial b : ℕ) * (1 / (n : ℝ)) ^ (a + b)
          * (kMatchings G (n - u)).card|
      ≤ 1 / 4 * ((u.descFactorial a * u.descFactorial b : ℕ) * (1 / (n : ℝ)) ^ (a + b)
          * (kMatchings G (n - u)).card) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set ℓ : ℝ := Real.log n with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le hn']
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hn3
  set r1 : ℝ := (n : ℝ) ^ (1 / 10 : ℝ) with hr1
  have hr1p : 0 < r1 := Real.rpow_pos_of_pos hn' _
  set y : ℝ := r1⁻¹ with hy
  have hy0 : 0 < y := inv_pos.mpr hr1p
  have hq : ℓ ^ 3 * y ≤ 1 / 1000000000 := by
    rw [hy, ← div_eq_mul_inv, div_le_iff₀ hr1p]; exact hsmall
  have hP2 : ℓ ^ 2 * y ≤ ℓ ^ 3 * y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hℓ1 (by norm_num)) hy0.le
  -- `1/n ≤ y`, `1/d ≤ y`
  have hF1 : 1 / (n : ℝ) ≤ y := by
    rw [hy, one_div]
    refine inv_anti₀ hr1p ?_
    calc r1 ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n := Real.rpow_one _
  have hdr : r1 ≤ d :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans hd
  have hd' : (0 : ℝ) < d := hr1p.trans_le hdr
  have hd0 : 0 < d := by exact_mod_cast hd'
  have hF2 : 1 / (d : ℝ) ≤ y := by
    rw [hy, one_div]; exact inv_anti₀ hr1p hdr
  -- `θ² ≤ 16 ℓ² y`
  set σ : ℝ := 4 * Real.sqrt n * Real.log n with hσdef
  have hσ0 : 0 ≤ σ := by rw [hσdef, ← hℓ]; positivity
  have hF3 : (σ / d) ^ 2 ≤ 16 * (ℓ ^ 2 * y) := by
    have hd2 : (n : ℝ) * r1 ≤ (d : ℝ) ^ 2 := by
      have e : (n : ℝ) * r1 = ((n : ℝ) ^ (11 / 20 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, hr1]
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        rw [Real.rpow_one, ← Real.rpow_one_add' hn'.le (by norm_num)]
        norm_num
      rw [e]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn'.le _) hd 2
    have hσ2 : σ ^ 2 = 16 * n * ℓ ^ 2 := by
      rw [hσdef, ← hℓ, mul_pow, mul_pow, Real.sq_sqrt hn'.le]; norm_num
    rw [div_pow, hσ2, div_le_iff₀ (by positivity), hy]
    have : 16 * (ℓ ^ 2 * r1⁻¹) * ((n : ℝ) * r1) = 16 * n * ℓ ^ 2 := by
      field_simp
    nlinarith [mul_le_mul_of_nonneg_left hd2 (show (0 : ℝ) ≤ 16 * (ℓ ^ 2 * r1⁻¹) by positivity)]
  have hθ : σ ≤ d / 4 := by
    have h1 : (σ / d) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
    have h2 : σ / d ≤ 1 / 4 := by
      by_contra h
      push Not at h
      nlinarith
    rw [div_le_iff₀ hd'] at h2; linarith
  -- the sequence `ρ`
  have hu' : (u : ℝ) < n := by exact_mod_cast hun
  have hu0 : (0 : ℝ) < u := by positivity
  set κ : ℝ := ((n : ℝ) - u) / n with hκ
  have hκ64 : 1 / 64 ≤ κ := by
    have : (n : ℝ) < 64 * ((n : ℝ) - u) := by
      have h := hK
      rw [← Nat.cast_lt (α := ℝ)] at h
      rw [Nat.cast_mul, Nat.cast_sub hun.le] at h
      exact_mod_cast h
    rw [hκ, le_div_iff₀ hn']; linarith
  set N : ℝ := (n : ℝ) + u with hN
  have hNn : (n : ℝ) ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNp : 0 < N := by linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogN : Real.log N ≤ 2 * ℓ := by
    have h1 : Real.log N ≤ Real.log (2 * n) := Real.log_le_log hNp (by linarith)
    rw [Real.log_mul (by norm_num) hn'.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hS : ∀ L, ∑ k ∈ Ico 1 L, dummyRho n d u σ k ≤ y + 128 * (ℓ ^ 2 * y) + 192 * y := by
    intro L
    refine (sum_dummyRho_le hd0 hu hun hσ0 hθ L).trans ?_
    have h3 : 3 / ((n : ℝ) - u) ≤ 192 * (1 / (n : ℝ)) := by
      have hκ' : (n : ℝ) / 64 ≤ (n : ℝ) - u := by
        rw [hκ, le_div_iff₀ hn'] at hκ64; linarith
      rw [div_le_iff₀ (by linarith)]
      have : 192 * (1 / (n : ℝ)) * ((n : ℝ) / 64) = 3 := by field_simp; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hκ' (show (0 : ℝ) ≤ 192 * (1 / (n : ℝ)) by positivity)]
    linarith
  have hρ0 : ∀ r, 0 ≤ dummyRho n d u σ r := by
    intro r
    have hα : 0 ≤ alpha0 n d u := alpha0_nonneg hun.le
    have hθ' : 0 ≤ alpha0 n d u * σ := mul_nonneg hα hσ0
    have hhm : 0 ≤ 1 / dummyNorm n u := div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hg0 : (0 : ℝ) ≤ u / n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine le_min (pow_nonneg (le_max_of_le_left hg0) r) ?_
    unfold wSeq
    refine add_nonneg ?_ (mul_nonneg (abs_nonneg _) (sum_nonneg fun i _ ↦
      mul_nonneg (hSeq_nonneg hθ' hhm i) (vSeq_nonneg hθ' hhm hg0 _)))
    unfold ySeq
    split_ifs
    · exact hα
    · exact pow_nonneg hθ' r
  have key : ∀ (z L : ℕ), z < 8 → 384 * Real.log N ≤ L → (L : ℝ) + 8 ≤ 800 * ℓ →
      nsEps N (dummyRho n d u σ) z L ≤ 1 / 500 := fun z L hz hL1 hL2 ↦
    nsEps_le_small hρ0 (fun r ↦ dummyRho_le_exp hn0 hd0 hun.le hσ0 hθ r) hS hκ64 hn' hNn hN1
      hF1 hℓ1 hy0 hq hz hL1 hL2
  -- the walk length
  set m : ℕ := ⌈384 * Real.log N⌉₊ + 1 with hm
  have hm1 : 384 * Real.log N ≤ (m : ℝ) := by
    rw [hm]; push_cast; linarith [Nat.le_ceil (384 * Real.log N)]
  have hm2 : (m : ℝ) + 1 + 8 ≤ 800 * ℓ := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 384 * Real.log N by positivity)
    rw [hm]; push_cast; linarith
  have h := uncovered_bounds_of_eps hG hd0 hu hun hσ0 hσ hcc hss ha hb
    (m := m) (by omega) (ε := 1 / 500)
    (fun z hz ↦ key z (m + 1) hz (by push_cast; linarith) (by push_cast; linarith))
    (fun z hz ↦ key z m hz hm1 (by linarith))
    (by linarith [le_mul_of_one_le_left hy0.le (one_le_pow₀ hℓ1 (n := 3))])
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hab : ((a + b : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : a + b ≤ 8)
  have h1n : (1 / 500 : ℝ) + 1 / (n : ℝ) ≤ 1 / 160 := by
    linarith [le_mul_of_one_le_left hy0.le (one_le_pow₀ hℓ1 (n := 3))]
  have h0n : (0 : ℝ) ≤ 1 / 500 + 1 / (n : ℝ) := by positivity
  calc 5 * ((a + b : ℕ) : ℝ) * (1 / 500 + 1 / (n : ℝ)) ≤ 5 * 8 * (1 / 160) :=
        mul_le_mul (by linarith) h1n h0n (by norm_num)
    _ = 1 / 4 := by norm_num

/-- For all large `n`, `ln³ n ≤ 10⁻⁹ n^{1/10}`. -/
theorem exists_log_small : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    Real.log n ^ 3 ≤ 1 / 1000000000 * (n : ℝ) ^ (1 / 10 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := 1 / 10) 3 (by norm_num)).bound
    (show (0 : ℝ) < 1 / 1000000000 by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp h
  refine ⟨⌈x₀⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hx : x₀ ≤ n := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ n))
  have h' := hx₀ n hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_ofNat] at h'
  rw [abs_of_nonneg (pow_nonneg (Real.log_nonneg hn1) 3),
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h'
  exact h'

open scoped Classical in
/-- **Lemma `lem:M` (monomer–dimer marginals).** There is `n₁` such that for all `n ≥ n₁`, all
`d ≥ n^{0.55}`, every `d`-regular bipartite graph `G` on `n + n` vertices whose adjacency matrix
satisfies `‖A - (d/n) J‖ ≤ 4 √n ln n`, every `0 ≤ K ≤ n - 1` and all sets `C` of at most four
columns and `S` of at most four symbols: the number of `K`-matchings of `G` covering no vertex of
`C ∪ S` lies between `3/4` and `4/3` times `p⁰ · m_K(G)`, where
`p⁰ = (u)_a (u)_b / n^{a+b}`, `u = n - K`, `a = |C|`, `b = |S|`.  (The paper's hypothesis
`max(a, b) ≤ u` is not needed: otherwise both sides vanish.) -/
theorem monomer_dimer_marginals : ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n → ∀ (d : ℕ) (G : Graph n),
    IsRegular d G → (n : ℝ) ^ (11 / 20 : ℝ) ≤ d →
    OpBound ((adj G)ᵀ - constMat (Fin n) (d / n)) (4 * Real.sqrt n * Real.log n) →
    ∀ K : ℕ, K ≤ n - 1 → ∀ C S : Finset (Fin n), C.card ≤ 4 → S.card ≤ 4 →
    3 / 4 * ((((n - K).descFactorial C.card * (n - K).descFactorial S.card : ℕ) : ℝ)
        * (1 / (n : ℝ)) ^ (C.card + S.card)) * (kMatchings G K).card
      ≤ (((kMatchings G K).filter fun H ↦
          (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s).card : ℝ) ∧
    (((kMatchings G K).filter fun H ↦
          (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s).card : ℝ)
      ≤ 4 / 3 * ((((n - K).descFactorial C.card * (n - K).descFactorial S.card : ℕ) : ℝ)
        * (1 / (n : ℝ)) ^ (C.card + S.card)) * (kMatchings G K).card := by
  obtain ⟨n₀, hn₀⟩ := exists_log_small
  refine ⟨max n₀ 1000, fun n hn d G hG hd hσ K hK C S hC hS ↦ ?_⟩
  have hn1 : 1000 ≤ n := (le_max_right _ _).trans hn
  by_cases hsm : 64 * K ≤ n
  · exact uncovered_small hG hn1 hsm C S hC hS
  have hforall : ∀ (T : Finset (Fin n)) (P : Fin n → Prop),
      (∀ i, P (T.orderEmbOfFin rfl i)) ↔ ∀ c ∈ T, P c := by
    intro T P
    constructor
    · intro h c hc
      have : c ∈ Set.range (T.orderEmbOfFin rfl) := by
        rw [range_orderEmbOfFin]; exact hc
      obtain ⟨i, rfl⟩ := this
      exact h i
    · exact fun h i ↦ h _ (orderEmbOfFin_mem T rfl i)
  have h := uncovered_large (u := n - K) hG (by omega) (hn₀ n ((le_max_left _ _).trans hn)) hd
    (by omega) (by omega) (by omega) hσ (C.orderEmbOfFin rfl).injective
    (S.orderEmbOfFin rfl).injective hC hS
  rw [show n - (n - K) = K by omega] at h
  have hfil : ((kMatchings G K).filter fun H ↦
        (∀ i, ¬ CoversCol H (C.orderEmbOfFin rfl i)) ∧ ∀ i, ¬ CoversSym H (S.orderEmbOfFin rfl i))
      = (kMatchings G K).filter fun H ↦
        (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s :=
    filter_congr fun H _ ↦ and_congr (hforall C fun c ↦ ¬ CoversCol H c)
      (hforall S fun s ↦ ¬ CoversSym H s)
  rw [hfil] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Erdos725Proof.FixedSupport
