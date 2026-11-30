import Erdos725Proof.SpectralTransfer
import Erdos725Proof.FixedSupportM

/-!
# Section 8: the measures `μ_K` and the comparison with `P_K`

`μ_K` is the probability measure on `m × n` Latin rectangles with `μ_K(R) ∝ m_K(B_R)`, the
number of `K`-matchings of the leftover graph.  Here `Spectral.Wt K P` is the unnormalised
`μ_K`-weight of the property `P`.  `Spectral.transfer_bounds` is the comparison from the proof of
Lemma `lem:Xp`: `P_K(Π) ≤ (16/9) μ_K(Π) + e^{-2n}` and `μ_K(Π) ≤ (16/9) P_K(Π) + e^{-2n}` for
properties `Π` in at most four free columns and four free symbols.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

open Erdos725Proof.FixedSupport

variable {m n : ℕ}

/-- `m_K(B_R)`: the number of `K`-matchings of the leftover graph. -/
noncomputable def mK (K : ℕ) (R : PRect m n) : ℝ := ((kMatchings (leftover R) K).card : ℝ)

open scoped Classical in
/-- The unnormalised `μ_K`-weight of a property of Latin rectangles. -/
noncomputable def Wt (K : ℕ) (P : PRect m n → Prop) : ℝ :=
  ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ P R, mK K R

theorem mK_nonneg (K : ℕ) (R : PRect m n) : 0 ≤ mK K R := Nat.cast_nonneg _

theorem Wt_nonneg (K : ℕ) (P : PRect m n → Prop) : 0 ≤ Wt K P :=
  sum_nonneg fun _ _ ↦ mK_nonneg _ _

theorem Wt_mono (K : ℕ) {P Q : PRect m n → Prop} (h : ∀ R, IsLatin R → P R → Q R) :
    Wt K P ≤ Wt K Q := by
  classical
  refine sum_le_sum_of_subset_of_nonneg (fun R hR ↦ ?_) fun _ _ _ ↦ mK_nonneg _ _
  rw [mem_filter] at hR ⊢
  exact ⟨hR.1, hR.2.1, h R hR.2.1 hR.2.2⟩

theorem mK_le (K : ℕ) (R : PRect m n) : mK K R ≤ ((n * n : ℕ) : ℝ) ^ K := by
  classical
  unfold mK kMatchings
  have h1 : ((leftover R).powersetCard K |>.filter IsMatching).card ≤ (n * n) ^ K := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard]
    refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
    exact (card_le_univ _).trans (by simp)
  exact_mod_cast h1

theorem one_le_mK {K : ℕ} (hK : K ≤ n) {R : PRect m n} (hR : IsLatin R) (hm : m < n) :
    1 ≤ mK K R := by
  classical
  have hreg : IsRegular (n - m) (leftover R) := (isRegular_supp hR).compl
  have hpos : (0 : ℝ) < (matchings (leftover R)).card := by
    refine lt_of_lt_of_le ?_ (card_matchings_ge hreg)
    have : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  obtain ⟨σ, hσ⟩ := card_pos.1 (by exact_mod_cast hpos : 0 < (matchings (leftover R)).card)
  rw [mem_matchings] at hσ
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := K) (by simpa using hK)
  have hmem : T.image (fun c ↦ (c, σ c)) ∈ kMatchings (leftover R) K := by
    rw [mem_kMatchings]
    refine ⟨fun p hp ↦ ?_, ?_, ?_, ?_⟩
    · obtain ⟨c, -, rfl⟩ := mem_image.1 hp; exact hσ c
    · rw [card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.1 h).1, hT]
    · intro p hp q hq h
      obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨c', -, rfl⟩ := mem_image.1 (mem_coe.1 hq)
      simp only at h; rw [h]
    · intro p hp q hq h
      obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨c', -, rfl⟩ := mem_image.1 (mem_coe.1 hq)
      simp only at h; rw [σ.injective h]
  have : 0 < (kMatchings (leftover R) K).card := card_pos.2 ⟨_, hmem⟩
  unfold mK
  exact_mod_cast this

theorem arith_core {x δ α β : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 8)
    (h1 : α ≤ 4 / 3 * x + δ) (h2 : 3 / 4 * (x - δ) ≤ α) (h3 : β ≤ 4 / 3 + δ)
    (h4 : 3 / 4 * (1 - δ) ≤ β) :
    0 < β ∧ α ≤ (16 / 9 * x + 7 * δ) * β ∧ x * β ≤ 16 / 9 * α + 7 * δ * β := by
  have hβ : 21 / 32 ≤ β := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have e1 : (16 / 9 * x + 7 * δ) * (3 / 4 * (1 - δ)) ≤ (16 / 9 * x + 7 * δ) * β :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith [mul_nonneg hx0 hδ0, mul_nonneg hδ0 hδ0, mul_nonneg hδ0 (sub_nonneg.2 hδ),
      mul_nonneg (mul_nonneg hx0 hδ0) (sub_nonneg.2 hδ)]
  · have e1 : x * β ≤ x * (4 / 3 + δ) := mul_le_mul_of_nonneg_left h3 hx0
    have e2 : 7 * δ * (21 / 32) ≤ 7 * δ * β := mul_le_mul_of_nonneg_left hβ (by positivity)
    nlinarith [mul_nonneg hx0 hδ0, mul_nonneg hδ0 (sub_nonneg.2 hx1)]

theorem card_filter_all {β : Type*} {s : Finset β} {p : β → Prop} {_ : DecidablePred p}
    (h : ∀ x ∈ s, p x) : (s.filter p).card = s.card :=
  congrArg card (filter_true_of_mem h)

theorem sum_filter_le_sum_filter {β : Type*} {s : Finset β} {p q : β → Prop}
    {_ : DecidablePred p} {_ : DecidablePred q} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, p x → q x) : ∑ x ∈ s.filter p, f x ≤ ∑ x ∈ s.filter q, f x :=
  sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
    rw [mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.2⟩) fun x _ _ ↦ hf x

theorem delta_small {n : ℕ} (hn : Real.exp 12 ≤ n) :
    Real.exp (-(n : ℝ) * Real.log n ^ 2) * (n : ℝ) ^ (2 * n) * (n : ℝ) ^ 8 ≤ 1 / 8 ∧
    7 * (Real.exp (-(n : ℝ) * Real.log n ^ 2) * (n : ℝ) ^ (2 * n) * (n : ℝ) ^ 8)
      ≤ Real.exp (-2 * n) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast hn0 : 0 < n)
  have hL : 12 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos _) hn
    rwa [Real.log_exp] at this
  have e : Real.exp (-(n : ℝ) * Real.log n ^ 2) * (n : ℝ) ^ (2 * n) * (n : ℝ) ^ 8
      = Real.exp (-(n : ℝ) * Real.log n ^ 2 + ((2 * n : ℕ) : ℝ) * Real.log n
          + ((8 : ℕ) : ℝ) * Real.log n) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hn0]
  have hle : Real.exp (-(n : ℝ) * Real.log n ^ 2) * (n : ℝ) ^ (2 * n) * (n : ℝ) ^ 8
      ≤ Real.exp (-3) * Real.exp (-2 * n) := by
    rw [e, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    nlinarith [mul_nonneg hn0.le (sub_nonneg.2 hL), mul_nonneg (sub_nonneg.2 hn1) (sub_nonneg.2 hL)]
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [mul_le_mul h2 h2 (by norm_num) (by linarith : (0 : ℝ) ≤ Real.exp 1)]
  have h3' : Real.exp (-3) ≤ 1 / 8 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h3
  have hE1 : Real.exp (-2 * (n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 := Real.exp_pos (-2 * (n : ℝ))
  have hE3 := Real.exp_pos (-3 : ℝ)
  constructor
  · calc _ ≤ Real.exp (-3) * Real.exp (-2 * n) := hle
      _ ≤ Real.exp (-3) * 1 := mul_le_mul_of_nonneg_left hE1 hE3.le
      _ ≤ 1 / 8 := by linarith
  · nlinarith

open scoped Classical in
/-- **The comparison of `P_K` and `μ_K`** (proof of Lemma `lem:Xp`, from Lemmas `lem:T`, `lem:M`
and `lem:S`): for a property `P` in the free columns `C` and the free symbols `S`
(at most four of each, and at most `n - K`),
`P_K(P) ≤ (16/9) μ_K(P) + e^{-2n}` and `μ_K(P) ≤ (16/9) P_K(P) + e^{-2n}`. -/
theorem transfer_bounds : ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ m : ℕ, 1 ≤ m → m < n →
    (n : ℝ) ^ (11 / 20 : ℝ) ≤ ((n - m : ℕ) : ℝ) → ∀ K : ℕ, K ≤ n - 1 →
    ∀ C S : Finset (Fin n), C.card ≤ 4 → S.card ≤ 4 → C.card ≤ n - K → S.card ≤ n - K →
    (∀ c ∈ C, K ≤ c.val) → (∀ s ∈ S, K ≤ s.val) →
    ∀ P : PRect m n → Prop,
      (∀ π π' : Equiv.Perm (Fin n), (∀ c ∈ C, π c = c) → (∀ s ∈ S, π' s = s) →
        ∀ R, IsLatin R → (P (act π π' R) ↔ P R)) →
      0 < Wt (m := m) (n := n) K (fun _ ↦ True) ∧
      Setting.prob K P ≤ 16 / 9 * (Wt K P / Wt K fun _ : PRect m n ↦ True)
        + Real.exp (-2 * n) ∧
      Wt K P / Wt K (fun _ : PRect m n ↦ True) ≤ 16 / 9 * Setting.prob K P
        + Real.exp (-2 * n) := by
  obtain ⟨n₁, h₁⟩ := monomer_dimer_marginals
  refine ⟨max n₁ ⌈Real.exp 12⌉₊, fun n hn m hm1 hmn hd K hK C S hC4 hS4 hCu hSu hC hS P hP ↦ ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hne : Real.exp 12 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hne
  have hnN : 0 < n := by exact_mod_cast hn0
  set d := n - m with hdd
  set a := C.card with ha
  set b := S.card with hb
  set u := n - K with hu
  set p : ℝ := ((u.descFactorial a * u.descFactorial b : ℕ) : ℝ) * (1 / (n : ℝ)) ^ (a + b) with hp
  set E : ℝ := Real.exp (-(n : ℝ) * Real.log n ^ 2) with hE
  set δ : ℝ := E * (n : ℝ) ^ (2 * n) * (n : ℝ) ^ 8 with hδ
  obtain ⟨hδ8, hδe⟩ := delta_small hne
  have hE0 : 0 < E := Real.exp_pos _
  have hδ0 : 0 ≤ δ := by positivity
  -- `p⁰`
  have hda : 1 ≤ u.descFactorial a :=
    Nat.pos_of_ne_zero fun h ↦ by rw [Nat.descFactorial_eq_zero_iff_lt] at h; omega
  have hdb : 1 ≤ u.descFactorial b :=
    Nat.pos_of_ne_zero fun h ↦ by rw [Nat.descFactorial_eq_zero_iff_lt] at h; omega
  have hinv1 : (1 / (n : ℝ)) ≤ 1 := by
    rw [div_le_one hn0]; exact_mod_cast hnN
  have hinv0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hp8 : (1 / (n : ℝ)) ^ 8 ≤ p := by
    have h1 : (1 : ℝ) ≤ ((u.descFactorial a * u.descFactorial b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul hda hdb
    calc (1 / (n : ℝ)) ^ 8 ≤ (1 / (n : ℝ)) ^ (a + b) :=
          pow_le_pow_of_le_one hinv0 hinv1 (by omega)
      _ ≤ p := le_mul_of_one_le_left (by positivity) h1
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp8
  have hp1 : p ≤ 1 := by
    have h1 : ((u.descFactorial a * u.descFactorial b : ℕ) : ℝ) ≤ (n : ℝ) ^ (a + b) := by
      have : u.descFactorial a * u.descFactorial b ≤ n ^ (a + b) := by
        rw [pow_add]
        exact Nat.mul_le_mul
          ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
          ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
      exact_mod_cast this
    rw [hp, one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h1
  -- the weights
  set X : PRect m n → ℝ := fun R ↦
    (((kMatchings (leftover R) K).filter (AvoidsCS C S)).card : ℝ) with hX
  set bd : PRect m n → ℝ := fun R ↦ if BadGraph d (leftover R) then mK K R else 0 with hbd
  have hbd0 : ∀ R, 0 ≤ bd R := fun R ↦ by
    simp only [hbd]; split
    · exact mK_nonneg _ _
    · exact le_rfl
  set Bd : ℝ := ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R, bd R with hBd
  set w : ℝ := Wt (m := m) (n := n) K (fun _ ↦ True) with hw
  have hterm : ∀ R : PRect m n, IsLatin R →
      X R ≤ 4 / 3 * p * mK K R + bd R ∧ 3 / 4 * p * (mK K R - bd R) ≤ X R := by
    intro R hR
    have hXm : X R ≤ mK K R := by
      simp only [hX, mK]; exact_mod_cast card_filter_le _ _
    have hX0 : 0 ≤ X R := Nat.cast_nonneg _
    by_cases hbad : BadGraph d (leftover R)
    · have : bd R = mK K R := by simp only [hbd]; rw [if_pos hbad]
      rw [this, sub_self, mul_zero]
      exact ⟨by nlinarith [mK_nonneg K R], hX0⟩
    · have : bd R = 0 := by simp only [hbd]; rw [if_neg hbad]
      rw [this, add_zero, sub_zero]
      have key := h₁ n hn1 d (leftover R) (isRegular_supp hR).compl hd (not_not.1 hbad) K hK
        C S hC4 hS4
      have eX : X R = (((kMatchings (leftover R) K).filter fun H ↦
          (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s).card : ℝ) := by
        simp only [hX]; congr!
      rw [eX]
      refine ⟨?_, ?_⟩
      · have := key.2; simp only [mK]; linarith
      · have := key.1; simp only [mK]; linarith
  have hBdsub : ∀ Q : PRect m n → Prop,
      ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ Q R, bd R ≤ Bd :=
    fun Q ↦ sum_le_sum_of_subset_of_nonneg (fun R hR ↦ by
      rw [mem_filter] at hR ⊢; exact ⟨hR.1, hR.2.1⟩) fun R _ _ ↦ hbd0 R
  set h : ℝ := (((kMatchings (univ : Graph n) K).filter (AvoidsCS C S)).card : ℝ) with hh
  have main : ∀ Q : PRect m n → Prop,
      (∀ π π' : Equiv.Perm (Fin n), (∀ c ∈ C, π c = c) → (∀ s ∈ S, π' s = s) →
        ∀ R, IsLatin R → (Q (act π π' R) ↔ Q R)) →
      h * cnt K Q ≤ 4 / 3 * p * Wt K Q + Bd ∧ 3 / 4 * p * (Wt K Q - Bd) ≤ h * cnt K Q := by
    intro Q hQ
    have e : h * cnt K Q = ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ Q R, X R := by
      have := transfer_count C S hC hS Q hQ
      rw [hh, ← Nat.cast_mul, this, Nat.cast_sum]
    have hb := hBdsub Q
    rw [e]
    constructor
    · calc _ ≤ ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ Q R,
            (4 / 3 * p * mK K R + bd R) :=
          sum_le_sum fun R hR ↦ (hterm R (mem_filter.1 hR).2.1).1
        _ = 4 / 3 * p * Wt K Q + ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ Q R, bd R := by
          rw [sum_add_distrib, ← mul_sum]; rfl
        _ ≤ _ := by linarith
    · calc 3 / 4 * p * (Wt K Q - Bd)
          ≤ 3 / 4 * p * (Wt K Q - ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ Q R, bd R) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ Q R,
            3 / 4 * p * (mK K R - bd R) := by
          rw [← mul_sum, sum_sub_distrib]; rfl
        _ ≤ _ := sum_le_sum fun R hR ↦ (hterm R (mem_filter.1 hR).2.1).2
  -- the bad weight
  have hLpos : (0 : ℝ) < Erdos725.L m n :=
    lt_of_lt_of_le (prod_pos fun k hk ↦ by
      have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
        exact_mod_cast (by have := mem_range.1 hk; omega : 0 < n - k)
      positivity) (prod_le_L n m hmn.le)
  have hwL : (Erdos725.L m n : ℝ) ≤ w := by
    rw [hw, L_eq_card_filter, card_eq_sum_ones, Nat.cast_sum]
    unfold Wt
    calc ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R, ((1 : ℕ) : ℝ)
        ≤ ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R, mK K R :=
          sum_le_sum fun R hR ↦ by
            rw [Nat.cast_one]; exact one_le_mK (by omega) (mem_filter.1 hR).2 hmn
      _ ≤ _ := sum_filter_le_sum_filter (fun R ↦ mK_nonneg _ _) fun R hR ↦ ⟨hR, trivial⟩
  have hw0 : 0 < w := lt_of_lt_of_le hLpos hwL
  have hBd1 : Bd ≤ E * Erdos725.L m n * (n : ℝ) ^ (2 * n) := by
    have hN : ((n * n : ℕ) : ℝ) ^ K ≤ (n : ℝ) ^ (2 * n) := by
      have : (n * n) ^ K ≤ n ^ (2 * n) := by
        rw [← pow_two, ← pow_mul]
        exact Nat.pow_le_pow_right hnN (by omega)
      exact_mod_cast this
    have h1 : Bd ≤ ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R,
        if BadGraph d (leftover R) then (n : ℝ) ^ (2 * n) else 0 := by
      refine sum_le_sum fun R _ ↦ ?_
      simp only [hbd]
      split
      · exact (mK_le K R).trans hN
      · exact le_rfl
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter] at h1
    have h2 := spectral_gap (n := n) (m := m) hne hm1 hmn
    have hpw : (0 : ℝ) ≤ (n : ℝ) ^ (2 * n) := by positivity
    calc Bd ≤ _ := h1
      _ ≤ E * Erdos725.L m n * (n : ℝ) ^ (2 * n) := by
        refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) h2) hpw
        congr! 2
  have hBdδ : Bd ≤ δ * p * w := by
    have h1 : E * (n : ℝ) ^ (2 * n) * Erdos725.L m n ≤ δ * p * w := by
      have e : E * (n : ℝ) ^ (2 * n) = δ * (1 / (n : ℝ)) ^ 8 := by
        rw [hδ]; field_simp
      rw [e]
      have : δ * (1 / (n : ℝ)) ^ 8 ≤ δ * p := mul_le_mul_of_nonneg_left hp8 hδ0
      exact mul_le_mul this hwL hLpos.le (by positivity)
    linarith
  have hBd0 : 0 ≤ Bd := sum_nonneg fun R _ ↦ hbd0 R
  have hBdw : Bd ≤ δ * w := hBdδ.trans (by
    have := mul_le_mul_of_nonneg_left hp1 hδ0
    nlinarith)
  -- normalisation
  have hA0 : 0 ≤ Wt K P := Wt_nonneg K P
  have hAw : Wt K P ≤ w := Wt_mono K fun _ _ _ ↦ trivial
  obtain ⟨hP1, hP2⟩ := main P hP
  obtain ⟨hT1, hT2⟩ := main (fun _ ↦ True) fun _ _ _ _ _ _ ↦ Iff.rfl
  rw [← hw] at hT1 hT2
  have hpw : 0 < p * w := mul_pos hp0 hw0
  set x := Wt K P / w with hx
  have hxw : x * w = Wt K P := div_mul_cancel₀ _ hw0.ne'
  set α := h * cnt K P / (p * w) with hα
  set β := h * cnt (m := m) (n := n) K (fun _ ↦ True) / (p * w) with hβ
  have c1 : α ≤ 4 / 3 * x + δ := by
    rw [hα, div_le_iff₀ hpw]
    calc _ ≤ 4 / 3 * p * Wt K P + δ * p * w := by linarith
      _ = _ := by rw [← hxw]; ring
  have c2 : 3 / 4 * (x - δ) ≤ α := by
    rw [hα, le_div_iff₀ hpw]
    calc 3 / 4 * (x - δ) * (p * w) = 3 / 4 * p * (Wt K P - δ * w) := by rw [← hxw]; ring
      _ ≤ 3 / 4 * p * (Wt K P - Bd) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hP2
  have c3 : β ≤ 4 / 3 + δ := by
    rw [hβ, div_le_iff₀ hpw]
    calc _ ≤ 4 / 3 * p * w + δ * p * w := by linarith
      _ = _ := by ring
  have c4 : 3 / 4 * (1 - δ) ≤ β := by
    rw [hβ, le_div_iff₀ hpw]
    calc 3 / 4 * (1 - δ) * (p * w) = 3 / 4 * p * (w - δ * w) := by ring
      _ ≤ 3 / 4 * p * (w - Bd) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hT2
  obtain ⟨hβ0, r1, r2⟩ := arith_core (div_nonneg hA0 hw0.le) ((div_le_one hw0).2 hAw) hδ0 hδ8
    c1 c2 c3 c4
  have hcard : cnt (m := m) (n := n) K (fun _ ↦ True) = (Om m n K).card := by
    unfold cnt; exact card_filter_all fun _ _ ↦ trivial
  have hprob : Setting.prob K P = α / β := by
    have hh0 : h ≠ 0 := by
      intro h0; rw [hβ, h0, zero_mul, zero_div] at hβ0; exact lt_irrefl _ hβ0
    rw [hα, hβ, div_div_div_cancel_right₀ hpw.ne', Setting.prob, hcard, mul_div_mul_left _ _ hh0]
  refine ⟨hw0, ?_, ?_⟩
  · rw [hprob, div_le_iff₀ hβ0]
    calc α ≤ (16 / 9 * x + 7 * δ) * β := r1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hβ0.le
  · rw [hprob]
    have : x ≤ 16 / 9 * (α / β) + 7 * δ := by
      rw [← sub_le_iff_le_add, mul_div_assoc', le_div_iff₀ hβ0]
      linarith
    linarith

end Erdos725Proof.Spectral
