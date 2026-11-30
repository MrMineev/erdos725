import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Independent Bernoulli variables on a finite set, and the covariance lemma

`Eb s V f` is the expectation of `f U`, where `U` is the random subset of `V` that contains each
element independently with probability `s`. `binE s k g` is `E g(B_k)` for a binomial variable.
The main result is the covariance lemma (Lemma "cov" of the paper).
-/

open Finset

namespace LatinAsymptotics

variable {ι : Type*} [DecidableEq ι]

/-- Expectation over a random subset `U ⊆ V`, each element present with probability `s`. -/
def Eb (s : ℝ) (V : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ U ∈ V.powerset, s ^ U.card * (1 - s) ^ (V.card - U.card) * f U

/-- `E g(B_k)` for `B_k` binomial with parameters `k`, `s`. -/
def binE (s : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0
  | k + 1, g => s * binE s k (fun j ↦ g (j + 1)) + (1 - s) * binE s k g

omit [DecidableEq ι] in
theorem Eb_empty (s : ℝ) (f : Finset ι → ℝ) : Eb s ∅ f = f ∅ := by
  simp [Eb]

theorem Eb_insert (s : ℝ) {a : ι} {V : Finset ι} (h : a ∉ V) (f : Finset ι → ℝ) :
    Eb s (insert a V) f = s * Eb s V (fun U ↦ f (insert a U)) + (1 - s) * Eb s V f := by
  unfold Eb
  rw [sum_powerset_insert h, mul_sum, mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun U hU ↦ ?_
    have hUV := mem_powerset.1 hU
    have haU : a ∉ U := fun h' ↦ h (hUV h')
    rw [card_insert_of_notMem h, card_insert_of_notMem haU, Nat.add_sub_add_right]
    ring
  · refine sum_congr rfl fun U hU ↦ ?_
    have hUV := card_le_card (mem_powerset.1 hU)
    rw [card_insert_of_notMem h, Nat.succ_sub hUV, pow_succ]
    ring

omit [DecidableEq ι] in
theorem Eb_congr (s : ℝ) (V : Finset ι) {f g : Finset ι → ℝ} (h : ∀ U ⊆ V, f U = g U) :
    Eb s V f = Eb s V g :=
  sum_congr rfl fun U hU ↦ by rw [h U (mem_powerset.1 hU)]

theorem binE_add (s : ℝ) : ∀ k (g h : ℕ → ℝ), binE s k (fun j ↦ g j + h j) = binE s k g + binE s k h
  | 0, g, h => rfl
  | k + 1, g, h => by simp only [binE, binE_add s k]; ring

theorem binE_sub (s : ℝ) : ∀ k (g h : ℕ → ℝ), binE s k (fun j ↦ g j - h j) = binE s k g - binE s k h
  | 0, g, h => rfl
  | k + 1, g, h => by simp only [binE, binE_sub s k]; ring

theorem binE_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ∀ k (g : ℕ → ℝ), (∀ j, 0 ≤ g j) →
    0 ≤ binE s k g
  | 0, g, hg => hg 0
  | k + 1, g, hg => by
    have h1 := binE_nonneg hs0 hs1 k (fun j ↦ g (j + 1)) (fun j ↦ hg _)
    have h2 := binE_nonneg hs0 hs1 k g hg
    have : 0 ≤ 1 - s := by linarith
    simp only [binE]
    positivity

/-- Jensen: `(E g)^2 ≤ E g^2`. -/
theorem binE_sq_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ∀ k (g : ℕ → ℝ),
    binE s k g ^ 2 ≤ binE s k (fun j ↦ g j ^ 2)
  | 0, g => le_rfl
  | k + 1, g => by
    have h1 := binE_sq_le hs0 hs1 k (fun j ↦ g (j + 1))
    have h2 := binE_sq_le hs0 hs1 k g
    simp only [binE]
    have : 0 ≤ 1 - s := by linarith
    nlinarith [sq_nonneg (binE s k (fun j ↦ g (j + 1)) - binE s k g), mul_nonneg hs0 this]

/-- Cauchy–Schwarz for a two-point mixture. -/
theorem mix_sqrt_le {s x₁ y₁ x₂ y₂ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    s * √(x₁ * y₁) + (1 - s) * √(x₂ * y₂) ≤ √((s * x₁ + (1 - s) * x₂) * (s * y₁ + (1 - s) * y₂)) := by
  have h1s : 0 ≤ 1 - s := by linarith
  apply Real.le_sqrt_of_sq_le
  have ha := Real.sq_sqrt (mul_nonneg hx₁ hy₁)
  have hb := Real.sq_sqrt (mul_nonneg hx₂ hy₂)
  have ha0 := Real.sqrt_nonneg (x₁ * y₁)
  have hb0 := Real.sqrt_nonneg (x₂ * y₂)
  have hab : 2 * (√(x₁ * y₁) * √(x₂ * y₂)) ≤ x₁ * y₂ + x₂ * y₁ := by
    have e : √(x₁ * y₁) * √(x₂ * y₂) = √(x₁ * y₂) * √(x₂ * y₁) := by
      rw [← Real.sqrt_mul (mul_nonneg hx₁ hy₁), ← Real.sqrt_mul (mul_nonneg hx₁ hy₂)]
      congr 1
      ring
    rw [e]
    nlinarith [sq_nonneg (√(x₁ * y₂) - √(x₂ * y₁)), Real.sq_sqrt (mul_nonneg hx₁ hy₂),
      Real.sq_sqrt (mul_nonneg hx₂ hy₁)]
  nlinarith [mul_nonneg hs0 h1s, mul_le_mul_of_nonneg_left hab (mul_nonneg hs0 h1s)]

/-- Removing one element `a` from the ground set: what happens to a statistic `f |U ∩ I|`. -/
theorem cov_step_facts (s : ℝ) {a : ι} {V : Finset ι} (h : a ∉ V) {I : Finset ι}
    (hI : I ⊆ insert a V) (f : ℕ → ℝ) :
    ∃ g : ℕ → ℝ, I.erase a ⊆ V ∧
      (∀ U ⊆ V, f (insert a U ∩ I).card = g (U ∩ I.erase a).card) ∧
      (∀ U ⊆ V, f (U ∩ I).card = f (U ∩ I.erase a).card) ∧
      binE s I.card f = s * binE s (I.erase a).card g + (1 - s) * binE s (I.erase a).card f ∧
      (1 ≤ (I.erase a).card → binE s (I.card - 1) (fun j ↦ (f (j + 1) - f j) ^ 2)
        = s * binE s ((I.erase a).card - 1) (fun j ↦ (g (j + 1) - g j) ^ 2)
          + (1 - s) * binE s ((I.erase a).card - 1) (fun j ↦ (f (j + 1) - f j) ^ 2)) ∧
      (a ∈ I → I.card - 1 = (I.erase a).card ∧
        binE s (I.erase a).card g - binE s (I.erase a).card f
          = binE s (I.erase a).card (fun j ↦ f (j + 1) - f j)) ∧
      (a ∉ I → g = f) := by
  have hJ : I.erase a ⊆ V := by
    intro x hx
    obtain ⟨hxa, hxI⟩ := mem_erase.1 hx
    exact (mem_insert.1 (hI hxI)).resolve_left hxa
  have hUI : ∀ U ⊆ V, U ∩ I = U ∩ I.erase a := by
    intro U hU
    ext x
    simp only [mem_inter, mem_erase]
    constructor
    · rintro ⟨hxU, hxI⟩
      exact ⟨hxU, fun hxa ↦ h (hxa ▸ hU hxU), hxI⟩
    · rintro ⟨hxU, -, hxI⟩
      exact ⟨hxU, hxI⟩
  by_cases haI : a ∈ I
  · refine ⟨fun j ↦ f (j + 1), hJ, ?_, fun U hU ↦ by rw [hUI U hU], ?_, ?_, ?_, ?_⟩
    · intro U hU
      have haU : a ∉ U := fun h' ↦ h (hU h')
      have e : insert a U ∩ I = insert a (U ∩ I.erase a) := by
        rw [← hUI U hU, insert_inter_of_mem haI]
      rw [e, card_insert_of_notMem (fun h' ↦ haU (mem_inter.1 h').1)]
    · have : I.card = (I.erase a).card + 1 := (card_erase_add_one haI).symm
      rw [this]
      rfl
    · intro h1
      have e1 : I.card - 1 = ((I.erase a).card - 1) + 1 := by
        rw [card_erase_of_mem haI]; rw [card_erase_of_mem haI] at h1; omega
      rw [e1]
      rfl
    · exact fun _ ↦ ⟨(card_erase_of_mem haI).symm, (binE_sub s _ _ _).symm⟩
    · exact fun h' ↦ absurd haI h'
  · have hE : I.erase a = I := erase_eq_of_notMem haI
    refine ⟨f, hJ, ?_, fun U hU ↦ by rw [hUI U hU], ?_, ?_, fun h' ↦ absurd h' haI, fun _ ↦ rfl⟩
    · intro U hU
      rw [insert_inter_of_notMem haI, hUI U hU]
    · rw [hE]; ring
    · intro _
      rw [hE]; ring

/-- **Covariance lemma** (Lemma "cov" of the paper). -/
theorem cov_lemma {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (V : Finset ι) :
    ∀ (I₁ I₂ : Finset ι) (f₁ f₂ : ℕ → ℝ), I₁ ⊆ V → I₂ ⊆ V →
      |Eb s V (fun U ↦ f₁ (U ∩ I₁).card * f₂ (U ∩ I₂).card)
          - binE s I₁.card f₁ * binE s I₂.card f₂|
        ≤ (I₁ ∩ I₂).card * (s * (1 - s)) *
          √(binE s (I₁.card - 1) (fun j ↦ (f₁ (j + 1) - f₁ j) ^ 2) *
            binE s (I₂.card - 1) (fun j ↦ (f₂ (j + 1) - f₂ j) ^ 2)) := by
  have h1s : 0 ≤ 1 - s := by linarith
  have hss : 0 ≤ s * (1 - s) := mul_nonneg hs0 h1s
  induction V using Finset.induction_on with
  | empty =>
    intro I₁ I₂ f₁ f₂ h₁ h₂
    rw [subset_empty.1 h₁, subset_empty.1 h₂]
    simp [Eb_empty, binE]
  | insert a V ha ih =>
    intro I₁ I₂ f₁ f₂ h₁ h₂
    obtain ⟨g₁, hJ₁, hF1, hF2, hF3, hF4, hF5, hF6⟩ := cov_step_facts s ha h₁ f₁
    obtain ⟨g₂, hJ₂, hG1, hG2, hG3, hG4, hG5, hG6⟩ := cov_step_facts s ha h₂ f₂
    set J₁ := I₁.erase a
    set J₂ := I₂.erase a
    have ihg := ih J₁ J₂ g₁ g₂ hJ₁ hJ₂
    have ihf := ih J₁ J₂ f₁ f₂ hJ₁ hJ₂
    rw [Eb_insert s ha,
      Eb_congr s V (g := fun U ↦ g₁ (U ∩ J₁).card * g₂ (U ∩ J₂).card)
        (fun U hU ↦ by rw [hF1 U hU, hG1 U hU]),
      Eb_congr s V (f := fun U ↦ f₁ (U ∩ I₁).card * f₂ (U ∩ I₂).card)
        (g := fun U ↦ f₁ (U ∩ J₁).card * f₂ (U ∩ J₂).card)
        (fun U hU ↦ by rw [hF2 U hU, hG2 U hU]), hF3, hG3]
    set Eg := Eb s V (fun U ↦ g₁ (U ∩ J₁).card * g₂ (U ∩ J₂).card)
    set Ef := Eb s V (fun U ↦ f₁ (U ∩ J₁).card * f₂ (U ∩ J₂).card)
    set A₁g := binE s J₁.card g₁
    set A₁ := binE s J₁.card f₁
    set A₂g := binE s J₂.card g₂
    set A₂ := binE s J₂.card f₂
    set X₁g := binE s (J₁.card - 1) (fun j ↦ (g₁ (j + 1) - g₁ j) ^ 2)
    set X₁ := binE s (J₁.card - 1) (fun j ↦ (f₁ (j + 1) - f₁ j) ^ 2)
    set X₂g := binE s (J₂.card - 1) (fun j ↦ (g₂ (j + 1) - g₂ j) ^ 2)
    set X₂ := binE s (J₂.card - 1) (fun j ↦ (f₂ (j + 1) - f₂ j) ^ 2)
    set Y₁ := binE s (I₁.card - 1) (fun j ↦ (f₁ (j + 1) - f₁ j) ^ 2)
    set Y₂ := binE s (I₂.card - 1) (fun j ↦ (f₂ (j + 1) - f₂ j) ^ 2)
    have hX₁g : 0 ≤ X₁g := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
    have hX₁ : 0 ≤ X₁ := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
    have hX₂g : 0 ≤ X₂g := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
    have hX₂ : 0 ≤ X₂ := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
    have hY₁ : 0 ≤ Y₁ := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
    have hY₂ : 0 ≤ Y₂ := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
    have hsplit : s * Eg + (1 - s) * Ef - (s * A₁g + (1 - s) * A₁) * (s * A₂g + (1 - s) * A₂)
        = s * (Eg - A₁g * A₂g) + (1 - s) * (Ef - A₁ * A₂)
          + s * (1 - s) * ((A₁g - A₁) * (A₂g - A₂)) := by ring
    rw [hsplit]
    -- first part
    have hpart1 : |s * (Eg - A₁g * A₂g) + (1 - s) * (Ef - A₁ * A₂)|
        ≤ (J₁ ∩ J₂).card * (s * (1 - s)) * √(Y₁ * Y₂) := by
      rcases Nat.eq_zero_or_pos (J₁ ∩ J₂).card with h0 | hpos
      · rw [h0] at ihg ihf
        simp only [Nat.cast_zero, zero_mul] at ihg ihf
        rw [h0, abs_nonpos_iff.1 ihg, abs_nonpos_iff.1 ihf]
        simp
      · have hc₁ : 1 ≤ J₁.card := le_trans hpos (card_le_card inter_subset_left)
        have hc₂ : 1 ≤ J₂.card := le_trans hpos (card_le_card inter_subset_right)
        have hmix := mix_sqrt_le hs0 hs1 hX₁g hX₂g hX₁ hX₂
        rw [← hF4 hc₁, ← hG4 hc₂] at hmix
        have hc : (0 : ℝ) ≤ ((J₁ ∩ J₂).card : ℝ) * (s * (1 - s)) := by positivity
        calc |s * (Eg - A₁g * A₂g) + (1 - s) * (Ef - A₁ * A₂)|
            ≤ s * |Eg - A₁g * A₂g| + (1 - s) * |Ef - A₁ * A₂| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg h1s]
          _ ≤ s * ((J₁ ∩ J₂).card * (s * (1 - s)) * √(X₁g * X₂g))
                + (1 - s) * ((J₁ ∩ J₂).card * (s * (1 - s)) * √(X₁ * X₂)) :=
              add_le_add (mul_le_mul_of_nonneg_left ihg hs0) (mul_le_mul_of_nonneg_left ihf h1s)
          _ = (J₁ ∩ J₂).card * (s * (1 - s)) * (s * √(X₁g * X₂g) + (1 - s) * √(X₁ * X₂)) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmix hc
    -- second part
    have hpart2 : |s * (1 - s) * ((A₁g - A₁) * (A₂g - A₂))|
        ≤ (if a ∈ I₁ ∩ I₂ then 1 else 0) * (s * (1 - s)) * √(Y₁ * Y₂) := by
      by_cases hab : a ∈ I₁ ∩ I₂
      · obtain ⟨ha₁, ha₂⟩ := mem_inter.1 hab
        obtain ⟨e₁, d₁⟩ := hF5 ha₁
        obtain ⟨e₂, d₂⟩ := hG5 ha₂
        rw [if_pos hab, one_mul, abs_mul, abs_of_nonneg hss]
        refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) hss
        have q₁ := binE_sq_le hs0 hs1 J₁.card (fun j ↦ f₁ (j + 1) - f₁ j)
        have q₂ := binE_sq_le hs0 hs1 J₂.card (fun j ↦ f₂ (j + 1) - f₂ j)
        rw [mul_pow, d₁, d₂]
        have hY₁' : Y₁ = binE s J₁.card (fun j ↦ (f₁ (j + 1) - f₁ j) ^ 2) := by
          simp only [Y₁]; rw [e₁]
        have hY₂' : Y₂ = binE s J₂.card (fun j ↦ (f₂ (j + 1) - f₂ j) ^ 2) := by
          simp only [Y₂]; rw [e₂]
        rw [hY₁', hY₂']
        exact mul_le_mul q₁ q₂ (sq_nonneg _) (le_trans (sq_nonneg _) q₁)
      · rw [if_neg hab, zero_mul, zero_mul]
        have : (A₁g - A₁) * (A₂g - A₂) = 0 := by
          rw [mem_inter, not_and_or] at hab
          rcases hab with h' | h'
          · have : A₁g = A₁ := by simp only [A₁g, A₁]; rw [hF6 h']
            rw [this, sub_self, zero_mul]
          · have : A₂g = A₂ := by simp only [A₂g, A₂]; rw [hG6 h']
            rw [this, sub_self, mul_zero]
        rw [this, mul_zero, abs_zero]
    have hcard : ((I₁ ∩ I₂).card : ℝ) = (J₁ ∩ J₂).card + (if a ∈ I₁ ∩ I₂ then 1 else 0) := by
      have e : J₁ ∩ J₂ = (I₁ ∩ I₂).erase a := by
        ext x
        simp only [J₁, J₂, mem_inter, mem_erase]
        tauto
      rw [e]
      by_cases hab : a ∈ I₁ ∩ I₂
      · rw [if_pos hab, ← Nat.cast_one, ← Nat.cast_add, card_erase_add_one hab]
      · rw [if_neg hab, erase_eq_of_notMem hab, add_zero]
    rw [hcard]
    calc _ ≤ |s * (Eg - A₁g * A₂g) + (1 - s) * (Ef - A₁ * A₂)|
          + |s * (1 - s) * ((A₁g - A₁) * (A₂g - A₂))| := abs_add_le _ _
      _ ≤ _ := by linarith [add_le_add hpart1 hpart2]

end LatinAsymptotics
