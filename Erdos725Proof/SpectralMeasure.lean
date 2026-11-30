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

end Erdos725Proof.Spectral
