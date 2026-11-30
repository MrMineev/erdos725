import LatinAsymptotics.Upper.DenseInt
import LatinAsymptotics.Upper.OrderGibbs
import LatinAsymptotics.Upper.Leftover
import LatinAsymptotics.Upper.BernoulliMore

/-!
# Brègman's bound for the number of rows that extend a Latin rectangle

A `k × n` Latin rectangle has at most `(d!)^(n/d)` extensions by one row, `d = n - k`
(Radhakrishnan's entropy proof: reveal the columns in a random order and guess uniformly
among the symbols that are still available).
-/

open Finset intervalIntegral

namespace LatinAsymptotics

variable {k n : ℕ}

/-- The symbols available at the column `u` when the columns of `R` have been revealed. -/
def availSet (M : Fin k → Fin n → Fin n) (u : Fin n) (R : Finset (Fin n)) (σ : Fin n → Fin n) :
    Finset (Fin n) :=
  univ.filter fun w ↦ (∀ i, M i u ≠ w) ∧ ∀ c ∈ R, σ c ≠ w

/-- Guess uniformly among the available symbols. -/
noncomputable def availGuess (M : Fin k → Fin n → Fin n) : Guess (Fin n) (Fin n) where
  ρ u R σ w := if w ∈ availSet M u R σ then ((availSet M u R σ).card : ℝ)⁻¹ else 0
  nonneg u R σ w := by split_ifs <;> positivity
  sum_le u R σ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : univ.filter (fun w ↦ w ∈ availSet M u R σ) = availSet M u R σ := by ext; simp
    rw [this]
    exact mul_inv_le_one
  congr u R σ σ' h := by
    have : availSet M u R σ = availSet M u R σ' := by
      unfold availSet
      refine filter_congr fun w _ ↦ ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun c hc ↦ by rw [← h c hc]; exact h2 c hc⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun c hc ↦ by rw [h c hc]; exact h2 c hc⟩
    funext w
    simp only [this]

/-- The columns other than `u` whose symbol in `σ` is admissible at `u`. -/
def altCols (M : Fin k → Fin n → Fin n) (σ : Fin n → Fin n) (u : Fin n) : Finset (Fin n) :=
  (univ.erase u).filter fun c ↦ ∀ i, M i u ≠ σ c

theorem card_altCols (M : Rect k n) (σ : Ext M.1) (u : Fin n) :
    (altCols M.1 σ.1 u).card = n - k - 1 := by
  have hσ := σ.2.1
  have hJ : (univ.filter fun c ↦ ∀ i, M.1 i u ≠ σ.1 c).card = n - k := by
    rw [← leftover_nbrC_card M.2 u, ← card_image_of_injective _ hσ]
    congr 1
    have key : ∀ w, w ∈ (leftover M.1).nbrC u ↔ ∀ i, M.1 i u ≠ w := fun w ↦
      ⟨fun h ↦ (mem_filter.1 h).2, fun h ↦ mem_filter.2 ⟨mem_univ _, h⟩⟩
    ext w
    rw [key]
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hw
      obtain ⟨c, rfl⟩ := (Finite.injective_iff_surjective.1 hσ) w
      exact ⟨c, hw, rfl⟩
  have e : altCols M.1 σ.1 u = (univ.filter fun c ↦ ∀ i, M.1 i u ≠ σ.1 c).erase u := by
    ext c; simp [altCols, and_comm]
  rw [e, card_erase_of_mem, hJ]
  simp only [mem_filter, mem_univ, true_and]
  exact fun i ↦ (σ.2.2 i u).symm

theorem card_availSet (M : Rect k n) (σ : Ext M.1) (u : Fin n) {R : Finset (Fin n)}
    (hR : R ⊆ univ.erase u) :
    (availSet M.1 u R σ.1).card = 1 + (((univ.erase u) \ R) ∩ altCols M.1 σ.1 u).card := by
  have hσ := σ.2.1
  have huR : u ∉ R := fun h ↦ by simpa using hR h
  have e : availSet M.1 u R σ.1
      = (insert u (((univ.erase u) \ R) ∩ altCols M.1 σ.1 u)).image σ.1 := by
    ext w
    obtain ⟨c, rfl⟩ := (Finite.injective_iff_surjective.1 hσ) w
    simp only [availSet, altCols, mem_filter, mem_univ, true_and, mem_image, mem_insert, mem_inter,
      mem_sdiff, mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨c, ?_, rfl⟩
      by_cases hc : c = u
      · exact Or.inl hc
      · exact Or.inr ⟨⟨hc, fun hcR ↦ h2 c hcR rfl⟩, hc, h1⟩
    · rintro ⟨c', hc', hcc⟩
      obtain rfl := hσ hcc
      rcases hc' with rfl | ⟨⟨hc, hcR⟩, _, h1⟩
      · exact ⟨fun i ↦ (σ.2.2 i c').symm, fun c hc h ↦ huR (hσ h ▸ hc)⟩
      · exact ⟨h1, fun c hc h ↦ hcR (hσ h ▸ hc)⟩
  rw [e, card_image_of_injective _ hσ, card_insert_of_notMem (by simp), add_comm]

theorem sum_log_succ' (d : ℕ) :
    ∑ j ∈ range d, Real.log ((1 + j : ℕ) : ℝ) = Real.log d.factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm, add_comm 1 d]

/-- **Brègman's bound** for the extensions of a Latin rectangle. -/
theorem card_ext_le (M : Rect k n) (hk : k < n) :
    (Nat.card (Ext M.1) : ℝ)
      ≤ Real.exp (n * Real.log (n - k).factorial / ((n - k : ℕ) : ℝ)) := by
  classical
  set d := n - k with hd
  have hd1 : 1 ≤ d := by omega
  set T : Finset (Fin n → Fin n) :=
    univ.filter fun σ ↦ Function.Injective σ ∧ ∀ i j, σ j ≠ M.1 i j with hT
  have hcard : Nat.card (Ext M.1) = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set g : ℕ → ℝ := fun j ↦ Real.log ((1 + j : ℕ) : ℝ) with hg
  have hmemA : ∀ σ ∈ T, ∀ u R, u ∉ R → σ u ∈ availSet M.1 u R σ := by
    intro σ hσ u R hu
    obtain ⟨h1, h2⟩ := (mem_filter.1 hσ).2
    simp only [availSet, mem_filter, mem_univ, true_and]
    exact ⟨fun i ↦ (h2 i u).symm, fun c hc h ↦ hu (h1 h ▸ hc)⟩
  have hpos : ∀ σ ∈ T, ∀ u R, u ∉ R → 0 < (availGuess M.1).ρ u R σ (σ u) := by
    intro σ hσ u R hu
    have hm := hmemA σ hσ u R hu
    simp only [availGuess, if_pos hm]
    have : 0 < (availSet M.1 u R σ).card := card_pos.2 ⟨_, hm⟩
    positivity
  obtain ⟨Q, hQ0, hQ1, hQ⟩ := exists_order_rule (availGuess M.1) T hpos
  set c0 : ℝ := n * Real.log d.factorial / (d : ℝ) with hc0
  have hval : ∀ σ ∈ T, Q σ = Real.exp (-c0) := by
    intro σ hσ
    obtain ⟨hQpos, hlog⟩ := hQ σ hσ
    obtain ⟨h1, h2⟩ := (mem_filter.1 hσ).2
    set σ' : Ext M.1 := ⟨σ, h1, h2⟩
    have key : ∀ u : Fin n, ∫ s in (0 : ℝ)..1, ∑ R ∈ (univ.erase u).powerset,
        (1 - s) ^ R.card * s ^ (Fintype.card (Fin n) - 1 - R.card)
          * -Real.log ((availGuess M.1).ρ u R σ (σ u)) = Real.log d.factorial / (d : ℝ) := by
      intro u
      set V : Finset (Fin n) := univ.erase u with hV
      set I := altCols M.1 σ u with hI
      have hIV : I ⊆ V := filter_subset _ _
      have hVc : V.card = Fintype.card (Fin n) - 1 := card_erase_of_mem (mem_univ u)
      have hIc : I.card = d - 1 := card_altCols M σ' u
      have e : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∑ R ∈ V.powerset,
          (1 - s) ^ R.card * s ^ (Fintype.card (Fin n) - 1 - R.card)
            * -Real.log ((availGuess M.1).ρ u R σ (σ u)) = binE s (d - 1) g := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [← hIc, ← Eb_card hs.1 hs.2 hIV g, Eb_compl]
        unfold Eb
        refine sum_congr rfl fun R hR ↦ ?_
        have hRV := mem_powerset.1 hR
        have huR : u ∉ R := fun h ↦ by simpa [hV] using hRV h
        have hm := hmemA σ hσ u R huR
        simp only [availGuess, if_pos hm, Real.log_inv, neg_neg]
        rw [card_availSet M σ' u hRV, hVc, sub_sub_cancel]
      have hd' : d - 1 + 1 = d := by omega
      rw [integral_congr e, integral_binE, hd', sum_log_succ']
      congr 1
      rw [← hd']; push_cast; ring
    have : -Real.log (Q σ) = c0 := by
      rw [hlog, sum_congr rfl fun u _ ↦ key u, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, hc0]
      ring
    rw [← this, neg_neg, Real.exp_log hQpos]
  have hsum : (T.card : ℝ) * Real.exp (-c0) ≤ 1 := by
    have : ∑ σ ∈ T, Q σ ≤ ∑ σ, Q σ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ ↦ hQ0 σ
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul] at this
    exact this.trans hQ1
  rw [hcard]
  have h := Real.exp_pos (-c0)
  rw [Real.exp_neg] at hsum
  have h2 := Real.exp_pos c0
  rwa [← div_eq_mul_inv, div_le_one h2] at hsum

end LatinAsymptotics
