import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# The univariate step of Gurvits's inequality

If `c * t ≤ ∏ i, (1 + a i * t)` for all `t > 0`, with `a i ≥ 0` and `k` factors, then
`c * g(k) ≤ ∑ i, a i`, where `g(k) = ((k-1)/k)^(k-1)`.
-/

open Finset

namespace LatinAsymptotics

/-- Gurvits's function `g(0) = 1`, `g(k) = ((k-1)/k)^(k-1)`. -/
noncomputable def gurvitsG (k : ℕ) : ℝ := (((k : ℝ) - 1) / k) ^ (k - 1)

theorem prod_le_pow_card_avg {ι : Type*} (s : Finset ι) (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i)
    (hs : s.Nonempty) : ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / s.card) ^ s.card := by
  have hk : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean s (fun _ ↦ (1 : ℝ)) z (fun _ _ ↦ zero_le_one)
    (by simpa using hk) hz
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have hp : 0 ≤ ∏ i ∈ s, z i := prod_nonneg hz
  calc ∏ i ∈ s, z i = ((∏ i ∈ s, z i) ^ ((s.card : ℝ)⁻¹)) ^ s.card := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp, inv_mul_cancel₀ hk.ne', Real.rpow_one]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h _

theorem gurvits_univariate {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (c : ℝ)
    (h : ∀ t : ℝ, 0 < t → c * t ≤ ∏ i ∈ s, (1 + a i * t)) :
    c * gurvitsG s.card ≤ ∑ i ∈ s, a i := by
  set S := ∑ i ∈ s, a i with hS
  generalize hsk : s.card = k
  have hS0 : 0 ≤ S := sum_nonneg fun i hi ↦ ha i hi
  have hbound : ∀ t : ℝ, 0 < t → 0 < k → c * t ≤ (1 + S * t / k) ^ k := by
    intro t ht hk
    refine (h t ht).trans ?_
    have := prod_le_pow_card_avg s (fun i ↦ 1 + a i * t)
      (fun i hi ↦ by have := mul_nonneg (ha i hi) ht.le; linarith) (card_pos.1 (by omega))
    rw [hsk] at this
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have e : (∑ i ∈ s, (1 + a i * t)) / (k : ℝ) = 1 + S * t / k := by
      rw [sum_add_distrib, ← sum_mul, ← hS]
      simp only [sum_const, hsk, nsmul_eq_mul, mul_one]
      field_simp
    rw [e] at this
    exact this
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · -- no factors: `c * t ≤ 1` for all `t`
      rw [card_eq_zero.1 hsk] at h
      simp only [prod_empty] at h
      have hc : c ≤ 0 := by
        by_contra hc
        rw [not_le] at hc
        have := h (2 / c) (by positivity)
        rw [mul_div_cancel₀ _ hc.ne'] at this
        norm_num at this
      simpa [gurvitsG] using hc.trans hS0
    · -- one factor
      have hc : c ≤ S := by
        by_contra hc
        rw [not_le] at hc
        have := hbound (2 / (c - S)) (by have : 0 < c - S := by linarith
                                         positivity) one_pos
        simp only [Nat.cast_one, div_one, pow_one] at this
        have h2 : (c - S) * (2 / (c - S)) = 2 := mul_div_cancel₀ _ (by linarith)
        nlinarith
      simpa [gurvitsG] using hc
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hg : 0 < gurvitsG k := pow_pos (div_pos hk1 hk0) _
    rcases hS0.eq_or_lt with hS' | hS'
    · -- `S = 0`: `c * t ≤ 1` for all `t`
      have hc : c ≤ 0 := by
        by_contra hc
        rw [not_le] at hc
        have := hbound (2 / c) (by positivity) (by omega)
        rw [mul_div_cancel₀ _ hc.ne', ← hS'] at this
        norm_num at this
      rw [← hS']
      exact mul_nonpos_of_nonpos_of_nonneg hc hg.le
    · have := hbound (k / ((k - 1) * S)) (by positivity) (by omega)
      have e1 : 1 + S * (k / ((k - 1) * S)) / k = k / (k - 1) := by
        field_simp
        ring
      rw [e1] at this
      -- `c * (k / ((k-1) S)) ≤ (k/(k-1))^k`
      have e2 : gurvitsG k * ((k : ℝ) / (k - 1)) ^ (k - 1) = 1 := by
        unfold gurvitsG
        rw [← mul_pow]
        have : ((k : ℝ) - 1) / k * (k / (k - 1)) = 1 := by field_simp
        rw [this, one_pow]
      have e3 : ((k : ℝ) / (k - 1)) ^ k = (k / (k - 1)) ^ (k - 1) * (k / (k - 1)) := by
        rw [← pow_succ]
        congr 1
        omega
      rw [e3] at this
      have hpos : 0 < ((k : ℝ) / (k - 1)) ^ (k - 1) := pow_pos (div_pos hk0 hk1) _
      -- multiply by `g(k) * (k-1) S / k`
      have h4 : c * (k / ((k - 1) * S)) * (gurvitsG k * ((k - 1) * S / k))
          ≤ (k / (k - 1)) ^ (k - 1) * (k / (k - 1)) * (gurvitsG k * ((k - 1) * S / k)) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      have e5 : c * (k / ((k - 1) * S)) * (gurvitsG k * ((k - 1) * S / k)) = c * gurvitsG k := by
        field_simp
      have e6 : ((k : ℝ) / (k - 1)) ^ (k - 1) * (k / (k - 1)) * (gurvitsG k * ((k - 1) * S / k))
          = (gurvitsG k * (k / (k - 1)) ^ (k - 1)) * S := by
        field_simp
      rw [e5, e6, e2, one_mul] at h4
      exact h4

theorem gurvitsG_pos (k : ℕ) : 0 < gurvitsG k := by
  unfold gurvitsG
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp
  · have : (2 : ℝ) ≤ k := by exact_mod_cast h
    exact pow_pos (div_pos (by linarith) (by linarith)) _

theorem gurvitsG_le_one (k : ℕ) : gurvitsG k ≤ 1 := by
  unfold gurvitsG
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp
  · have : (2 : ℝ) ≤ k := by exact_mod_cast h
    refine pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ?_
    rw [div_le_one (by linarith)]
    linarith

theorem gurvitsG_succ_le (k : ℕ) : gurvitsG (k + 1) ≤ gurvitsG k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp [gurvitsG]
    · exact (gurvitsG_le_one 2).trans (by simp [gurvitsG])
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast h
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk0 : (0 : ℝ) < k := by linarith
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    -- AM-GM for `j` copies of `(j+1)/j` and one copy of `1`
    have hj : (0 : ℝ) < j := by push_cast at hk1; linarith
    have h1 := prod_le_pow_card_avg (univ : Finset (Fin (j + 1)))
      (fun i ↦ if i = Fin.last j then (1 : ℝ) else ((j : ℝ) + 1) / j)
      (fun i _ ↦ by split_ifs <;> positivity) univ_nonempty
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc] at h1
    simp only [Fin.castSucc_ne_last, if_false, if_true, prod_const, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have e : ((j : ℝ) * (((j : ℝ) + 1) / j) + 1) / ((j + 1 : ℕ) : ℝ) = ((j : ℝ) + 2) / (j + 1) := by
      push_cast
      field_simp
      ring
    rw [e] at h1
    -- `((j+1)/j)^j ≤ ((j+2)/(j+1))^(j+1)`; invert
    unfold gurvitsG
    simp only [Nat.add_sub_cancel]
    push_cast
    have e1 : ((j : ℝ) + 1 + 1 - 1) / (j + 1 + 1) = (((j : ℝ) + 2) / (j + 1))⁻¹ := by
      rw [inv_div]; ring
    have e2 : ((j : ℝ) + 1 - 1) / (j + 1) = (((j : ℝ) + 1) / j)⁻¹ := by
      rw [inv_div]; ring
    rw [e1, e2, inv_pow, inv_pow]
    exact inv_anti₀ (by positivity) h1

theorem gurvitsG_antitone : Antitone gurvitsG := antitone_nat_of_succ_le gurvitsG_succ_le

end LatinAsymptotics
