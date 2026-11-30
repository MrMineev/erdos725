import LatinAsymptotics.Upper.Weak
import LatinAsymptotics.LowerBound

/-!
# An unconditional upper bound with error `O(n ln n)`

`ln L_n ≤ n²(ln n - 2) + 153 n ln n + 193 n` for all `n ≥ 1`, with no hypothesis. The bound on
the number of intercalates is replaced by the trivial bound `I(X) ≤ n³`; the term of the row
bound that it controls is then `O(n / d)` per row instead of `O(1)`. The constant is not
optimized; the constant `4.86` of the paper is not formalized.
-/

open Finset intervalIntegral Filter

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- A Latin square of order `n` has at most `n³` intercalates. -/
theorem intercalates_le (X : Rect n n) : intercalates X.1 ≤ n ^ 3 := by
  unfold intercalates
  have h := card_le_card_of_injOn (s := (univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter
      fun q ↦ q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧
        X.1 q.1.1 q.2.1 = X.1 q.1.2 q.2.2 ∧ X.1 q.1.1 q.2.2 = X.1 q.1.2 q.2.1)
    (t := (univ : Finset (Fin n × Fin n × Fin n)))
    (fun q ↦ (q.1.1, q.2.1, q.2.2)) (fun _ _ ↦ mem_univ _) ?_
  · refine h.trans (le_of_eq ?_)
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · rintro ⟨⟨i, i'⟩, ⟨j, j'⟩⟩ hq ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ hq' he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have : i' = a' := X.2.2 j (hq.2.2.2.symm.trans hq'.2.2.2)
    rw [this]

/-- The integral over `s ≥ 1/(2d)` of the part of the error term controlled by the
intercalates. -/
theorem RowConst.integral_errT_sub_le {C : ℝ} (hC : 0 ≤ C) {d : ℕ} (hd : 4 ≤ d) :
    ∫ s in (1 / 2 / (d : ℝ))..1, (errT C s d - errT 0 s d) ≤ 90 * C / d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  set g : ℝ → ℝ := fun s ↦ errT C s d - errT 0 s d with hg
  have hgc : ContinuousOn g (Set.Icc 0 1) :=
    ((rowBound_continuousOn 0 C (by omega : 1 ≤ d)).sub
      (rowBound_continuousOn 0 0 (by omega : 1 ≤ d))).congr fun s _ ↦ by simp [hg]
  have hc0 : (0 : ℝ) < 1 / 2 / (d : ℝ) := by positivity
  have hc4 : 1 / 2 / (d : ℝ) ≤ 4 / d := by
    rw [div_div, div_le_div_iff₀ (by positivity) hd0]; nlinarith
  have h40 : (0 : ℝ) < 4 / d := by positivity
  have h41 : 4 / (d : ℝ) ≤ 1 := (div_le_one hd0).2 hd'
  have hgi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g MeasureTheory.volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hgc.mono (Set.Icc_subset_Icc ha hb)).integrableOn_compact isCompact_Icc
  have hsplit := integral_add_adjacent_intervals (hgi _ _ hc0.le hc4 h41)
    (hgi _ _ h40.le h41 le_rfl)
  have h1 : ∫ s in (1 / 2 / (d : ℝ))..(4 / (d : ℝ)), g s ≤ (4 / (d : ℝ)) * (20 * C) := by
    have h := integral_mono_on hc4 (hgi _ _ hc0.le hc4 h41)
      (intervalIntegrable_const (c := 20 * C) (μ := MeasureTheory.volume)) (fun s hs ↦ ?_)
    · rw [integral_const, smul_eq_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have hds : (d : ℝ) * s ≤ 4 := by
        have := mul_le_mul_of_nonneg_left hs.2 hd0.le
        rwa [mul_div_cancel₀ _ hd0.ne'] at this
      exact errT_sub_le_small hC (hc0.le.trans hs.1) (hs.2.trans h41) hd hds
  have hnot : (0 : ℝ) ∉ Set.uIcc (4 / (d : ℝ)) 1 := by
    rw [Set.uIcc_of_le h41]
    exact fun h ↦ absurd h.1 (not_le.2 h40)
  have hzi : IntervalIntegrable (fun s : ℝ ↦ 40 * C / (d : ℝ) ^ 2 * s ^ (-2 : ℤ))
      MeasureTheory.volume (4 / (d : ℝ)) 1 :=
    (intervalIntegral.intervalIntegrable_zpow (Or.inr hnot)).const_mul _
  have h2 : ∫ s in (4 / (d : ℝ))..1, g s ≤ 10 * C / d := by
    have h := integral_mono_on h41 (hgi _ _ h40.le h41 le_rfl) hzi (fun s hs ↦ ?_)
    · refine h.trans ?_
      rw [integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hnot⟩)]
      have e : (4 / (d : ℝ)) ^ ((-2 : ℤ) + 1) = (d : ℝ) / 4 := by
        norm_num [zpow_neg]
      rw [e]
      norm_num
      have : 40 * C / (d : ℝ) ^ 2 * ((1 - (d : ℝ) / 4) / -1) = 10 * C / d - 40 * C / (d : ℝ) ^ 2 := by
        field_simp
        ring
      rw [this]
      have : 0 ≤ 40 * C / (d : ℝ) ^ 2 := by positivity
      linarith
    · have hs0 : 0 < s := h40.trans_le hs.1
      have hμ : 4 ≤ (d : ℝ) * s := by
        have := mul_le_mul_of_nonneg_left hs.1 hd0.le
        rwa [mul_div_cancel₀ _ hd0.ne'] at this
      exact errT_sub_le hC hs0 hs.2 hd hμ
  rw [← hsplit]
  have e : (4 / (d : ℝ)) * (20 * C) + 10 * C / d = 90 * C / d := by ring
  linarith

/-- A row with `d ≥ 4`, with the intercalate constant `C` kept outside. -/
theorem weakRow_le' {n d : ℕ} {C : ℝ} (hC : 0 ≤ C) (hd : 4 ≤ d) (hdn : d ≤ n) :
    (∫ x in (0 : ℝ)..(1 - 1 / 2 / (d : ℝ)), ((n : ℝ) * Phi (1 - x) d + errT C (1 - x) d))
      + Real.log 2 * (n * (1 / 2 / (d : ℝ)) * (1 / 2 / (d : ℝ) * ((d - 1 : ℕ) : ℝ))
        / (1 - 1 / 2 / (d : ℝ) * ((d - 1 : ℕ) : ℝ)))
      ≤ n * (Real.log d - 1) + 53 * ((n : ℝ) / d) + 9 * Real.log n + 45 + 90 * C / d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h := weakRow_le (n := n) (C := 0) le_rfl hd hdn
  have hg := integral_errT_sub_le hC hd
  have hc0 : (0 : ℝ) < 1 / 2 / (d : ℝ) := by positivity
  have hc1 : 1 / 2 / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd0]; linarith
  have hi : ∀ C' : ℝ, IntervalIntegrable (fun s : ℝ ↦ (n : ℝ) * Phi s d + errT C' s d)
      MeasureTheory.volume (1 / 2 / (d : ℝ)) 1 := by
    intro C'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc1]
    exact ((rowBound_continuousOn (n : ℝ) C' (by omega : 1 ≤ d)).mono
      (Set.Icc_subset_Icc hc0.le le_rfl)).integrableOn_compact isCompact_Icc
  have hint : ∀ C' : ℝ, (∫ x in (0 : ℝ)..(1 - 1 / 2 / (d : ℝ)),
      ((n : ℝ) * Phi (1 - x) d + errT C' (1 - x) d))
      = ∫ s in (1 / 2 / (d : ℝ))..1, ((n : ℝ) * Phi s d + errT C' s d) := by
    intro C'
    have := integral_comp_sub_left (fun s : ℝ ↦ (n : ℝ) * Phi s d + errT C' s d)
      (a := 0) (b := 1 - 1 / 2 / (d : ℝ)) 1
    simpa only [sub_sub_cancel, sub_zero] using this
  rw [hint] at h ⊢
  have e : (∫ s in (1 / 2 / (d : ℝ))..1, ((n : ℝ) * Phi s d + errT C s d))
      = (∫ s in (1 / 2 / (d : ℝ))..1, ((n : ℝ) * Phi s d + errT 0 s d))
        + ∫ s in (1 / 2 / (d : ℝ))..1, (errT C s d - errT 0 s d) := by
    rw [← integral_add (hi 0) ((hi C).sub (hi 0) |>.congr fun s _ ↦ by simp)]
    refine integral_congr fun s _ ↦ ?_
    ring
  rw [e]
  linarith

/-- **Unconditional upper bound with error `O(n ln n)`.** -/
theorem log_L_le_uncond (hn : 0 < n) :
    Real.log (Erdos725.L n n)
      ≤ (n : ℝ) ^ 2 * (Real.log n - 2) + 153 * (n * Real.log n) + 193 * n := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set C : ℝ := (n : ℝ) with hCdef
  have hC : 0 ≤ C := hn0.le
  have hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n := by
    have hL : (Erdos725.L n n : ℝ) = Fintype.card (Rect n n) := by
      rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
    have h : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ ∑ _X : Rect n n, (n : ℝ) ^ 3 :=
      sum_le_sum fun X _ ↦ by exact_mod_cast intercalates_le X
    rw [sum_const, card_univ, nsmul_eq_mul, ← hL] at h
    rw [hCdef]
    linarith [h, (by ring : (n : ℝ) * (n : ℝ) ^ 2 * (Erdos725.L n n : ℝ)
      = (Erdos725.L n n : ℝ) * (n : ℝ) ^ 3)]
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  set mid : ∀ k, Rect k n → Guess (Fin n) (Fin n) := fun k M ↦ (leftover M.1).nbrGuess with hmid
  have hbig : ∀ k : ℕ, ¬ n - k < 4 → (4 : ℝ) ≤ ((n - k : ℕ) : ℝ) := fun k hk ↦ by
    exact_mod_cast not_lt.1 hk
  have hc : ∀ k : ℕ, ¬ n - k < 4 →
      0 < 1 / 2 / ((n - k : ℕ) : ℝ) ∧ 1 / 2 / ((n - k : ℕ) : ℝ) ≤ 1 := by
    intro k hk
    have h4 := hbig k hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by linarith)]; linarith
  have h0 : ∀ k, 0 ≤ weakA1 n k := by
    intro k
    unfold weakA1
    split_ifs with h
    · exact le_rfl
    · linarith [(hc k h).2]
  have h12 : ∀ k, weakA1 n k ≤ weakA2 n k := by
    intro k
    unfold weakA1 weakA2
    split_ifs with h
    · exact zero_le_one
    · exact le_rfl
  have h2 : ∀ k, weakA2 n k ≤ 1 := by
    intro k
    unfold weakA2
    split_ifs with h
    · exact le_rfl
    · linarith [(hc k h).1]
  have hr : ∀ k : Fin n, (1 - weakA2 n k) * ((n - k - 1 : ℕ) : ℝ) < 1 := by
    intro k
    unfold weakA2
    split_ifs with h
    · simp
    · have h4 := hbig k h
      rw [sub_sub_cancel, div_mul_eq_mul_div, div_lt_one (by linarith)]
      have h3 : ((n - (k : ℕ) - 1 : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      nlinarith
  refine (log_L_le_frame hn hI (weakA1 n) (weakA2 n) h0 h12 h2 mid
    (fun k M σ u R _ ↦ nbrGuess_pos M σ u R) hr).trans ?_
  set G : ℕ → ℝ := fun d ↦ n * (Real.log d - 1) + 143 * ((n : ℝ) / d) + 9 * Real.log n
    + 45 + (if (d : ℝ) ≤ 4 then (n : ℝ) else 0) with hG
  have hrow : ∀ k : Fin n,
      (∫ x in (0 : ℝ)..(weakA1 n k), (n * Phi (1 - x) (n - k) + errT C (1 - x) (n - k)))
        + midCost mid (weakA1 n) (weakA2 n) k
        + Real.log 2 * (n * (1 - weakA2 n k) * ((1 - weakA2 n k) * ((n - k - 1 : ℕ) : ℝ))
            / (1 - (1 - weakA2 n k) * ((n - k - 1 : ℕ) : ℝ)))
      ≤ G (n - k) := by
    intro k
    have hd1 : 1 ≤ n - (k : ℕ) := by have := k.2; omega
    have hdpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hd1
    have hx1 : 0 ≤ 143 * ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by positivity
    have hx2 : 0 ≤ 9 * Real.log n := mul_nonneg (by norm_num) hlogn
    simp only [hG]
    by_cases hs : n - (k : ℕ) < 4
    · have e1 : weakA1 n k = 0 := by unfold weakA1; rw [if_pos hs]
      have e2 : weakA2 n k = 1 := by unfold weakA2; rw [if_pos hs]
      rw [midCost_nbrGuess hn mid (weakA1 n) (weakA2 n) k rfl e1 e2, e1, e2]
      simp only [integral_same, sub_self, mul_zero, zero_mul, zero_div, zero_add, add_zero]
      have hle : (((n - k : ℕ) : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hs.le
      rw [if_pos hle]
      linarith
    · have e1 : weakA1 n k = 1 - 1 / 2 / ((n - k : ℕ) : ℝ) := by unfold weakA1; rw [if_neg hs]
      have e2 : weakA2 n k = 1 - 1 / 2 / ((n - k : ℕ) : ℝ) := by unfold weakA2; rw [if_neg hs]
      rw [midCost_eq_zero mid _ _ k (e1.trans e2.symm), e1, e2, sub_sub_cancel, add_zero]
      have h := weakRow_le' (n := n) (d := n - k) hC (not_lt.1 hs) (Nat.sub_le _ _)
      have hCe : 90 * C / ((n - k : ℕ) : ℝ) = 90 * ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by
        rw [hCdef]; ring
      rw [hCe] at h
      have hx3 : 0 ≤ (if (((n - k : ℕ) : ℕ) : ℝ) ≤ 4 then (n : ℝ) else 0) := by
        split_ifs
        · exact hn0.le
        · exact le_rfl
      linarith
  refine (sum_le_sum fun k _ ↦ hrow k).trans ?_
  rw [sum_rows G]
  have e : ∀ j : ℕ, G (j + 1)
      = n * Real.log ((j : ℝ) + 1) + (-(n : ℝ) + 9 * Real.log n + 45)
        + 143 * n * (1 / ((j + 1 : ℕ) : ℝ))
        + (if ((j + 1 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) then (n : ℝ) else 0) := by
    intro j
    simp only [hG]
    push_cast
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_log_succ]
  have s1 := sum_inv_succ_le n
  have s1' := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 143 * (n : ℝ) by positivity)
  have s3 := sum_range_indicator_le (c := ((4 : ℕ) : ℝ)) (A := (n : ℝ)) (by positivity) hn0.le n
  have hf := mul_le_mul_of_nonneg_left (log_factorial_le n hn) hn0.le
  have e3 : (n : ℝ) * ((n : ℝ) * Real.log n - n + 1 / 2 * Real.log n + 1)
      = (n : ℝ) ^ 2 * Real.log n - (n : ℝ) ^ 2 + 1 / 2 * (n * Real.log n) + n := by ring
  rw [e3] at hf
  have s3' := s3.trans (le_of_eq (by norm_num : ((4 : ℕ) : ℝ) * (n : ℝ) = 4 * n))
  have e4 : 143 * (n : ℝ) * (1 + Real.log n) = 143 * n + 143 * (n * Real.log n) := by ring
  rw [e4] at s1'
  have e5 : (n : ℝ) ^ 2 * (Real.log n - 2) = (n : ℝ) ^ 2 * Real.log n - 2 * (n : ℝ) ^ 2 := by ring
  have e6 : (n : ℝ) * -(n : ℝ) = -(n : ℝ) ^ 2 := by ring
  rw [e5, e6]
  have s3'' : (∑ x ∈ range n, if ((x + 1 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) then (n : ℝ) else 0) ≤ 4 * n := by
    convert s3'
  generalize (∑ x ∈ range n, if ((x + 1 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) then (n : ℝ) else 0) = S3
    at s3'' ⊢
  generalize (∑ i ∈ range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ)) = S1 at s1' ⊢
  generalize Real.log (n.factorial : ℝ) = F at hf ⊢
  generalize Real.log (n : ℝ) = l at hf s1' hlogn ⊢
  nlinarith [hf, s1', s3'', mul_nonneg hn0.le hlogn]

/-- **The unconditional upper bound with error `O(n ln n)`.** -/
theorem upper_bound_nlogn_unconditional (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Erdos725.L n n : ℝ)
      ≤ (n : ℝ) ^ 2 * (Real.log n - 2) + 153 * (n : ℝ) * Real.log n + 193 * n := by
  have h := log_L_le_uncond (n := n) hn
  linarith

/-- **Two-sided bound**: `ln L_n = n²(ln n - 2) + Θ(n ln n)`, with no hypothesis. -/
theorem log_L_two_sided (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (Real.log n - 2) + 3 / 2 * (n : ℝ) * Real.log n - n
        ≤ Real.log (Erdos725.L n n : ℝ) ∧
      Real.log (Erdos725.L n n : ℝ)
        ≤ (n : ℝ) ^ 2 * (Real.log n - 2) + 153 * (n : ℝ) * Real.log n + 193 * n :=
  ⟨lower_bound n hn, upper_bound_nlogn_unconditional n hn⟩

end LatinAsymptotics
