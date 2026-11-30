import LatinAsymptotics.Upper.Final
import LatinAsymptotics.Intercalates

/-!
# An upper bound with error `O(n ln n)`, conditional only on the intercalate bound

`ln L_n ≤ n²(ln n - 2) + K n (1 + ln n)` with a constant `K` depending only on the constant of
`IntercalateBound`. No tree argument is used: every row with `d = n - k ≥ 4` is guessed by the
row rule for `s ≥ 1/(2d)` and by a uniformly random matching afterwards. The constant is not
optimized (it is `103 + 20 C`, where `C` is the constant of `IntercalateBound`); the constants
`3.53`, `2.76`, `2.32` of the paper are not formalized.
-/

open Finset intervalIntegral Filter

namespace LatinAsymptotics

open RowConst

variable {n : ℕ}

/-- A crude bound for the row rule on `ds ≤ 4`. -/
theorem RowConst.rowBound_small_le {N C s : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {d : ℕ} (hd : 4 ≤ d) (hds : (d : ℝ) * s ≤ 4) :
    N * Phi s d + errT C s d ≤ 12 * N + 10 * d + 20 * C + 5 := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hm : ((d : ℝ) - 1) * s ≤ 4 := by nlinarith
  have hm0 : 0 ≤ ((d : ℝ) - 1) * s := mul_nonneg (by linarith) hs0
  -- β ≤ (d-1)s
  have hβ : beta s d ≤ 4 := by
    unfold beta
    obtain ⟨k, hk⟩ : ∃ k, d - 1 = k + 1 := ⟨d - 2, by omega⟩
    have h1 : binE s (d - 1) (fun j ↦ Real.log (1 + (j : ℝ)))
        ≤ binE s (d - 1) (fun j ↦ (j : ℝ) * 1) := by
      refine binE_mono hs0 hs1 _ fun j ↦ ?_
      have : Real.log (1 + (j : ℝ)) ≤ (1 + (j : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith
    have h2 : binE s (d - 1) (fun j ↦ (j : ℝ) * 1) = ((d : ℝ) - 1) * s := by
      rw [hk, binE_mul_self s k (fun _ ↦ 1), binE_one, mul_one]
      have : ((k + 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [← hk, hd1]
      push_cast at this
      rw [this]
    linarith
  have he1 : e1 s d ≤ 1 := binE_le_const hs0 hs1 _ _ fun j ↦ by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have he2 : e2 s d ≤ 1 := binE_le_const hs0 hs1 _ _ fun j ↦ by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have he1' : 0 ≤ e1 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have he2' : 0 ≤ e2 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ by positivity
  have hcpos := cE_pos hs0 hs1 (show 1 ≤ d by omega)
  have hc5 : cE s d ≤ 5 := by
    unfold cE
    have : e1 s d ^ 2 ≤ 1 := by nlinarith
    have : e2 s d ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hlog : Real.log (cE s d) ≤ 4 := by
    have := Real.log_le_sub_one_of_pos hcpos
    linarith
  have hΦ : Phi s d ≤ 12 := by unfold Phi; linarith
  have hinv : 1 / cE s d ≤ 5 := by
    have h := one_le_mul_cE hs0 (show 2 ≤ d by omega)
    rw [div_le_iff₀ hcpos]
    nlinarith
  have hk0 := kappa0_le hs0 hs1 d
  have hk := kappa_le hs0 hs1 d
  have hk0' : 0 ≤ kappa0 s d := kappa0_nonneg hs0 hs1 d
  have hk' : 0 ≤ kappa s d := kappa_nonneg hs0 hs1 d
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hA : s * kappa0 s d * ((d : ℝ) ^ 2 + 4 * C * d) ≤ d + 4 * C := by
    have h1 : s * ((d : ℝ) ^ 2 + 4 * C * d) ≤ 4 * d + 16 * C := by nlinarith
    have h2 : 0 ≤ s * ((d : ℝ) ^ 2 + 4 * C * d) := by positivity
    calc s * kappa0 s d * ((d : ℝ) ^ 2 + 4 * C * d)
        = kappa0 s d * (s * ((d : ℝ) ^ 2 + 4 * C * d)) := by ring
      _ ≤ 1 / 4 * (s * ((d : ℝ) ^ 2 + 4 * C * d)) := mul_le_mul_of_nonneg_right hk0 h2
      _ ≤ d + 4 * C := by linarith
  have hB : s ^ 2 * kappa s d * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) ≤ d + 1 := by
    have hds0 : 0 ≤ (d : ℝ) * s := mul_nonneg hd0 hs0
    have h1 : s ^ 2 * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) ≤ 16 * d + 16 := by
      have e : s ^ 2 * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) = ((d : ℝ) * s) ^ 2 * (d + 1) := by ring
      rw [e]
      have : ((d : ℝ) * s) ^ 2 ≤ 16 := by nlinarith
      nlinarith
    have h2 : 0 ≤ s ^ 2 * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) := by positivity
    calc s ^ 2 * kappa s d * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2)
        = kappa s d * (s ^ 2 * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2)) := by ring
      _ ≤ 1 / 36 * (s ^ 2 * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hk h2
      _ ≤ d + 1 := by linarith
  have hA0 : 0 ≤ s * kappa0 s d * ((d : ℝ) ^ 2 + 4 * C * d) := by positivity
  have hB0 : 0 ≤ s ^ 2 * kappa s d * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) := by positivity
  have herr : errT C s d ≤ 10 * d + 20 * C + 5 := by
    unfold errT
    set T := s * kappa0 s d * ((d : ℝ) ^ 2 + 4 * C * d)
      + s ^ 2 * kappa s d * ((d : ℝ) ^ 3 + (d : ℝ) ^ 2) with hT
    have hT0 : 0 ≤ T := by linarith
    have hT1 : T ≤ 2 * d + 4 * C + 1 := by linarith
    have h1 : 1 / cE s d * (1 - s) ≤ 5 := by
      have : 0 ≤ 1 / cE s d := by positivity
      nlinarith
    have h1' : 0 ≤ 1 / cE s d * (1 - s) := mul_nonneg (by positivity) (by linarith)
    calc 1 / cE s d * (1 - s) * T ≤ 5 * T := mul_le_mul_of_nonneg_right h1 hT0
      _ ≤ 10 * d + 20 * C + 5 := by linarith
  have := mul_le_mul_of_nonneg_left hΦ hN
  linarith

/-- A row with `d ≥ 4`: the row rule for `s ≥ 1/(2d)` and the cycles for `s < 1/(2d)`. -/
theorem weakRow_le {n d : ℕ} {C : ℝ} (hC : 0 ≤ C) (hd : 4 ≤ d) (hdn : d ≤ n) :
    (∫ x in (0 : ℝ)..(1 - 1 / 2 / (d : ℝ)), ((n : ℝ) * Phi (1 - x) d + errT C (1 - x) d))
      + Real.log 2 * (n * (1 / 2 / (d : ℝ)) * (1 / 2 / (d : ℝ) * ((d - 1 : ℕ) : ℝ))
        / (1 - 1 / 2 / (d : ℝ) * ((d - 1 : ℕ) : ℝ)))
      ≤ n * (Real.log d - 1) + 53 * ((n : ℝ) / d) + (9 + 3 * C) * Real.log n + (20 * C + 45) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdn' : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hd0 hdn'
  have hnd : 0 ≤ (n : ℝ) / d := by positivity
  set f : ℝ → ℝ := fun s ↦ (n : ℝ) * Phi s d + errT C s d with hf
  have hint := integral_comp_sub_left f (a := 0) (b := 1 - 1 / 2 / (d : ℝ)) 1
  simp only [sub_sub_cancel, sub_zero] at hint
  have hfc : ContinuousOn f (Set.Icc 0 1) := rowBound_continuousOn (n : ℝ) C (by omega : 1 ≤ d)
  have hc0 : (0 : ℝ) < 1 / 2 / (d : ℝ) := by positivity
  have hc4 : 1 / 2 / (d : ℝ) ≤ 4 / d := by
    rw [div_div, div_le_div_iff₀ (by positivity) hd0]; nlinarith
  have h41 : 4 / (d : ℝ) ≤ 1 := (div_le_one hd0).2 hd'
  have hfi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable f MeasureTheory.volume a b := by
    intro a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hfc.mono (Set.Icc_subset_Icc ha hb)).integrableOn_compact isCompact_Icc
  have hsplit := integral_add_adjacent_intervals (hfi _ _ hc0.le hc4 h41)
    (hfi _ _ (hc0.le.trans hc4) h41 le_rfl)
  have h1 : ∫ s in (1 / 2 / (d : ℝ))..(4 / (d : ℝ)), f s
      ≤ (4 / (d : ℝ)) * (12 * n + 10 * d + 20 * C + 5) := by
    have h := integral_mono_on hc4 (hfi _ _ hc0.le hc4 h41)
      (intervalIntegrable_const (c := 12 * (n : ℝ) + 10 * d + 20 * C + 5)
        (μ := MeasureTheory.volume)) (fun s hs ↦ ?_)
    · rw [integral_const, smul_eq_mul] at h
      refine h.trans ?_
      have hB : 0 ≤ 12 * (n : ℝ) + 10 * d + 20 * C + 5 := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hB
    · have hs0 : 0 ≤ s := hc0.le.trans hs.1
      have hds : (d : ℝ) * s ≤ 4 := by
        have := mul_le_mul_of_nonneg_left hs.2 hd0.le
        rwa [mul_div_cancel₀ _ hd0.ne'] at this
      exact rowBound_small_le hn0.le hC hs0 (hs.2.trans h41) hd hds
  have h2 := integral_rowBound_le (N := n) (C := C) (Λ := 4) hn0.le hC hd le_rfl hd'
  have h2' : Real.log ((d : ℝ) / 4) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by linarith)
  have h2'' := mul_le_mul_of_nonneg_left h2' (show 0 ≤ 9 + 3 * C by linarith)
  have hl4 : 0 ≤ 4 * Real.log 4 - 4 := by
    have : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have e1 : (n : ℝ) * (Real.log d - 1 - (4 * Real.log 4 - 4) / d + 16 / (d * 4))
      = n * (Real.log d - 1) - (n : ℝ) / d * (4 * Real.log 4 - 4) + 4 * ((n : ℝ) / d) := by
    field_simp
    ring
  have e2 : (4 / (d : ℝ)) * (12 * n + 10 * d + 20 * C + 5)
      = 48 * ((n : ℝ) / d) + 40 + (20 * C + 5) * (4 / d) := by
    field_simp
    ring
  have h3 : (20 * C + 5) * (4 / (d : ℝ)) ≤ 20 * C + 5 :=
    mul_le_of_le_one_right (by positivity) h41
  have h4 : 0 ≤ (n : ℝ) / d * (4 * Real.log 4 - 4) := mul_nonneg hnd hl4
  -- the cycles
  set r : ℝ := 1 / 2 / (d : ℝ) * ((d - 1 : ℕ) : ℝ) with hr
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, hd1, div_mul_eq_mul_div, div_le_iff₀ hd0]; nlinarith
  have hfrac : r / (1 - r) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h5 : Real.log 2 * ((n : ℝ) * (1 / 2 / (d : ℝ)) * r / (1 - r)) ≤ (n : ℝ) / d := by
    have e : (n : ℝ) * (1 / 2 / (d : ℝ)) * r / (1 - r) = (n : ℝ) / d * (1 / 2) * (r / (1 - r)) := by
      ring
    rw [e]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have ha : (n : ℝ) / d * (1 / 2) * (r / (1 - r)) ≤ (n : ℝ) / d := by
      have : (n : ℝ) / d * (1 / 2) * (r / (1 - r)) ≤ (n : ℝ) / d * (1 / 2) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      linarith
    have hb : 0 ≤ (n : ℝ) / d * (1 / 2) * (r / (1 - r)) :=
      mul_nonneg (by positivity) (div_nonneg hr0 (by linarith))
    nlinarith
  rw [hint, ← hsplit]
  rw [e1] at h2
  rw [e2] at h1
  linarith

/-- The time until which the row rule is used. -/
noncomputable def weakA1 (n k : ℕ) : ℝ :=
  if n - k < 4 then 0 else 1 - 1 / 2 / ((n - k : ℕ) : ℝ)

/-- The time from which the uniform matching is used. -/
noncomputable def weakA2 (n k : ℕ) : ℝ :=
  if n - k < 4 then 1 else 1 - 1 / 2 / ((n - k : ℕ) : ℝ)

theorem midCost_eq_zero (mid : ∀ k, Rect k n → Guess (Fin n) (Fin n)) (a1 a2 : ℕ → ℝ) (k : Fin n)
    (h : a1 k = a2 k) : midCost mid a1 a2 k = 0 := by
  unfold midCost
  simp [h]

/-- **Upper bound with error `O(n ln n)`**, given a bound on the number of intercalates. -/
theorem log_L_le_weak (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C)
    (hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n) :
    Real.log (Erdos725.L n n)
      ≤ (n : ℝ) ^ 2 * (Real.log n - 2) + (63 + 3 * C) * (n * Real.log n) + (103 + 20 * C) * n := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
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
  set G : ℕ → ℝ := fun d ↦ n * (Real.log d - 1) + 53 * ((n : ℝ) / d) + (9 + 3 * C) * Real.log n
    + (20 * C + 45) + (if (d : ℝ) ≤ 4 then (n : ℝ) else 0) with hG
  have hrow : ∀ k : Fin n,
      (∫ x in (0 : ℝ)..(weakA1 n k), (n * Phi (1 - x) (n - k) + errT C (1 - x) (n - k)))
        + midCost mid (weakA1 n) (weakA2 n) k
        + Real.log 2 * (n * (1 - weakA2 n k) * ((1 - weakA2 n k) * ((n - k - 1 : ℕ) : ℝ))
            / (1 - (1 - weakA2 n k) * ((n - k - 1 : ℕ) : ℝ)))
      ≤ G (n - k) := by
    intro k
    have hd1 : 1 ≤ n - (k : ℕ) := by have := k.2; omega
    have hdpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hd1
    have hx1 : 0 ≤ 53 * ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by positivity
    have hx2 : 0 ≤ (9 + 3 * C) * Real.log n := mul_nonneg (by linarith) hlogn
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
      have h := weakRow_le (n := n) (d := n - k) hC (not_lt.1 hs) (Nat.sub_le _ _)
      have hx3 : 0 ≤ (if (((n - k : ℕ) : ℕ) : ℝ) ≤ 4 then (n : ℝ) else 0) := by
        split_ifs
        · exact hn0.le
        · exact le_rfl
      linarith
  refine (sum_le_sum fun k _ ↦ hrow k).trans ?_
  rw [sum_rows G]
  have e : ∀ j : ℕ, G (j + 1)
      = n * Real.log ((j : ℝ) + 1) + (-(n : ℝ) + (9 + 3 * C) * Real.log n + (20 * C + 45))
        + 53 * n * (1 / ((j + 1 : ℕ) : ℝ))
        + (if ((j + 1 : ℕ) : ℝ) ≤ ((4 : ℕ) : ℝ) then (n : ℝ) else 0) := by
    intro j
    simp only [hG]
    push_cast
    ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_log_succ]
  have s1 := sum_inv_succ_le n
  have s1' := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 53 * (n : ℝ) by positivity)
  have s3 := sum_range_indicator_le (c := ((4 : ℕ) : ℝ)) (A := (n : ℝ)) (by positivity) hn0.le n
  have hf := mul_le_mul_of_nonneg_left (log_factorial_le n hn) hn0.le
  have e3 : (n : ℝ) * ((n : ℝ) * Real.log n - n + 1 / 2 * Real.log n + 1)
      = (n : ℝ) ^ 2 * Real.log n - (n : ℝ) ^ 2 + 1 / 2 * (n * Real.log n) + n := by ring
  rw [e3] at hf
  have hCn : 0 ≤ C * n := by positivity
  have s3' := s3.trans (le_of_eq (by norm_num : ((4 : ℕ) : ℝ) * (n : ℝ) = 4 * n))
  have e4 : 53 * (n : ℝ) * (1 + Real.log n) = 53 * n + 53 * (n * Real.log n) := by ring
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
  have hCl : 0 ≤ C * ((n : ℝ) * l) := mul_nonneg hC (mul_nonneg hn0.le hlogn)
  nlinarith [hf, s1', s3'', mul_nonneg hn0.le hlogn]

/-- **The upper bound with error `O(n ln n)`, conditional only on the theorem of Kwan, Sah and
Sawhney.** -/
theorem upper_bound_nlogn (hKSS : IntercalateBound) :
    ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n →
      Real.log (Erdos725.L n n : ℝ)
        ≤ (n : ℝ) ^ 2 * (Real.log n - 2) + K * (n * (1 + Real.log n)) := by
  obtain ⟨C₀, hC₀⟩ := hKSS
  set C : ℝ := max C₀ 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨103 + 20 * C, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n := by
    have h := hC₀ n
    rw [finsum_eq_sum_of_fintype] at h
    refine h.trans ?_
    have : C₀ ≤ C := le_max_left _ _
    have h2 : 0 ≤ (n : ℝ) ^ 2 * (Erdos725.L n n : ℝ) := by positivity
    nlinarith
  refine (log_L_le_weak hn hC hI).trans ?_
  have hnL : 0 ≤ (n : ℝ) * Real.log n :=
    mul_nonneg hn0.le (Real.log_nonneg (by exact_mod_cast hn))
  nlinarith [mul_nonneg hC hnL]

end LatinAsymptotics
