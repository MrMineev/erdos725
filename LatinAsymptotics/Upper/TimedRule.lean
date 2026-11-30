import LatinAsymptotics.Upper.OrderGibbs

/-!
# Rules that depend on the time of the point

The rule of the paper for a column `u` may depend on its time `t_u ∈ [0, 1]`. Here the time axis is
cut at `0 = a 0 ≤ a 1 ≤ … ≤ a r = 1` and a different `Guess` is used on each piece. The cost is
`Σ_u Σ_i ∫_{a i}^{a (i+1)} E_x[-ln ρ_i] dx`, where under `E_x` each other point is revealed
independently with probability `x`.
-/

open Finset intervalIntegral

namespace LatinAsymptotics

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]

theorem exists_timed_rule (r : ℕ) (a : ℕ → ℝ) (ha : Monotone a) (ha0 : a 0 = 0) (har : a r = 1)
    (g : ℕ → Guess C S) (T : Finset (C → S))
    (hpos : ∀ i < r, ∀ σ ∈ T, ∀ u R, u ∉ R → 0 < (g i).ρ u R σ (σ u)) :
    ∃ Q : (C → S) → ℝ, (∀ σ, 0 ≤ Q σ) ∧ ∑ σ, Q σ ≤ 1 ∧ ∀ σ ∈ T, 0 < Q σ ∧
      -Real.log (Q σ) = ∑ u, ∑ i ∈ range r, ∫ x in (a i)..(a (i + 1)),
        ∑ R ∈ (univ.erase u).powerset,
          x ^ R.card * (1 - x) ^ (Fintype.card C - 1 - R.card)
            * -Real.log ((g i).ρ u R σ (σ u)) := by
  classical
  set m := Fintype.card C - 1 with hm
  -- weights
  set W : ℕ → ℕ → ℝ := fun i k ↦ ∫ x in (a i)..(a (i + 1)), x ^ k * (1 - x) ^ (m - k) with hW
  have ha01 : ∀ i ≤ r, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦
    ⟨ha0 ▸ ha (Nat.zero_le i), har ▸ ha hi⟩
  have hW0 : ∀ i < r, ∀ k, 0 ≤ W i k := by
    intro i hi k
    refine integral_nonneg (ha (Nat.le_succ i)) fun x hx ↦ ?_
    have h0 : 0 ≤ x := (ha01 i hi.le).1.trans hx.1
    have h1 : x ≤ 1 := hx.2.trans (ha01 (i + 1) hi).2
    exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  have hWsum : ∀ k, ∑ i ∈ range r, W i k
      = (k.factorial * (m - k).factorial : ℝ) / (k + (m - k) + 1).factorial := by
    intro k
    have h := sum_integral_adjacent_intervals (a := a) (n := r)
      (f := fun x : ℝ ↦ x ^ k * (1 - x) ^ (m - k)) (μ := MeasureTheory.volume)
      (fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [ha0, har] at h
    rw [← integral_pow_mul_one_sub_pow]
    exact h
  have hWpos : ∀ k, 0 < ∑ i ∈ range r, W i k := fun k ↦ by rw [hWsum]; positivity
  set p : ℕ → ℕ → ℝ := fun i k ↦ W i k / ∑ j ∈ range r, W j k with hp
  have hp0 : ∀ i < r, ∀ k, 0 ≤ p i k := fun i hi k ↦ div_nonneg (hW0 i hi k) (hWpos k).le
  have hpsum : ∀ k, ∑ i ∈ range r, p i k = 1 := fun k ↦ by
    rw [hp, ← sum_div, div_self (hWpos k).ne']
  -- the combined guess
  let gt : Guess C S :=
    { ρ := fun u R σ w ↦ ∏ i ∈ range r, (g i).ρ u R σ w ^ p i R.card
      nonneg := fun u R σ w ↦ prod_nonneg fun i _ ↦ Real.rpow_nonneg ((g i).nonneg _ _ _ _) _
      sum_le := fun u R σ ↦ by
        calc ∑ w, ∏ i ∈ range r, (g i).ρ u R σ w ^ p i R.card
            ≤ ∑ w, ∑ i ∈ range r, p i R.card * (g i).ρ u R σ w :=
              sum_le_sum fun w _ ↦ Real.geom_mean_le_arith_mean_weighted _ _ _
                (fun i hi ↦ hp0 i (mem_range.1 hi) _) (hpsum _)
                (fun i _ ↦ (g i).nonneg _ _ _ _)
          _ = ∑ i ∈ range r, p i R.card * ∑ w, (g i).ρ u R σ w := by
              rw [sum_comm]; simp [mul_sum]
          _ ≤ ∑ i ∈ range r, p i R.card * 1 :=
              sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ((g i).sum_le _ _ _)
                (hp0 i (mem_range.1 hi) _)
          _ = 1 := by simp [hpsum]
      congr := fun u R σ σ' h ↦ by
        funext w
        refine prod_congr rfl fun i _ ↦ ?_
        rw [(g i).congr u R σ σ' h] }
  have hgtpos : ∀ σ ∈ T, ∀ u R, u ∉ R → 0 < gt.ρ u R σ (σ u) := fun σ hσ u R hu ↦
    prod_pos fun i hi ↦ Real.rpow_pos_of_pos (hpos i (mem_range.1 hi) σ hσ u R hu) _
  obtain ⟨Q, hQ0, hQ1, hQ⟩ := exists_order_rule gt T hgtpos
  refine ⟨Q, hQ0, hQ1, fun σ hσ ↦ ⟨(hQ σ hσ).1, ?_⟩⟩
  rw [(hQ σ hσ).2]
  refine sum_congr rfl fun u _ ↦ ?_
  -- the cost of the combined guess
  have hlog : ∀ R ∈ (univ.erase u).powerset, -Real.log (gt.ρ u R σ (σ u))
      = ∑ i ∈ range r, p i R.card * -Real.log ((g i).ρ u R σ (σ u)) := by
    intro R hR
    have huR : u ∉ R := fun h ↦ (mem_erase.1 (mem_powerset.1 hR h)).1 rfl
    show -Real.log (∏ i ∈ range r, (g i).ρ u R σ (σ u) ^ p i R.card) = _
    rw [Real.log_prod (fun i hi ↦
      (Real.rpow_pos_of_pos (hpos i (mem_range.1 hi) σ hσ u R huR) _).ne'), ← sum_neg_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [Real.log_rpow (hpos i (mem_range.1 hi) σ hσ u R huR)]
    ring
  have hcardle : ∀ R ∈ (univ.erase u).powerset, R.card ≤ m := by
    intro R hR
    have := card_le_card (mem_powerset.1 hR)
    rwa [card_erase_of_mem (mem_univ u), card_univ] at this
  calc ∫ s in (0 : ℝ)..1, ∑ R ∈ (univ.erase u).powerset,
          (1 - s) ^ R.card * s ^ (m - R.card) * -Real.log (gt.ρ u R σ (σ u))
      = ∑ R ∈ (univ.erase u).powerset,
          (∑ j ∈ range r, W j R.card) * -Real.log (gt.ρ u R σ (σ u)) := by
        rw [integral_finsetSum (fun R _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
        refine sum_congr rfl fun R hR ↦ ?_
        rw [integral_mul_const, hWsum]
        have e : ∀ s : ℝ, (1 - s) ^ R.card * s ^ (m - R.card)
            = s ^ (m - R.card) * (1 - s) ^ R.card := fun s ↦ mul_comm _ _
        simp only [e]
        rw [integral_pow_mul_one_sub_pow]
        have : m - R.card + R.card + 1 = R.card + (m - R.card) + 1 := by ring
        rw [this]
        ring
    _ = ∑ R ∈ (univ.erase u).powerset, ∑ i ∈ range r,
          W i R.card * -Real.log ((g i).ρ u R σ (σ u)) := by
        refine sum_congr rfl fun R hR ↦ ?_
        rw [hlog R hR, mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [hp]
        field_simp [(hWpos R.card).ne']
    _ = ∑ i ∈ range r, ∫ x in (a i)..(a (i + 1)), ∑ R ∈ (univ.erase u).powerset,
          x ^ R.card * (1 - x) ^ (m - R.card) * -Real.log ((g i).ρ u R σ (σ u)) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum (fun R _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
        refine sum_congr rfl fun R _ ↦ ?_
        rw [integral_mul_const]

end LatinAsymptotics
