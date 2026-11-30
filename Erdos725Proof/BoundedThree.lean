import Erdos725Proof.BoundedRec

/-!
# Bounded switch ratios (Section 4, Theorem 4.5)

**Theorem 4.5**: for `n ≥ 10^20` and every `h` with `h ≥ n - n^(3/5)/4`, `Λ_h ≤ 3`
(`switchBound_three`, `Lam_le_three`), i.e. every switch ratio `f(G')/f(G)` of `h`-regular graphs
lies in `[1/3, 3]` (`switch_ratio_three`).

The proof iterates Theorem 4.4 (`switchBound_rec`) from the first bound of Theorem 3.7
(`switchBound_first`), as in the paper, with `s = n^(1/5)`, `D₀ = s³/3` and `Λ⁰ = 0.7 s³ = 2.1 D₀`.
The count of the steps is simpler than in the paper: for `3 ≤ Λ' ≤ Λ⁰` and `h̄ ≤ D₀` one double step
gives `Λ_h ≤ Λ' (1 - 7/s²)` (`three_step`), hence `Λ_h ≤ max(3, Λ⁰ (1 - 7/s²)^j)` whenever
`h̄ + 2j ≤ D₀` (`three_aux`), and `Λ⁰ (1 - 7/s²)^j ≤ 3` for `j = ⌊s³/24⌋`.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

/-- One double step of the iteration: for `n = s⁵`, `s ≥ 10⁴`, `h̄ = n - h ≤ s³/3` and
`3 ≤ Λ' ≤ 0.7 s³`, the hypotheses of Theorem 4.4 hold and its bound is at most `Λ' (1 - 7/s²)`. -/
theorem three_step {h : ℕ} {s Λ' : ℝ} (hs : 10000 ≤ s) (hn : (n : ℝ) = s ^ 5) (h0 : h ≤ n)
    (h1 : (n : ℝ) - h ≤ s ^ 3 / 3) (h3 : 3 ≤ Λ') (hΛ : Λ' ≤ 7 / 10 * s ^ 3) :
    0 < (n : ℝ) - 3 * ((n : ℝ) - h) - 5 ∧ 0 < 1 - 2 * psi n h + (Λ' - 1) / Kh n h Λ' ∧
      recBound n h Λ' ≤ Λ' * (1 - 7 / s ^ 2) := by
  have hs0 : 0 < s := by linarith
  have s2 : (10 ^ 8 : ℝ) ≤ s ^ 2 := by nlinarith
  have s3 : (10 ^ 12 : ℝ) ≤ s ^ 3 := by
    calc (10 ^ 12 : ℝ) = 10000 * 10 ^ 8 := by norm_num
      _ ≤ s * s ^ 2 := mul_le_mul hs s2 (by norm_num) hs0.le
      _ = s ^ 3 := by ring
  have s5 : 10 ^ 8 * s ^ 3 ≤ s ^ 5 := by
    calc 10 ^ 8 * s ^ 3 ≤ s ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_right s2 (by positivity)
      _ = s ^ 5 := by ring
  obtain ⟨e, he_def⟩ : ∃ e : ℝ, e = 1 / s ^ 2 := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; positivity
  have hes2 : e * s ^ 2 = 1 := by rw [he_def]; field_simp
  have hes3 : e * s ^ 3 = s := by rw [he_def]; field_simp
  have hes5 : e * s ^ 5 = s ^ 3 := by rw [he_def]; field_simp
  have he8 : e ≤ 1 / 10 ^ 8 := by
    have := mul_le_mul_of_nonneg_left s2 he.le
    rw [hes2] at this
    rw [le_div_iff₀ (by norm_num)]
    exact this
  have h7 : 7 / s ^ 2 = 7 * e := by rw [he_def]; ring
  have hD0 : (0 : ℝ) ≤ (n : ℝ) - h := by
    have : (h : ℝ) ≤ n := by exact_mod_cast h0
    linarith
  have hA : 99 / 100 * s ^ 5 ≤ (n : ℝ) - 3 * ((n : ℝ) - h) - 5 := by rw [hn] at h1 ⊢; linarith
  have hB : 99 / 100 * s ^ 5 ≤ (h : ℝ) - 1 := by rw [hn] at h1; linarith
  have hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - h) - 5 := by linarith
  have hB0 : 0 < (h : ℝ) - 1 := by linarith
  have tA := mul_le_mul_of_nonneg_left hA he.le
  have tB := mul_le_mul_of_nonneg_left hB he.le
  have hΛ0 : 0 ≤ Λ' := by linarith
  have hψ : psi n h ≤ 27 / 40 * e := by
    unfold psi
    rw [div_le_iff₀ hB0]
    nlinarith
  have hθ : ((n : ℝ) - h + 1) / ((n : ℝ) - 3 * ((n : ℝ) - h) - 5) ≤ 17 / 50 * e := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hκ0 := kappa_nonneg h0 hΛ0 hpos
  have hκ : kappa n h Λ' ≤ 119 / 500 * s := by
    unfold kappa
    rw [mul_div_assoc]
    calc Λ' * (((n : ℝ) - h + 1) / ((n : ℝ) - 3 * ((n : ℝ) - h) - 5))
        ≤ (7 / 10 * s ^ 3) * (17 / 50 * e) :=
          mul_le_mul hΛ hθ (div_nonneg (by linarith) hpos.le) (by positivity)
      _ = 119 / 500 * (e * s ^ 3) := by ring
      _ = 119 / 500 * s := by rw [hes3]
  have hsq : (1 + kappa n h Λ') ^ 2 ≤ 567 / 10000 * s ^ 2 := by
    calc (1 + kappa n h Λ') ^ 2 ≤ (2381 / 10000 * s) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
      _ ≤ 567 / 10000 * s ^ 2 := by nlinarith [sq_nonneg s]
  have hG : 44 / 5 * e ≤ (Λ' - 1) / Kh n h Λ' := by
    unfold Kh
    rw [le_div_iff₀ (mul_pos (by linarith) (pow_pos (by linarith) 2))]
    have q : e * (1 + kappa n h Λ') ^ 2 ≤ 567 / 10000 := by
      calc e * (1 + kappa n h Λ') ^ 2 ≤ e * (567 / 10000 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hsq he.le
        _ = 567 / 10000 * (e * s ^ 2) := by ring
        _ = 567 / 10000 := by rw [hes2]; ring
    have := mul_le_mul_of_nonneg_left q (show (0 : ℝ) ≤ 44 / 5 * (1 + Λ') by linarith)
    nlinarith
  have hden : 1 + 149 / 20 * e ≤ 1 - 2 * psi n h + (Λ' - 1) / Kh n h Λ' := by linarith
  have hr : ((h : ℝ) + 1) / ((h : ℝ) - 1) ≤ 1 + 1 / 100 * e := by
    rw [div_le_iff₀ hB0]
    nlinarith
  have hd0 : (0 : ℝ) < 1 + 149 / 20 * e := by linarith
  refine ⟨hpos, by linarith, ?_⟩
  unfold recBound
  calc ((h : ℝ) + 1) / ((h : ℝ) - 1) * (Λ' / (1 - 2 * psi n h + (Λ' - 1) / Kh n h Λ'))
      ≤ (1 + 1 / 100 * e) * (Λ' / (1 + 149 / 20 * e)) :=
        mul_le_mul hr (div_le_div_of_nonneg_left hΛ0 hd0 hden)
          (div_nonneg hΛ0 (by linarith)) (by linarith)
    _ = Λ' * ((1 + 1 / 100 * e) / (1 + 149 / 20 * e)) := by ring
    _ ≤ Λ' * (1 - 7 / s ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hΛ0
        rw [div_le_iff₀ hd0, h7]
        nlinarith [mul_le_mul_of_nonneg_left he8 he.le]

/-- The iteration: for `n = s⁵`, `s ≥ 10⁴` and `h̄ + 2j ≤ s³/3`,
`Λ_h ≤ max(3, 0.7 s³ (1 - 7/s²)^j)`. -/
theorem three_aux {s : ℝ} (hs : 10000 ≤ s) (hn : (n : ℝ) = s ^ 5) :
    ∀ (j h : ℕ), 2 ≤ h → h ≤ n → (n : ℝ) - h + 2 * j ≤ s ^ 3 / 3 →
      SwitchBound n h (max 3 (7 / 10 * s ^ 3 * (1 - 7 / s ^ 2) ^ j)) := by
  have hs0 : 0 < s := by linarith
  have s2 : (10 ^ 8 : ℝ) ≤ s ^ 2 := by nlinarith
  have s3 : (10 ^ 12 : ℝ) ≤ s ^ 3 := by
    calc (10 ^ 12 : ℝ) = 10000 * 10 ^ 8 := by norm_num
      _ ≤ s * s ^ 2 := mul_le_mul hs s2 (by norm_num) hs0.le
      _ = s ^ 3 := by ring
  have s5 : 10 ^ 8 * s ^ 3 ≤ s ^ 5 := by
    calc 10 ^ 8 * s ^ 3 ≤ s ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_right s2 (by positivity)
      _ = s ^ 5 := by ring
  have hρ0 : 0 ≤ 1 - 7 / s ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hρ1 : 1 - 7 / s ^ 2 ≤ 1 := by
    have : 0 ≤ 7 / s ^ 2 := by positivity
    linarith
  intro j
  induction j with
  | zero =>
    intro h h2 hle hD
    refine (switchBound_first h2 hle).mono (le_max_of_le_right ?_)
    have hsqrt : Real.sqrt n ≤ s ^ 3 / 100 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [hn]
      have : s ^ 5 * 10000 ≤ s ^ 5 * s := mul_le_mul_of_nonneg_left hs (by positivity)
      nlinarith
    simp only [Nat.cast_zero, mul_zero, add_zero] at hD
    rw [pow_zero, mul_one]
    linarith
  | succ j ih =>
    intro h h2 hle hD
    push_cast at hD
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h4 : 4 ≤ h := by
      have : (4 : ℝ) ≤ h := by rw [hn] at hD; linarith
      exact_mod_cast this
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    have hk := ih k (by omega) (by omega) (by push_cast at hD ⊢; linarith)
    set Λ' := max 3 (7 / 10 * s ^ 3 * (1 - 7 / s ^ 2) ^ j) with hΛ'
    have hΛ3 : 3 ≤ Λ' := le_max_left _ _
    have hΛle : Λ' ≤ 7 / 10 * s ^ 3 := by
      refine max_le (by linarith) ?_
      have := pow_le_one₀ (n := j) hρ0 hρ1
      exact mul_le_of_le_one_right (by positivity) this
    obtain ⟨hpos, hden, hb⟩ := three_step hs hn hle (by linarith) hΛ3 hΛle
    refine (switchBound_rec hle hk hpos hden).mono (hb.trans ?_)
    rcases max_choice 3 (7 / 10 * s ^ 3 * (1 - 7 / s ^ 2) ^ j) with hm | hm
    · rw [hΛ', hm]
      exact le_max_of_le_left (by linarith)
    · rw [hΛ', hm]
      exact le_max_of_le_right (le_of_eq (by ring))

/-- Theorem 4.5 for `h ≤ n` (the only case with `h`-regular graphs). -/
theorem switchBound_three_of_le (hn : 10 ^ 20 ≤ n) {h : ℕ} (hle : h ≤ n)
    (hh : (n : ℝ) - (n : ℝ) ^ (3 / 5 : ℝ) / 4 ≤ h) : SwitchBound n h 3 := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = (n : ℝ) ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs5 : (n : ℝ) = s ^ 5 := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hs3 : (n : ℝ) ^ (3 / 5 : ℝ) = s ^ 3 := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hs0 : 0 ≤ s := by rw [hs_def]; positivity
  have hs : 10000 ≤ s := by
    by_contra hlt
    have h1 := pow_lt_pow_left₀ (not_le.mp hlt) hs0 (show 5 ≠ 0 by norm_num)
    have h2 : ((10 ^ 20 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    rw [← hs5] at h1
    norm_num at h1 h2
    linarith
  have hspos : 0 < s := by linarith
  have s2 : (10 ^ 8 : ℝ) ≤ s ^ 2 := by nlinarith
  have s3 : (10 ^ 12 : ℝ) ≤ s ^ 3 := by
    calc (10 ^ 12 : ℝ) = 10000 * 10 ^ 8 := by norm_num
      _ ≤ s * s ^ 2 := mul_le_mul hs s2 (by norm_num) hspos.le
      _ = s ^ 3 := by ring
  have s5 : 10 ^ 8 * s ^ 3 ≤ s ^ 5 := by
    calc 10 ^ 8 * s ^ 3 ≤ s ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_right s2 (by positivity)
      _ = s ^ 5 := by ring
  rw [hs3] at hh
  have h2 : 2 ≤ h := by
    have : (2 : ℝ) ≤ h := by rw [hs5] at hh; linarith
    exact_mod_cast this
  set J := ⌊s ^ 3 / 24⌋₊ with hJ
  have hJ1 : (J : ℝ) ≤ s ^ 3 / 24 := Nat.floor_le (by positivity)
  have hJ2 : s ^ 3 / 24 < J + 1 := Nat.lt_floor_add_one _
  have hmain := three_aux hs hs5 J h h2 hle (by linarith)
  refine hmain.mono (max_le le_rfl ?_)
  -- `0.7 s³ (1 - 7/s²)^J ≤ 3`
  have hρ0 : 0 ≤ 1 - 7 / s ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hpow : (1 - 7 / s ^ 2) ^ J ≤ Real.exp (-(7 / 25 * s)) := by
    calc (1 - 7 / s ^ 2) ^ J ≤ Real.exp (-(7 / s ^ 2)) ^ J :=
          pow_le_pow_left₀ hρ0 (Real.one_sub_le_exp_neg _) J
      _ = Real.exp (J * -(7 / s ^ 2)) := (Real.exp_nat_mul _ J).symm
      _ ≤ Real.exp (-(7 / 25 * s)) := by
          rw [Real.exp_le_exp]
          have hJ3 : s ^ 3 / 25 ≤ J := by linarith
          have h7 : (0 : ℝ) ≤ 7 / s ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_right hJ3 h7
          have e1 : s ^ 3 / 25 * (7 / s ^ 2) = 7 / 25 * s := by field_simp
          rw [e1] at this
          linarith
  have hexp : (7 / 125 * s) ^ 5 ≤ Real.exp (7 / 25 * s) := by
    calc (7 / 125 * s) ^ 5 ≤ Real.exp (7 / 125 * s) ^ 5 :=
          pow_le_pow_left₀ (by positivity)
            ((by linarith : 7 / 125 * s ≤ 7 / 125 * s + 1).trans (Real.add_one_le_exp _)) 5
      _ = Real.exp ((5 : ℕ) * (7 / 125 * s)) := (Real.exp_nat_mul _ 5).symm
      _ = Real.exp (7 / 25 * s) := by congr 1; push_cast; ring
  have hfin : 7 / 10 * s ^ 3 ≤ 3 * Real.exp (7 / 25 * s) := by
    have : (7 / 125 * s) ^ 5 = 16807 / 30517578125 * s ^ 5 := by ring
    rw [this] at hexp
    linarith
  calc 7 / 10 * s ^ 3 * (1 - 7 / s ^ 2) ^ J
      ≤ 7 / 10 * s ^ 3 * Real.exp (-(7 / 25 * s)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 7 / 10 * s ^ 3 / Real.exp (7 / 25 * s) := by rw [Real.exp_neg]; rfl
    _ ≤ 3 := by rw [div_le_iff₀ (Real.exp_pos _)]; exact hfin

/-- **Theorem 4.5** (bounded ratios). For `n ≥ 10^20` and every `h ≥ n - n^(3/5)/4`, `Λ_h ≤ 3`,
in the form `SwitchBound n h 3`: for every `h`-regular graph `G` and every switch `G'` of `G`,
`f(G') ≤ 3 f(G)`, where `f = decompCount h`. -/
theorem switchBound_three (hn : 10 ^ 20 ≤ n) {h : ℕ}
    (hh : (n : ℝ) - (n : ℝ) ^ (3 / 5 : ℝ) / 4 ≤ h) : SwitchBound n h 3 := by
  by_cases hle : h ≤ n
  · exact switchBound_three_of_le hn hle hh
  · exact ⟨by norm_num, fun G hG a b x y hs ↦ absurd (hs.lt_of_isRegular hG).le hle⟩

/-- **Theorem 4.5** (bounded ratios), for `Λ_h = Lam n h`: `Λ_h ≤ 3` for `n ≥ 10^20` and
`h ≥ n - n^(3/5)/4`. -/
theorem Lam_le_three (hn : 10 ^ 20 ≤ n) {h : ℕ}
    (hh : (n : ℝ) - (n : ℝ) ^ (3 / 5 : ℝ) / 4 ≤ h) : Lam n h ≤ 3 :=
  Lam_le_iff.mpr (switchBound_three hn hh)

/-- **Theorem 4.5** (bounded ratios), explicitly: for `n ≥ 10^20` and `h ≥ n - n^(3/5)/4`,
every switch ratio lies in `[1/3, 3]`: `f(G') ≤ 3 f(G)` and `f(G) ≤ 3 f(G')` for every switch `G'`
of a graph `G`, where `f = decompCount h`. -/
theorem switch_ratio_three (hn : 10 ^ 20 ≤ n) {h : ℕ}
    (hh : (n : ℝ) - (n : ℝ) ^ (3 / 5 : ℝ) / 4 ≤ h) {G : Graph n} {a b x y : Fin n}
    (hs : Switchable G a b x y) :
    (decompCount h (switch G a b x y) : ℝ) ≤ 3 * decompCount h G ∧
      (decompCount h G : ℝ) ≤ 3 * decompCount h (switch G a b x y) :=
  (switchBound_three hn hh).le_both hs

end Erdos725Proof
