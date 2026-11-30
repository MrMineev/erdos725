import LatinAsymptotics.Switching.LogSum

/-!
# Second-order summation of the logarithms of the level ratios (pure real analysis)
-/

open Finset

namespace LatinAsymptotics.Switching

set_option maxHeartbeats 1600000 in
/-- First-order facts on the level ratios, with `x J = lam * r J - 1`. -/
theorem ratio_first_order {n : ℕ} (hn : 3 ≤ n) {d m lam E : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hdm : d + m = n) (hlam : lam = n / d) (hE : 1 ≤ E) {r t : ℕ → ℝ}
    (h0 : r 0 = d / n)
    (hrec : ∀ J, 1 ≤ J → J ≤ n - 1 → r J = d / n + J * t (J - 1) / (n * r (J - 1)))
    (ht0 : ∀ K, K ≤ n - 2 → 0 ≤ t K)
    (ht1 : ∀ K, K ≤ n - 2 → t K ≤ E / ((n : ℝ) - 1))
    (ht2 : ∀ K, 1 ≤ K → K ≤ n - 2 →
      |t K - m * d / (n * ((n : ℝ) - 1) ^ 2)| ≤ 3 * lam * E ^ 2 / ((n : ℝ) - 1) ^ 2)
    (J : ℕ) (hJn : J ≤ n - 1) :
    0 ≤ lam * r J - 1 ∧ lam * r J - 1 ≤ lam ^ 2 * E / n ∧
      |lam * r J - 1 - J * (m / (d * ((n : ℝ) - 1) ^ 2))|
        ≤ 4 * lam ^ 4 * E ^ 2 / ((n : ℝ) - 1) ^ 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set s : ℝ := (n : ℝ) - 1 with hs
  have hs2 : 2 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hdn : d ≤ n := by linarith
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hd]; linarith
  have hlam0 : 0 < lam := by linarith
  have hlamd : lam * d = n := by rw [hlam]; field_simp
  have hE0 : 0 < E := by linarith
  have hdn0 : 0 < d / n := div_pos hd hn0
  have hlamdn : lam * (d / n) = 1 := by rw [hlam]; field_simp
  -- A: the ratios are at least `d / n`
  have A : ∀ J, J ≤ n - 1 → d / n ≤ r J := by
    intro J
    induction J with
    | zero => intro _; rw [h0]
    | succ J ih =>
      intro hJ
      have hr := ih (by omega)
      rw [hrec (J + 1) (by omega) hJ, Nat.add_sub_cancel]
      have : 0 ≤ ((J + 1 : ℕ) : ℝ) * t J / (n * r J) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ht0 J (by omega)))
          (mul_nonneg hn0.le (hdn0.le.trans hr))
      linarith
  -- B: `lam * r J - 1` is small
  have B : ∀ J, J ≤ n - 1 → 0 ≤ lam * r J - 1 ∧ lam * r J - 1 ≤ lam ^ 2 * E / n := by
    intro J hJ
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (A J hJ) hlam0.le
      linarith
    · rcases Nat.eq_zero_or_pos J with rfl | hJ1
      · rw [h0, hlamdn, sub_self]; positivity
      · have hr := A (J - 1) (by omega)
        have hr0 : 0 < r (J - 1) := hdn0.trans_le hr
        rw [hrec J hJ1 hJ, mul_add, hlamdn, add_sub_cancel_left]
        have hJs : (J : ℝ) ≤ s := by
          have : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
          push_cast at this; rw [hs]; linarith
        have h1 : (J : ℝ) * t (J - 1) ≤ s * (E / s) :=
          mul_le_mul hJs (ht1 _ (by omega)) (ht0 _ (by omega)) hs0.le
        have h1' : s * (E / s) = E := by field_simp
        have h2 : (J : ℝ) * t (J - 1) / (n * r (J - 1)) ≤ E / d := by
          rw [div_le_div_iff₀ (mul_pos hn0 hr0) hd]
          have : d ≤ n * r (J - 1) := by
            have := mul_le_mul_of_nonneg_left hr hn0.le
            rwa [mul_div_cancel₀ _ hn0.ne'] at this
          calc (J : ℝ) * t (J - 1) * d ≤ E * d := by
                exact mul_le_mul_of_nonneg_right (by linarith) hd.le
            _ ≤ E * (n * r (J - 1)) := mul_le_mul_of_nonneg_left this hE0.le
        calc lam * ((J : ℝ) * t (J - 1) / (n * r (J - 1))) ≤ lam * (E / d) :=
              mul_le_mul_of_nonneg_left h2 hlam0.le
          _ = lam ^ 2 * E / n := by rw [hlam]; field_simp
  obtain ⟨bx0, bx1⟩ := B J hJn
  refine ⟨bx0, bx1, ?_⟩
  rcases Nat.eq_zero_or_pos J with rfl | hJ1
  · rw [h0, hlamdn]; simp only [Nat.cast_zero, zero_mul, sub_self, abs_zero]; positivity
  obtain ⟨by0, by1⟩ := B (J - 1) (by omega)
  have hr := A (J - 1) (by omega)
  have hr0 : 0 < r (J - 1) := hdn0.trans_le hr
  set x' : ℝ := lam * r (J - 1) - 1 with hx'
  set tt : ℝ := t (J - 1) with htt
  set rho : ℝ := m * d / (n * s ^ 2) with hrho
  have htt0 : 0 ≤ tt := ht0 _ (by omega)
  have hrr : r (J - 1) = (1 + x') / lam := by rw [hx']; field_simp; ring
  have hx1 : 0 < 1 + x' := by linarith
  have ident : lam * r J - 1 - J * (m / (d * s ^ 2))
      = J / d * lam * ((tt - rho) - tt * x' / (1 + x')) := by
    rw [hrec J hJ1 hJn, mul_add, hlamdn, add_sub_cancel_left, ← htt, hrr, hrho, hlam]
    field_simp
    ring
  have hfrac : tt * x' / (1 + x') ≤ tt * x' := by
    rw [div_le_iff₀ hx1]
    nlinarith [mul_nonneg (mul_nonneg htt0 by0) by0]
  have hfrac0 : 0 ≤ tt * x' / (1 + x') := div_nonneg (mul_nonneg htt0 by0) hx1.le
  have habs : |(tt - rho) - tt * x' / (1 + x')| ≤ |tt - rho| + tt * x' := by
    calc _ ≤ |tt - rho| + |tt * x' / (1 + x')| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg hfrac0]; linarith
  have hJd : 0 ≤ (J : ℝ) / d * lam := by positivity
  have hxy : |lam * r J - 1 - J * (m / (d * s ^ 2))| ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
    rw [ident, abs_mul, abs_of_nonneg hJd]
    refine (mul_le_mul_of_nonneg_left habs hJd).trans ?_
    have hrho0 : 0 ≤ rho := by rw [hrho]; positivity
    rcases Nat.eq_or_lt_of_le hJ1 with hJe | hJ2
    · -- `J = 1`
      have hJ0 : J - 1 = 0 := by omega
      have hJc : (J : ℝ) = 1 := by rw [← hJe]; simp
      have hx0 : x' = 0 := by rw [hx', hJ0, h0, hlamdn, sub_self]
      have ht : tt ≤ E / s := ht1 _ (by omega)
      have hrhoE : rho ≤ E / s := by
        rw [hrho, div_le_div_iff₀ (by positivity) hs0]
        have : m * d ≤ n * s := by
          have hm' : m = n - d := by linarith
          rw [hs, hm']; nlinarith [sq_nonneg (2 * d - n)]
        calc m * d * s ≤ n * s * s := mul_le_mul_of_nonneg_right this hs0.le
          _ = 1 * (n * s ^ 2) := by ring
          _ ≤ E * (n * s ^ 2) := mul_le_mul_of_nonneg_right hE (by positivity)
      have h1 : |tt - rho| ≤ E / s := by
        rw [abs_le]; constructor <;> linarith
      rw [hx0, mul_zero, add_zero, hJc]
      calc 1 / d * lam * |tt - rho| ≤ 1 / d * lam * (E / s) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = lam ^ 2 * E / (n * s) := by rw [hlam]; field_simp
        _ ≤ lam ^ 2 * E / (s * s) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right (by linarith) hs0.le)
        _ ≤ 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by
            rw [← pow_two]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have : lam ^ 2 ≤ lam ^ 4 := pow_le_pow_right₀ hlam1 (by norm_num)
            have : E ≤ E ^ 2 := by nlinarith
            nlinarith [pow_pos hlam0 4, pow_pos hlam0 2]
    · -- `J ≥ 2`
      have h1 := ht2 (J - 1) (by omega) (by omega)
      rw [← htt] at h1
      have ht : tt ≤ E / s := ht1 _ (by omega)
      have h2 : tt * x' ≤ E / s * (lam ^ 2 * E / s) :=
        mul_le_mul ht (by1.trans
          (div_le_div_of_nonneg_left (by positivity) hs0 (by linarith))) by0
          (by positivity)
      have h3 : |tt - rho| + tt * x' ≤ 4 * lam ^ 2 * E ^ 2 / s ^ 2 := by
        have e : E / s * (lam ^ 2 * E / s) = lam ^ 2 * E ^ 2 / s ^ 2 := by
          field_simp
        have : 3 * lam * E ^ 2 / s ^ 2 ≤ 3 * lam ^ 2 * E ^ 2 / s ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          nlinarith [mul_nonneg (mul_nonneg hlam0.le (sub_nonneg.mpr hlam1)) (pow_pos hE0 2).le]
        rw [e] at h2
        have e2 : 4 * lam ^ 2 * E ^ 2 / s ^ 2
            = 3 * lam ^ 2 * E ^ 2 / s ^ 2 + lam ^ 2 * E ^ 2 / s ^ 2 := by ring
        linarith
      have hJs : (J : ℝ) ≤ s := by
        have : ((J + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : J + 1 ≤ n)
        push_cast at this; rw [hs]; linarith
      have h4 : (J : ℝ) / d * lam ≤ lam ^ 2 := by
        have : (J : ℝ) / d ≤ lam := by
          rw [hlam]; exact div_le_div_of_nonneg_right (by linarith) hd.le
        nlinarith
      calc (J : ℝ) / d * lam * (|tt - rho| + tt * x')
          ≤ lam ^ 2 * (4 * lam ^ 2 * E ^ 2 / s ^ 2) :=
            mul_le_mul h4 h3 (by positivity) (by positivity)
        _ = 4 * lam ^ 4 * E ^ 2 / s ^ 2 := by ring
  exact hxy

end LatinAsymptotics.Switching
