import Erdos725Proof.AssemblyUniform
import Erdos725Proof.AssemblyComplete

/-!
# The final deduction: Erdős Problem 725 from the three inputs

This file formalises Sections 10 and 11 of the paper.

* `log_square_sub_log_rect`: for `2 d ≤ n`, from flatness and the count of `d`-regular graphs,
  `ln L(n,n) - ln X(n)` and `ln L(n-d,n) - ln Φ(n-d,n)` differ by a small amount. Read with
  `d = ⌈n^{0.55}⌉` this is Theorem `thm:squares`, and read with `d = j = n - k` it is
  Theorem `thm:near`.
* `mainTheorem_of_uniform`: Theorem `thm:main`,
  `sup_{k < n} |ln L(k,n) - ln Φ(k,n)| → 0`, from the uniform forms of the inputs.
* `squares_of_uniform`: Theorem `thm:squares`, without the rate.
* `statement_of_uniform`, `statement_of_inputs`: `Erdos725Target.Statement` from the uniform
  forms, and from the paper forms, of the inputs.

No subsequence argument is needed for an arbitrary function `k(n)`, because every estimate is
uniform in `k`.
-/

open Finset Filter Topology Asymptotics

namespace Erdos725Proof

open Erdos725Target

/- ### Elementary inequalities -/

theorem abs_log_sub_log_le {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 ≤ δ)
    (h1 : x ≤ (1 + δ) * y) (h2 : y ≤ (1 + δ) * x) : |Real.log x - Real.log y| ≤ δ := by
  have hδ1 : (0 : ℝ) < 1 + δ := by linarith
  have hl : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos hδ1
    linarith
  have h1' := Real.log_le_log hx h1
  have h2' := Real.log_le_log hy h2
  rw [Real.log_mul hδ1.ne' hy.ne'] at h1'
  rw [Real.log_mul hδ1.ne' hx.ne'] at h2'
  rw [abs_le]
  constructor <;> linarith

theorem abs_log_sub_log_of_rel {N F η : ℝ} (hF : 0 < F) (hη : 0 ≤ η) (hη' : η ≤ 1 / 2)
    (h : |N - F| ≤ η * F) : 0 < N ∧ |Real.log N - Real.log F| ≤ 2 * η := by
  rw [abs_le] at h
  have h0 : η * F ≤ 1 / 2 * F := mul_le_mul_of_nonneg_right hη' hF.le
  have hN : 0 < N := by linarith
  refine ⟨hN, abs_log_sub_log_le hN hF (by linarith) ?_ ?_⟩
  · have := mul_nonneg hη hF.le
    linarith
  · have a : (1 + 2 * η) * ((1 - η) * F) ≤ (1 + 2 * η) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have b : 0 ≤ η * (1 - 2 * η) * F := mul_nonneg (mul_nonneg hη (by linarith)) hF.le
    linarith

/-- If `g` varies by at most the factor `1 + δ` over `s`, then `∑ f g` and
`(∑ f)(∑ g)/|s|` agree up to the factor `1 + δ`. -/
theorem sum_mul_card_two_sided {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {δ : ℝ}
    (hf : ∀ B ∈ s, 0 ≤ f B) (h : ∀ B ∈ s, ∀ B' ∈ s, g B' ≤ (1 + δ) * g B) :
    (∑ B ∈ s, f B * g B) * s.card ≤ (1 + δ) * ((∑ B ∈ s, f B) * ∑ B ∈ s, g B) ∧
    (∑ B ∈ s, f B) * ∑ B ∈ s, g B ≤ (1 + δ) * ((∑ B ∈ s, f B * g B) * s.card) := by
  have hA : ∀ B ∈ s, g B * s.card ≤ (1 + δ) * ∑ B' ∈ s, g B' := by
    intro B hB
    calc g B * s.card = ∑ _B' ∈ s, g B := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ B' ∈ s, (1 + δ) * g B' := sum_le_sum fun B' hB' ↦ h B' hB' B hB
      _ = _ := by rw [mul_sum]
  have hB : ∀ B ∈ s, ∑ B' ∈ s, g B' ≤ (1 + δ) * (g B * s.card) := by
    intro B hB
    calc ∑ B' ∈ s, g B' ≤ ∑ _B' ∈ s, (1 + δ) * g B := sum_le_sum fun B' hB' ↦ h B hB B' hB'
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  constructor
  · rw [sum_mul]
    calc ∑ B ∈ s, f B * g B * s.card
        ≤ ∑ B ∈ s, (1 + δ) * (f B * ∑ B' ∈ s, g B') := sum_le_sum fun B hB' ↦ by
          have := mul_le_mul_of_nonneg_left (hA B hB') (hf B hB')
          linarith
      _ = _ := by rw [← mul_sum, ← sum_mul]
  · rw [sum_mul]
    calc ∑ B ∈ s, f B * ∑ B' ∈ s, g B'
        ≤ ∑ B ∈ s, (1 + δ) * (f B * g B * s.card) := sum_le_sum fun B hB' ↦ by
          have := mul_le_mul_of_nonneg_left (hB B hB') (hf B hB')
          linarith
      _ = _ := by rw [← mul_sum, ← sum_mul]

/- ### Flatness and the duality identities -/

/-- **Corollary `cor:flat`** (second display): if `f(B'ᶜ) ≤ (1 + δ) f(Bᶜ)` for all `d`-regular
`B`, `B'`, then `L(n,n) N_d` and `L(d,n) L(n-d,n)` agree up to the factor `1 + δ`. -/
theorem flat_two_sided {n d : ℕ} {δ : ℝ} (hd : d ≤ n)
    (h : ∀ B ∈ regGraphs n d, ∀ B' ∈ regGraphs n d,
      (decompCount (n - d) B'ᶜ : ℝ) ≤ (1 + δ) * decompCount (n - d) Bᶜ) :
    (Erdos725.L n n : ℝ) * (regGraphs n d).card
        ≤ (1 + δ) * ((Erdos725.L d n : ℝ) * Erdos725.L (n - d) n) ∧
    (Erdos725.L d n : ℝ) * Erdos725.L (n - d) n
        ≤ (1 + δ) * ((Erdos725.L n n : ℝ) * (regGraphs n d).card) := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + d := ⟨n - d, by omega⟩
  rw [Nat.add_sub_cancel] at h ⊢
  have e1 : (Erdos725.L d (a + d) : ℝ) = ∑ B ∈ regGraphs (a + d) d, (decompCount d B : ℝ) := by
    rw [L_eq_sum_decompCount]; push_cast; rfl
  have e2 : (Erdos725.L a (a + d) : ℝ)
      = ∑ B ∈ regGraphs (a + d) d, (decompCount a Bᶜ : ℝ) := by
    have h2 := L_eq_sum_decompCount_compl (d := d) (n := a + d) (by omega)
    rw [Nat.add_sub_cancel] at h2
    rw [h2]; push_cast; rfl
  have e3 : (Erdos725.L (a + d) (a + d) : ℝ)
      = ∑ B ∈ regGraphs (a + d) d, (decompCount d B : ℝ) * (decompCount a Bᶜ : ℝ) := by
    rw [L_square_eq_sum]; push_cast; rfl
  rw [e1, e2, e3]
  exact sum_mul_card_two_sided _ _ _ (fun B _ ↦ Nat.cast_nonneg _) h

/-- **The common step of Theorems `thm:squares` and `thm:near`.** Let `2 d ≤ n`, `n ≥ 3`. If
`f(B'ᶜ) ≤ (1 + δ) f(Bᶜ)` for all `d`-regular `B`, `B'` and `|N_d - regForm n d| ≤ η regForm n d`
with `η ≤ 1/2`, then
`|(ln L(n,n) - ln X(n)) - (ln L(n-d,n) - ln Φ(n-d,n))| ≤ δ + 2 η + denseErr 2 n`.
The proof uses flatness, the closed form for `L(d,n)` (`abs_log_sub_le_denseErr`) and the identity
`eq:alg`. -/
theorem log_square_sub_log_rect {n d : ℕ} {δ η : ℝ} (hd : 2 * d ≤ n) (hn : 3 ≤ n) (hδ : 0 ≤ δ)
    (hflat : ∀ B ∈ regGraphs n d, ∀ B' ∈ regGraphs n d,
      (decompCount (n - d) B'ᶜ : ℝ) ≤ (1 + δ) * decompCount (n - d) Bᶜ)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 2)
    (hN : |((regGraphs n d).card : ℝ) - regForm n d| ≤ η * regForm n d) :
    |(Real.log (Erdos725.L n n : ℝ) - Real.log (squareForm n))
        - (Real.log (Erdos725.L (n - d) n : ℝ) - Real.log (closedForm (n - d) n))|
      ≤ δ + 2 * η + denseErr 2 n := by
  have hdn : d ≤ n := by omega
  have hLn : (0 : ℝ) < Erdos725.L n n := LatinAsymptotics.L_pos_of_le le_rfl
  have hLd : (0 : ℝ) < Erdos725.L d n := LatinAsymptotics.L_pos_of_le hdn
  have hLa : (0 : ℝ) < Erdos725.L (n - d) n := LatinAsymptotics.L_pos_of_le (Nat.sub_le n d)
  obtain ⟨hNpos, hNlog⟩ := abs_log_sub_log_of_rel (regForm_pos hdn) hη hη' hN
  obtain ⟨f1, f2⟩ := flat_two_sided hdn hflat
  have hfl := abs_log_sub_log_le (mul_pos hLn hNpos) (mul_pos hLd hLa) hδ f1 f2
  rw [Real.log_mul hLn.ne' hNpos.ne', Real.log_mul hLd.ne' hLa.ne'] at hfl
  have hdense : |Real.log (Erdos725.L d n : ℝ) - Real.log (closedForm d n)| ≤ denseErr 2 n := by
    refine abs_log_sub_le_denseErr (by omega) ?_ hn
    have : (2 * d : ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have halg := congrArg Real.log (closedForm_mul_closedForm hdn (by omega : 0 < n))
  rw [Real.log_mul (closedForm_pos _ _).ne' (closedForm_pos _ _).ne',
    Real.log_mul (squareForm_pos n).ne' (regForm_pos hdn).ne'] at halg
  rw [abs_le] at hfl hNlog hdense ⊢
  constructor <;> linarith

/- ### The main theorem -/

/-- **Theorem `thm:main`** and **Theorem `thm:squares`** from the uniform forms of the inputs:
there is `ε n → 0` with `|ln L(k,n) - ln Φ(k,n)| ≤ ε n` for all large `n` and all `k < n`, and
`|ln L(n,n) - ln X(n)| ≤ ε n`. No rate for `ε` is claimed. -/
theorem mainTheorem_of_uniform (hF : FlatnessUniform) (hN : RegCountUniform)
    (hC : TheoremCUniform) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
      (∀ k : ℕ, k < n → |Real.log (Erdos725.L k n : ℝ) - Real.log (closedForm k n)| ≤ ε n) ∧
      |Real.log (Erdos725.L n n : ℝ) - Real.log (squareForm n)| ≤ ε n := by
  obtain ⟨εF, hεF, hF⟩ := hF
  obtain ⟨εN, hεN, hN⟩ := hN
  obtain ⟨εC, hεC, hC⟩ := hC
  refine ⟨fun n ↦ 2 * |εF n| + 4 * |εN n| + 2 * denseErr 2 n + |εC n|, ?_, ?_⟩
  · have h := (((hεF.abs.const_mul 2).add (hεN.abs.const_mul 4)).add
      ((tendsto_denseErr 2).const_mul 2)).add hεC.abs
    simpa using h
  · have hNsmall : ∀ᶠ n in atTop, |εN n| ≤ 1 / 2 := by
      have h := hεN.abs
      rw [abs_zero] at h
      exact h.eventually_le_const (by norm_num)
    filter_upwards [hF, hN, hC, hNsmall, eventually_two_mul_ceil_le, eventually_ge_atTop 3]
      with n hF hN hC hs hceil hn3
    obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ := ⟨_, rfl⟩
    rw [← hD] at hF hN hceil
    have hn1 : 1 ≤ n := by omega
    have hD1 : 1 ≤ D := hD ▸ one_le_ceil_rpow hn1
    have hDge : (n : ℝ) ^ (11 / 20 : ℝ) ≤ D := hD ▸ Nat.le_ceil _
    have hden : 0 ≤ denseErr 2 n := by
      have h1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      have h2 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      unfold denseErr
      positivity
    have hcore : ∀ d : ℕ, 1 ≤ d → d ≤ D →
        |(Real.log (Erdos725.L n n : ℝ) - Real.log (squareForm n))
          - (Real.log (Erdos725.L (n - d) n : ℝ) - Real.log (closedForm (n - d) n))|
        ≤ |εF n| + 2 * |εN n| + denseErr 2 n := fun d h1 h2 ↦
      log_square_sub_log_rect (by omega) hn3 (abs_nonneg _)
        (fun B hB B' hB' ↦ (hF d h1 h2 B hB B' hB').trans
          (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (εF n)]) (Nat.cast_nonneg _)))
        (abs_nonneg _) hs
        ((hN d h1 h2).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (regForm_pos (by omega)).le))
    -- Theorem `thm:squares`
    have hsq : |Real.log (Erdos725.L n n : ℝ) - Real.log (squareForm n)|
        ≤ |εF n| + 2 * |εN n| + denseErr 2 n + |εC n| := by
      have h1 := hcore D hD1 le_rfl
      have h2 := hC (n - D) (by omega) (by
        rw [Nat.cast_sub (by omega)]
        linarith)
      have h3 := le_abs_self (εC n)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    have hF0 := abs_nonneg (εF n)
    have hN0 := abs_nonneg (εN n)
    have hC0 := abs_nonneg (εC n)
    refine ⟨fun k hk ↦ ?_, hsq.trans (by linarith)⟩
    by_cases hj : n - k ≤ D
    · -- Theorem `thm:near`
      have h1 := hcore (n - k) (by omega) hj
      rw [Nat.sub_sub_self hk.le] at h1
      rw [abs_le] at h1 hsq ⊢
      constructor <;> linarith
    · push Not at hj
      have hj' : (D : ℝ) + k ≤ n := by exact_mod_cast (show D + k ≤ n by omega)
      by_cases h2k : n ≤ 2 * k
      · exact (hC k h2k (by linarith)).trans (by linarith [le_abs_self (εC n)])
      · refine (abs_log_sub_le_denseErr hk ?_ hn3).trans (by linarith)
        have : (2 * k : ℝ) ≤ n := by exact_mod_cast (show 2 * k ≤ n by omega)
        linarith

/-- **Erdős Problem 725 from the uniform forms of the three inputs.** The case `k(n) = n` uses
`L(n,n) = L(n-1,n)`. -/
theorem statement_of_uniform (hF : FlatnessUniform) (hN : RegCountUniform)
    (hC : TheoremCUniform) : Statement := by
  obtain ⟨ε, hε, h⟩ := mainTheorem_of_uniform hF hN hC
  intro k hk
  apply isEquivalent_of_tendsto_one
  let k' : ℕ → ℕ := fun n ↦ if k n < n then k n else n - 1
  have hk' : ∀ n, 1 ≤ n → k' n < n := by
    intro n hn
    simp only [k']
    split_ifs <;> omega
  have hexp : Tendsto (fun n ↦ Real.exp (Real.log (Erdos725.L (k' n) n : ℝ)
      - Real.log (closedForm (k' n) n))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    refine (Real.continuous_exp.tendsto 0).comp ?_
    refine squeeze_zero_norm' ?_ hε
    filter_upwards [h, eventually_ge_atTop 1] with n hn h1
    exact hn.1 (k' n) (hk' n h1)
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n h1
  have hL : Erdos725.L (k n) n = Erdos725.L (k' n) n := by
    simp only [k']
    split_ifs with h
    · rfl
    · have : k n = n := by have := hk n; omega
      rw [this, L_self_eq_L_pred]
  have ha : answer (k n) n = closedForm (k' n) n := by
    simp only [answer, k']
    split_ifs <;> rfl
  have hpos : (0 : ℝ) < Erdos725.L (k' n) n := LatinAsymptotics.L_pos_of_le (hk' n h1).le
  simp only [Pi.div_apply]
  rw [hL, ha, Real.exp_sub, Real.exp_log hpos, Real.exp_log (closedForm_pos _ _)]

/-- **Theorem `thm:squares`** (without the rate `O(n^{-0.05})`) from the uniform forms of the
inputs: `L(n,n) ~ e^{5/6 - n/2} (n!)^{3n} / (n²)!`. -/
theorem squares_of_uniform (hF : FlatnessUniform) (hN : RegCountUniform)
    (hC : TheoremCUniform) :
    (fun n ↦ (Erdos725.L n n : ℝ)) ~[atTop] squareForm := by
  obtain ⟨ε, hε, h⟩ := mainTheorem_of_uniform hF hN hC
  apply isEquivalent_of_tendsto_one
  have hexp : Tendsto (fun n ↦ Real.exp (Real.log (Erdos725.L n n : ℝ)
      - Real.log (squareForm n))) atTop (𝓝 1) := by
    rw [← Real.exp_zero]
    refine (Real.continuous_exp.tendsto 0).comp ?_
    refine squeeze_zero_norm' ?_ hε
    filter_upwards [h] with n hn
    exact hn.2
  refine hexp.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < Erdos725.L n n := LatinAsymptotics.L_pos_of_le le_rfl
  simp only [Pi.div_apply]
  rw [Real.exp_sub, Real.exp_log hpos, Real.exp_log (squareForm_pos n)]

/-- **Erdős Problem 725 from the paper forms of the inputs:** Corollary `cor:flat`, the two
Liebenau–Wormald inputs `in:lw` and `in:lwsparse`, and Theorem `thm:C`. -/
theorem statement_of_inputs (hF : Flatness) (hD : RegCountDense) (hS : RegCountSparse)
    (hC : TheoremC) : Statement :=
  statement_of_uniform (flatnessUniform_of_flatness hF) (regCountUniform_of_inputs hD hS)
    (theoremCUniform_of_theoremC hC)

end Erdos725Proof
