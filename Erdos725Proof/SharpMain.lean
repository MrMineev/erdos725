import Erdos725Proof.BoundedThree
import Erdos725Proof.SwitchPaths
import Erdos725Proof.AssemblyUniform
import Erdos725Proof.SharpRest

/-!
# Sharp switch ratios and flatness (Section 5, Theorem `thm:sharp`, Corollary `cor:flat`)

* `sharp_step`: one step of the second-phase recursion. If `Λ_{h-2} ≤ 1 + ν` with `0 ≤ ν ≤ 2`,
  `400 h̄ ≤ n` and `n ≥ 1000`, then `Λ_h ≤ 1 + (19/25) ν + 3^13 · 2^17 (h̄⁴/n⁴ + h̄²/n³)`.
  This is Proposition `prop:pair` with Lemma `lem:rest` and `1 - 1/K_h ≤ 19/25`.
* `sharp_iter`: the recursion iterated `J` times, starting from `Λ ≤ 3` (Theorem 4.5).
* `sharp_switchBound`, `sharp_switch_ratio`: **Theorem `thm:sharp`**: for `n ≥ 10^20`,
  `d + 25 ln n ≤ n^{3/5}/4` and `h ≥ n - d`, every switch `G → G'` of an `h`-regular graph has
  `|f(G') - f(G)| ≤ ϱ_d f(G)`, `ϱ_d = C₂ ((d + 25 ln n)⁴/n⁴ + (d + 25 ln n)²/n³) + n⁻³`, with
  `C₂ = sharpC2 = (25/6) · 3^13 · 2^17`.
* `sharp_flatness : Flatness` and `sharp_flatnessUniform : FlatnessUniform`:
  **Corollary `cor:flat`**, in the form of the hypotheses of `Erdos725Proof/Assembly*.lean`.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

/-- The error function `E(D) = D⁴/n⁴ + D²/n³` of the rest term. -/
noncomputable def shE (n : ℕ) (D : ℝ) : ℝ := D ^ 4 / (n : ℝ) ^ 4 + D ^ 2 / (n : ℝ) ^ 3

theorem shE_nonneg (n : ℕ) (D : ℝ) : 0 ≤ shE n D := by
  unfold shE; positivity

theorem shE_mono (n : ℕ) {D D' : ℝ} (h0 : 0 ≤ D) (h : D ≤ D') : shE n D ≤ shE n D' := by
  unfold shE; gcongr

/-- **One step of the second-phase recursion** (proof of Theorem `thm:sharp`). If
`Λ_{h-2} ≤ 1 + ν` with `0 ≤ ν ≤ 2`, `h = k + 2`, `400 h̄ ≤ n` and `n ≥ 1000`, then
`Λ_h ≤ 1 + (19/25) ν + 3^13 · 2^17 (h̄⁴/n⁴ + h̄²/n³)`. -/
theorem sharp_step (h1000 : 1000 ≤ n) (h400 : 400 * ((n : ℝ) - (k + 2 : ℕ)) ≤ n) {ν : ℝ}
    (hν0 : 0 ≤ ν) (hν2 : ν ≤ 2) (hΛ : SwitchBound n k (1 + ν)) :
    SwitchBound n (k + 2)
      (1 + 19 / 25 * ν + 3 ^ 13 * 2 ^ 17 * shE n ((n : ℝ) - (k + 2 : ℕ))) := by
  have hE0 := shE_nonneg n ((n : ℝ) - (k + 2 : ℕ))
  refine ⟨by nlinarith, fun G hG a b x y hs ↦ ?_⟩
  have hkn : k + 2 ≤ n := (hs.lt_of_isRegular hG).le
  have hN : (1000 : ℝ) ≤ n := by exact_mod_cast h1000
  have hM0 : (0 : ℝ) ≤ (n : ℝ) - (k + 2 : ℕ) := by
    have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5 := by linarith
  have h8 : 8 * (n - (k + 2)) ≤ n := by
    have : ((8 * (n - (k + 2)) : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_mul, Nat.cast_sub hkn]; push_cast at hM0 h400 ⊢; linarith
    exact_mod_cast this
  have hp := sharp_pairing hG hs hΛ hpos
  have hr := sharp_rest hG hs hΛ h8 (by omega)
  have hκ0 := kappa_nonneg hkn hΛ.nonneg hpos
  have hκ : kappa n (k + 2) (1 + ν) ≤ 1 / 50 := by
    rw [kappa, div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_right (show 1 + ν ≤ 3 by linarith)
      (show (0 : ℝ) ≤ (n : ℝ) - (k + 2 : ℕ) + 1 by linarith)
    linarith
  have hK : Kh n (k + 2) (1 + ν) ≤ 25 / 6 := by
    unfold Kh
    have h1 : (1 + kappa n (k + 2) (1 + ν)) ^ 2 ≤ (51 / 50 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (1 + (1 + ν)) * (1 + kappa n (k + 2) (1 + ν)) ^ 2 ≤ 4 * (51 / 50 : ℝ) ^ 2 :=
          mul_le_mul (by linarith) h1 (sq_nonneg _) (by norm_num)
      _ ≤ 25 / 6 := by norm_num
  have hK1 := one_le_Kh hkn hΛ.nonneg hpos
  have hγ : 1 - 1 / Kh n (k + 2) (1 + ν) ≤ 19 / 25 := by
    have : (6 / 25 : ℝ) ≤ 1 / Kh n (k + 2) (1 + ν) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have h13 : (1 + ν) ^ 13 ≤ (3 : ℝ) ^ 13 := pow_le_pow_left₀ (by linarith) (by linarith) 13
  have hf : (0 : ℝ) ≤ decompCount (k + 2) G := Nat.cast_nonneg _
  have a1 := le_abs_self ((decompCount (k + 2) (switch G a b x y) : ℝ) - decompCount (k + 2) G)
  have a2 : (1 + ν - 1) * (1 - 1 / Kh n (k + 2) (1 + ν)) * decompCount (k + 2) G
      ≤ ν * (19 / 25) * decompCount (k + 2) G := by
    rw [show 1 + ν - 1 = ν by ring]
    gcongr
  have a3 : 2 ^ 17 * (1 + ν) ^ 13 * shE n ((n : ℝ) - (k + 2 : ℕ)) * decompCount (k + 2) G
      ≤ 2 ^ 17 * 3 ^ 13 * shE n ((n : ℝ) - (k + 2 : ℕ)) * decompCount (k + 2) G := by
    gcongr
  rw [shE] at a3 ⊢
  linarith

/-- **The second-phase recursion** (proof of Theorem `thm:sharp`), iterated `J` times from
Theorem 4.5: if `h̄ + 2J ≤ D ≤ n^{3/5}/4` and `400 D ≤ n`, then
`Λ_h ≤ 1 + min(2, 2 (19/25)^J + (25/6) · 3^13 · 2^17 (D⁴/n⁴ + D²/n³))`. -/
theorem sharp_iter (hn : 10 ^ 20 ≤ n) {Dm : ℝ} (hDm : Dm ≤ (n : ℝ) ^ (3 / 5 : ℝ) / 4)
    (h400 : 400 * Dm ≤ n) :
    ∀ (J h : ℕ), (n : ℝ) - h + 2 * J ≤ Dm →
      SwitchBound n h
        (1 + min 2 (2 * (19 / 25) ^ J + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm)) := by
  have hE0 := shE_nonneg n Dm
  have hcE : (0 : ℝ) ≤ 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm :=
    mul_nonneg (by norm_num) hE0
  have hN' : (1000 : ℝ) ≤ n := by
    exact_mod_cast le_trans (show 1000 ≤ 10 ^ 20 by norm_num) hn
  intro J
  induction J with
  | zero =>
    intro h hh
    simp only [Nat.cast_zero, mul_zero, add_zero] at hh
    have h3 := switchBound_three hn (h := h) (by linarith)
    refine h3.mono ?_
    have : (2 : ℝ) ≤ 2 * (19 / 25) ^ 0 + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm := by
      rw [pow_zero]; linarith
    rw [min_eq_left this]; norm_num
  | succ J ih =>
    intro h hh
    push_cast at hh
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h3 := switchBound_three hn (h := h) (by linarith)
    rcases le_total (2 : ℝ) (2 * (19 / 25) ^ (J + 1) + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm)
      with hcase | hcase
    · refine h3.mono ?_
      rw [min_eq_left hcase]; norm_num
    rw [min_eq_right hcase]
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := by
      refine ⟨h - 2, ?_⟩
      have : (2 : ℝ) ≤ h := by linarith
      have : 2 ≤ h := by exact_mod_cast this
      omega
    by_cases hle : k + 2 ≤ n
    swap
    · exact ⟨by linarith [pow_nonneg (show (0 : ℝ) ≤ 19 / 25 by norm_num) (J + 1)],
        fun G hG a b x y hs ↦ absurd (hs.lt_of_isRegular hG).le hle⟩
    have hle' : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
    have ihk := ih k (by push_cast at hh ⊢; linarith)
    have hν0 : (0 : ℝ) ≤ min 2 (2 * (19 / 25) ^ J + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm) :=
      le_min (by norm_num) (add_nonneg (by positivity) hcE)
    have hν2 := min_le_left (2 : ℝ) (2 * (19 / 25) ^ J + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm)
    have hν3 := min_le_right (2 : ℝ) (2 * (19 / 25) ^ J + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm)
    have hM : (n : ℝ) - (k + 2 : ℕ) ≤ Dm := by linarith
    have st := sharp_step (le_trans (by norm_num) hn) (by linarith) hν0 hν2 ihk
    refine st.mono ?_
    have hmono := shE_mono n (show (0 : ℝ) ≤ (n : ℝ) - (k + 2 : ℕ) by linarith) hM
    have key : 19 / 25 * (2 * (19 / 25 : ℝ) ^ J + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm)
        + 3 ^ 13 * 2 ^ 17 * shE n Dm
        = 2 * (19 / 25) ^ (J + 1) + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n Dm := by ring
    linarith

/-- The number of steps: with `J = ⌈12 ln n⌉`, `2 (19/25)^J ≤ n⁻³` and `2J ≤ 25 ln n`. -/
theorem sharp_theta_pow (hn : 10 ^ 20 ≤ n) :
    2 * (19 / 25 : ℝ) ^ ⌈12 * Real.log n⌉₊ ≤ 1 / (n : ℝ) ^ 3 ∧
      2 * (⌈12 * Real.log n⌉₊ : ℝ) ≤ 25 * Real.log n := by
  have hN : ((3 ^ 9 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast le_trans (show 3 ^ 9 ≤ 10 ^ 20 by norm_num) hn
  push_cast at hN
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : 9 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have e9 : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    have e1 := Real.exp_one_lt_d9
    calc Real.exp 9 = Real.exp 1 ^ 9 := e9
      _ ≤ 3 ^ 9 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 9
      _ ≤ n := by linarith
  have hJ1 : 12 * Real.log n ≤ ⌈12 * Real.log n⌉₊ := Nat.le_ceil _
  have hJ2 : (⌈12 * Real.log n⌉₊ : ℝ) < 12 * Real.log n + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨?_, by linarith⟩
  generalize ⌈12 * Real.log n⌉₊ = J at hJ1 hJ2 ⊢
  have hθ : (19 / 25 : ℝ) ≤ Real.exp (-(13 / 50)) := by
    have h1 : (187 / 200 : ℝ) ≤ Real.exp (-(13 / 200)) := by
      have := Real.add_one_le_exp (-(13 / 200) : ℝ); linarith
    have h2 : Real.exp (-(13 / 50)) = Real.exp (-(13 / 200)) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    calc (19 / 25 : ℝ) ≤ (187 / 200) ^ 4 := by norm_num
      _ ≤ Real.exp (-(13 / 200)) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      _ = _ := h2.symm
  have e3 : Real.exp (3 * Real.log n) = (n : ℝ) ^ 3 := by
    rw [show (3 : ℝ) * Real.log n = ((3 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul,
      Real.exp_log hn0]
  have hx : Real.exp (-(3 / 25 * Real.log n)) ≤ 1 / 2 := by
    have h2 : 2 ≤ Real.exp (3 / 25 * Real.log n) := by
      have := Real.add_one_le_exp (3 / 25 * Real.log n); linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  have h1 : (19 / 25 : ℝ) ^ J ≤ Real.exp (-(3 * Real.log n)) * Real.exp (-(3 / 25 * Real.log n)) := by
    calc (19 / 25 : ℝ) ^ J ≤ Real.exp (-(13 / 50)) ^ J := pow_le_pow_left₀ (by norm_num) hθ J
      _ = Real.exp (J * (-(13 / 50))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(3 * Real.log n) + -(3 / 25 * Real.log n)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_add _ _
  have e3' : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, e3, one_div]
  rw [e3'] at h1
  have hp : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left hx hp
  linarith

/-- For `n ≥ 10^20`, `100 n^{3/5} ≤ n`. -/
theorem sharp_hundred_rpow_le (hn : 10 ^ 20 ≤ n) : 100 * (n : ℝ) ^ (3 / 5 : ℝ) ≤ n := by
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
  rw [hs3, hs5]
  nlinarith [mul_nonneg (pow_nonneg hs0 3) (show 0 ≤ s ^ 2 - 100 by nlinarith)]

/-- The constant `C₂` of Theorem `thm:sharp`. -/
noncomputable def sharpC2 : ℝ := 25 / 6 * (3 ^ 13 * 2 ^ 17)

/-- **Theorem `thm:sharp`** (sharp switch ratio), as a bound for `Λ_h`: for `n ≥ 10^20`,
`d + 25 ln n ≤ n^{3/5}/4` and `h ≥ n - d`, `Λ_h ≤ 1 + ϱ_d`, where
`ϱ_d = switchErr C₂ n d = C₂ ((d + 25 ln n)⁴/n⁴ + (d + 25 ln n)²/n³) + n⁻³`. -/
theorem sharp_switchBound (hn : 10 ^ 20 ≤ n) {d : ℕ}
    (hd : (d : ℝ) + 25 * Real.log n ≤ (n : ℝ) ^ (3 / 5 : ℝ) / 4) {h : ℕ} (hh : n ≤ h + d) :
    SwitchBound n h (1 + switchErr sharpC2 n d) := by
  obtain ⟨t1, t2⟩ := sharp_theta_pow hn
  have h100 := sharp_hundred_rpow_le hn
  have hh' : (n : ℝ) ≤ h + d := by exact_mod_cast hh
  have it := sharp_iter hn hd (by linarith) ⌈12 * Real.log n⌉₊ h (by linarith)
  refine it.mono ?_
  have h1 := min_le_right (2 : ℝ) (2 * (19 / 25) ^ ⌈12 * Real.log n⌉₊
    + 25 / 6 * (3 ^ 13 * 2 ^ 17) * shE n ((d : ℝ) + 25 * Real.log n))
  rw [switchErr, sharpC2]
  unfold shE at h1 ⊢
  linarith

/-- **Theorem `thm:sharp`** (sharp switch ratio). For `n ≥ 10^20`, every `d` with
`d + 25 ln n ≤ n^{3/5}/4`, every regular bipartite graph `G` on `n + n` of degree `h ≥ n - d` and
every switch `G → G'`: `|f(G') - f(G)| ≤ ϱ_d f(G)`, i.e. `|f(G')/f(G) - 1| ≤ ϱ_d`, where
`ϱ_d = C₂ ((d + 25 ln n)⁴/n⁴ + (d + 25 ln n)²/n³) + n⁻³` and `C₂ = (25/6) · 3^13 · 2^17`. -/
theorem sharp_switch_ratio (hn : 10 ^ 20 ≤ n) {d : ℕ}
    (hd : (d : ℝ) + 25 * Real.log n ≤ (n : ℝ) ^ (3 / 5 : ℝ) / 4) {h : ℕ} (hh : n ≤ h + d)
    {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    |(decompCount h (switch G a b x y) : ℝ) - decompCount h G|
      ≤ switchErr sharpC2 n d * decompCount h G := by
  have hsb := sharp_switchBound hn hd hh
  obtain ⟨u, l⟩ := hsb.le_both hs
  have hε : 0 ≤ switchErr sharpC2 n d := by linarith [hsb.one_le]
  have hf : (0 : ℝ) ≤ decompCount h G := Nat.cast_nonneg _
  have hf' : (0 : ℝ) ≤ decompCount h (switch G a b x y) := Nat.cast_nonneg _
  generalize switchErr sharpC2 n d = ε at *
  generalize (decompCount h G : ℝ) = f at *
  generalize (decompCount h (switch G a b x y) : ℝ) = f' at *
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  rcases le_total ε 1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left l (show 0 ≤ 1 - ε by linarith)
    nlinarith [mul_nonneg (mul_nonneg hε hε) hf']
  · nlinarith [mul_nonneg (show 0 ≤ ε - 1 by linarith) hf]

/-- **Corollary `cor:flat`** (flatness), the hypothesis `Flatness` of the assembly: for
`n ≥ 10^20`, `d ≥ 1` with `d + 25 ln n ≤ n^{3/5}/4` and all `d`-regular `B`, `B'`,
`f(B'ᶜ) ≤ (1 + ϱ_d)^{nd} f(Bᶜ)`. It follows from Theorem `thm:sharp` and the switch paths of
length at most `nd` between `d`-regular graphs (`le_pow_mul_of_switch_le`). -/
theorem sharp_flatness : Flatness := by
  refine ⟨sharpC2, 10 ^ 20, by unfold sharpC2; norm_num, fun n hn d _ hd B hB B' hB' ↦ ?_⟩
  have hsb := sharp_switchBound hn hd (h := n - d) (by omega)
  rw [mem_regGraphs] at hB hB'
  refine le_pow_mul_of_switch_le (f := fun G : Graph n ↦ (decompCount (n - d) Gᶜ : ℝ))
    hsb.one_le (fun _ _ ↦ Nat.cast_nonneg _) (fun G a b x y hG hs ↦ ?_) hB hB'
  rw [← hs.switch_compl]
  exact hsb.2 Gᶜ hG.compl a b y x hs.compl

/-- **Corollary `cor:flat`** (flatness) in the uniform form `FlatnessUniform` used by the final
assembly: `f(B'ᶜ) ≤ (1 + ε_n) f(Bᶜ)` for all `d`-regular `B`, `B'`, `1 ≤ d ≤ ⌈n^{11/20}⌉`,
with `ε_n → 0`. -/
theorem sharp_flatnessUniform : FlatnessUniform :=
  flatnessUniform_of_flatness sharp_flatness

end Erdos725Proof
