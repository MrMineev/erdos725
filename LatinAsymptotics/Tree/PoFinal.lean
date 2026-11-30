import LatinAsymptotics.Tree.DepthMeas
import LatinAsymptotics.Tree.MeasCost
import LatinAsymptotics.Tree.PoLimit

/-!
# The limit on the Poisson tree

`poissonLimit : PoissonLimit`, and the main statement under the single hypothesis
`IntercalateBound` (the theorem of Kwan, Sah and Sawhney).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem remK_le {θ M L : ℝ} (hθ : 0 < θ) (h1 : θ ≤ L) (h2 : L ≤ M) :
    remK L ≤ 4 * (8 * M * √(24 * √M) + √(8 * M) * (24 * √M))
      + M * (4 * (8 * √(24 / √θ) + √8 * (24 / √θ))) := by
  have hL : 0 < L := lt_of_lt_of_le hθ h1
  have hs : √θ ≤ √L := Real.sqrt_le_sqrt h1
  have hs0 : 0 < √θ := Real.sqrt_pos.2 hθ
  have hd : 24 / √L ≤ 24 / √θ := div_le_div_of_nonneg_left (by norm_num) hs0 hs
  have hLM : √L ≤ √M := Real.sqrt_le_sqrt h2
  unfold remK
  have a1 : 8 * L * √(24 * √L) ≤ 8 * M * √(24 * √M) :=
    mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      (by linarith)
  have a2 : √(8 * L) * (24 * √L) ≤ √(8 * M) * (24 * √M) :=
    mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (by linarith) (by positivity)
      (Real.sqrt_nonneg _)
  have a3 : 8 * √(24 / √L) + √8 * (24 / √L) ≤ 8 * √(24 / √θ) + √8 * (24 / √θ) :=
    add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (by norm_num))
      (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
  have a4 : L * (4 * (8 * √(24 / √L) + √8 * (24 / √L)))
      ≤ M * (4 * (8 * √(24 / √θ) + √8 * (24 / √θ))) :=
    mul_le_mul h2 (by linarith) (by positivity) (by linarith)
  linarith

theorem main_term {Λ h G : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) (hh1 : h ≤ 1)
    (g : G ≤ Real.log (Λ + h) - 1 + 1 / (2 * (Λ + h)) + 14 / (Λ + h) ^ 2) :
    (Λ + h) * G ≤ Λ * Real.log Λ - Λ + 1 / 2 + 14 / Λ + h * (Λ + 2) := by
  have hΛh : 0 < Λ + h := by linarith
  have e1 : (Λ + h) * (Real.log (Λ + h) - 1 + 1 / (2 * (Λ + h)) + 14 / (Λ + h) ^ 2)
      = (Λ + h) * Real.log (Λ + h) - (Λ + h) + 1 / 2 + 14 / (Λ + h) := by
    field_simp
  have l1 : Real.log (Λ + h) ≤ Real.log Λ + h / Λ := by
    have := Real.log_le_sub_one_of_pos (x := (Λ + h) / Λ) (by positivity)
    rw [Real.log_div hΛh.ne' hΛ.ne'] at this
    have e : (Λ + h) / Λ - 1 = h / Λ := by field_simp; ring
    linarith
  have l2 : Real.log (Λ + h) ≤ Λ + 1 := by
    have := Real.log_le_sub_one_of_pos hΛh
    linarith
  have l3 : Λ * Real.log (Λ + h) ≤ Λ * Real.log Λ + h := by
    have := mul_le_mul_of_nonneg_left l1 hΛ.le
    have e : Λ * (Real.log Λ + h / Λ) = Λ * Real.log Λ + h := by field_simp
    linarith
  have l4 : h * Real.log (Λ + h) ≤ h * (Λ + 1) := mul_le_mul_of_nonneg_left l2 hh.le
  have l5 : 14 / (Λ + h) ≤ 14 / Λ :=
    div_le_div_of_nonneg_left (by norm_num) hΛ (by linarith)
  have := mul_le_mul_of_nonneg_left g hΛh.le
  rw [e1] at this
  have e2 : (Λ + h) * Real.log (Λ + h) = Λ * Real.log (Λ + h) + h * Real.log (Λ + h) := by
    ring
  have e3 : h * (Λ + 2) = h + h * (Λ + 1) := by ring
  linarith

theorem h_terms {h Λ θ u v : ℝ} :
    2 * h + h * (Λ + 2) + h * v + 2 * h * (1 + u) * (Λ - θ)
      = h * (Λ + 4 + v + 2 * (1 + u) * Λ) - (2 * h * θ + 2 * (h * u) * θ) := by ring

set_option maxHeartbeats 1000000 in
/-- The integral of the limiting cost. -/
theorem cs_integral {δ : ℝ} (hδ : 0 < δ) : ∃ θ Λ : ℝ, 0 < θ ∧ θ < 1 ∧
    Real.log 2 * (θ ^ 2 / (1 - θ)) ≤ δ ∧ 4 ≤ Λ ∧ 16 / Λ ≤ δ ∧
    ∫ lam in θ..Λ, cs lam ≤ Λ * Real.log Λ - Λ + 1 / 2 + δ / 4 := by
  set Λ : ℝ := 4 + 224 / δ with hΛd
  set θ : ℝ := min (1 / 2) (δ / 16) with hθd
  have hΛ4 : 4 ≤ Λ := by have : 0 < 224 / δ := by positivity
                         linarith
  have hΛ : 0 < Λ := by linarith
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hθδ : θ ≤ δ / 16 := min_le_right _ _
  have hθΛ : θ ≤ Λ := by linarith
  have hδΛ : 224 ≤ δ * Λ := by
    have : δ * (224 / δ) = 224 := by field_simp
    nlinarith
  set K : ℝ := 4 * (8 * (Λ + 1) * √(24 * √(Λ + 1)) + √(8 * (Λ + 1)) * (24 * √(Λ + 1)))
      + (Λ + 1) * (4 * (8 * √(24 / √θ) + √8 * (24 / √θ))) with hKd
  have hK : ∀ L ∈ Icc θ (Λ + 1), remK L ≤ K := fun L hL ↦ remK_le hθ hL.1 hL.2
  have hK0 : 0 ≤ K := (remK_nonneg hθ.le).trans (hK θ ⟨le_rfl, by linarith⟩)
  have hLK : 0 ≤ Λ * K := mul_nonneg hΛ.le hK0
  set s : ℝ := δ / (16 * (Λ * K + 1)) with hsd
  have hs : 0 < s := by positivity
  set ε0 : ℝ := s ^ 2 with hε0d
  have hε0 : 0 < ε0 := by positivity
  have hsq : √ε0 = s := Real.sqrt_sq hs.le
  set u : ℝ := 1 / θ with hud
  set v : ℝ := 1 / ε0 with hvd
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  set T : ℝ := Λ + 4 + v + 2 * (1 + u) * Λ with hTd
  have hT : 0 < T := by positivity
  set h : ℝ := min 1 (δ / (16 * T)) with hhd
  have hh : 0 < h := lt_min one_pos (by positivity)
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhT : h * T ≤ δ / 16 := by
    have : h ≤ δ / (16 * T) := min_le_right _ _
    have e : δ / (16 * T) * T = δ / 16 := by field_simp
    nlinarith
  obtain ⟨hci, -, -⟩ := Pd_integral hθ hθΛ
  have hb := bethe_int hθ hθΛ hh hh1 hε0 hK hci fun _ _ ↦ le_rfl
  have hΛh : 0 < Λ + h := by linarith
  have g := Gs_large (lam := Λ + h) (by linarith)
  have f1 := main_term hΛ hh hh1 g
  have f2 : 14 / Λ ≤ δ / 16 := by
    rw [div_le_iff₀ hΛ]; linarith
  have f4 : Λ * K * √ε0 ≤ δ / 16 := by
    rw [hsq]
    have e : Λ * K * s = δ / 16 * (Λ * K / (Λ * K + 1)) := by
      rw [hsd]; field_simp
    have : Λ * K / (Λ * K + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [e]
    exact mul_le_of_le_one_right (by positivity) this
  have f5 : 2 * h + h * (Λ + 2) + h / ε0 + 2 * h * (1 + 1 / θ) * (Λ - θ) ≤ h * T := by
    have e : h / ε0 = h * v := by rw [hvd]; ring
    rw [e, ← hud, hTd]
    rw [h_terms]
    have := mul_pos hh hθ
    have := mul_pos (mul_pos hh hu) hθ
    linarith
  refine ⟨θ, Λ, hθ, by linarith, ?_, hΛ4, ?_, by linarith⟩
  · have hl : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
      linarith
    have ht : θ ^ 2 / (1 - θ) ≤ θ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have ht0 : 0 ≤ θ ^ 2 / (1 - θ) := div_nonneg (sq_nonneg _) (by linarith)
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  · rw [div_le_iff₀ hΛ]; linarith

/-- **The limit on the Poisson tree.** -/
theorem poissonLimit : PoissonLimit := by
  intro δ hδ
  obtain ⟨θ, Λ, hθ, hθ1, hlog, hΛ4, hΛδ, hcs⟩ := cs_integral hδ
  have hΛ : 0 < Λ := by linarith
  have hθΛ : θ ≤ Λ := by linarith
  obtain ⟨hci, hPi, hPt⟩ := Pd_integral hθ hθΛ
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hPt).2 _
    (lt_add_of_pos_right _ (by positivity : 0 < δ / 16))).exists
  set ε : ℝ := min (1 / 2) (δ / (32 * Λ)) with hεd
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεδ : ε * (32 * Λ) ≤ δ := by
    have : ε ≤ δ / (32 * Λ) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  set W : ℝ := Λ + (Λ + 1) ^ 2 with hWd
  have hW : 0 < W := by positivity
  set m : ℕ := ⌈16 * Λ * W / δ⌉₊ + 1 with hmd
  have hm0 : 0 < m := Nat.succ_pos _
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmW : 16 * Λ * W ≤ δ * m := by
    have h1 : 16 * Λ * W / δ ≤ m := by
      have := Nat.le_ceil (16 * Λ * W / δ)
      rw [hmd]; push_cast; linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  set c0 : ℝ := -Real.log (1 - ε) with hc0
  have hc0' : c0 ≤ 2 * ε := by
    have h1 := Real.one_sub_inv_le_log_of_pos (x := 1 - ε) (by linarith)
    have h2 : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hB : 0 ≤ Real.log (m / ε) :=
    Real.log_nonneg ((one_le_div hε0).2 (by linarith))
  have hcI := costP_intervalIntegrable (j + 1) m hε0 (by linarith : ε ≤ 1) hθ hθΛ
  refine ⟨θ, Λ, hθ, hθ1, hlog, hΛ4, hΛδ, j + 1, m, ε, hm0, hε0, by linarith, hcI, ?_⟩
  have hpt : ∀ lam ∈ Icc θ Λ, costP (j + 1) m ε lam ≤ c0 + Pd j lam := fun lam hl ↦ by
    have h0 : 0 < lam := lt_of_lt_of_le hθ hl.1
    have := costP_le h0 hε0 (by linarith : ε < 1) (j + 1) m
    have := cB_le h0 j hB
    unfold Pd
    linarith
  have hI : ∫ lam in θ..Λ, costP (j + 1) m ε lam ≤ ∫ lam in θ..Λ, (c0 + Pd j lam) :=
    intervalIntegral.integral_mono_on hθΛ hcI (intervalIntegrable_const.add (hPi j)) hpt
  rw [intervalIntegral.integral_add intervalIntegrable_const (hPi j),
    intervalIntegral.integral_const, smul_eq_mul] at hI
  have t1 : (Λ - θ) * c0 ≤ δ / 16 := by
    have : (Λ - θ) * c0 ≤ Λ * (2 * ε) := by
      rcases le_total 0 c0 with hc | hc
      · exact mul_le_mul (by linarith) hc0' hc hΛ.le
      · nlinarith
    nlinarith
  have t2 : (Λ - θ) * (W / m) ≤ δ / 16 := by
    have hmp : (0 : ℝ) < m := by linarith
    rw [← mul_div_assoc, div_le_iff₀ hmp]
    nlinarith
  linarith

/-- **Main theorem.** `ln L_n = n² (ln n - 2) + (3/2 + o(1)) n ln n`, with no hypothesis. -/
theorem mainStatement : MainStatement :=
  mainStatement_of_poissonLimit poissonLimit

/-- The earlier conditional form; the hypothesis is not used. -/
theorem mainStatement_of_intercalateBound (_hKSS : IntercalateBound) : MainStatement :=
  mainStatement

theorem conditionalStatement : ConditionalStatement := mainStatement_of_intercalateBound

end LatinAsymptotics
