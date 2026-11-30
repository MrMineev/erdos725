import LatinAsymptotics.Tree.LamPair

/-!
# The limit of the posterior law as the height tends to infinity

Moments of the posterior are monotone in the height, hence converge.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

/-- The projection of the real line onto `[0, 1]`. -/
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x 1)

theorem measurable_clamp : Measurable clamp := measurable_const.max (measurable_id.min measurable_const)

theorem clamp_nonneg (x : ℝ) : 0 ≤ clamp x := le_max_left _ _

theorem clamp_le_one (x : ℝ) : clamp x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem clamp_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by
  rw [clamp, min_eq_left h1, max_eq_right h0]

theorem clamp_Mr (x : ℝ≥0∞) : clamp (Mr x) = Mr x := clamp_of_mem (Mr_nonneg x) (Mr_le_one x)

/-- The tangent inequality for `x ^ n` on `[0, ∞)`. -/
theorem pow_tangent (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ n + n * a ^ (n - 1) * (b - a) ≤ b ^ n := by
  rcases n with _ | n
  · simp
  rcases ha.eq_or_lt with rfl | ha'
  · rcases n with _ | n
    · simp
    · simp [pow_nonneg hb]
  have ht : -2 ≤ b / a - 1 := by
    have : 0 ≤ b / a := div_nonneg hb ha
    linarith
  have hB := one_add_mul_le_pow ht (n + 1)
  have e1 : a ^ (n + 1) * (1 + (b / a - 1)) ^ (n + 1) = b ^ (n + 1) := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have e2 : a ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * (b / a - 1))
      = a ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a ^ (n + 1 - 1) * (b - a) := by
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [← e1, ← e2]
  exact mul_le_mul_of_nonneg_left hB (pow_nonneg ha _)

/-- The `n`-th moment of the posterior, at rate `lam` and height `j`. -/
noncomputable def mom (n : ℕ) (lam : ℝ) (j : ℕ) : ℝ := Vphi (fun x ↦ clamp x ^ n) lam j

theorem mom_eq (n : ℕ) (lam : ℝ) (j : ℕ) : mom n lam j = ∫ x, Mr x ^ n ∂nuMix lam j := by
  simp only [mom, Vphi, clamp_Mr]

private theorem pow_facts (n : ℕ) :
    Measurable (fun x : ℝ ↦ clamp x ^ n) ∧ Measurable (fun x : ℝ ↦ (n : ℝ) * clamp x ^ (n - 1))
    ∧ Bdd (fun x : ℝ ↦ clamp x ^ n) ∧ Bdd (fun x : ℝ ↦ (n : ℝ) * clamp x ^ (n - 1))
    ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      clamp a ^ n + (n : ℝ) * clamp a ^ (n - 1) * (b - a) ≤ clamp b ^ n := by
  refine ⟨measurable_clamp.pow_const n, (measurable_clamp.pow_const _).const_mul _,
    ⟨1, fun x ↦ ?_⟩, ⟨n, fun x ↦ ?_⟩, fun a b ha ha1 hb hb1 ↦ ?_⟩
  · rw [abs_of_nonneg (pow_nonneg (clamp_nonneg x) n)]
    exact pow_le_one₀ (clamp_nonneg x) (clamp_le_one x)
  · rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (clamp_nonneg x) _))]
    calc (n : ℝ) * clamp x ^ (n - 1) ≤ n * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (clamp_nonneg x) (clamp_le_one x))
            (Nat.cast_nonneg n)
      _ = n := mul_one _
  · rw [clamp_of_mem ha ha1, clamp_of_mem hb hb1]
    exact pow_tangent n ha hb

/-- Moments are non-decreasing in the height. -/
theorem mom_mono {lam : ℝ} (h : 0 < lam) (n : ℕ) : Monotone (mom n lam) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pow_facts n
  exact monotone_nat_of_le_succ fun j ↦ Vphi_mono h h1 h2 h3 h4 h5 j

/-- Moments are non-increasing in the rate. -/
theorem mom_anti {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) (n j : ℕ) :
    mom n (lam + mu) j ≤ mom n lam j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := pow_facts n
  exact Vphi_anti h hm h1 h2 h3 h4 h5 j

theorem mom_nonneg (n : ℕ) (lam : ℝ) (j : ℕ) : 0 ≤ mom n lam j := by
  rw [mom_eq]
  exact integral_nonneg fun x ↦ pow_nonneg (Mr_nonneg x) n

theorem mom_le {lam : ℝ} (h : 0 ≤ lam) (n j : ℕ) : mom n lam j ≤ 2 := by
  obtain ⟨h1, h2⟩ := nu_prob h j
  have hfin := nuMix_finite h j
  rw [mom_eq]
  have hm : (nuMix lam j).real Set.univ = 2 := by
    simp [nuMix, Measure.real, one_add_one_eq_two]
  calc ∫ x, Mr x ^ n ∂nuMix lam j ≤ ∫ _, (1 : ℝ) ∂nuMix lam j := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ pow_nonneg (Mr_nonneg x) n)
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        exact pow_le_one₀ (Mr_nonneg x) (Mr_le_one x)
    _ = 2 := by rw [integral_const, hm]; simp

/-- The limit of the `n`-th moment as the height tends to infinity. -/
noncomputable def momLim (n : ℕ) (lam : ℝ) : ℝ := ⨆ j, mom n lam j

theorem mom_tendsto {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    Tendsto (mom n lam) atTop (𝓝 (momLim n lam)) :=
  tendsto_atTop_ciSup (mom_mono h n) ⟨2, by rintro _ ⟨j, rfl⟩; exact mom_le h.le n j⟩

/-- The limit moments are non-increasing in the rate. -/
theorem momLim_anti {lam mu : ℝ} (h : 0 < lam) (hm : 0 ≤ mu) (n : ℕ) :
    momLim n (lam + mu) ≤ momLim n lam :=
  le_of_tendsto_of_tendsto' (mom_tendsto (by linarith) n) (mom_tendsto h n)
    fun j ↦ mom_anti h hm n j

end LatinAsymptotics
