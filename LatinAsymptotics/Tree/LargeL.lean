import LatinAsymptotics.Tree.LargeL2

/-!
# The Bethe functional at large rate

`Gs lam ≤ log lam - 1 + 1 / (2 lam) + 14 / lam ^ 2` for `lam ≥ 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace LatinAsymptotics

theorem log_third {t : ℝ} (ht : -1 < t) : Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  set f : ℝ → ℝ := fun y ↦ y - y ^ 2 / 2 + y ^ 3 / 3 - Real.log (1 + y) with hf
  have hd : ∀ x : ℝ, -1 < x → HasDerivAt f (x ^ 3 / (1 + x)) x := by
    intro x hx
    have hx' : (1 : ℝ) + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id' x).const_add 1).log hx'
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have := ((hasDerivAt_id' x).pow 2).div_const 2
      simpa using this
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
      have := ((hasDerivAt_id' x).pow 3).div_const 3
      simpa using this
    have h4 : HasDerivAt f (1 - x + x ^ 2 - 1 / (1 + x)) x :=
      (((hasDerivAt_id' x).sub h2).add h3).sub h1
    exact h4.congr_deriv (by field_simp; ring)
  have f0 : f 0 = 0 := by simp [hf]
  have key : 0 ≤ f t := by
    rcases le_total 0 t with h0 | h0
    · have hm : MonotoneOn f (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ x ^ 3 / (1 + x)) (convex_Ici 0)
          (fun x hx ↦ (hd x (by linarith [mem_Ici.1 hx])).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hd x (by linarith [mem_Ici.1 (interior_subset hx)])).hasDerivWithinAt)
          (fun x hx ↦ ?_)
        have := mem_Ici.1 (interior_subset hx)
        positivity
      simpa [f0] using hm (mem_Ici.2 le_rfl) (mem_Ici.2 h0) h0
    · have hm : AntitoneOn f (Ioc (-1) 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ x ^ 3 / (1 + x))
          (convex_Ioc (-1) 0)
          (fun x hx ↦ (hd x hx.1).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hd x (interior_subset hx).1).hasDerivWithinAt)
          (fun x hx ↦ ?_)
        obtain ⟨a, b⟩ := interior_subset hx
        have : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x]
        exact div_nonpos_of_nonpos_of_nonneg this (by linarith)
      simpa [f0] using hm ⟨ht, h0⟩ ⟨by norm_num, le_rfl⟩ h0
  simp only [hf] at key
  linarith

theorem poW_hasSum (lam : ℝ) : HasSum (poW lam) 1 :=
  (poW_summable lam).hasSum_iff.2 (poW_tsum lam)

theorem poW_succ_mul {lam : ℝ} (k : ℕ) : poW lam (k + 1) * ((k : ℝ) + 1) = lam * poW lam k := by
  unfold poW
  rw [Nat.factorial_succ]
  push_cast
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem poW_shift {lam : ℝ} (g : ℕ → ℝ) {c : ℝ} (H : HasSum (fun k ↦ poW lam k * g (k + 1)) c) :
    HasSum (fun k : ℕ ↦ poW lam k * (k * g k)) (lam * c) := by
  have h1 : HasSum (fun k : ℕ ↦ poW lam (k + 1) * (((k + 1 : ℕ) : ℝ) * g (k + 1))) (lam * c) := by
    have e : (fun k : ℕ ↦ poW lam (k + 1) * (((k + 1 : ℕ) : ℝ) * g (k + 1)))
        = fun k ↦ lam * (poW lam k * g (k + 1)) := by
      ext k
      push_cast
      rw [← mul_assoc, poW_succ_mul]; ring
    rw [e]; exact H.mul_left lam
  have := (hasSum_nat_add_iff (f := fun k : ℕ ↦ poW lam k * (k * g k)) 1).1 h1
  simpa using this

theorem poW_m1 (lam : ℝ) : HasSum (fun k : ℕ ↦ poW lam k * k) lam := by
  have := poW_shift (lam := lam) (fun _ ↦ 1) (c := 1) (by simpa using poW_hasSum lam)
  simpa using this

theorem poW_m2 (lam : ℝ) : HasSum (fun k : ℕ ↦ poW lam k * (k * (k - 1))) (lam * lam) := by
  refine poW_shift (lam := lam) (fun k ↦ (k : ℝ) - 1) ?_
  have := poW_m1 lam
  simpa using this

theorem poW_m3 (lam : ℝ) :
    HasSum (fun k : ℕ ↦ poW lam k * (k * ((k - 1) * (k - 2)))) (lam * (lam * lam)) := by
  refine poW_shift (lam := lam) (fun k ↦ ((k : ℝ) - 1) * (k - 2)) ?_
  have e : (fun k : ℕ ↦ poW lam k * ((((k + 1 : ℕ) : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) - 2)))
      = fun k : ℕ ↦ poW lam k * (k * (k - 1)) := by
    ext k; push_cast; ring
  rw [e]; exact poW_m2 lam

theorem poW_inv {lam : ℝ} (h : 0 < lam) :
    HasSum (fun k : ℕ ↦ poW lam k / (k + 1)) ((1 - poW lam 0) / lam) := by
  have h1 : HasSum (fun k : ℕ ↦ poW lam (k + 1)) (1 - poW lam 0) := by
    refine (hasSum_nat_add_iff (f := poW lam) 1).2 ?_
    simpa using poW_hasSum lam
  have e : (fun k : ℕ ↦ poW lam k / (k + 1)) = fun k : ℕ ↦ poW lam (k + 1) / lam := by
    ext k
    have := poW_succ_mul (lam := lam) k
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linarith
  rw [e]; exact h1.div_const lam

theorem poW_c1 (lam : ℝ) : HasSum (fun k : ℕ ↦ poW lam k * (k - lam)) 0 := by
  have e : (fun k : ℕ ↦ poW lam k * (k - lam)) = fun k : ℕ ↦ poW lam k * k - lam * poW lam k := by
    ext k; ring
  rw [e]
  simpa using (poW_m1 lam).sub ((poW_hasSum lam).mul_left lam)

theorem poW_c2 (lam : ℝ) : HasSum (fun k : ℕ ↦ poW lam k * (k - lam) ^ 2) lam := by
  have e : (fun k : ℕ ↦ poW lam k * (k - lam) ^ 2) = fun k : ℕ ↦
      poW lam k * (k * (k - 1)) + (1 - 2 * lam) * (poW lam k * k) + lam ^ 2 * poW lam k := by
    ext k; ring
  have H := ((poW_m2 lam).add ((poW_m1 lam).mul_left (1 - 2 * lam))).add
    ((poW_hasSum lam).mul_left (lam ^ 2))
  rw [e]
  convert H using 1
  ring

theorem poW_c3 (lam : ℝ) : HasSum (fun k : ℕ ↦ poW lam k * (k - lam) ^ 3) lam := by
  have e : (fun k : ℕ ↦ poW lam k * (k - lam) ^ 3) = fun k : ℕ ↦
      poW lam k * (k * ((k - 1) * (k - 2))) + (3 - 3 * lam) * (poW lam k * (k * (k - 1)))
        + (1 - 3 * lam + 3 * lam ^ 2) * (poW lam k * k) + -lam ^ 3 * poW lam k := by
    ext k; ring
  have H := (((poW_m3 lam).add ((poW_m2 lam).mul_left (3 - 3 * lam))).add
    ((poW_m1 lam).mul_left (1 - 3 * lam + 3 * lam ^ 2))).add ((poW_hasSum lam).mul_left (-lam ^ 3))
  rw [e]
  convert H using 1
  ring

/-- The majorant of the Poisson summand. -/
noncomputable def RB (lam : ℝ) (k : ℕ) : ℝ :=
  Real.log (1 + lam) + (k - lam) / (1 + lam) - ((k - lam) / (1 + lam)) ^ 2 / 2
    + ((k - lam) / (1 + lam)) ^ 3 / 3 - 1 - 1 / lam * (1 - 6 / lam) + (1 + 6 / lam) / (k + 1)

theorem Bq_le {lam : ℝ} (h : 0 < lam) (k : ℕ) :
    Bq lam (lam / ((k + 1 : ℕ) : ℝ)) ≤ RB lam (k + 1) := by
  unfold Bq RB
  have hx : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  generalize ((k + 1 : ℕ) : ℝ) = x at hx
  have hx0 : 0 < x := by linarith
  have e1 : 1 + lam / (lam / x) = 1 + x := by field_simp
  have e2 : lam / (lam / x + lam) = 1 - 1 / (x + 1) := by field_simp; ring
  set t := (x - lam) / (1 + lam) with ht
  have ht1 : 1 + t = (1 + x) / (1 + lam) := by rw [ht]; field_simp; ring
  have htp : -1 < t := by
    have : 0 < (1 + x) / (1 + lam) := by positivity
    linarith
  have e4 : Real.log (1 + x) = Real.log (1 + lam) + Real.log (1 + t) := by
    rw [ht1, Real.log_div (by positivity) (by positivity)]; ring
  have L := log_third htp
  set y := 2 / lam + 1 / x with hy
  have hy0 : 0 ≤ y := by positivity
  have e3 : lam ^ 2 / (lam + 2 + lam / x) ^ 3 = 1 / lam * (1 / (1 + y) ^ 3) := by
    rw [hy]; field_simp; ring
  have b1 : 1 - 3 * y ≤ 1 / (1 + y) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg y, pow_nonneg hy0 3, pow_nonneg hy0 4]
  have b2 : 1 - 6 / lam - 6 / (x + 1) ≤ 1 - 3 * y := by
    have : 3 / x ≤ 6 / (x + 1) := by
      rw [div_le_div_iff₀ hx0 (by linarith)]; linarith
    rw [hy]
    have e : 3 * (2 / lam + 1 / x) = 6 / lam + 3 / x := by ring
    rw [e]; linarith
  have b3 : 1 / lam * (1 - 6 / lam - 6 / (x + 1)) ≤ 1 / lam * (1 / (1 + y) ^ 3) :=
    mul_le_mul_of_nonneg_left (b2.trans b1) (by positivity)
  rw [e1, e2, e3, e4]
  have e5 : (1 + 6 / lam) / (x + 1) = 1 / (x + 1) + 1 / lam * (6 / (x + 1)) := by
    field_simp
  rw [e5]
  linarith

theorem RB_zero_nonneg {lam : ℝ} (h : 0 < lam) : 0 ≤ RB lam 0 := by
  unfold RB
  set t := (((0 : ℕ) : ℝ) - lam) / (1 + lam) with ht
  have ht1 : 1 + t = 1 / (1 + lam) := by rw [ht]; push_cast; field_simp; ring
  have htp : -1 < t := by
    have : 0 < 1 / (1 + lam) := by positivity
    linarith
  have L := log_third htp
  rw [ht1, one_div, Real.log_inv] at L
  have e : -1 - 1 / lam * (1 - 6 / lam) + (1 + 6 / lam) / (((0 : ℕ) : ℝ) + 1)
      = 5 / lam + 6 / lam ^ 2 := by
    push_cast; field_simp; ring
  have : 0 ≤ 5 / lam + 6 / lam ^ 2 := by positivity
  linarith

theorem RB_hasSum {lam : ℝ} (h : 0 < lam) :
    HasSum (fun k : ℕ ↦ poW lam k * RB lam k)
      (Real.log (1 + lam) - 1 - 1 / lam * (1 - 6 / lam) - lam / (2 * (1 + lam) ^ 2)
        + lam / (3 * (1 + lam) ^ 3) + (1 + 6 / lam) * ((1 - poW lam 0) / lam)) := by
  have e : (fun k : ℕ ↦ poW lam k * RB lam k) = fun k : ℕ ↦
      (Real.log (1 + lam) - 1 - 1 / lam * (1 - 6 / lam)) * poW lam k
        + 1 / (1 + lam) * (poW lam k * (k - lam))
        + -(1 / (2 * (1 + lam) ^ 2)) * (poW lam k * (k - lam) ^ 2)
        + 1 / (3 * (1 + lam) ^ 3) * (poW lam k * (k - lam) ^ 3)
        + (1 + 6 / lam) * (poW lam k / (k + 1)) := by
    ext k
    unfold RB
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have H := (((((poW_hasSum lam).mul_left (Real.log (1 + lam) - 1 - 1 / lam * (1 - 6 / lam))).add
    ((poW_c1 lam).mul_left (1 / (1 + lam)))).add
    ((poW_c2 lam).mul_left (-(1 / (2 * (1 + lam) ^ 2))))).add
    ((poW_c3 lam).mul_left (1 / (3 * (1 + lam) ^ 3)))).add
    ((poW_inv h).mul_left (1 + 6 / lam))
  have hv : Real.log (1 + lam) - 1 - 1 / lam * (1 - 6 / lam) - lam / (2 * (1 + lam) ^ 2)
        + lam / (3 * (1 + lam) ^ 3) + (1 + 6 / lam) * ((1 - poW lam 0) / lam)
      = (Real.log (1 + lam) - 1 - 1 / lam * (1 - 6 / lam)) * 1 + 1 / (1 + lam) * 0
        + -(1 / (2 * (1 + lam) ^ 2)) * lam + 1 / (3 * (1 + lam) ^ 3) * lam
        + (1 + 6 / lam) * ((1 - poW lam 0) / lam) := by ring
  rw [e, hv]
  exact H

/-- **The Bethe functional at large rate.** -/
theorem Gs_large {lam : ℝ} (h : 1 ≤ lam) :
    Gs lam ≤ Real.log lam - 1 + 1 / (2 * lam) + 14 / lam ^ 2 := by
  have h0 : 0 < lam := by linarith
  have HS := RB_hasSum h0
  set S := Real.log (1 + lam) - 1 - 1 / lam * (1 - 6 / lam) - lam / (2 * (1 + lam) ^ 2)
        + lam / (3 * (1 + lam) ^ 3) + (1 + 6 / lam) * ((1 - poW lam 0) / lam) with hS
  have Rnn : ∀ k, 0 ≤ RB lam k := by
    intro k
    rcases k with _ | k
    · exact RB_zero_nonneg h0
    · exact (lintegral_gB h0 (div_pos h0 (by positivity))).1.trans (Bq_le h0 k)
  have Snn : 0 ≤ S := HS.nonneg fun k ↦ mul_nonneg (poW_nonneg h0.le k) (Rnn k)
  have c1 : ENNReal.ofReal (Gd lam 0) ≤ ENNReal.ofReal S := by
    refine (Gd_zero_le h0).trans ?_
    calc ∑' k : ℕ, poWe lam (k + 1) * ENNReal.ofReal (Bq lam (lam / (k + 1 : ℕ)))
        ≤ ∑' k : ℕ, poWe lam (k + 1) * ENNReal.ofReal (RB lam (k + 1)) :=
          ENNReal.tsum_le_tsum fun k ↦ by
            gcongr
            exact Bq_le h0 k
      _ ≤ ∑' k : ℕ, poWe lam k * ENNReal.ofReal (RB lam k) := by
          rw [tsum_eq_zero_add' (f := fun k : ℕ ↦ poWe lam k * ENNReal.ofReal (RB lam k))
            ENNReal.summable]
          exact le_add_self
      _ = ∑' k : ℕ, ENNReal.ofReal (poW lam k * RB lam k) :=
          tsum_congr fun k ↦ (ENNReal.ofReal_mul (poW_nonneg h0.le k)).symm
      _ = ENNReal.ofReal S := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (poW_nonneg h0.le k) (Rnn k)) HS.summable, HS.tsum_eq]
  rw [ENNReal.ofReal_le_ofReal_iff Snn] at c1
  refine (Gs_le_Gd h0 0).trans (c1.trans ?_)
  have p0 : 0 ≤ poW lam 0 := poW_nonneg h0.le 0
  have t1 : (1 + 6 / lam) * ((1 - poW lam 0) / lam) ≤ 1 / lam + 6 / lam ^ 2 := by
    have : (1 - poW lam 0) / lam ≤ 1 / lam :=
      div_le_div_of_nonneg_right (by linarith) h0.le
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 + 6 / lam)
    have e : (1 + 6 / lam) * (1 / lam) = 1 / lam + 6 / lam ^ 2 := by field_simp
    linarith
  have t2 : Real.log (1 + lam) ≤ Real.log lam + 1 / lam := by
    have e : 1 + lam = lam * (1 + 1 / lam) := by field_simp; ring
    rw [e, Real.log_mul h0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / lam)
    linarith
  have t3 : 1 / (2 * lam) - lam / (2 * (1 + lam) ^ 2) ≤ 1 / lam ^ 2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    ring_nf
    nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4]
  have t4 : lam / (3 * (1 + lam) ^ 3) ≤ 1 / (3 * lam ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    ring_nf
    nlinarith [pow_pos h0 2, pow_pos h0 3]
  have e6 : 1 / lam * (1 - 6 / lam) = 1 / lam - 6 / lam ^ 2 := by field_simp
  have e7 : 1 / (3 * lam ^ 2) ≤ 1 / lam ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos h0 2]
  have e8 : (14 : ℝ) / lam ^ 2 = 12 / lam ^ 2 + 1 / lam ^ 2 + 1 / lam ^ 2 := by ring
  have e9 : 1 / lam = 1 / (2 * lam) + 1 / (2 * lam) := by field_simp; ring
  have e10 : (12 : ℝ) / lam ^ 2 = 6 / lam ^ 2 + 6 / lam ^ 2 := by ring
  rw [hS, e6, e8]
  linarith

end LatinAsymptotics
