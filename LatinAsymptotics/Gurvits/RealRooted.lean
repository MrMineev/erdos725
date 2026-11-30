import LatinAsymptotics.Gurvits.Univariate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Multiset.Fintype

/-!
# The univariate step for polynomials with nonpositive real roots
-/

open Finset Polynomial

namespace LatinAsymptotics

theorem coeff_prod_one_add {F : Type*} [CommRing F] (S : Multiset F) :
    (S.map fun a ↦ (1 + C a * X : F[X])).prod.coeff 0 = 1 ∧
      (S.map fun a ↦ (1 + C a * X : F[X])).prod.coeff 1 = S.sum := by
  induction S using Multiset.induction with
  | empty => simp [coeff_one]
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    constructor
    · simp [mul_coeff_zero, ih.1]
    · rw [coeff_mul, Finset.Nat.antidiagonal_succ]
      simp [ih.1, ih.2, add_comm, coeff_one]

/-- Factorization of a complex polynomial with nonzero constant term. -/
theorem eq_prod_one_add (Q : ℂ[X]) (h0 : Q.coeff 0 ≠ 0) :
    Q = C (Q.coeff 0) * (Q.roots.map fun b ↦ (1 + C (-b⁻¹) * X : ℂ[X])).prod := by
  have hQ : Q ≠ 0 := fun h ↦ h0 (by simp [h])
  have hfac : (Q.roots.map fun b ↦ (X - C b : ℂ[X]))
      = Q.roots.map fun b ↦ C (-b) * (1 + C (-b⁻¹) * X) := by
    refine Multiset.map_congr rfl fun b hb ↦ ?_
    have hb0 : b ≠ 0 := by
      rintro rfl
      have := (mem_roots hQ).1 hb
      rw [IsRoot, ← coeff_zero_eq_eval_zero] at this
      exact h0 this
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul]
    have : -b * -b⁻¹ = 1 := by field_simp
    rw [this, C_neg]
    simp
    ring
  have hCprod : (Q.roots.map fun b ↦ (C (-b) : ℂ[X])).prod = C (Q.roots.map fun b ↦ -b).prod := by
    rw [← Multiset.prod_hom _ (C : ℂ →+* ℂ[X]), Multiset.map_map]
    rfl
  have h := (IsAlgClosed.splits Q).eq_prod_roots
  rw [hfac, Multiset.prod_map_mul, ← mul_assoc, hCprod, ← C_mul] at h
  have h1 := congrArg (fun q : ℂ[X] ↦ q.coeff 0) h
  simp only [coeff_C_mul] at h1
  have h2 := (coeff_prod_one_add (Q.roots.map fun b ↦ -b⁻¹)).1
  rw [Multiset.map_map] at h2
  simp only [Function.comp_def] at h1 h2
  rw [h2, mul_one] at h1
  rw [h1]
  exact h

theorem one_le_norm_multiset_prod (M : Multiset ℂ) (h : ∀ w ∈ M, 1 ≤ ‖w‖) : 1 ≤ ‖M.prod‖ := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a M))
      (ih fun w hw ↦ h w (Multiset.mem_cons_of_mem hw))

/-- If all complex roots of `P` are real and nonpositive, `deg P ≤ k`, and `c t ≤ P(t)` for
`t > 0`, then `c g(k) ≤ P'(0)`. -/
theorem gurvits_poly (P : ℝ[X]) (k : ℕ) (hdeg : P.natDegree ≤ k) (hcoef : ∀ i, 0 ≤ P.coeff i)
    (hroots : ∀ r : ℂ, (P.map (algebraMap ℝ ℂ)).IsRoot r → r.im = 0 ∧ r.re ≤ 0)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 < t → c * t ≤ P.eval t) :
    c * gurvitsG k ≤ P.coeff 1 := by
  have hg := gurvitsG_pos k
  by_cases h0 : P.coeff 0 = 0
  · -- `P = X * Q` and `c ≤ Q(t)` for `t > 0`
    have hP : ∀ t, P.eval t = P.divX.eval t * t := by
      intro t
      conv_lhs => rw [← divX_mul_X_add P]
      simp [h0]
    have hQ : ∀ t : ℝ, 0 < t → c ≤ P.divX.eval t := by
      intro t ht
      have := h t ht
      rw [hP] at this
      exact le_of_mul_le_mul_right this ht
    have hlim : c ≤ P.divX.eval 0 := by
      refine ge_of_tendsto ((P.divX.continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using hQ t ht
    rw [← coeff_zero_eq_eval_zero, coeff_divX] at hlim
    calc c * gurvitsG k ≤ c * 1 := mul_le_mul_of_nonneg_left (gurvitsG_le_one k) hc
      _ ≤ _ := by simpa using hlim
  · have hP0 : 0 < P.coeff 0 := lt_of_le_of_ne (hcoef 0) (Ne.symm h0)
    have hPne : P ≠ 0 := fun h ↦ h0 (by simp [h])
    set Pc := P.map (algebraMap ℝ ℂ) with hPc
    have hPcne : Pc ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hPne
    have hs : Pc.Splits := IsAlgClosed.splits Pc
    set R := Pc.roots with hR
    have hr : ∀ r ∈ R, r.im = 0 ∧ r.re < 0 := by
      intro r hr
      have hroot : Pc.IsRoot r := (mem_roots hPcne).1 hr
      obtain ⟨h1, h2⟩ := hroots r hroot
      refine ⟨h1, lt_of_le_of_ne h2 fun h3 ↦ h0 ?_⟩
      have : r = 0 := Complex.ext h3 h1
      rw [this, IsRoot, ← coeff_zero_eq_eval_zero, hPc, coeff_map] at hroot
      simpa using hroot
    set S : Multiset ℝ := R.map fun r ↦ (-r.re)⁻¹ with hS
    have hSpos : ∀ a ∈ S, 0 < a := by
      intro a ha
      obtain ⟨r, hrR, rfl⟩ := Multiset.mem_map.1 ha
      have := (hr r hrR).2
      exact inv_pos.2 (by linarith)
    set T : ℝ[X] := (S.map fun a ↦ (1 + C a * X : ℝ[X])).prod with hT
    -- factor each `X - r`
    have hfac : (R.map fun r ↦ (X - C r : ℂ[X]))
        = R.map fun r ↦ C (-r) * (1 + C (((-r.re)⁻¹ : ℝ) : ℂ) * X) := by
      refine Multiset.map_congr rfl fun r hrR ↦ ?_
      obtain ⟨h1, h2⟩ := hr r hrR
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, r = x := ⟨r.re, Complex.ext rfl (by simpa using h1)⟩
      have hx : x < 0 := by simpa using h2
      have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne
      simp only [Complex.ofReal_re]
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul]
      have : -(x : ℂ) * (((-x)⁻¹ : ℝ) : ℂ) = 1 := by
        push_cast
        field_simp
      rw [this, C_neg]
      simp
      ring
    have hTmap : (R.map fun r ↦ (1 + C (((-r.re)⁻¹ : ℝ) : ℂ) * X : ℂ[X])).prod
        = T.map (algebraMap ℝ ℂ) := by
      rw [hT, Polynomial.map_multiset_prod, hS, Multiset.map_map, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun r _ ↦ ?_)
      simp
    have hPcfac := hs.eq_prod_roots
    have hCprod : (R.map fun r ↦ (C (-r) : ℂ[X])).prod = C (R.map fun r ↦ -r).prod := by
      rw [← Multiset.prod_hom _ (C : ℂ →+* ℂ[X]), Multiset.map_map]
      rfl
    rw [← hR, hfac, Multiset.prod_map_mul, hTmap, ← mul_assoc, hCprod, ← C_mul] at hPcfac
    set K : ℂ := Pc.leadingCoeff * (R.map fun r ↦ -r).prod with hK
    have hT01 := coeff_prod_one_add S
    rw [← hT] at hT01
    have hK0 : K = (P.coeff 0 : ℂ) := by
      have := congrArg (fun q : ℂ[X] ↦ q.coeff 0) hPcfac
      simp only [coeff_C_mul, coeff_map, hT01.1] at this
      simpa [hPc] using this.symm
    have hPfac : P = C (P.coeff 0) * T := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      rw [Polynomial.map_mul, map_C, ← hPc]
      convert hPcfac using 2
      rw [hK0]
      rfl
    -- pass to a finset
    have hprod : ∀ t : ℝ, P.eval t = P.coeff 0 * ∏ x ∈ S.toEnumFinset, (1 + x.1 * t) := by
      intro t
      conv_lhs => rw [hPfac]
      rw [eval_mul, eval_C, hT, eval_multiset_prod, Multiset.map_map, Finset.prod_eq_multiset_prod]
      congr 2
      conv_lhs => rw [← Multiset.map_toEnumFinset_fst S]
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun x _ ↦ ?_
      simp
    have hsum : ∑ x ∈ S.toEnumFinset, x.1 = S.sum := by
      rw [Finset.sum_eq_multiset_sum]
      conv_rhs => rw [← Multiset.map_toEnumFinset_fst S]
    have hcard : S.toEnumFinset.card ≤ k := by
      rw [Multiset.card_toEnumFinset, hS, Multiset.card_map, hR, ← hs.natDegree_eq_card_roots,
        hPc, natDegree_map]
      exact hdeg
    have hmain := gurvits_univariate S.toEnumFinset (fun x ↦ x.1)
      (fun x hx ↦ (hSpos x.1 (Multiset.mem_of_mem_toEnumFinset hx)).le) (c / P.coeff 0) (by
        intro t ht
        have := h t ht
        rw [hprod] at this
        rw [div_mul_eq_mul_div, div_le_iff₀ hP0, mul_comm _ (P.coeff 0)]
        exact this)
    rw [hsum] at hmain
    have hc1 : P.coeff 1 = P.coeff 0 * S.sum := by
      conv_lhs => rw [hPfac]
      rw [coeff_C_mul, hT01.2]
    rw [hc1]
    calc c * gurvitsG k ≤ c * gurvitsG S.toEnumFinset.card :=
          mul_le_mul_of_nonneg_left (gurvitsG_antitone hcard) hc
      _ = P.coeff 0 * (c / P.coeff 0 * gurvitsG S.toEnumFinset.card) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmain hP0.le

end LatinAsymptotics
