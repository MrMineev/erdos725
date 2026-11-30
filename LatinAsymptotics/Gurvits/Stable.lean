import LatinAsymptotics.Gurvits.Capacity
import LatinAsymptotics.Gurvits.RealRooted

/-!
# The one-variable step for H-stable polynomials (Laurent–Schrijver, Theorem 1)
-/

open Finset MvPolynomial

namespace LatinAsymptotics

variable {m : ℕ}

theorem aeval_smul_of_isHomogeneous {p : MvPolynomial (Fin m) ℝ} {n : ℕ} (hp : p.IsHomogeneous n)
    (l : ℂ) (z : Fin m → ℂ) : aeval (fun i ↦ l * z i) p = l ^ n * aeval z p := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', mul_sum]
  refine sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i, d i = n := by
    have := hp (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hdeg]
  ring

/-- The polynomial `t ↦ p(t, y)` over `ℂ`. -/
noncomputable def slice (p : MvPolynomial (Fin (m + 1)) ℝ) (y : Fin m → ℂ) : Polynomial ℂ :=
  (finSuccEquiv ℝ m p).map ((aeval y : MvPolynomial (Fin m) ℝ →ₐ[ℝ] ℂ) : MvPolynomial (Fin m) ℝ →+* ℂ)

theorem eval_slice (p : MvPolynomial (Fin (m + 1)) ℝ) (y : Fin m → ℂ) (t : ℂ) :
    (slice p y).eval t = aeval (Fin.cons t y : Fin (m + 1) → ℂ) p := by
  unfold slice
  induction p using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, map_mul]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

theorem coeff_slice (p : MvPolynomial (Fin (m + 1)) ℝ) (y : Fin m → ℂ) (i : ℕ) :
    (slice p y).coeff i = aeval y ((finSuccEquiv ℝ m p).coeff i) := by
  simp [slice]

/-- Roots of a slice of an H-stable homogeneous polynomial. -/
theorem slice_root {p : MvPolynomial (Fin (m + 1)) ℝ} (hom : p.IsHomogeneous (m + 1))
    (hst : HStable p) {y : Fin m → ℂ} {r : ℂ} (hr : (slice p y).IsRoot r) (l : ℂ)
    (hl : ∀ i, 0 < (l * y i).re) : (l * r).re ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  refine hst (fun i ↦ l * (Fin.cons r y : Fin (m + 1) → ℂ) i) ?_ ?_
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa using hpos
    · simpa using hl j
  · rw [aeval_smul_of_isHomogeneous hom, ← eval_slice, hr.eq_zero, mul_zero]

theorem slice_root_real {p : MvPolynomial (Fin (m + 1)) ℝ} (hom : p.IsHomogeneous (m + 1))
    (hst : HStable p) {y : Fin m → ℝ} (hy : ∀ i, 0 < y i) {r : ℂ}
    (hr : (slice p fun i ↦ (y i : ℂ)).IsRoot r) : r.im = 0 ∧ r.re ≤ 0 := by
  have key : ∀ l : ℂ, 0 < l.re → (l * r).re ≤ 0 := by
    intro l hl
    refine slice_root hom hst hr l fun i ↦ ?_
    simpa using mul_pos hl (hy i)
  have h1 := key 1 (by simp)
  simp only [one_mul] at h1
  refine ⟨?_, h1⟩
  by_contra him
  have h2 := key ⟨1, -(r.im * ((|r.re| + 1) / r.im ^ 2))⟩ (by simp)
  have e : ((⟨1, -(r.im * ((|r.re| + 1) / r.im ^ 2))⟩ : ℂ) * r).re = r.re + |r.re| + 1 := by
    simp only [Complex.mul_re]
    field_simp
    ring
  rw [e] at h2
  have := neg_abs_le r.re
  linarith

theorem eval_nonneg_of_coeff_nonneg {q : MvPolynomial (Fin m) ℝ} (hq : ∀ s, 0 ≤ q.coeff s)
    {y : Fin m → ℝ} (hy : ∀ i, 0 < y i) : 0 ≤ eval y q := by
  rw [eval_eq']
  exact sum_nonneg fun d _ ↦ mul_nonneg (hq d) (prod_nonneg fun i _ ↦ pow_nonneg (hy i).le _)

theorem map_eval_eq_slice (p : MvPolynomial (Fin (m + 1)) ℝ) (y : Fin m → ℝ) :
    ((finSuccEquiv ℝ m p).map (eval y)).map (algebraMap ℝ ℂ) = slice p fun i ↦ (y i : ℂ) := by
  rw [Polynomial.map_map, slice]
  congr 1
  ext i <;> simp

theorem capGe_deriv0 {p : MvPolynomial (Fin (m + 1)) ℝ} {c : ℝ} (hp : Good p c) (hc : 0 ≤ c)
    {k : ℕ} (hk : degreeOf 0 p ≤ k) : CapGe (deriv0 p) (c * gurvitsG k) := by
  intro y hy
  set P : Polynomial ℝ := (finSuccEquiv ℝ m p).map (eval y) with hP
  have hY : 0 < ∏ i, y i := prod_pos fun i _ ↦ hy i
  have h := gurvits_poly P k
    ((Polynomial.natDegree_map_le).trans ((natDegree_finSuccEquiv p).le.trans hk))
    (fun i ↦ by
      rw [hP, Polynomial.coeff_map]
      refine eval_nonneg_of_coeff_nonneg (fun s ↦ ?_) hy
      rw [finSuccEquiv_coeff_coeff]
      exact hp.nonneg _)
    (fun r hr ↦ by
      rw [hP, map_eval_eq_slice] at hr
      exact slice_root_real hp.hom hp.stable hy hr)
    (c * ∏ i, y i) (mul_nonneg hc hY.le)
    (fun t ht ↦ by
      rw [hP, ← eval_eq_eval_mv_eval']
      have := hp.cap (Fin.cons t y) (fun i ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using ht
        · simpa using hy j)
      rw [Fin.prod_univ_succ] at this
      simp only [Fin.cons_zero, Fin.cons_succ] at this
      linarith)
  rw [hP, Polynomial.coeff_map] at h
  unfold deriv0
  linarith

theorem deriv0_hom {p : MvPolynomial (Fin (m + 1)) ℝ} (hp : p.IsHomogeneous (m + 1)) :
    (deriv0 p).IsHomogeneous m :=
  hp.finSuccEquiv_coeff_isHomogeneous 1 m (by omega)

/-- The polynomial `s ↦ p(u + s z)`. -/
noncomputable def line (p : MvPolynomial (Fin m) ℝ) (u z : Fin m → ℂ) : Polynomial ℂ :=
  aeval (fun i ↦ Polynomial.C (u i) + Polynomial.C (z i) * Polynomial.X) p

theorem eval_line (p : MvPolynomial (Fin m) ℝ) (u z : Fin m → ℂ) (s : ℂ) :
    (line p u z).eval s = aeval (fun i ↦ u i + z i * s) p := by
  unfold line
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => simp [hp]

/-- Lemma 1 of Laurent–Schrijver: `|p(z)| ≥ |p(Re z)|`. -/
theorem norm_aeval_ge {p : MvPolynomial (Fin m) ℝ} {n : ℕ} (hom : p.IsHomogeneous n)
    (hst : HStable p) (z : Fin m → ℂ) (hz : ∀ i, 0 < (z i).re) :
    ‖aeval (fun i ↦ ((z i).re : ℂ)) p‖ ≤ ‖aeval z p‖ := by
  set u : Fin m → ℂ := fun i ↦ ((z i).re : ℂ) with hu
  set G := line p u (fun i ↦ z i - u i) with hG
  have hG0 : G.coeff 0 = aeval u p := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hG, eval_line]
    simp
  have hne : G.coeff 0 ≠ 0 := by
    rw [hG0]
    exact hst u fun i ↦ by simpa [hu] using hz i
  have hG1 : G.eval 1 = aeval z p := by
    rw [hG, eval_line]
    simp
  have hfac := eq_prod_one_add G hne
  rw [← hG1, ← hG0]
  conv_rhs => rw [hfac]
  rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Polynomial.eval_multiset_prod,
    Multiset.map_map]
  refine le_mul_of_one_le_right (norm_nonneg _) (one_le_norm_multiset_prod _ fun w hw ↦ ?_)
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hw
  have hGne : G ≠ 0 := fun h ↦ hne (by simp [h])
  have hroot : G.eval b = 0 := (Polynomial.mem_roots hGne).1 hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hroot
    exact hne hroot
  rw [hG, eval_line] at hroot
  have hre : (b⁻¹).re ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    refine hst (fun i ↦ b⁻¹ * (u i + (z i - u i) * b)) (fun i ↦ ?_) ?_
    · have : b⁻¹ * (u i + (z i - u i) * b) = b⁻¹ * u i + (z i - u i) := by
        field_simp
      rw [this]
      simp only [hu, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.sub_re, sub_self, add_zero]
      exact mul_pos hpos (hz i)
    · rw [aeval_smul_of_isHomogeneous hom, hroot, mul_zero]
  simp only [Function.comp_apply, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one]
  calc (1 : ℝ) ≤ (1 + -b⁻¹).re := by
        rw [Complex.add_re, Complex.neg_re, Complex.one_re]; linarith
    _ ≤ ‖1 + -b⁻¹‖ := Complex.re_le_norm _

theorem slice_root_re_neg {p : MvPolynomial (Fin (m + 1)) ℝ} (hom : p.IsHomogeneous (m + 1))
    (hst : HStable p) {y : Fin m → ℂ} (hy : ∀ i, 0 < (y i).re) {r : ℂ}
    (hr : (slice p y).IsRoot r) (hr0 : r ≠ 0) : r.re < 0 := by
  have h1 := slice_root hom hst hr 1 (by simpa using hy)
  rw [one_mul] at h1
  refine lt_of_le_of_ne h1 fun hre ↦ ?_
  have him : r.im ≠ 0 := fun h ↦ hr0 (Complex.ext hre h)
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ i, ε * |(y i).im| < (y i).re) ∧ 0 < ε := by
    have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, ε * |(y i).im| < (y i).re := by
      rw [Filter.eventually_all]
      intro i
      have ht : Filter.Tendsto (fun ε : ℝ ↦ ε * |(y i).im|) (nhds 0) (nhds 0) := by
        have hcont : Continuous fun ε : ℝ ↦ ε * |(y i).im| := by fun_prop
        simpa using hcont.tendsto 0
      exact (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (hy i))
    exact (this.and self_mem_nhdsWithin).exists
  have hb : ∀ i, -(ε * |(y i).im|) ≤ ε * (y i).im ∧ -(ε * |(y i).im|) ≤ -ε * (y i).im := by
    intro i
    have h2 := neg_abs_le (y i).im
    have h3 := le_abs_self (y i).im
    constructor <;> nlinarith
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have h2 := slice_root hom hst hr ⟨1, ε⟩ (fun i ↦ by
      simp only [Complex.mul_re]
      have := (hb i).2
      have := hε i
      linarith)
    simp only [Complex.mul_re, hre] at h2
    nlinarith
  · have h2 := slice_root hom hst hr ⟨1, -ε⟩ (fun i ↦ by
      simp only [Complex.mul_re]
      have := (hb i).1
      have := hε i
      linarith)
    simp only [Complex.mul_re, hre] at h2
    nlinarith

theorem aeval_ofReal (p : MvPolynomial (Fin m) ℝ) (w : Fin m → ℝ) :
    aeval (fun i ↦ (w i : ℂ)) p = ((eval w p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem re_multiset_sum_pos (M : Multiset ℂ) (h : ∀ w ∈ M, 0 < w.re) (hM : M ≠ 0) :
    0 < M.sum.re := by
  induction M using Multiset.induction with
  | empty => exact absurd rfl hM
  | cons a M ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    have ha := h a (Multiset.mem_cons_self a M)
    by_cases hM0 : M = 0
    · simp [hM0, ha]
    · have := ih (fun w hw ↦ h w (Multiset.mem_cons_of_mem hw)) hM0
      linarith

theorem deriv0_stable {p : MvPolynomial (Fin (m + 1)) ℝ} {c : ℝ} (hp : Good p c) (hc : 0 < c) :
    HStable (deriv0 p) := by
  intro y hy hzero
  set x : Fin m → ℝ := fun i ↦ (y i).re with hx
  set δ := eval x (deriv0 p) with hδ
  have hδ0 : 0 < δ := by
    have := capGe_deriv0 hp hc.le le_rfl x hy
    exact lt_of_lt_of_le (mul_pos (mul_pos hc (gurvitsG_pos _)) (prod_pos fun i _ ↦ hy i)) this
  set Q := slice p y with hQ
  have hQ1 : Q.coeff 1 = 0 := by rw [hQ, coeff_slice]; exact hzero
  have key : ∀ t : ℝ, 0 < t → δ * t ≤ ‖Q.eval (t : ℂ)‖ := by
    intro t ht
    rw [hQ, eval_slice]
    have hz : ∀ i, 0 < ((Fin.cons (t : ℂ) y : Fin (m + 1) → ℂ) i).re := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using ht
      · simpa using hy j
    refine le_trans ?_ (norm_aeval_ge hp.hom hp.stable _ hz)
    have e : (fun i ↦ (((Fin.cons (t : ℂ) y : Fin (m + 1) → ℂ) i).re : ℂ))
        = fun i ↦ (((Fin.cons t x : Fin (m + 1) → ℝ) i : ℝ) : ℂ) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [hx]
    rw [e, aeval_ofReal, Complex.norm_real, eval_eq_eval_mv_eval']
    refine le_trans ?_ (le_abs_self _)
    set P : Polynomial ℝ := (finSuccEquiv ℝ m p).map (eval x) with hP
    have hcoef : ∀ i, 0 ≤ P.coeff i := fun i ↦ by
      rw [hP, Polynomial.coeff_map]
      refine eval_nonneg_of_coeff_nonneg (fun s ↦ ?_) hy
      rw [finSuccEquiv_coeff_coeff]
      exact hp.nonneg _
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_add_of_pos_right (n := P.natDegree) two_pos)]
    have h1 : P.coeff 1 = δ := by rw [hP, Polynomial.coeff_map]; rfl
    have := Finset.single_le_sum (f := fun i ↦ P.coeff i * t ^ i)
      (fun i _ ↦ mul_nonneg (hcoef i) (pow_nonneg ht.le i))
      (mem_range.2 (by omega : 1 < P.natDegree + 2))
    simpa [h1] using this
  by_cases h0 : Q.coeff 0 = 0
  · -- `Q = X^2 * Q₂`
    have hQ2 : ∀ s, Q.eval s = Q.divX.divX.eval s * s ^ 2 := by
      intro s
      conv_lhs => rw [← Polynomial.divX_mul_X_add Q, ← Polynomial.divX_mul_X_add Q.divX]
      simp [h0, Polynomial.coeff_divX, hQ1]
      ring
    have hle : ∀ t : ℝ, 0 < t → δ ≤ ‖Q.divX.divX.eval (t : ℂ)‖ * t := by
      intro t ht
      have := key t ht
      rw [hQ2, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le] at this
      have ht2 : δ * t ≤ ‖Q.divX.divX.eval (t : ℂ)‖ * t * t := by nlinarith
      exact le_of_mul_le_mul_right ht2 ht
    have hcont : Continuous fun t : ℝ ↦ ‖Q.divX.divX.eval (t : ℂ)‖ * t :=
      ((Q.divX.divX.continuous.comp Complex.continuous_ofReal).norm).mul continuous_id
    have hlim : δ ≤ ‖Q.divX.divX.eval ((0 : ℝ) : ℂ)‖ * 0 := by
      refine ge_of_tendsto ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht using hle t ht
    linarith
  · have hfac := eq_prod_one_add Q h0
    have hc1 := congrArg (fun q : Polynomial ℂ ↦ q.coeff 1) hfac
    have h2 := (coeff_prod_one_add (Q.roots.map fun b ↦ -b⁻¹)).2
    rw [Multiset.map_map] at h2
    simp only [Function.comp_def] at h2
    simp only [Polynomial.coeff_C_mul, h2, hQ1] at hc1
    have hsum : (Q.roots.map fun b ↦ -b⁻¹).sum = 0 := by
      rcases mul_eq_zero.1 hc1.symm with h | h
      · exact absurd h h0
      · exact h
    by_cases hroots : Q.roots = 0
    · -- `Q` is constant
      rw [hroots] at hfac
      simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at hfac
      have := key ((‖Q.coeff 0‖ + 1) / δ) (by positivity)
      rw [hfac, Polynomial.eval_C, mul_div_cancel₀ _ hδ0.ne'] at this
      simp only [Polynomial.coeff_C_zero] at this
      linarith
    · have hQne : Q ≠ 0 := fun h ↦ h0 (by simp [h])
      have hpos := re_multiset_sum_pos (Q.roots.map fun b ↦ -b⁻¹) (fun w hw ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hw
        have hroot : Q.IsRoot b := (Polynomial.mem_roots hQne).1 hb
        have hb0 : b ≠ 0 := by
          rintro rfl
          rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at hroot
          exact h0 hroot
        have hre := slice_root_re_neg hp.hom hp.stable hy hroot hb0
        rw [Complex.neg_re, Complex.inv_re]
        have : 0 < Complex.normSq b := Complex.normSq_pos.2 hb0
        have : b.re / Complex.normSq b < 0 := div_neg_of_neg_of_pos hre this
        linarith) (by simpa using hroots)
      rw [hsum] at hpos
      simp at hpos

/-- Theorem 1 of Laurent–Schrijver. -/
theorem Good.deriv0 {p : MvPolynomial (Fin (m + 1)) ℝ} {c : ℝ} (hp : Good p c) (hc : 0 < c)
    {k : ℕ} (hk : degreeOf 0 p ≤ k) : Good (deriv0 p) (c * gurvitsG k) :=
  ⟨deriv0_hom hp.hom, fun s ↦ by rw [coeff_deriv0]; exact hp.nonneg _,
    deriv0_stable hp hc, capGe_deriv0 hp hc.le hk⟩

theorem Good.coeff_ones_ge (d : ℕ) : ∀ {m : ℕ} {p : MvPolynomial (Fin m) ℝ} {c : ℝ},
    Good p c → 0 < c → (∀ j, degreeOf j p ≤ d) →
    c * ∏ i : Fin m, gurvitsG (min (i.val + 1) d) ≤ p.coeff (ones m) := by
  intro m
  induction m with
  | zero =>
    intro p c hp _ _
    have h := hp.cap (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    have e : ones 0 = 0 := by ext i; exact i.elim0
    have e2 : eval (fun i : Fin 0 ↦ i.elim0) p = p.coeff 0 := by
      rw [eval_eq]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        exact absurd (Subsingleton.elim b 0) hb
      · intro h0
        simp [notMem_support_iff.1 h0]
    simpa [e, e2] using h
  | succ m ih =>
    intro p c hp hc hd
    have hk : degreeOf 0 p ≤ min (m + 1) d :=
      le_min (degreeOf_le_of_isHomogeneous hp.hom 0) (hd 0)
    have h := ih (hp.deriv0 hc hk) (mul_pos hc (gurvitsG_pos _))
      (fun j ↦ (degreeOf_deriv0_le p j).trans (hd _))
    rw [coeff_deriv0, cons_ones] at h
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc _ = c * gurvitsG (min (m + 1) d) * ∏ i : Fin m, gurvitsG (min (i.val + 1) d) := by ring
      _ ≤ _ := h

end LatinAsymptotics
