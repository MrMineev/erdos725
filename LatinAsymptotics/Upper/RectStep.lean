import LatinAsymptotics.Upper.RectQ
import LatinAsymptotics.Upper.FrameDense
import LatinAsymptotics.Inter.Bound

/-!
# One more row of a Latin rectangle: the dense row bound

`ln L(k+1, n) - ln L(k, n) ≤ n(ln d - 1) + ln d - ½ ln n + 137 n/d` for `d = n - k ≥ 4`.

The proof is that of the dense row bound for Latin squares, applied to the last row of a uniformly
random `(k+1) × n` Latin rectangle; the `4`-cycle count is bounded by `sum_rect_QR_le`.
-/

open Finset

namespace LatinAsymptotics

open RowConst

variable {k n : ℕ}

/-- The first `k` rows. -/
abbrev initR (X : Rect (k + 1) n) : Rect k n := (rectSuccEquiv X).1

/-- The last row, as a permutation. -/
noncomputable def lastEquiv (X : Rect (k + 1) n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (X.1 (Fin.last k)) (Finite.injective_iff_bijective.1 (X.2.1 _))

@[simp] theorem lastEquiv_apply (X : Rect (k + 1) n) (c : Fin n) :
    lastEquiv X c = X.1 (Fin.last k) c := rfl

theorem leftover_adj_last (X : Rect (k + 1) n) (c : Fin n) :
    (leftover (initR X).1).Adj c (X.1 (Fin.last k) c) :=
  fun i h ↦ (rectSuccEquiv X).2.2.2 i c h.symm

/-- Free for the whole rectangle = free for the first `k` rows and not used by the last row. -/
theorem free_iff (X : Rect (k + 1) n) (c w : Fin n) :
    (∀ i, X.1 i c ≠ w) ↔ (leftover (initR X).1).Adj c w ∧ X.1 (Fin.last k) c ≠ w :=
  Fin.forall_fin_succ'

/-- **Gibbs' inequality for one more row.** -/
theorem log_L_succ_le (Q : Rect k n → (Fin n → Fin n) → ℝ) (h0 : ∀ M σ, 0 ≤ Q M σ)
    (h1 : ∀ M, ∑ σ, Q M σ ≤ 1) (hpos : ∀ (M : Rect k n) (σ : Ext M.1), 0 < Q M σ.1) :
    Real.log (Erdos725.L (k + 1) n)
      ≤ Real.log (Erdos725.L k n)
        + (∑ X : Rect (k + 1) n, -Real.log (Q (initR X) (X.1 (Fin.last k))))
          / Erdos725.L (k + 1) n := by
  have hL : Erdos725.L (k + 1) n = Fintype.card (Rect (k + 1) n) := Nat.card_eq_fintype_card
  have hLk : Erdos725.L k n = Fintype.card (Rect k n) := Nat.card_eq_fintype_card
  rcases isEmpty_or_nonempty (Rect (k + 1) n) with h | h
  · rw [hL]
    simp only [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, univ_eq_empty, sum_empty,
      div_zero, add_zero]
    exact Real.log_natCast_nonneg _
  · have hne : Nonempty (Rect k n) := ⟨initR h.some⟩
    have hK : (0 : ℝ) < Fintype.card (Rect k n) := by exact_mod_cast Fintype.card_pos
    have hsub : ∀ M : Rect k n, ∑ y : Ext M.1, Q M y.1 ≤ 1 := by
      intro M
      classical
      refine le_trans ?_ (h1 M)
      rw [← Finset.sum_subtype (univ.filter fun σ : Fin n → Fin n ↦
        Function.Injective σ ∧ ∀ i j, σ j ≠ M.1 i j) (by simp) (fun σ ↦ Q M σ)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ ↦ h0 M σ
    have hsum : ∑ X : Rect (k + 1) n,
        Q (initR X) (X.1 (Fin.last k)) / Fintype.card (Rect k n) ≤ 1 := by
      rw [Fintype.sum_equiv rectSuccEquiv
        (fun X ↦ Q (initR X) (X.1 (Fin.last k)) / Fintype.card (Rect k n))
        (fun p ↦ Q p.1 p.2.1 / Fintype.card (Rect k n)) (fun X ↦ rfl), Fintype.sum_sigma]
      calc ∑ M : Rect k n, ∑ y : Ext M.1, Q M y.1 / (Fintype.card (Rect k n) : ℝ)
          ≤ ∑ _M : Rect k n, 1 / (Fintype.card (Rect k n) : ℝ) := by
            refine sum_le_sum fun M _ ↦ ?_
            rw [← sum_div]
            exact div_le_div_of_nonneg_right (hsub M) hK.le
        _ = 1 := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            field_simp
    have hW : ∀ X : Rect (k + 1) n,
        0 < Q (initR X) (X.1 (Fin.last k)) / Fintype.card (Rect k n) :=
      fun X ↦ div_pos (hpos _ (rectSuccEquiv X).2) hK
    have := gibbs_uniform _ hW hsum
    rw [hL, hLk]
    refine this.trans (le_of_eq ?_)
    have hN : (0 : ℝ) < Fintype.card (Rect (k + 1) n) := by exact_mod_cast Fintype.card_pos
    have e : ∀ X : Rect (k + 1) n,
        -Real.log (Q (initR X) (X.1 (Fin.last k)) / Fintype.card (Rect k n))
          = Real.log (Fintype.card (Rect k n)) + -Real.log (Q (initR X) (X.1 (Fin.last k))) :=
      fun X ↦ by
        have := Real.log_div (x := Q (initR X) (X.1 (Fin.last k)))
          (hpos _ (rectSuccEquiv X).2).ne' hK.ne'
        rw [this]; ring
    simp_rw [e]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, add_div]
    field_simp

/-- The `4`-cycle count of the dense row bound is `QR`. -/
theorem sum_cw_eq_QR (X : Rect (k + 1) n) :
    ∑ u, ∑ w ∈ ((leftover (initR X).1).nbrC u).erase (X.1 (Fin.last k) u),
        ((leftover (initR X).1).cw (lastEquiv X) u w : ℝ)
      = QR X (Fin.last k) := by
  classical
  unfold QR
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  rw [← univ_inter (((leftover (initR X).1).nbrC u).erase (X.1 (Fin.last k) u)),
    ← sum_ite_mem]
  refine sum_congr rfl fun w _ ↦ ?_
  unfold BGraph.cw
  rw [← univ_inter ((((((leftover (initR X).1).nbrC u).erase ((lastEquiv X) u)).image
      (lastEquiv X).symm).erase ((lastEquiv X).symm w))
    ∩ (((leftover (initR X).1).nbrS w).erase u).erase ((lastEquiv X).symm w)),
    ← filter_mem_eq_inter, ← sum_boole]
  have key : ∀ x, freeInd X u w * freeInd X x w * freeInd X u (X.1 (Fin.last k) x)
      = if w ∈ ((leftover (initR X).1).nbrC u).erase (X.1 (Fin.last k) u) ∧
          x ∈ (image (⇑(lastEquiv X).symm) (((leftover (initR X).1).nbrC u).erase
                ((lastEquiv X) u))).erase ((lastEquiv X).symm w) ∩
              (((leftover (initR X).1).nbrS w).erase u).erase ((lastEquiv X).symm w)
        then 1 else 0 := by
    intro x
    have hiff : (w ∈ ((leftover (initR X).1).nbrC u).erase (X.1 (Fin.last k) u) ∧
          x ∈ (image (⇑(lastEquiv X).symm) (((leftover (initR X).1).nbrC u).erase
                ((lastEquiv X) u))).erase ((lastEquiv X).symm w) ∩
              (((leftover (initR X).1).nbrS w).erase u).erase ((lastEquiv X).symm w))
        ↔ ((∀ i, X.1 i u ≠ w) ∧ (∀ i, X.1 i x ≠ w) ∧ ∀ i, X.1 i u ≠ X.1 (Fin.last k) x) := by
      rw [free_iff, free_iff, free_iff]
      have hs : ∀ y, x = (lastEquiv X).symm y ↔ X.1 (Fin.last k) x = y := fun y ↦ by
        rw [Equiv.eq_symm_apply]; rfl
      simp only [mem_erase, mem_inter, mem_image, BGraph.nbrC, BGraph.nbrS, mem_filter, mem_univ,
        true_and, lastEquiv_apply, ne_eq, hs]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, a, ⟨h4, h5⟩, h8⟩, -, h6, h7⟩
        have ha : X.1 (Fin.last k) x = a := (hs a).1 h8.symm
        subst ha
        exact ⟨⟨h2, fun h ↦ h1 h.symm⟩, ⟨h7, h3⟩, h5, fun h ↦ h4 h.symm⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
        have hxu : x ≠ u := fun h ↦ h6 (by rw [h])
        exact ⟨⟨fun h ↦ h2 h.symm, h1⟩, ⟨h4, X.1 (Fin.last k) x,
          ⟨fun h ↦ h6 h.symm, h5⟩, ((hs _).2 rfl).symm⟩, h4, hxu, h3⟩
    rw [if_congr hiff rfl rfl]
    by_cases c1 : ∀ i, X.1 i u ≠ w <;> by_cases c2 : ∀ i, X.1 i x ≠ w <;>
      by_cases c3 : ∀ i, X.1 i u ≠ X.1 (Fin.last k) x <;> simp [freeInd, c1, c2, c3]
  simp_rw [key]
  by_cases hw : w ∈ ((leftover (initR X).1).nbrC u).erase (X.1 (Fin.last k) u) <;> simp [hw]

theorem c0_le (X : Rect (k + 1) n) (u : Fin n) :
    (leftover (initR X).1).c0 (lastEquiv X) u ≤ n - k - 1 := by
  refine (card_le_card inter_subset_left).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem, leftover_nbrC_card (initR X).2]
  exact mem_filter.2 ⟨mem_univ _, leftover_adj_last X u⟩

/-- `dense_cost_le` for the column `u` of the last row of a Latin rectangle. -/
theorem dense_cost_le_rect (X : Rect (k + 1) n) (hd : 4 ≤ n - k) (u : Fin n) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {c : ℝ} (hc : 0 < c) :
    (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x
      ≤ 2 * beta (1 - x) (n - k) - beta (1 - x) n + Real.log c - 1
        + 1 / c * (PhiD (1 - x) (n - k) n
          + (leftover (initR X).1).c0 (lastEquiv X) u * a0D (1 - x) (n - k) n
          + (∑ w ∈ ((leftover (initR X).1).nbrC u).erase (X.1 (Fin.last k) u),
                ((leftover (initR X).1).cw (lastEquiv X) u w : ℝ))
              * aD (1 - x) (n - k) n) := by
  set G := leftover (initR X).1
  have hadj : ∀ c, G.Adj c (lastEquiv X c) := leftover_adj_last X
  have h := G.dense_cost_le (lastEquiv X) u hadj (d := n - k) hd
    (leftover_nbrC_card (initR X).2) (leftover_nbrS_card (initR X).2)
    (s := 1 - x) (by linarith) (by linarith) hc
  rw [sub_sub_cancel, Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  rw [Guess.costAt_eq_Eb]
  refine Eb_congr x _ fun B hB ↦ ?_
  have hu : u ∉ B := fun h ↦ (mem_erase.1 (hB h)).1 rfl
  have := (G.rowGuess_cost (σ := X.1 (Fin.last k)) (X.2.1 _) hadj hu).2
  rw [this]
  rfl

theorem sum_dense_le_pointwise_rect (X : Rect (k + 1) n) (hd : 4 ≤ n - k) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {c : ℝ} (hc : 0 < c) :
    ∑ u, (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x
      ≤ n * (2 * beta (1 - x) (n - k) - beta (1 - x) n + Real.log c - 1)
        + 1 / c * (n * PhiD (1 - x) (n - k) n
          + (∑ u, ((leftover (initR X).1).c0 (lastEquiv X) u : ℝ)) * a0D (1 - x) (n - k) n
          + QR X (Fin.last k) * aD (1 - x) (n - k) n) := by
  refine (sum_le_sum fun u _ ↦ dense_cost_le_rect X hd u hx0 hx1 hc).trans (le_of_eq ?_)
  rw [← sum_cw_eq_QR]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_mul, ← sum_mul]

/-- The dense row bound at time `x`, summed over the columns and all `(k+1) × n` rectangles. -/
theorem sum_dense_le_rect (hd : 4 ≤ n - k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ X : Rect (k + 1) n, ∑ u, (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x
      ≤ Erdos725.L (k + 1) n * denseF (n - k) n (1 - x) := by
  have hL : (Erdos725.L (k + 1) n : ℝ) = Fintype.card (Rect (k + 1) n) := by
    rw [show Erdos725.L (k + 1) n = Fintype.card (Rect (k + 1) n) from Nat.card_eq_fintype_card]
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) ≤ 1 - x := by linarith
  have hs1 : (1 : ℝ) - x ≤ 1 := by linarith
  have hdn : (((n - k : ℕ) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have ha0 := a0D_nonneg hs0 hs1 (show 2 ≤ n - k by omega) hdn
  have ha := aD_nonneg hs0 hs1 (show 3 ≤ n - k by omega) hdn
  have hΨ : 0 < PsiD (1 - x) (n - k) n :=
    PsiD_pos (by linarith) (by linarith) (by omega) (Nat.sub_le n k)
  set Ψ := PsiD (1 - x) (n - k) n with hΨdef
  have hinv : 0 ≤ 1 / Ψ := (one_div_pos.2 hΨ).le
  have hd4 : (4 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hd
  have hQ : ∑ X : Rect (k + 1) n, QR X (Fin.last k)
      ≤ (((n - k : ℕ) : ℝ) ^ 3 + ((n - k : ℕ) : ℝ) ^ 2) * Erdos725.L (k + 1) n := by
    refine (sum_rect_QR_le (by omega) hn (Fin.last k)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h1 : ((n - (k + 1) : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 1 := by
      rw [show n - (k + 1) = n - k - 1 by omega, Nat.cast_sub (by omega)]; simp
    rw [h1]
    nlinarith [sq_nonneg (((n - k : ℕ) : ℝ) - 1)]
  have hQ0 : ∀ X : Rect (k + 1) n, ∑ u, ((leftover (initR X).1).c0 (lastEquiv X) u : ℝ)
      ≤ n * (((n - k : ℕ) : ℝ) - 1) := by
    intro X
    have h : ∀ u ∈ (univ : Finset (Fin n)),
        ((leftover (initR X).1).c0 (lastEquiv X) u : ℝ) ≤ ((n - k : ℕ) : ℝ) - 1 := by
      intro u _
      have := c0_le X u
      have h' : ((leftover (initR X).1).c0 (lastEquiv X) u : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'
      simpa using h'
    have := sum_le_sum h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  refine (sum_le_sum fun X _ ↦ sum_dense_le_pointwise_rect X hd hx0 hx1 hΨ).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hL, ← mul_sum, sum_add_distrib,
    sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hL, ← sum_mul, ← sum_mul]
  have hA : (∑ X : Rect (k + 1) n, ∑ u, ((leftover (initR X).1).c0 (lastEquiv X) u : ℝ))
        * a0D (1 - x) (n - k) n
      ≤ (Erdos725.L (k + 1) n * (n * (((n - k : ℕ) : ℝ) - 1))) * a0D (1 - x) (n - k) n := by
    refine mul_le_mul_of_nonneg_right ?_ ha0
    refine (sum_le_sum fun X _ ↦ hQ0 X).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← hL]
  have hB := mul_le_mul_of_nonneg_right hQ ha
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hA
    (Erdos725.L (k + 1) n * (n * PhiD (1 - x) (n - k) n))) hB) hinv
  have hid : 1 / Ψ * (Erdos725.L (k + 1) n * (n * PhiD (1 - x) (n - k) n)
        + (Erdos725.L (k + 1) n * (n * (((n - k : ℕ) : ℝ) - 1))) * a0D (1 - x) (n - k) n
        + (((n - k : ℕ) : ℝ) ^ 3 + ((n - k : ℕ) : ℝ) ^ 2) * Erdos725.L (k + 1) n
          * aD (1 - x) (n - k) n)
      = Erdos725.L (k + 1) n * n := by
    have e : Erdos725.L (k + 1) n * (n * PhiD (1 - x) (n - k) n)
        + (Erdos725.L (k + 1) n * (n * (((n - k : ℕ) : ℝ) - 1))) * a0D (1 - x) (n - k) n
        + (((n - k : ℕ) : ℝ) ^ 3 + ((n - k : ℕ) : ℝ) ^ 2) * Erdos725.L (k + 1) n
          * aD (1 - x) (n - k) n = Erdos725.L (k + 1) n * n * Ψ := by
      rw [hΨdef]; unfold PsiD; field_simp
    rw [e]; field_simp
  have hF : denseF (n - k) n (1 - x)
      = n * (2 * beta (1 - x) (n - k) - beta (1 - x) n + Real.log Ψ) := rfl
  rw [hF]
  linarith

/-- The dense row bound integrated over the time. -/
theorem sum_integral_dense_le_rect (hd : 4 ≤ n - k) :
    ∑ X : Rect (k + 1) n, ∑ u, ∫ x in (0 : ℝ)..1,
        (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x
      ≤ Erdos725.L (k + 1) n * denseRow n (n - k) := by
  have hdn : n - k ≤ n := Nat.sub_le _ _
  have hint : ∀ (X : Rect (k + 1) n) (u : Fin n), IntervalIntegrable
      ((leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u) MeasureTheory.volume 0 1 :=
    fun X u ↦ (Guess.costAt_continuous _ _ _).intervalIntegrable _ _
  have hin : ∀ X : Rect (k + 1) n, Continuous fun x : ℝ ↦ ∑ u,
      (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x :=
    fun X ↦ continuous_finsetSum _ fun u _ ↦ Guess.costAt_continuous _ _ _
  have e : (∑ X : Rect (k + 1) n, ∑ u, ∫ x in (0 : ℝ)..1,
        (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x)
      = ∫ x in (0 : ℝ)..1, ∑ X : Rect (k + 1) n, ∑ u,
        (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x := by
    rw [intervalIntegral.integral_finsetSum fun X _ ↦ (hin X).intervalIntegrable _ _]
    exact sum_congr rfl fun X _ ↦
      (intervalIntegral.integral_finsetSum fun u _ ↦ hint X u).symm
  have hcont : ContinuousOn (fun x : ℝ ↦ denseF (n - k) n (1 - x)) (Set.Icc 0 1) :=
    (denseF_continuousOn (by omega) hdn).comp (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hmono : (∫ x in (0 : ℝ)..1, ∑ X : Rect (k + 1) n, ∑ u,
        (leftover (initR X).1).rowGuess.costAt (X.1 (Fin.last k)) u x)
      ≤ ∫ x in (0 : ℝ)..1, (Erdos725.L (k + 1) n : ℝ) * denseF (n - k) n (1 - x) := by
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_
      fun x hx ↦ sum_dense_le_rect hd hx.1 hx.2
    · exact (continuous_finsetSum _ fun X _ ↦ hin X).intervalIntegrable _ _
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      exact (continuousOn_const.mul hcont).integrableOn_compact isCompact_Icc
  rw [e]
  refine hmono.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (denseF (n - k) n) 1]
  simp only [sub_self, sub_zero]
  exact mul_le_mul_of_nonneg_left (integral_denseF_le hd hdn) (Nat.cast_nonneg _)

/-- **One more row**: `ln L(k+1, n) ≤ ln L(k, n) + n(ln d - 1) + ln d - ½ ln n + 137 n/d`,
`d = n - k ≥ 4`. -/
theorem log_L_succ_le_denseRow (hd : 4 ≤ n - k) :
    Real.log (Erdos725.L (k + 1) n) ≤ Real.log (Erdos725.L k n) + denseRow n (n - k) := by
  classical
  have key : ∀ M : Rect k n, ∃ Q : (Fin n → Fin n) → ℝ, (∀ σ, 0 ≤ Q σ) ∧ ∑ σ, Q σ ≤ 1 ∧
      ∀ σ : Ext M.1, 0 < Q σ.1 ∧
        -Real.log (Q σ.1) = ∑ u, ∫ x in (0 : ℝ)..1, (leftover M.1).rowGuess.costAt σ.1 u x := by
    intro M
    obtain ⟨Q, h0, h1, h2⟩ := exists_timed_rule 1 (fun i ↦ (i : ℝ))
      (fun a b h ↦ Nat.cast_le.2 h) (by simp) (by simp) (fun _ ↦ (leftover M.1).rowGuess)
      (univ.filter fun σ : Fin n → Fin n ↦ Function.Injective σ ∧ ∀ i j, σ j ≠ M.1 i j)
      (fun i _ σ hσ u R hu ↦ ((leftover M.1).rowGuess_cost (mem_filter.1 hσ).2.1
        (fun c i h ↦ (mem_filter.1 hσ).2.2 i c h.symm) hu).1)
    refine ⟨Q, h0, h1, fun σ ↦ ?_⟩
    have := h2 σ.1 (mem_filter.2 ⟨mem_univ _, σ.2⟩)
    refine ⟨this.1, this.2.trans ?_⟩
    simp [Guess.costAt]
  choose Q hQ0 hQ1 hQ using key
  have h := log_L_succ_le Q hQ0 hQ1 fun M σ ↦ (hQ M σ).1
  have hLpos : (0 : ℝ) < Erdos725.L (k + 1) n := L_pos_of_le (by omega)
  refine h.trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ hLpos, mul_comm]
  refine le_trans (le_of_eq ?_) (sum_integral_dense_le_rect hd)
  exact sum_congr rfl fun X _ ↦ (hQ (initR X) (rectSuccEquiv X).2).2

end LatinAsymptotics
