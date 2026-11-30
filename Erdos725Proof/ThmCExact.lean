/-
Copyright (c) 2026 The Erdos725 Project. All rights reserved.
-/
import Erdos725Proof.ThmCDefs

/-!
# Section 9 (`sec:thmC`): exact level identities

The exact identities of the paper's Section 9 (`eq:abar`, `eq:rJ`, `lem:tau` and
`lem:79(iii)`), expressed in the directed probability quantities of `ThmCDefs`.
-/

namespace Erdos725Proof.ThmC

open Finset Real
open LatinAsymptotics.Switching Erdos725Proof.Setting

variable {m n : ℕ} (hn3 : 3 ≤ n)

/-- `Link tA ⟨J⟩ ⟨J⟩ tA` has the same count as `cT`. -/
theorem cnt_link_mixed {J : ℕ} (hJ : J ≤ n - 2) :
    cnt (m := m) J (fun R : PRect m n ↦
        Link R (top (two_le hn3)) ⟨J, by omega⟩ ⟨J, by omega⟩ (top (two_le hn3)))
      = cT m n hn3 J := by
  have hJn : J < n := by omega
  have hy1 : (⟨J, hJn⟩ : Fin n) ≠ top (two_le hn3) := by
    intro e; have := congrArg Fin.val e; simp only [top_val] at this; omega
  have t1 : top (two_le hn3) ≠ top' (two_le hn3) := top_ne_top' _
  unfold cT
  have h1 : J ≤ (top (two_le hn3)).val := by simp only [top_val]; omega
  have h2 : J ≤ (top' (two_le hn3)).val := by simp only [top'_val]; omega
  exact cnt_link_free h1 le_rfl le_rfl h1 h1 h2 h1 h2 hy1.symm hy1 t1 t1

/-- `prob_J(Link tA ⟨J⟩ ⟨J⟩ tA) = tp_J`. -/
theorem prob_link_mixed {J : ℕ} (hJ : J ≤ n - 2) :
    prob J (fun R : PRect m n ↦
        Link R (top (two_le hn3)) ⟨J, by omega⟩ ⟨J, by omega⟩ (top (two_le hn3)))
      = tp m n hn3 J := by
  unfold prob tp cardOm
  rw [cnt_link_mixed hn3 hJ]

/-- **Lemma `eq:abar`, the `ā`-recursion.** For `J + 1 < n`,
`ā_{J+1} = d/n + ((J+1)/n)·tp_J/ā_J`. -/
theorem abar_rec {J : ℕ} (hJ : J + 1 < n) (hm : m < n) :
    Setting.abar m n (J + 1)
      = ((n : ℝ) - m) / n + ((J : ℝ) + 1) / n * tp m n hn3 J / Setting.abar m n J := by
  have hpos' : 0 < (Om m n (J + 1)).card := card_Om_pos hm (J + 1) (by omega)
  have hJn : J < n := by omega
  have occr := Setting.occ_recursion (m := m) (n := n) (J := J) hJ
    (x := ⟨J, hJn⟩) rfl (f := top (two_le hn3)) (s := top (two_le hn3))
    (by simp only [top_val]; omega) (by simp only [top_val]; omega) hpos'
  rw [prob_link_mixed hn3 (by omega)] at occr
  have e2 : prob (J + 1) (Occ (m := m) ⟨J + 1, hJ⟩ ⟨J + 1, hJ⟩)
      = prob (J + 1) (Occ (m := m) (top (two_le hn3)) (top (two_le hn3))) := by
    have hA : J + 1 ≤ (top (two_le hn3)).val := by simp only [top_val]; omega
    unfold prob
    rw [cnt_occ_free (J := J + 1) (c := ⟨J + 1, hJ⟩) (c₁ := top (two_le hn3))
      (s := ⟨J + 1, hJ⟩) (s₁ := top (two_le hn3)) le_rfl hA le_rfl hA]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [Setting.abar_eq (x := ⟨J + 1, hJ⟩) rfl hpos', e2, occr]
  push_cast
  field_simp
  ring

/-- `r_J` recursion (`eq:rJ`): `r_{J+1} = 1 + ((J+1)ρ/n²)·w_J/r_J`. -/
theorem rJ_rec {J : ℕ} (hJ : J + 1 < n) (hm0 : 0 < m) (hm : m < n) :
    rJ m n (J + 1)
      = 1 + ((J : ℝ) + 1) * rho m n * wJ m n hn3 J / ((n : ℝ) ^ 2 * rJ m n J) := by
  have hpos : 0 < (Om m n J).card := card_Om_pos hm J (by omega)
  have hn' : (0 : ℝ) < n := by positivity
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  have hpos' : 0 < (Om m n (J + 1)).card := card_Om_pos hm (J + 1) (by omega)
  have hā : Setting.abar m n J ≠ 0 := by unfold abar; positivity
  have hm0' : (m : ℝ) ≠ 0 := by positivity
  have hd' : (n : ℝ) - m ≠ 0 := hd.ne'
  have hN : ((Om m n J).card : ℝ) ≠ 0 := by positivity
  unfold rJ
  rw [abar_rec hn3 hJ hm]
  unfold wJ tp rho taub cardOm
  field_simp
  try ring

/-- **Lemma `lem:tau`, ungrouped (T)-form.** For `J ≤ n − 3`,
`n·(n−1)²·tp_{J+1} = md + (J+1)·(−d·tp_J + n·up_J − n(n−1)·dp_J)/ā_J`. -/
theorem tau_rec {J : ℕ} (hJ : J ≤ n - 3) (hm : m < n) :
    (n : ℝ) * ((n : ℝ) - 1) ^ 2 * tp m n hn3 (J + 1)
      = (m : ℝ) * ((n : ℝ) - m)
        + ((J : ℝ) + 1) * (-((n : ℝ) - m) * tp m n hn3 J
            + (n : ℝ) * up m n hn3 J
            - (n : ℝ) * ((n : ℝ) - 1) * dp m n hn3 J) / Setting.abar m n J := by
  have hpos : 0 < (Om m n J).card := card_Om_pos hm J (by omega)
  have hpos' : 0 < (Om m n (J + 1)).card := card_Om_pos hm (J + 1) (by omega)
  have hN' : ((Om m n (J + 1)).card : ℝ) ≠ 0 := by positivity
  have hN : ((Om m n J).card : ℝ) ≠ 0 := by positivity
  have hā : Setting.abar m n J ≠ 0 := by unfold abar; positivity
  have key := tau_ident (m := m) (n := n) hn3 (J := J) hJ
  rw [← sub_eq_zero] at key ⊢
  have e : (n : ℝ) * ((n : ℝ) - 1) ^ 2 * tp m n hn3 (J + 1)
      - ((m : ℝ) * ((n : ℝ) - m)
        + ((J : ℝ) + 1) * (-((n : ℝ) - m) * tp m n hn3 J
            + (n : ℝ) * up m n hn3 J
            - (n : ℝ) * ((n : ℝ) - 1) * dp m n hn3 J) / Setting.abar m n J)
      = ((n : ℝ) * ((n : ℝ) - 1) ^ 2 * (cT m n hn3 (J + 1) : ℝ)
          - (m : ℝ) * ((n : ℝ) - m) * ((Om m n (J + 1)).card : ℝ)
          - ((J : ℝ) + 1) * (-(((n : ℝ) - m) * (cT m n hn3 J : ℝ)) + (n : ℝ) * (cU m n hn3 J : ℝ)
            - (n : ℝ) * ((n : ℝ) - 1) * ((cW m n hn3 J : ℝ) - (cU m n hn3 J : ℝ))))
        / ((Om m n (J + 1)).card : ℝ) := by
    unfold dp tp up wp cardOm abar
    field_simp
    ring
  rw [e, key, zero_div]

/-- **Lemma `lem:79(iii)`, the `D`-identity.** For `J ≤ n − 3` and a matched column
`x`, `(n−J−2)·dp_J = tp_J − vp_J − vq_J − J·dpm_J(x)`. -/
theorem dp_ident {J : ℕ} (hJ : J ≤ n - 3) (hm : m < n) {x : Fin n} (hx : x.val < J) :
    ((n : ℝ) - J - 2) * dp m n hn3 J
      = tp m n hn3 J - vp m n hn3 J - vq m n hn3 J - (J : ℝ) * dpm m n hn3 J x := by
  have t1 : top (two_le hn3) ≠ top' (two_le hn3) := top_ne_top' _
  have hA : J ≤ (top (two_le hn3)).val := by simp only [top_val]; omega
  have hB : J ≤ (top' (two_le hn3)).val := by simp only [top'_val]; omega
  have hC : J ≤ (top'' hn3).val := by simp only [top''_val]; omega
  have hCA : top'' hn3 ≠ top (two_le hn3) := top''_ne_top _
  have hCB : top'' hn3 ≠ top' (two_le hn3) := top''_ne_top' _
  have hPM : ∀ y : Fin n, y.val < J →
      cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
          (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ y (top'' hn3) R)
        = cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
          (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ x (top'' hn3) R) := by
    intro y hy
    have h := cnt_link_occ_swap (m := m) (J := J) (x := x) (x' := y) hx hy hA hB hA hB
      (v := y) (g := top'' hn3)
    rw [Equiv.swap_apply_right, swap_apply_ge hx hy hC] at h
    exact h.symm
  have hQM : ∀ y : Fin n, y.val < J →
      cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
          (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ y (top' (two_le hn3)) R)
        = cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
          (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ x (top' (two_le hn3)) R) := by
    intro y hy
    have h := cnt_link_occ_swap (m := m) (J := J) (x := x) (x' := y) hx hy hA hB hA hB
      (v := y) (g := top' (two_le hn3))
    rw [Equiv.swap_apply_right, swap_apply_ge hx hy hB] at h
    exact h.symm
  have key := sum_cnt_link_diff (m := m) J hA hB hC t1 hCA hCB _ _ hPM hQM
  have hpos : 0 < (Om m n J).card := card_Om_pos hm J (by omega)
  have hN : ((Om m n J).card : ℝ) ≠ 0 := by positivity
  have h2 : ((n - J - 2 : ℕ) : ℝ) = (n : ℝ) - J - 2 := by
    have : J + 2 ≤ n := by omega
    rw [show n - J - 2 = n - (J + 2) by omega, Nat.cast_sub this]
    push_cast
    ring
  have keyR := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at keyR
  rw [h2] at keyR
  set PM := (cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
      (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ x (top'' hn3) R) : ℝ) with hPMd
  set QM := (cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
      (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ x (top' (two_le hn3)) R) : ℝ) with hQMd
  have e : ((n : ℝ) - J - 2) * dp m n hn3 J
      - (tp m n hn3 J - vp m n hn3 J - vq m n hn3 J - (J : ℝ) * dpm m n hn3 J x)
      = (((n : ℝ) - J - 2) * ((cW m n hn3 J : ℝ) - (cU m n hn3 J : ℝ))
          - ((cT m n hn3 J : ℝ) - (cV m n hn3 J : ℝ) - (cV' m n hn3 J : ℝ)
            - (J : ℝ) * (PM - QM))) / ((Om m n J).card : ℝ) := by
    unfold dp dpm tp vp vq wp up cardOm
    field_simp
    ring
  rw [← sub_eq_zero, e, div_eq_zero_iff]
  left
  unfold cW cU cV cV' cT
  linarith [keyR]

/-- `J = 0` occupation probability: `prob_0(Occ tA tA) = m/n`. -/
theorem prob_occ_zero (hn3 : 3 ≤ n) (hN : 0 < (Om m n 0).card) :
    prob 0 (Occ (m := m) (top (two_le hn3)) (top (two_le hn3))) = (m : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by positivity
  have hN' : ((Om m n 0).card : ℝ) ≠ 0 := by positivity
  have hsum := sum_cnt_occ (m := m) 0 (top (two_le hn3))
  have hall : ∀ c : Fin n, cnt (m := m) 0 (Occ c (top (two_le hn3)))
      = cnt (m := m) 0 (Occ (top (two_le hn3)) (top (two_le hn3))) := by
    intro c
    exact cnt_occ_free (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  rw [Finset.sum_congr rfl (fun c _ ↦ hall c)] at hsum
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcast : (n : ℝ) * (cnt (m := m) 0 (Occ (top (two_le hn3)) (top (two_le hn3))) : ℝ)
      = m * ((Om m n 0).card : ℝ) := by exact_mod_cast hsum
  unfold prob
  field_simp
  linarith

/-- `J = 0` link probability (`lem:1`-style): `tp_0 = m(n−m)/(n·(n−1)²) = τ̄·(n/(n−1))²`. -/
theorem tp_zero (hm : m < n) :
    tp m n hn3 0 = (m : ℝ) * ((n : ℝ) - m) / (n * ((n : ℝ) - 1) ^ 2) := by
  have hN0 : 0 < (Om m n 0).card := card_Om_pos hm 0 (by omega)
  have hN : ((Om m n 0).card : ℝ) ≠ 0 := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have t1 : top (two_le hn3) ≠ top' (two_le hn3) := top_ne_top' _
  set A := (top (two_le hn3) : Fin n) with hA
  set B := (top' (two_le hn3) : Fin n) with hB
  -- `cnt(Occ A A) = m N/n`
  have hocc : (cnt (m := m) 0 (Occ A A) : ℝ) = m * ((Om m n 0).card : ℝ) / n := by
    have h := prob_occ_zero hn3 hN0
    unfold prob at h
    rw [hA] at *
    field_simp at h ⊢
    linarith
  -- `(n−1)·cnt(both) = (m−1)·cnt(Occ)`
  have hsum := sum_cnt_overlap (m := m) 0 (c := A) (c' := B) (s := A) (Nat.zero_le _)
    (Nat.zero_le _) t1 0 (fun v hv ↦ by omega)
  rw [zero_mul, zero_add] at hsum
  have hsum' : (n : ℝ) * (cnt (m := m) 0 (fun R : PRect m n ↦ Occ A A R ∧ Occ B A R) : ℝ)
        + (cnt (m := m) 0 (Occ A A) : ℝ)
      = (m : ℝ) * (cnt (m := m) 0 (Occ A A) : ℝ)
        + (cnt (m := m) 0 (fun R : PRect m n ↦ Occ A A R ∧ Occ B A R) : ℝ) := by
    exact_mod_cast hsum
  -- `s·cT = cnt(only) = cnt(Occ) − cnt(both)`
  have hlink := Setting.sum_link_rule (m := m) 0 (c := A) (c' := B) (s := A) (h := B)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) t1 t1 0 (fun y hy ↦ by omega)
  rw [zero_mul, zero_add] at hlink
  simp only [Nat.sub_zero] at hlink
  have hsplit := Setting.cnt_occ_only (m := m) 0 A B A
  have hsplit' : (cnt (m := m) 0 (fun R : PRect m n ↦ Occ A A R ∧ ¬ Occ B A R) : ℝ)
        + (cnt (m := m) 0 (fun R : PRect m n ↦ Occ A A R ∧ Occ B A R) : ℝ)
      = (cnt (m := m) 0 (Occ A A) : ℝ) := by
    exact_mod_cast hsplit
  have hlink' : ((n : ℝ) - 1) * (cnt (m := m) 0 (fun R : PRect m n ↦
        Link R A B A B) : ℝ)
      = (cnt (m := m) 0 (fun R : PRect m n ↦ Occ A A R ∧ ¬ Occ B A R) : ℝ) := by
    have e : (n - 1) * cnt (m := m) 0 (fun R : PRect m n ↦ Link R A B A B)
        = cnt (m := m) 0 (fun R : PRect m n ↦ Occ A A R ∧ ¬ Occ B A R) := hlink
    rw [← e, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hocc' : (n : ℝ) * (cnt (m := m) 0 (Occ A A) : ℝ) = m * ((Om m n 0).card : ℝ) := by
    rw [hocc]; field_simp
  have hH := hsum'
  have hI : ((n : ℝ) - 1) * (cnt (m := m) 0 (fun R : PRect m n ↦ Occ A A R ∧ ¬ Occ B A R) : ℝ)
      = ((n : ℝ) - m) * (cnt (m := m) 0 (Occ A A) : ℝ) := by
    linear_combination ((n : ℝ) - 1) * hsplit' - hH
  have hT : ((n : ℝ) - 1) ^ 2 * (cnt (m := m) 0 (fun R : PRect m n ↦ Link R A B A B) : ℝ)
      = ((n : ℝ) - m) * (cnt (m := m) 0 (Occ A A) : ℝ) := by
    linear_combination ((n : ℝ) - 1) * hlink' + hI
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  unfold tp cardOm cT
  rw [← hA, ← hB, div_eq_div_iff hN (by positivity)]
  linear_combination (n : ℝ) * hT + ((n : ℝ) - m) * hocc'



/-- `J = 0`: the probability that a given column contains a given symbol is `m/n`. -/
theorem prob_occ_zero_gen (x : Fin n) (hN : 0 < (Om m n 0).card) :
    prob 0 (Occ (m := m) x x) = (m : ℝ) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr x.pos
  have hN' : ((Om m n 0).card : ℝ) ≠ 0 := by positivity
  have hsum := sum_cnt_occ (m := m) 0 x
  have hall : ∀ c : Fin n, cnt (m := m) 0 (Occ c x) = cnt (m := m) 0 (Occ x x) := by
    intro c
    exact cnt_occ_free (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  rw [Finset.sum_congr rfl (fun c _ ↦ hall c)] at hsum
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcast : (n : ℝ) * (cnt (m := m) 0 (Occ x x) : ℝ) = m * ((Om m n 0).card : ℝ) := by
    exact_mod_cast hsum
  unfold prob
  field_simp
  linarith

/-- `ā_0 = (n − m)/n`, hence `r_0 = 1`. -/
theorem abar_zero (hm : m < n) : Setting.abar m n 0 = ((n : ℝ) - m) / n := by
  have hN := card_Om_pos hm 0 (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Setting.abar_eq (x := ⟨0, by omega⟩) rfl hN, prob_occ_zero_gen _ hN]
  field_simp

/-- `r_0 = 1`. -/
theorem rJ_zero (hm : m < n) : rJ m n 0 = 1 := by
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold rJ
  rw [abar_zero hm]
  field_simp

section level0

/-- Level `0` of `cor:four`(ii): `up_0 = (m−1) tp_0/(n−2)`. -/
theorem up_zero (hm : m < n) :
    up m n hn3 0 = ((m : ℝ) - 1) * tp m n hn3 0 / ((n : ℝ) - 2) := by
  classical
  have t1 : top (two_le hn3) ≠ top' (two_le hn3) := top_ne_top' _
  have key := sum_cnt_link_col (m := m) 0 (c := top (two_le hn3)) (c' := top' (two_le hn3))
    (v := top'' hn3) (s := top (two_le hn3)) (h := top' (two_le hn3)) (g := top' (two_le hn3))
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) t1 (top''_ne_top _) (top''_ne_top' _) 0
    (fun x hx ↦ by omega)
  have z : cnt (m := m) 0 (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
      (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ (top (two_le hn3)) (top' (two_le hn3)) R) = 0 := by
    rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
    exact fun R hR a ↦ a.1.not_occ_right (mem_Om.mp hR).1 a.2
  have t : cnt (m := m) 0 (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3))
      (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ (top' (two_le hn3)) (top' (two_le hn3)) R)
      = cT m n hn3 0 :=
    cnt_congr fun R _ ↦ ⟨fun a ↦ a.1, fun a ↦ ⟨a, a.occ_right⟩⟩
  rw [z, t] at key
  have hpos : 0 < (Om m n 0).card := card_Om_pos hm 0 (by omega)
  have hN : ((Om m n 0).card : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    intro e; linarith
  have h2 : ((n - 0 - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [show n - 0 - 2 = n - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have keyR := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at keyR
  rw [h2] at keyR
  unfold cT at keyR
  unfold up tp cardOm cU cT
  field_simp
  linear_combination keyR

/-- Level `0` of `cor:four`(iii): `vp_0 = (m−1) tp_0/(n−2)`. -/
theorem vp_zero (hm : m < n) :
    vp m n hn3 0 = ((m : ℝ) - 1) * tp m n hn3 0 / ((n : ℝ) - 2) := by
  have t1 : top (two_le hn3) ≠ top' (two_le hn3) := top_ne_top' _
  have key := sum_cnt_link_sym (m := m) 0 (c := top (two_le hn3)) (c' := top' (two_le hn3))
    (s := top (two_le hn3)) (h := top' (two_le hn3)) (g := top'' hn3)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) t1 (top''_ne_top _) (top''_ne_top' _) 0
    (fun y hy ↦ by omega)
  have hpos : 0 < (Om m n 0).card := card_Om_pos hm 0 (by omega)
  have hN : ((Om m n 0).card : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    intro e; linarith
  have h2 : ((n - 0 - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [show n - 0 - 2 = n - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have keyR := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at keyR
  rw [h2] at keyR
  unfold vp tp cardOm cV cT
  field_simp
  linear_combination keyR

/-- Level `0` of `cor:four`(iii) for the second column: `vq_0 = (m−1) tp_0/(n−2)`. -/
theorem vq_zero (hm : m < n) :
    vq m n hn3 0 = ((m : ℝ) - 1) * tp m n hn3 0 / ((n : ℝ) - 2) := by
  have t1 : top (two_le hn3) ≠ top' (two_le hn3) := top_ne_top' _
  have key := sum_cnt_link_sym' (m := m) 0 (c := top (two_le hn3)) (c' := top' (two_le hn3))
    (s := top (two_le hn3)) (h := top' (two_le hn3)) (g := top'' hn3)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) t1 (top''_ne_top _) (top''_ne_top' _) 0
    (fun y hy ↦ by omega)
  have hpos : 0 < (Om m n 0).card := card_Om_pos hm 0 (by omega)
  have hN : ((Om m n 0).card : ℝ) ≠ 0 := by positivity
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    intro e; linarith
  have h2 : ((n - 0 - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [show n - 0 - 2 = n - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have keyR := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at keyR
  rw [h2] at keyR
  unfold vq tp cardOm cV' cT
  field_simp
  linear_combination keyR

/-- Level `0` of `lem:79(iii)`: `(n−2) dp_0 = tp_0 − vp_0 − vq_0`. -/
theorem dp_zero (hm : m < n) :
    ((n : ℝ) - 2) * dp m n hn3 0 = tp m n hn3 0 - vp m n hn3 0 - vq m n hn3 0 := by
  have t1 : top (two_le hn3) ≠ top' (two_le hn3) := top_ne_top' _
  have key := sum_cnt_link_diff (m := m) 0 (c := top (two_le hn3)) (c' := top' (two_le hn3))
    (v := top'' hn3) (s := top (two_le hn3)) (h := top' (two_le hn3)) (h'' := top'' hn3)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) t1 (top''_ne_top _) (top''_ne_top' _) 0 0
    (fun x hx ↦ by omega) (fun x hx ↦ by omega)
  have hpos : 0 < (Om m n 0).card := card_Om_pos hm 0 (by omega)
  have hN : ((Om m n 0).card : ℝ) ≠ 0 := by positivity
  have h2 : ((n - 0 - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [show n - 0 - 2 = n - 2 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have keyR := congrArg (Nat.cast : ℕ → ℝ) key
  push_cast at keyR
  rw [h2] at keyR
  have e : ((n : ℝ) - 2) * dp m n hn3 0 - (tp m n hn3 0 - vp m n hn3 0 - vq m n hn3 0)
      = (((n : ℝ) - 2) * ((cW m n hn3 0 : ℝ) - (cU m n hn3 0 : ℝ))
          - ((cT m n hn3 0 : ℝ) - (cV m n hn3 0 : ℝ) - (cV' m n hn3 0 : ℝ)))
        / ((Om m n 0).card : ℝ) := by
    unfold dp tp vp vq wp up cardOm
    field_simp
    try ring
  rw [← sub_eq_zero, e, div_eq_zero_iff]
  left
  unfold cW cU cV cV' cT
  linarith [keyR]

end level0

end Erdos725Proof.ThmC
