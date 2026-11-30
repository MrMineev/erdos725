import LatinAsymptotics.Switching.TauApprox
import LatinAsymptotics.Switching.LogSum
import LatinAsymptotics.Switching.Append

/-!
# The row ratio of Latin rectangles

For `m < n` and `n ≥ 3`, with `d = n - m` and `λ = n / d`,
`log (L (m + 1) n / L m n) = log (n! (d / n) ^ n) + m / (2 d)` up to `8 λ⁴ exp (4 λ) / (n - 1)`.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- The exact recursion for the number of rectangles at consecutive levels. -/
theorem card_Om_recursion (hm : m < n) (hn : 2 ≤ n) (J : ℕ) (hJ : J + 1 < n) :
    n * (Om m n (J + 2)).card = (n - m) * (Om m n (J + 1)).card
      + (J + 1) * cnt (m := m) J
        (fun R ↦ Link R (top hn) (top' hn) (top hn) (top' hn)) := by
  have hJn : J < n := by omega
  have f1 := cnt_occ_recursion (m := m) J hJ (f := ⟨J + 1, hJ⟩) (s := ⟨J + 1, hJ⟩) le_rfl le_rfl
  have hne : (⟨J + 1, hJ⟩ : Fin n) ≠ ⟨J, hJn⟩ := by simp
  have e1 : cnt (m := m) J (fun R ↦ Link R ⟨J + 1, hJ⟩ ⟨J, hJn⟩ ⟨J, hJn⟩ ⟨J + 1, hJ⟩)
      = cnt (m := m) J (fun R ↦ Link R (top hn) (top' hn) (top hn) (top' hn)) :=
    cnt_link_free (by simp) le_rfl le_rfl (by simp) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) hne hne.symm (top_ne_top' hn) (top_ne_top' hn)
  rw [e1] at f1
  have h2 := cnt_succ (m := m) (J + 1) hJ (fun _ ↦ True)
  rw [cnt_true, cnt_true] at h2
  have h3 : cnt (m := m) (J + 1) (fun R ↦ True ∧ Occ ⟨J + 1, hJ⟩ ⟨J + 1, hJ⟩ R)
      = cnt (m := m) (J + 1) (Occ ⟨J + 1, hJ⟩ ⟨J + 1, hJ⟩) := cnt_congr fun R _ ↦ by simp
  rw [h3] at h2
  have h4 : (n - m) * (Om m n (J + 1)).card + m * (Om m n (J + 1)).card
      = n * (Om m n (J + 1)).card := by
    rw [← add_mul, Nat.sub_add_cancel hm.le]
  have h5 : n * (Om m n (J + 2)).card + n * cnt (m := m) (J + 1) (Occ ⟨J + 1, hJ⟩ ⟨J + 1, hJ⟩)
      = n * (Om m n (J + 1)).card := by rw [← mul_add, h2]
  omega

/-- The first level ratio is exactly `(n - m) / n`. -/
theorem card_Om_one (hm : m < n) (hn : 0 < n) :
    n * (Om m n 1).card = (n - m) * (Om m n 0).card := by
  have h1 : n * cnt (m := m) 0 (Occ ⟨0, hn⟩ ⟨0, hn⟩) = m * (Om m n 0).card := by
    rw [← sum_cnt_occ 0 (⟨0, hn⟩ : Fin n)]
    have : ∀ c ∈ (univ : Finset (Fin n)), cnt (m := m) 0 (Occ c ⟨0, hn⟩)
        = cnt (m := m) 0 (Occ ⟨0, hn⟩ ⟨0, hn⟩) :=
      fun c _ ↦ cnt_occ_free (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 := cnt_succ (m := m) 0 hn (fun _ ↦ True)
  rw [cnt_true, cnt_true] at h2
  have h3 : cnt (m := m) 0 (fun R ↦ True ∧ Occ ⟨0, hn⟩ ⟨0, hn⟩ R)
      = cnt (m := m) 0 (Occ ⟨0, hn⟩ ⟨0, hn⟩) := cnt_congr fun R _ ↦ by simp
  rw [h3] at h2
  have h4 : (n - m) * (Om m n 0).card + m * (Om m n 0).card = n * (Om m n 0).card := by
    rw [← add_mul, Nat.sub_add_cancel hm.le]
  have h5 : n * (Om m n 1).card + n * cnt (m := m) 0 (Occ ⟨0, hn⟩ ⟨0, hn⟩)
      = n * (Om m n 0).card := by rw [← mul_add, h2]
  omega

/-- **The row ratio.** For `m < n`, `n ≥ 3`, `d = n - m` and `λ = n / d`. -/
theorem log_row_ratio (hm : m < n) (hn : 3 ≤ n) :
    |Real.log ((Erdos725.L (m + 1) n : ℝ) / Erdos725.L m n)
        - Real.log (n.factorial * (((n : ℝ) - m) / n) ^ n) - (m : ℝ) / (2 * ((n : ℝ) - m))|
      ≤ 8 * ((n : ℝ) / ((n : ℝ) - m)) ^ 4 * Real.exp (4 * ((n : ℝ) / ((n : ℝ) - m)))
        / ((n : ℝ) - 1) := by
  have h2n : 2 ≤ n := two_le hn
  set d : ℝ := (n : ℝ) - m with hd
  set lam : ℝ := (n : ℝ) / d with hlam
  set E : ℝ := Real.exp (2 * lam) with hE
  have hmr : (m : ℝ) < n := by exact_mod_cast hm
  have hd0 : 0 < d := by rw [hd]; linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlam0 : 0 < lam := div_pos hn0 hd0
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hE2 : E ^ 2 = Real.exp (4 * lam) := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcd : ((n - m : ℕ) : ℝ) = d := by rw [Nat.cast_sub hm.le]
  set N : ℕ → ℝ := fun J ↦ ((Om m n J).card : ℝ) with hN
  have hNpos : ∀ J, J ≤ n → 0 < N J := fun J hJ ↦ by
    simp only [hN]; exact_mod_cast card_Om_pos hm J hJ
  have key := sum_log_le hn (d := d) (m := m) (lam := lam) (E := E)
    (r := fun J ↦ N (J + 1) / N J) (t := tau m n h2n) hd0 (Nat.cast_nonneg m)
    (by rw [hd]; ring) hlam hE1
    (by
      have h := card_Om_one (m := m) hm (by omega)
      have h' : (n : ℝ) * N 1 = d * N 0 := by simp only [← hcd, hN]; exact_mod_cast h
      have := hNpos 0 (Nat.zero_le _)
      show N (0 + 1) / N 0 = d / n
      rw [zero_add, div_eq_div_iff this.ne' hn0.ne']
      linarith)
    (by
      intro J hJ1 hJ
      obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
      have h := card_Om_recursion (m := m) hm h2n K (by omega)
      have h' : (n : ℝ) * N (K + 2) = d * N (K + 1)
          + ((K : ℝ) + 1) * (cnt (m := m) K
            (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) : ℝ) := by
        simp only [← hcd, hN]; exact_mod_cast h
      have p0 := hNpos K (by omega)
      have p1 := hNpos (K + 1) (by omega)
      show N (K + 1 + 1) / N (K + 1) = d / n + ((K + 1 : ℕ) : ℝ) * tau m n h2n (K + 1 - 1)
        / (n * (N (K + 1 - 1 + 1) / N (K + 1 - 1)))
      rw [Nat.add_sub_cancel, tau]
      have e : (N (K + 1 + 1) : ℝ) = (d * N (K + 1)
          + ((K : ℝ) + 1) * (cnt (m := m) K
            (fun R ↦ Link R (top h2n) (top' h2n) (top h2n) (top' h2n)) : ℝ)) / n := by
        rw [eq_div_iff hn0.ne']; linarith
      rw [e]
      push_cast
      show _ = d / n + ((K : ℝ) + 1) * (_ / N K) / (n * (N (K + 1) / N K))
      field_simp)
    (fun K _ ↦ by unfold tau; positivity)
    (fun K hK ↦ by
      have := tau_le hm h2n K hK
      rw [← hd, ← hlam, ← hE] at this
      calc _ ≤ _ := this
        _ = _ := by ring)
    (by
      intro K hK1 hK
      obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
      have h := tau_approx hm hn J (by omega)
      rw [← hd, ← hlam, ← hE] at h
      have hs1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hs2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hc : 0 < (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by positivity
      have e1 : tau m n h2n (J + 1) - (m : ℝ) * d / (n * ((n : ℝ) - 1) ^ 2)
          = ((n : ℝ) * ((n : ℝ) - 1) ^ 2 * tau m n h2n (J + 1) - (m : ℝ) * d)
            / (n * ((n : ℝ) - 1) ^ 2) := by field_simp
      have e2 : (n : ℝ) * ((n : ℝ) - 1) * (lam * (1 / ((n : ℝ) - 1) * E)
          + ((n : ℝ) - 2) * (lam * (2 * E / (((n : ℝ) - 1) * ((n : ℝ) - 2)) * E)))
          = n * lam * (E + 2 * E ^ 2) := by field_simp
      rw [e2] at h
      rw [e1, abs_div, abs_of_pos hc, div_le_iff₀ hc]
      refine h.trans ?_
      have hE' : E ≤ E ^ 2 := by nlinarith
      have e3 : 3 * lam * E ^ 2 / ((n : ℝ) - 1) ^ 2 * (n * ((n : ℝ) - 1) ^ 2)
          = n * lam * (3 * E ^ 2) := by field_simp
      rw [e3]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  -- telescoping
  have tel : ∀ k, k ≤ n → ∑ J ∈ range k, Real.log (N (J + 1) / N J)
      = Real.log (N k / N 0) := by
    intro k
    induction k with
    | zero => intro _; rw [sum_range_zero, div_self (hNpos 0 (Nat.zero_le _)).ne', Real.log_one]
    | succ k ih =>
      intro hk
      have p0 := hNpos 0 (Nat.zero_le _)
      have pk := hNpos k (by omega)
      have pk1 := hNpos (k + 1) hk
      rw [sum_range_succ, ih (by omega), ← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
  rw [tel n le_rfl] at key
  have hL : (Erdos725.L (m + 1) n : ℝ) / Erdos725.L m n = n.factorial * (N n / N 0) := by
    rw [← factorial_mul_card_Om, ← card_Om_zero]
    push_cast
    rw [mul_div_assoc]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have pn := hNpos n le_rfl
  have p0 := hNpos 0 (Nat.zero_le _)
  have hdn : 0 < d / n := div_pos hd0 hn0
  rw [hL, Real.log_mul hf.ne' (by positivity), Real.log_mul hf.ne' (by positivity),
    Real.log_pow, ← hE2]
  have e : Real.log n.factorial + Real.log (N n / N 0)
      - (Real.log n.factorial + n * Real.log (d / n)) - m / (2 * d)
      = Real.log (N n / N 0) - n * Real.log (d / n) - m / (2 * d) := by ring
  rw [e]
  exact key

end LatinAsymptotics.Switching
