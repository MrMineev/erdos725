import LatinAsymptotics.Switching.TouchLevel
import LatinAsymptotics.Switching.Unroll
import LatinAsymptotics.Inter.Bound

/-!
# The link probability

With `λ = n / (n - m)`, the probability of a link between free symbols in free columns is at
most `exp (2 λ) / (n - 1)` at every level.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- The sets `Om m n J` are nonempty for `m < n`. -/
theorem card_Om_pos (hm : m < n) (J : ℕ) (hJ : J ≤ n) : 0 < (Om m n J).card := by
  induction J with
  | zero =>
    rw [card_Om_zero]
    exact_mod_cast L_pos_of_le hm.le
  | succ J ih =>
    have h1 := card_Om_succ_ge (m := m) (n := n) J (by omega)
    have h2 := ih (by omega)
    have h3 : 0 < (n - m) * (Om m n J).card := Nat.mul_pos (by omega) h2
    by_contra h0
    have : (Om m n (J + 1)).card = 0 := by omega
    rw [this] at h1
    omega

/-- Real form of `card_Om_succ_ge`. -/
theorem card_Om_le_mul (hm : m < n) (J : ℕ) (hJ : J < n) :
    ((Om m n J).card : ℝ) ≤ (n : ℝ) / ((n : ℝ) - m) * (Om m n (J + 1)).card := by
  have h1 := card_Om_succ_ge (m := m) J hJ
  have h2 : ((n - m : ℕ) : ℝ) * (Om m n J).card ≤ (n : ℝ) * (Om m n (J + 1)).card := by
    exact_mod_cast h1
  rw [Nat.cast_sub hm.le] at h2
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith

/-- The links from a free symbol to the other free symbols have total count at most
`|Om m n J|`. -/
theorem cnt_link_sum_le {J : ℕ} {c c' s h : Fin n} (hc : J ≤ c.val) (hc' : J ≤ c'.val)
    (hs : J ≤ s.val) (hh : J ≤ h.val) (hcc : c ≠ c') (hsh : s ≠ h) :
    (n - J - 1) * cnt (m := m) J (fun R ↦ Link R c c' s h) ≤ (Om m n J).card := by
  classical
  set F := univ.filter fun w : Fin n ↦ J ≤ w.val ∧ w ∉ ({s} : Finset (Fin n)) with hF
  have h1 : ∑ w ∈ F, cnt (m := m) J (fun R ↦ Link R c c' s w)
      = F.card * cnt (m := m) J (fun R ↦ Link R c c' s h) := by
    rw [sum_congr rfl fun w hw ↦ ?_, sum_const, smul_eq_mul]
    rw [hF, mem_filter, mem_singleton] at hw
    exact cnt_link_free hc hc' hs hw.2.1 hc hc' hs hh hcc (fun e ↦ hw.2.2 e.symm) hcc hsh
  have h2 : ∑ w ∈ F, cnt (m := m) J (fun R ↦ Link R c c' s w)
      ≤ ∑ w, cnt (m := m) J (fun R ↦ Link R c c' s w) :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_cnt_link] at h2
  have h3 : cnt (m := m) J (fun R ↦ Occ c s R ∧ ¬ Occ c' s R) ≤ (Om m n J).card := by
    rw [← cnt_true]
    exact cnt_le fun _ _ _ ↦ trivial
  have h4 := card_free_ge' J ({s} : Finset (Fin n))
  rw [← hF, card_singleton] at h4
  have h5 := Nat.mul_le_mul_right (cnt (m := m) J (fun R ↦ Link R c c' s h)) h4
  omega

/-- The last index. -/
def top (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

/-- The index before the last. -/
def top' (hn : 2 ≤ n) : Fin n := ⟨n - 2, by omega⟩

@[simp] theorem top_val (hn : 2 ≤ n) : (top hn).val = n - 1 := rfl

@[simp] theorem top'_val (hn : 2 ≤ n) : (top' hn).val = n - 2 := rfl

theorem top_ne_top' (hn : 2 ≤ n) : top hn ≠ top' hn := by
  intro e
  have := congrArg Fin.val e
  simp only [top_val, top'_val] at this
  omega

/-- The link probability for the last two columns and symbols. -/
noncomputable def tau (m n : ℕ) (hn : 2 ≤ n) (J : ℕ) : ℝ :=
  (cnt (m := m) J (fun R ↦ Link R (top hn) (top' hn) (top hn) (top' hn)) : ℝ) / (Om m n J).card

theorem tau_nonneg (hn : 2 ≤ n) (J : ℕ) : 0 ≤ tau m n hn J := by
  unfold tau; positivity

/-- **Step 1.** The link probability is at most `exp (2 λ) / (n - 1)`. -/
theorem tau_le (hm : m < n) (hn : 2 ≤ n) (J : ℕ) (hJ : J ≤ n - 2) :
    tau m n hn J ≤ 1 / ((n : ℝ) - 1) * Real.exp (2 * ((n : ℝ) / ((n : ℝ) - m))) := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  have hlam : (0 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - m) := by positivity
  have key := unroll (a := 2 * ((n : ℝ) / ((n : ℝ) - m))) (b := 1 / ((n : ℝ) - 1))
    (by positivity) (by positivity) (n - 2) (tau m n hn) ?_ ?_ J hJ
  · exact key
  · -- level zero
    have hN := card_Om_pos hm 0 (Nat.zero_le n)
    have h1 := cnt_link_sum_le (m := m) (J := 0) (c := top hn)
      (c' := top' hn) (s := top hn) (h := top' hn)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (top_ne_top' hn) (top_ne_top' hn)
    have h2 : ((n - 0 - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.sub_zero, Nat.cast_sub (by omega)]; simp
    have h3 : ((n : ℝ) - 1) * (cnt (m := m) 0 (fun R ↦ Link R (top hn) (top' hn)
        (top hn) (top' hn)) : ℝ) ≤ (Om m n 0).card := by
      rw [← h2]; exact_mod_cast h1
    have hNr : (0 : ℝ) < (Om m n 0).card := by exact_mod_cast hN
    unfold tau
    rw [div_le_iff₀ hNr, div_mul_eq_mul_div, one_mul, le_div_iff₀ hn1]
    linarith
  · intro K hK
    have hN := card_Om_pos hm K (by omega)
    have hN' := card_Om_pos hm (K + 1) (by omega)
    have h1 := cnt_link_step (m := m) K (by omega) (c := top hn)
      (c' := top' hn) (s := top hn) (h := top' hn)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
      (top_ne_top' hn) (top_ne_top' hn)
    have hle := card_Om_le_mul hm K (by omega)
    set T' : ℝ := (cnt (m := m) (K + 1) (fun R ↦ Link R (top hn) (top' hn)
        (top hn) (top' hn)) : ℝ) with hT'
    set T : ℝ := (cnt (m := m) K (fun R ↦ Link R (top hn) (top' hn)
        (top hn) (top' hn)) : ℝ) with hT
    set N' : ℝ := ((Om m n (K + 1)).card : ℝ) with hN'r
    set N : ℝ := ((Om m n K).card : ℝ) with hNr
    have hNpos : 0 < N := by rw [hNr]; exact_mod_cast hN
    have hN'pos : 0 < N' := by rw [hN'r]; exact_mod_cast hN'
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    have c1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have c2 : ((n - K - 2 : ℕ) : ℝ) = (n : ℝ) - K - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have c3 : (((n - 2 : ℕ) : ℝ)) - K = (n : ℝ) - K - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 : ((n : ℝ) - 1) * ((n : ℝ) - K - 2) * T'
        ≤ ((n : ℝ) - K - 2) * N' + 2 * ((K : ℝ) + 1) * T := by
      rw [← c1, ← c2, hT', hT, hN'r]; exact_mod_cast h1
    have hD : (1 : ℝ) ≤ (n : ℝ) - K - 2 := by
      have : ((K + 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : K + 3 ≤ n)
      push_cast at this; linarith
    have hK1 : (K : ℝ) + 1 ≤ (n : ℝ) - 1 := by linarith
    have hDpos : (0 : ℝ) < (n : ℝ) - K - 2 := by linarith
    show T' / N' ≤ 1 / ((n : ℝ) - 1)
      + 2 * ((n : ℝ) / ((n : ℝ) - m)) / (((n - 2 : ℕ) : ℝ) - K) * (T / N)
    rw [c3]
    have h3 : T ≤ (n : ℝ) / ((n : ℝ) - m) * N' * (T / N) := by
      have : T = N * (T / N) := by field_simp
      calc T = N * (T / N) := this
        _ ≤ (n : ℝ) / ((n : ℝ) - m) * N' * (T / N) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg hT0 hNpos.le)
    have h4 : ((n : ℝ) - 1) * ((n : ℝ) - K - 2) * T'
        ≤ ((n : ℝ) - K - 2) * N' + 2 * ((n : ℝ) - 1) * T := by
      nlinarith
    have h5 : ((n : ℝ) - 1) * ((n : ℝ) - K - 2) * T'
        ≤ ((n : ℝ) - K - 2) * N'
          + 2 * ((n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - m) * N' * (T / N)) := by
      nlinarith
    rw [div_le_iff₀ hN'pos]
    have h6 : (1 / ((n : ℝ) - 1) + 2 * ((n : ℝ) / ((n : ℝ) - m)) / ((n : ℝ) - K - 2) * (T / N))
        * N' = (((n : ℝ) - K - 2) * N'
          + 2 * ((n : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - m) * N' * (T / N)))
            / (((n : ℝ) - 1) * ((n : ℝ) - K - 2)) := by
      field_simp
    rw [h6, le_div_iff₀ (by positivity)]
    linarith

end LatinAsymptotics.Switching
