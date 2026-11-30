import LatinAsymptotics.Switching.Second
import LatinAsymptotics.Switching.TauSecond
import LatinAsymptotics.Switching.RowRatio

/-!
# The refined expansion of the link probability
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

theorem abs_div_mul_le {x N q s B : ℝ} (hN : 0 < N) (h : |x| * q * s ≤ B * N) :
    |x / N| * s * q ≤ B := by
  rw [abs_div, abs_of_pos hN, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hN]
  linarith

set_option maxHeartbeats 1600000 in
/-- **The link probability to third order.** -/
theorem tau2_approx (hm : m < n) (hn : 3 ≤ n) (K : ℕ) (hK : K + 4 ≤ n) :
    |(n : ℝ) * ((n : ℝ) - 1) ^ 2 * tau m n (two_le hn) (K + 2) - (m : ℝ) * ((n : ℝ) - m)
        + 2 * (((K : ℝ) + 1) + 1) * m * ((n : ℝ) - 2 * m) / ((n : ℝ) - 1) ^ 2|
      * ((n : ℝ) - ((K : ℝ) + 1) - 2)
      ≤ 200 * ((n : ℝ) / ((n : ℝ) - m)) ^ 3 * Real.exp (4 * ((n : ℝ) / ((n : ℝ) - m))) * n := by
  have hnR : ((K : ℝ) + 4) ≤ n := by exact_mod_cast hK
  have hmR : (m : ℝ) < n := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) < (n : ℝ) - m := by linarith
  have hs0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hp0 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  -- the inputs
  have i_tle := tau_le hm (two_le hn) K (by omega)
  have i_tle1 := tau_le hm (two_le hn) (K + 1) (by omega)
  have i_tap := tau_approx hm hn K (by omega)
  have i_o1 := omg_le hm hn (h := top'' hn) (h' := top' (two_le hn)) (Or.inr rfl) (Or.inl rfl) K
    (by omega)
  have i_o2 := omg_le hm hn (h := top' (two_le hn)) (h' := top'' hn) (Or.inl rfl) (Or.inr rfl) K
    (by omega)
  have i_N0 := card_Om_pos hm K (by omega)
  have i_N1 := card_Om_pos hm (K + 1) (by omega)
  have i_N2 := card_Om_pos hm (K + 2) (by omega)
  have i_le := card_Om_le_mul hm K (by omega)
  have i_le1 := card_Om_le_mul hm (K + 1) (by omega)
  have i_rec := card_Om_recursion hm (two_le hn) K (by omega)
  have i_id := tau_ident (m := m) hn (J := K + 1) (by omega)
  have i_sub := cW_sub (m := m) hn (J := K + 1) (by omega)
  obtain ⟨X, i_u1, i_u2⟩ := cU_level (m := m) hn hK
  obtain ⟨VM, i_v1, i_v2, i_v3⟩ := cV_level (m := m) hn hK
  obtain ⟨VM', i_w1, i_w2, i_w3⟩ := cV'_level (m := m) hn hK
  obtain ⟨PM, QM, b1, b2, a1, a2, i_d1, i_d2, i_a1, i_a2, i_b1, i_b2, i_b3, i_b4⟩ :=
    cD_level (m := m) hn hK
  have c2 : ((n - K - 2 : ℕ) : ℝ) = (n : ℝ) - K - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have c3 : ((n - K - 3 : ℕ) : ℝ) = (n : ℝ) - K - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have cd : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hm.le
  have ha1 : (n : ℝ) - K - 3 ≤ a1 := by rw [← c3]; exact_mod_cast i_a1
  have ha2 : (n : ℝ) - K - 3 ≤ a2 := by rw [← c3]; exact_mod_cast i_a2
  -- cast everything to the reals
  have e_tK : tau m n (two_le hn) K = (cT m n hn K : ℝ) / (Om m n K).card := rfl
  have e_t1 : tau m n (two_le hn) (K + 1) = (cT m n hn (K + 1) : ℝ) / (Om m n (K + 1)).card := rfl
  have e_t2 : tau m n (two_le hn) (K + 2) = (cT m n hn (K + 2) : ℝ) / (Om m n (K + 2)).card := rfl
  have e_o1 : omg m n hn (top'' hn) (top' (two_le hn)) K
      = (cZ1 m n hn K : ℝ) / (Om m n K).card := rfl
  have e_o2 : omg m n hn (top' (two_le hn)) (top'' hn) K
      = (cZ2 m n hn K : ℝ) / (Om m n K).card := rfl
  have e_rec : (n : ℝ) * ((Om m n (K + 2)).card : ℝ) = ((n : ℝ) - m) * ((Om m n (K + 1)).card : ℝ)
      + ((K : ℝ) + 1) * (cT m n hn K : ℝ) := by
    rw [← cd]; unfold cT; exact_mod_cast i_rec
  rw [e_tK] at i_tle
  rw [e_t1] at i_tle1 i_tap
  rw [e_o1] at i_o1
  rw [e_o2] at i_o2
  rw [e_t2]
  push_cast at i_id
  have r_sub : (cW m n hn (K + 1) : ℝ) + cB2 m n hn (K + 1)
      = cU m n hn (K + 1) + cB1 m n hn (K + 1) := by exact_mod_cast i_sub
  have r_u1 : ((K : ℝ) + 1) * ((cU m n hn (K + 1) : ℝ) + X)
      + ((n : ℝ) - K - 3) * (cU m n hn (K + 1) : ℝ) + cT m n hn (K + 1)
      = m * (cT m n hn (K + 1) : ℝ) := by rw [← c3]; exact_mod_cast i_u1
  have r_u2 : ((n : ℝ) - K - 2) * (X : ℝ) ≤ cT m n hn K := by rw [← c2]; exact_mod_cast i_u2
  have r_v1 : ((K : ℝ) + 1) * (VM : ℝ)
      + ((n : ℝ) - K - 3) * (cV m n hn (K + 1) : ℝ) + cT m n hn (K + 1)
      = m * (cT m n hn (K + 1) : ℝ) := by rw [← c3]; exact_mod_cast i_v1
  have r_v2 : ((n : ℝ) - K - 2) * (VM : ℝ)
      ≤ ((n : ℝ) - K - 2) * (cV m n hn (K + 1) : ℝ) + 2 * (cT m n hn K : ℝ) := by
    rw [← c2]; exact_mod_cast i_v2
  have r_v3 : ((n : ℝ) - K - 2) * (cV m n hn (K + 1) : ℝ)
      ≤ ((n : ℝ) - K - 2) * (VM : ℝ) + 2 * (cT m n hn K : ℝ) := by
    rw [← c2]; exact_mod_cast i_v3
  have r_w1 : ((K : ℝ) + 1) * (VM' : ℝ)
      + ((n : ℝ) - K - 3) * (cV' m n hn (K + 1) : ℝ) + cT m n hn (K + 1)
      = m * (cT m n hn (K + 1) : ℝ) := by rw [← c3]; exact_mod_cast i_w1
  have r_w2 : ((n : ℝ) - K - 2) * (VM' : ℝ)
      ≤ ((n : ℝ) - K - 2) * (cV' m n hn (K + 1) : ℝ) + 2 * (cT m n hn K : ℝ) := by
    rw [← c2]; exact_mod_cast i_w2
  have r_w3 : ((n : ℝ) - K - 2) * (cV' m n hn (K + 1) : ℝ)
      ≤ ((n : ℝ) - K - 2) * (VM' : ℝ) + 2 * (cT m n hn K : ℝ) := by
    rw [← c2]; exact_mod_cast i_w3
  have r_d1 : ((K : ℝ) + 1) * (PM : ℝ) + ((n : ℝ) - K - 3) * (cW m n hn (K + 1) : ℝ)
      + cV m n hn (K + 1) + cV' m n hn (K + 1)
      = ((K : ℝ) + 1) * (QM : ℝ) + ((n : ℝ) - K - 3) * (cU m n hn (K + 1) : ℝ)
        + cT m n hn (K + 1) := by rw [← c3]; exact_mod_cast i_d1
  have r_d2 : (PM : ℝ) + b2 = QM + b1 := by exact_mod_cast i_d2
  have r_b1 : (a1 : ℝ) * b1 ≤ a1 * (cB1 m n hn (K + 1) : ℝ) + 2 * (cZ1 m n hn K : ℝ) := by
    exact_mod_cast i_b1
  have r_b2 : (a1 : ℝ) * (cB1 m n hn (K + 1) : ℝ) ≤ a1 * b1 + 2 * (cZ1 m n hn K : ℝ) := by
    exact_mod_cast i_b2
  have r_b3 : (a2 : ℝ) * b2 ≤ a2 * (cB2 m n hn (K + 1) : ℝ) + 2 * (cZ2 m n hn K : ℝ) := by
    exact_mod_cast i_b3
  have r_b4 : (a2 : ℝ) * (cB2 m n hn (K + 1) : ℝ) ≤ a2 * b2 + 2 * (cZ2 m n hn K : ℝ) := by
    exact_mod_cast i_b4
  have hN0 : (0 : ℝ) < ((Om m n K).card : ℝ) := by exact_mod_cast i_N0
  have hN1 : (0 : ℝ) < ((Om m n (K + 1)).card : ℝ) := by exact_mod_cast i_N1
  have hN2 : (0 : ℝ) < ((Om m n (K + 2)).card : ℝ) := by exact_mod_cast i_N2
  have hT0 : (0 : ℝ) ≤ (cT m n hn (K + 1) : ℝ) := Nat.cast_nonneg _
  have hTK0 : (0 : ℝ) ≤ (cT m n hn K : ℝ) := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg _
  have hZ10 : (0 : ℝ) ≤ (cZ1 m n hn K : ℝ) := Nat.cast_nonneg _
  have hZ20 : (0 : ℝ) ≤ (cZ2 m n hn K : ℝ) := Nat.cast_nonneg _
  have ha10 : (0 : ℝ) ≤ (a1 : ℝ) := Nat.cast_nonneg _
  have ha20 : (0 : ℝ) ≤ (a2 : ℝ) := Nat.cast_nonneg _
  clear i_rec i_sub i_u1 i_u2 i_v1 i_v2 i_v3 i_w1 i_w2 i_w3 i_d1 i_d2 i_a1 i_a2 i_b1 i_b2 i_b3
    i_b4 i_N0 i_N1 i_N2 e_tK e_t1 e_t2 e_o1 e_o2 c2 c3 cd
  generalize ((Om m n K).card : ℝ) = N0 at *
  generalize ((Om m n (K + 1)).card : ℝ) = N at *
  generalize ((Om m n (K + 2)).card : ℝ) = N2 at *
  generalize (cT m n hn K : ℝ) = TK at *
  generalize (cT m n hn (K + 1) : ℝ) = T at *
  generalize (cT m n hn (K + 2) : ℝ) = T2 at *
  generalize (cU m n hn (K + 1) : ℝ) = U at *
  generalize (cW m n hn (K + 1) : ℝ) = W at *
  generalize (cV m n hn (K + 1) : ℝ) = V at *
  generalize (cV' m n hn (K + 1) : ℝ) = V' at *
  generalize (cB1 m n hn (K + 1) : ℝ) = B1 at *
  generalize (cB2 m n hn (K + 1) : ℝ) = B2 at *
  generalize (cZ1 m n hn K : ℝ) = Z1 at *
  generalize (cZ2 m n hn K : ℝ) = Z2 at *
  generalize (X : ℝ) = X at *
  generalize (VM : ℝ) = VM at *
  generalize (VM' : ℝ) = VM' at *
  generalize (PM : ℝ) = PM at *
  generalize (QM : ℝ) = QM at *
  generalize (b1 : ℝ) = b1 at *
  generalize (b2 : ℝ) = b2 at *
  generalize (a1 : ℝ) = a1 at *
  generalize (a2 : ℝ) = a2 at *
  generalize hlam : (n : ℝ) / ((n : ℝ) - m) = lam at *
  have hlamd : lam * ((n : ℝ) - m) = n := by rw [← hlam]; field_simp
  have hlam1 : 1 ≤ lam := by rw [← hlam, le_div_iff₀ hd0]; linarith
  have hlam0 : 0 < lam := by linarith
  have hE4 : Real.exp (4 * lam) = Real.exp (2 * lam) * Real.exp (2 * lam) := by
    rw [← Real.exp_add]; ring_nf
  generalize Real.exp (4 * lam) = E at *
  have hE2 : 1 ≤ Real.exp (2 * lam) := Real.one_le_exp (by linarith)
  generalize Real.exp (2 * lam) = E2 at *
  have hE : 1 ≤ E := by rw [hE4]; exact one_le_mul_of_one_le_of_one_le hE2 hE2
  have hE2E : E2 ≤ E := by rw [hE4]; exact le_mul_of_one_le_left (by linarith) hE2
  generalize (n : ℝ) = nn at *
  generalize (m : ℝ) = mm at *
  generalize (K : ℝ) = k at *
  clear hK hm hn K
  -- consequences
  have hTKs : TK * (nn - 1) ≤ lam * E * N := by
    rw [div_le_iff₀ hN0] at i_tle
    have h1 : TK * (nn - 1) ≤ E2 * N0 := by
      have := mul_le_mul_of_nonneg_right i_tle hs0.le
      have e : 1 / (nn - 1) * E2 * N0 * (nn - 1) = E2 * N0 := by field_simp
      linarith
    have h2 : E2 * N0 ≤ E * (lam * N) := mul_le_mul hE2E i_le hN0.le (by linarith)
    linarith
  have hZ1s : Z1 * ((nn - 1) * (nn - 2)) ≤ 2 * (lam * E * N) := by
    rw [div_le_iff₀ hN0] at i_o1
    have := mul_le_mul_of_nonneg_right i_o1 (mul_pos hs0 hp0).le
    have e : 2 * E2 / ((nn - 1) * (nn - 2)) * E2 * N0 * ((nn - 1) * (nn - 2))
        = 2 * (E2 * E2 * N0) := by field_simp
    have h2 : E * N0 ≤ E * (lam * N) := mul_le_mul_of_nonneg_left i_le (by linarith)
    rw [e, ← hE4] at this
    linarith
  have hZ2s : Z2 * ((nn - 1) * (nn - 2)) ≤ 2 * (lam * E * N) := by
    rw [div_le_iff₀ hN0] at i_o2
    have := mul_le_mul_of_nonneg_right i_o2 (mul_pos hs0 hp0).le
    have e : 2 * E2 / ((nn - 1) * (nn - 2)) * E2 * N0 * ((nn - 1) * (nn - 2))
        = 2 * (E2 * E2 * N0) := by field_simp
    have h2 : E * N0 ≤ E * (lam * N) := mul_le_mul_of_nonneg_left i_le (by linarith)
    rw [e, ← hE4] at this
    linarith
  have hq0 : 0 ≤ nn - (k + 1) - 2 := by linarith
  have hYr : (nn * (nn - 1) ^ 2 * (T2 / N2) - mm * (nn - mm)) * (N2 / N)
      = (nn * (nn - 1) ^ 2 * T2 - mm * (nn - mm) * N2) / N := by field_simp
  refine tau2_real (n := nn) (m := mm) (d := nn - mm) (J := k + 1) (p := nn - 2) (s := nn - 1)
    (q := nn - (k + 1) - 2) (lam := lam) (E := E) (t := T / N) (u := U / N) (v := V / N)
    (v' := V' / N) (D := (W - U) / N) (ξ := X / N) (ξ₁ := (VM - V) / N) (ξ₂ := (VM' - V') / N)
    (ζ := ((b1 - B1) - (b2 - B2)) / N) (r := N2 / N) rfl rfl rfl rfl (by linarith) hm0 hd0 hlamd hE
    (by linarith) (by linarith) (div_nonneg hT0 hN1.le) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- t * s ≤ E
    rw [div_mul_eq_mul_div, div_le_iff₀ hN1]
    rw [div_le_iff₀ hN1] at i_tle1
    have := mul_le_mul_of_nonneg_right i_tle1 hs0.le
    have e : 1 / (nn - 1) * E2 * N * (nn - 1) = E2 * N := by field_simp
    have h2 : E2 * N ≤ E * N := mul_le_mul_of_nonneg_right hE2E hN1.le
    linarith
  · -- first-order approximation
    refine i_tap.trans (le_of_eq_of_le (b := nn * lam * E2 + 2 * (nn * lam * (E2 * E2))) ?_ ?_)
    · field_simp
    · rw [← hE4]
      have : nn * lam * E2 ≤ nn * lam * E :=
        mul_le_mul_of_nonneg_left hE2E (mul_nonneg (by linarith) hlam0.le)
      linarith
  · linear_combination (1 / N) * r_u1
  · refine abs_div_mul_le hN1 ?_
    rw [abs_of_nonneg hX0]
    have h1 : X * (nn - (k + 1) - 2) ≤ TK := by
      have : X * (nn - (k + 1) - 2) = (nn - k - 2) * X - X := by ring
      linarith
    have := mul_le_mul_of_nonneg_right h1 hs0.le
    linarith
  · linear_combination (1 / N) * r_v1
  · refine abs_div_mul_le hN1 ?_
    have h1 : |VM - V| * (nn - k - 2) ≤ 2 * TK := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ nn - k - 2), ← abs_mul, abs_le]
      constructor <;> linarith
    have h2 : |VM - V| * (nn - (k + 1) - 2) ≤ 2 * TK := by
      have h0 := abs_nonneg (VM - V)
      have : |VM - V| * (nn - (k + 1) - 2) = |VM - V| * (nn - k - 2) - |VM - V| := by ring
      linarith
    have := mul_le_mul_of_nonneg_right h2 hs0.le
    linarith
  · linear_combination (1 / N) * r_w1
  · refine abs_div_mul_le hN1 ?_
    have h1 : |VM' - V'| * (nn - k - 2) ≤ 2 * TK := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ nn - k - 2), ← abs_mul, abs_le]
      constructor <;> linarith
    have h2 : |VM' - V'| * (nn - (k + 1) - 2) ≤ 2 * TK := by
      have h0 := abs_nonneg (VM' - V')
      have : |VM' - V'| * (nn - (k + 1) - 2) = |VM' - V'| * (nn - k - 2) - |VM' - V'| := by ring
      linarith
    have := mul_le_mul_of_nonneg_right h2 hs0.le
    linarith
  · linear_combination (1 / N) * r_d1 - ((k + 1) / N) * r_d2 + ((k + 1) / N) * r_sub
  · refine abs_div_mul_le hN1 ?_
    have g1 : |b1 - B1| * (nn - (k + 1) - 2) ≤ 2 * Z1 := by
      have h : |b1 - B1| * a1 ≤ 2 * Z1 := by
        rw [← abs_of_nonneg ha10, ← abs_mul, abs_le]
        constructor <;> linarith
      have := mul_le_mul_of_nonneg_left (by linarith : nn - (k + 1) - 2 ≤ a1) (abs_nonneg (b1 - B1))
      linarith
    have g2 : |b2 - B2| * (nn - (k + 1) - 2) ≤ 2 * Z2 := by
      have h : |b2 - B2| * a2 ≤ 2 * Z2 := by
        rw [← abs_of_nonneg ha20, ← abs_mul, abs_le]
        constructor <;> linarith
      have := mul_le_mul_of_nonneg_left (by linarith : nn - (k + 1) - 2 ≤ a2) (abs_nonneg (b2 - B2))
      linarith
    have g3 : |b1 - B1 - (b2 - B2)| * (nn - (k + 1) - 2) ≤ 2 * (Z1 + Z2) := by
      have := mul_le_mul_of_nonneg_right (abs_sub (b1 - B1) (b2 - B2)) hq0
      rw [add_mul] at this
      linarith
    have := mul_le_mul_of_nonneg_right g3 (mul_pos hs0 hp0).le
    linarith
  · rw [← mul_div_assoc, le_div_iff₀ hN1]; linarith
  · have h1 : lam * (nn * N2) = nn * N + lam * ((k + 1) * TK) := by
      rw [e_rec]; linear_combination N * hlamd
    have h2 : (lam * (N2 / N) - 1) * nn = lam * ((k + 1) * TK) / N := by
      rw [eq_div_iff hN1.ne']
      have : (lam * (N2 / N) - 1) * nn * N = lam * (nn * N2) - nn * N := by field_simp
      rw [this, h1]; ring
    rw [h2, div_le_iff₀ hN1]
    have h3 : (k + 1) * TK ≤ lam * E * N := by
      have := mul_le_mul_of_nonneg_right (by linarith : k + 1 ≤ nn - 1) hTK0
      linarith
    have := mul_le_mul_of_nonneg_left h3 hlam0.le
    linarith
  · rw [hYr, i_id]; ring

end LatinAsymptotics.Switching
