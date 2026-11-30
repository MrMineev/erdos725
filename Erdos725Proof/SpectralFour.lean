import Erdos725Proof.SpectralFourP

/-!
# Section 8, Corollary `cor:four`: the four-term bounds (`ThmC.ThmCFour`)

`Spectral.thmCFour` proves `ThmC.ThmCFour`, parts (ii)–(iv) of Corollary `cor:four` in the
directed normalisation of `ThmCDefs.lean`.  The matched-versus-free identities of Section 6
(`Setting.link_sym_matched`, `Setting.D_matched_free`, `cnt_link_occ_level_end`) express the
differences by events at level `K - 1`; these are bounded by exchangeability over all vertices
(`Spectral.p_link`, `Spectral.p_touch`, `Spectral.p_inv_touch`), and, for (iv), by the a priori
bound `Spectral.thmCApriori`.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

variable {m n : ℕ}

theorem four_real {n m K V VM T E N : ℝ} (hN : 0 < N) (hK0 : 0 ≤ K) (hK : K + 3 ≤ n)
    (hsum : K * VM + (n - K - 2) * V + T = m * T) (h1 : V ≤ VM + E) (h2 : VM ≤ V + E) :
    |V / N - (m - 1) * (T / N) / (n - 2)| ≤ E / N := by
  have hn2 : 0 < n - 2 := by linarith
  have hE : 0 ≤ E := by linarith
  have e1 : V / N - (m - 1) * (T / N) / (n - 2) = (K * (V - VM)) / ((n - 2) * N) := by
    field_simp
    linarith
  have hb : |K * (V - VM)| ≤ (n - 2) * E := by
    rw [abs_le]
    have a1 : K * (V - VM) ≤ K * E := mul_le_mul_of_nonneg_left (by linarith) hK0
    have a2 : K * (VM - V) ≤ K * E := mul_le_mul_of_nonneg_left (by linarith) hK0
    have a3 : K * E ≤ (n - 2) * E := mul_le_mul_of_nonneg_right (by linarith) hE
    constructor <;> linarith
  rw [e1, abs_div, abs_of_pos (mul_pos hn2 hN), div_le_div_iff₀ (mul_pos hn2 hN) hN]
  calc _ ≤ ((n - 2) * E) * N := mul_le_mul_of_nonneg_right hb hN.le
    _ = _ := by ring

theorem cube_ge {n : ℝ} (hn : 16 ≤ n) : 6 * n ≤ n ^ 3 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (by nlinarith : (0 : ℝ) ≤ n * n - 6)]

theorem fin_lin {n lam t e c : ℝ} (hn : 16 ≤ n) (hl : lam ≤ n) (he : 0 ≤ e) :
    lam * (3.2 * c * t / (n - 3) + e) ≤ c * lam * t / ((n - 3) / 3.2) + n ^ 3 * e := by
  have h3 : (0 : ℝ) < n - 3 := by linarith
  have e1 : c * lam * t / ((n - 3) / 3.2) = lam * (3.2 * c * t / (n - 3)) := by
    field_simp
  have h1 : lam * e ≤ n ^ 3 * e :=
    mul_le_mul_of_nonneg_right (hl.trans (by have := cube_ge hn; linarith)) he
  rw [e1]; linarith

theorem fin_quad {n lam t e d : ℝ} (hn : 16 ≤ n) (hl0 : 0 ≤ lam) (hl : lam ≤ n) (he : 0 ≤ e)
    (hd : 0 ≤ d) (ht : t ≤ 2 * d / (n * (n - 1)) + e) :
    lam * (2 * (3.2 * 4 * (3.2 * 4 * t / (n - 3) + e) / (n - 3) + e))
      ≤ 80 * lam * d / (n ^ 2 * ((n - 3) / 3.2) ^ 2) + n ^ 3 * e := by
  have h3 : (0 : ℝ) < n - 3 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set r := 1 / (n - 3) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 12.8 * r ≤ 1 := by rw [hr, ← mul_div_assoc, div_le_one h3]; linarith
  have e0 : ∀ y : ℝ, y / (n - 3) = y * r := fun y ↦ by rw [hr]; ring
  have e2 : 80 * lam * d / (n ^ 2 * ((n - 3) / 3.2) ^ 2) = 819.2 * (lam * d * r ^ 2) / n ^ 2 := by
    rw [hr]; field_simp; ring
  have hfrac : 2 * d / (n * (n - 1)) * 327.68 ≤ 819.2 * d / n ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hn0 hn1) (by positivity)]
    nlinarith [mul_nonneg hd (mul_nonneg hn0.le (by linarith : (0 : ℝ) ≤ 163.84 * n - 819.2))]
  rw [e0, e0, e2]
  have hq : 0 ≤ lam * r ^ 2 := by positivity
  have m1 : lam * r ^ 2 * (327.68 * t) ≤ lam * r ^ 2 * (819.2 * d / n ^ 2 + 327.68 * e) :=
    mul_le_mul_of_nonneg_left (by linarith) hq
  have m2 : lam * e * (327.68 * r ^ 2 + 25.6 * r + 2) ≤ n * e * 6 := by
    have : 327.68 * r ^ 2 + 25.6 * r + 2 ≤ 6 := by nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hl he) this (by positivity) (by positivity)
  have m3 : n * e * 6 ≤ n ^ 3 * e := by
    have := mul_le_mul_of_nonneg_right (cube_ge hn) he; linarith
  have e3 : 819.2 * (lam * d * r ^ 2) / n ^ 2 = lam * r ^ 2 * (819.2 * d / n ^ 2) := by ring
  rw [e3]
  nlinarith

/-- Passing from level `J` to level `J + 1` costs a factor `λ = n / (n - m)`. -/
theorem lvl_le (hmn : m < n) {J : ℕ} (hJn : J < n) (C : PRect m n → Prop) :
    (cnt (m := m) J C : ℝ) / ThmC.cardOm m n (J + 1) ≤ ThmC.lam m n * Setting.prob J C := by
  have h0 := card_Om_pos hmn J hJn.le
  have h1 := card_Om_pos hmn (J + 1) hJn
  have h2 := card_Om_succ_ge (m := m) J hJn
  have h2R : ((n : ℝ) - m) * (Om m n J).card ≤ n * (Om m n (J + 1)).card := by
    rw [← Nat.cast_sub hmn.le]; exact_mod_cast h2
  unfold ThmC.cardOm ThmC.lam Setting.prob
  have hd : (0 : ℝ) < (n : ℝ) - m := by
    have : (m : ℝ) < n := by exact_mod_cast hmn
    linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by exact_mod_cast h1)
    (mul_pos hd (by exact_mod_cast h0))]
  have hc : (0 : ℝ) ≤ cnt (m := m) J C := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2R hc]

/-- **Lemma `lem:79`(ii)** for the second column of the link; the analogue of
`Setting.link_sym_matched`. -/
theorem link_sym_matched' {J : ℕ} {x c c' s h g : Fin n} (hx : x.val = J) (hs : J + 1 ≤ s.val)
    (hh : J + 1 ≤ h.val) (hg : J + 1 ≤ g.val) (hgs : g ≠ s) (hgh : g ≠ h) :
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c' g R)
        ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c' x R)
          + cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c' x R) ∧ Setting.B8 x g c c' R) ∧
    cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c' x R)
        ≤ cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c' g R)
          + cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c' x R) ∧ Setting.B8 x g c c' R) := by
  have hxg : J ≤ g.val := by omega
  have hsx : s ≠ x := fun e ↦ by rw [e] at hs; omega
  have hhx : h ≠ x := fun e ↦ by rw [e] at hh; omega
  have h0 := Setting.free_matched_sym (m := m) hx hg (fun R ↦ Link R c c' s h ∧ Occ c' x R)
  have h1 : cnt (m := m) (J + 1)
        (fun R ↦ Link (act 1 (Equiv.swap x g) R) c c' s h ∧ Occ c' x (act 1 (Equiv.swap x g) R))
      = cnt (m := m) (J + 1) (fun R ↦ Link R c c' s h ∧ Occ c' g R) := by
    refine cnt_congr fun R hR ↦ and_congr ?_ ?_
    · have e := link_act_symbol (mem_Om.mp hR).1 (Equiv.swap x g) c c' s h
      rwa [Equiv.swap_apply_of_ne_of_ne hsx (Ne.symm hgs),
        Equiv.swap_apply_of_ne_of_ne hhx (Ne.symm hgh)] at e
    · simpa using occ_act' 1 (Equiv.swap x g) R c' g
  have h2 := Setting.switch_error_sym (m := m) hx.ge hxg x
    (fun R ↦ Link R c c' s h ∧ Occ c' x R) (fun R ↦ TouchPair x g c c' x R)
    (fun R hR a b hno hZ ↦ link_occ_symSwap' hR hx.ge hxg a b hno hZ)
  have h3 := Setting.switch_error_sym (m := m) hxg hx.ge x
    (fun R ↦ Link R c c' s h ∧ Occ c' x R) (fun R ↦ TouchPair g x c c' x R)
    (fun R hR a b hno hZ ↦ link_occ_symSwap' hR hxg hx.ge a b hno hZ)
  have h4 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c' x R) ∧ TouchPair x g c c' x R
        ∧ Occ x x R ∧ ¬ Occ x g R)
      ≤ cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c' x R) ∧ Setting.B8 x g c c' R) :=
    cnt_le fun R _ hh ↦ ⟨hh.1, Or.inl hh.2.1⟩
  have h5 : cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c' x R) ∧ TouchPair g x c c' x R
        ∧ Occ x g R ∧ ¬ Occ x x R)
      ≤ cnt (m := m) J (fun R ↦ (Link R c c' s h ∧ Occ c' x R) ∧ Setting.B8 x g c c' R) :=
    cnt_le fun R _ hh ↦ ⟨hh.1, Or.inr hh.2.1⟩
  rw [h1] at h0
  constructor <;> omega

section
variable (m n) (hn : 3 ≤ n) {J : ℕ} (hJn : J < n) (hJ : J + 4 ≤ n)

local notation "tA" => top (two_le hn)
local notation "tB" => top' (two_le hn)
local notation "tC" => top'' hn

include hJ

/-- The sum rule of `cor:four`(ii) at level `J + 1`, with the explicit error event. -/
theorem cU_sum :
    (J + 1) * (cU m n hn (J + 1)
          + cnt (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Link R tC ⟨J, hJn⟩ ⟨J, hJn⟩ tB))
        + (n - J - 3) * cU m n hn (J + 1) + cT m n hn (J + 1) = m * cT m n hn (J + 1) := by
  have t1 : tA ≠ tB := top_ne_top' _
  have hA : J + 1 ≤ (tA).val := by simp; omega
  have hB : J + 1 ≤ (tB).val := by simp; omega
  have hC : J + 1 ≤ (tC).val := by simp; omega
  obtain ⟨l1, -⟩ := cnt_link_occ_level_end (m := m) J hJn (c := tA) (c' := tB) (f := tC)
    (s := tA) (h := tB) hA hB hC (top''_ne_top hn) (top''_ne_top' hn) hA hB
  have key := sum_cnt_link_col (m := m) (J + 1) (c := tA) (c' := tB) (v := tC) (s := tA)
    (h := tB) (g := tB) hA hB hC t1 (top''_ne_top hn) (top''_ne_top' hn)
    (cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ ⟨J, hJn⟩ tB R))
    (fun x hx ↦ by
      have := cnt_link_occ_swap (m := m) (J := J + 1) (x := ⟨J, hJn⟩) (x' := x)
        (Nat.lt_succ_self J) hx hA hB hA hB ⟨J, hJn⟩ tB
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self J) hx hB] at this)
  have z : cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tA tB R) = 0 := by
    classical
    rw [cnt_eq, card_eq_zero, filter_eq_empty_iff]
    exact fun R hR h ↦ Link.not_occ_right (mem_Om.mp hR).1 h.1 h.2
  have o : cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tB tB R)
      = cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB) :=
    cnt_congr fun R _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.occ_right⟩⟩
  rw [z, o, l1, add_zero] at key
  have e : n - (J + 1) - 2 = n - J - 3 := by omega
  rw [e] at key
  exact key

/-- The sum rule of `cor:four`(iii) at level `J + 1`, first column. -/
theorem cV_sum :
    (J + 1) * cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tA ⟨J, hJn⟩ R)
        + (n - J - 3) * cV m n hn (J + 1) + cT m n hn (J + 1) = m * cT m n hn (J + 1) := by
  have t1 : tA ≠ tB := top_ne_top' _
  have hA : J + 1 ≤ (tA).val := by simp; omega
  have hB : J + 1 ≤ (tB).val := by simp; omega
  have hC : J + 1 ≤ (tC).val := by simp; omega
  have key := sum_cnt_link_sym (m := m) (J + 1) (c := tA) (c' := tB) (s := tA)
    (h := tB) (g := tC) hA hB hC t1 (top''_ne_top hn) (top''_ne_top' hn)
    (cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tA ⟨J, hJn⟩ R))
    (fun y hy ↦ by
      have := cnt_link_occ_swap (m := m) (J := J + 1) (x := ⟨J, hJn⟩) (x' := y)
        (Nat.lt_succ_self J) hy hA hB hA hB tA ⟨J, hJn⟩
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self J) hy hA] at this)
  have e : n - (J + 1) - 2 = n - J - 3 := by omega
  rw [e] at key
  exact key

/-- The sum rule of `cor:four`(iii) at level `J + 1`, second column. -/
theorem cV'_sum :
    (J + 1) * cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tB ⟨J, hJn⟩ R)
        + (n - J - 3) * cV' m n hn (J + 1) + cT m n hn (J + 1) = m * cT m n hn (J + 1) := by
  have t1 : tA ≠ tB := top_ne_top' _
  have hA : J + 1 ≤ (tA).val := by simp; omega
  have hB : J + 1 ≤ (tB).val := by simp; omega
  have hC : J + 1 ≤ (tC).val := by simp; omega
  have key := sum_cnt_link_sym' (m := m) (J + 1) (c := tA) (c' := tB) (s := tA)
    (h := tB) (g := tC) hA hB hC t1 (top''_ne_top hn) (top''_ne_top' hn)
    (cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tB ⟨J, hJn⟩ R))
    (fun y hy ↦ by
      have := cnt_link_occ_swap (m := m) (J := J + 1) (x := ⟨J, hJn⟩) (x' := y)
        (Nat.lt_succ_self J) hy hA hB hA hB tB ⟨J, hJn⟩
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self J) hy hB] at this)
  have e : n - (J + 1) - 2 = n - J - 3 := by omega
  rw [e] at key
  exact key

end

/-- **Corollary `cor:four`(ii)–(iv)** in the directed normalisation: `ThmC.ThmCFour`. -/
theorem thmCFour : ThmC.ThmCFour := by
  obtain ⟨n1, h1⟩ := xpAt
  obtain ⟨n2, h2⟩ := thmCApriori
  refine ⟨max (max n1 n2) 16, fun n hn m hm2 hmn hd hn3 K hK1 hK ↦ ?_⟩
  have hn1 : n1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : n2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn16 : 16 ≤ n := (le_max_right _ _).trans hn
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  have hJ : J + 4 ≤ n := by omega
  have hJn : J < n := by omega
  have hmR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  have hd' : (n : ℝ) ^ (11 / 20 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]; exact hd
  have hX := h1 n hn1 m hm1 hmn hd' J (by omega)
  have hap := h2 n hn2 m hmn hd hn3 J (by omega)
  set x : Fin n := ⟨J, hJn⟩ with hxdef
  have hx : x.val = J := rfl
  set tA := top (two_le hn3) with htA
  set tB := top' (two_le hn3) with htB
  set tC := top'' hn3 with htC
  have hA : J + 1 ≤ tA.val := by rw [htA, top_val]; omega
  have hB : J + 1 ≤ tB.val := by rw [htB, top'_val]; omega
  have hC : J + 1 ≤ tC.val := by rw [htC, top''_val]; omega
  have hN : 0 < ThmC.cardOm m n (J + 1) := by
    unfold ThmC.cardOm; exact_mod_cast card_Om_pos hmn (J + 1) hJn
  set N := ThmC.cardOm m n (J + 1) with hNdef
  set L := ThmC.lam m n with hL
  have hnm1 : (1 : ℝ) ≤ (n : ℝ) - m := by linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hl0 : 0 ≤ L := by
    rw [hL, ThmC.lam]; exact div_nonneg hn0 (zero_le_one.trans hnm1)
  have hl : L ≤ n := by
    rw [hL, ThmC.lam]; exact div_le_self hn0 hnm1
  set e := Real.exp (-(n : ℝ)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set t := ThmC.tp m n hn3 J with ht
  have htp : Setting.prob (m := m) J (fun R ↦ Link R tA tB tA tB) = t := rfl
  have h3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have eK : ((n - J - 3 : ℕ) : ℝ) = (n : ℝ) - ((J : ℝ) + 1) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hKR : ((J : ℝ) + 1) + 3 ≤ n := by exact_mod_cast hJ
  have hK0 : (0 : ℝ) ≤ (J : ℝ) + 1 := by positivity
  simp only [Nat.add_sub_cancel]
  have pT := fun a b ha hb ↦ p_touch (m := m) hn3 hJ hX hx a b ha hb
  rw [htp] at pT
  -- the error of (iii)
  have hE : ∀ Q : PRect m n → Prop,
      (∀ R, Q R → Link R tA tB tA tB ∧ Setting.B8 x tC tA tB R) →
      (cnt (m := m) J Q : ℝ) / N ≤ 4 * L * t / ThmC.nStar n + ThmC.errE n := by
    intro Q hQ
    have a1 := lvl_le hmn hJn Q
    have a2 : Setting.prob (m := m) J Q ≤ 3.2 * 4 * t / ((n : ℝ) - 3) + e :=
      (prob_mono J fun R _ h ↦ hQ R h).trans (pT x tC hx.ge (by omega))
    have a3 := fin_lin (lam := L) (t := t) (e := e) (c := 4) hnR hl he0
    exact (a1.trans (mul_le_mul_of_nonneg_left a2 hl0)).trans a3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hs := cU_sum m n hn3 hJn hJ
    set X := cnt (m := m) J (fun R ↦ Link R tA tB tA tB ∧ Link R tC x x tB) with hXdef
    have hsR : ((J : ℝ) + 1) * ((cU m n hn3 (J + 1) : ℝ) + X)
        + ((n : ℝ) - ((J : ℝ) + 1) - 2) * cU m n hn3 (J + 1) + cT m n hn3 (J + 1)
        = m * cT m n hn3 (J + 1) := by
      rw [← eK]; exact_mod_cast hs
    have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have key := four_real (E := (X : ℝ)) hN hK0 hKR hsR
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right hX0) hX0) le_rfl
    refine le_trans key ?_
    have a1 := lvl_le hmn hJn (fun R ↦ Link R tA tB tA tB ∧ Link R tC x x tB)
    have a2 := p_link (m := m) hn3 hJ hX hx
    rw [htp] at a2
    have a3 := fin_lin (lam := L) (t := t) (e := e) (c := 1 / 2) hnR hl he0
    have a4 : L * t / (2 * ThmC.nStar n) = 1 / 2 * L * t / (((n : ℝ) - 3) / 3.2) := by
      have h3' : (n : ℝ) - 3 ≠ 0 := h3.ne'
      rw [ThmC.nStar]; field_simp
    rw [a4]
    exact (a1.trans (mul_le_mul_of_nonneg_left a2 hl0)).trans a3
  · have hs := cV_sum m n hn3 hJn hJ
    obtain ⟨d1, d2⟩ := Setting.link_sym_matched (m := m) (x := x) (c := tA) (c' := tB) (s := tA)
      (h := tB) (g := tC) hx hA hB hC (top''_ne_top hn3) (top''_ne_top' hn3)
    set VM := cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tA x R) with hVM
    set E := cnt (m := m) J
      (fun R ↦ (Link R tA tB tA tB ∧ Occ tA x R) ∧ Setting.B8 x tC tA tB R) with hEdef
    have hsR : ((J : ℝ) + 1) * (VM : ℝ)
        + ((n : ℝ) - ((J : ℝ) + 1) - 2) * cV m n hn3 (J + 1) + cT m n hn3 (J + 1)
        = m * cT m n hn3 (J + 1) := by
      rw [← eK]; exact_mod_cast hs
    have d1R : (cV m n hn3 (J + 1) : ℝ) ≤ VM + E := by exact_mod_cast d1
    have d2R : (VM : ℝ) ≤ cV m n hn3 (J + 1) + E := by exact_mod_cast d2
    exact (four_real hN hK0 hKR hsR d1R d2R).trans (hE _ fun R h ↦ ⟨h.1.1, h.2⟩)
  · have hs := cV'_sum m n hn3 hJn hJ
    obtain ⟨d1, d2⟩ := link_sym_matched' (m := m) (x := x) (c := tA) (c' := tB) (s := tA)
      (h := tB) (g := tC) hx hA hB hC (top''_ne_top hn3) (top''_ne_top' hn3)
    set VM := cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ tB x R) with hVM
    set E := cnt (m := m) J
      (fun R ↦ (Link R tA tB tA tB ∧ Occ tB x R) ∧ Setting.B8 x tC tA tB R) with hEdef
    have hsR : ((J : ℝ) + 1) * (VM : ℝ)
        + ((n : ℝ) - ((J : ℝ) + 1) - 2) * cV' m n hn3 (J + 1) + cT m n hn3 (J + 1)
        = m * cT m n hn3 (J + 1) := by
      rw [← eK]; exact_mod_cast hs
    have d1R : (cV' m n hn3 (J + 1) : ℝ) ≤ VM + E := by exact_mod_cast d1
    have d2R : (VM : ℝ) ≤ cV' m n hn3 (J + 1) + E := by exact_mod_cast d2
    exact (four_real hN hK0 hKR hsR d1R d2R).trans (hE _ fun R h ↦ ⟨h.1.1, h.2⟩)
  · intro x' hx'
    have hD := Setting.D_matched_free (m := m) (x := x) (c := tA) (c' := tB) (f := tC)
      (s := tA) (h := tB) (a := tB) (b := tC) hx hA hB hC (top''_ne_top hn3)
      (top''_ne_top' hn3) hB hC
    set E1 := cnt (m := m) J
      (fun R ↦ SwBad tA tB tA tB tC tB x R ∧ Setting.B9 x tC tB tC R) with hE1
    set E2 := cnt (m := m) J
      (fun R ↦ SwBad tA tB tA tB tB tC x R ∧ Setting.B9 x tC tB tC R) with hE2
    have sw : ∀ g : Fin n, J + 1 ≤ g.val →
        cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ x' g R)
          = cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ x g R) := fun g hg ↦ by
      have := cnt_link_occ_swap (m := m) (J := J + 1) (x := x) (x' := x')
        (Nat.lt_succ_self J) hx' hA hB hA hB x g
      rwa [Equiv.swap_apply_left, swap_apply_ge (Nat.lt_succ_self J) hx' hg] at this
    have hDR : |((cW m n hn3 (J + 1) : ℝ) - cU m n hn3 (J + 1))
        - ((cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ x tC R) : ℝ)
          - cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ x tB R))|
        ≤ (E1 : ℝ) + E2 := by exact_mod_cast hD
    have e1 : ThmC.dp m n hn3 (J + 1) - ThmC.dpm m n hn3 (J + 1) x'
        = (((cW m n hn3 (J + 1) : ℝ) - cU m n hn3 (J + 1))
        - ((cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ x tC R) : ℝ)
          - cnt (m := m) (J + 1) (fun R ↦ Link R tA tB tA tB ∧ Occ x tB R))) / N := by
      unfold ThmC.dp ThmC.dpm ThmC.wp ThmC.up
      rw [sw tC hC, sw tB hB]
      ring
    rw [e1, abs_div, abs_of_pos hN]
    have hstep : ∀ a b : Fin n, a ∈ ({tA, tB, tC} : Finset (Fin n)) →
        b ∈ ({tA, tB, tC} : Finset (Fin n)) → J ≤ a.val → J ≤ b.val →
        (cnt (m := m) J
          (fun R ↦ SwBad tA tB tA tB a b x R ∧ Setting.B9 x tC tB tC R) : ℝ) / N
          ≤ L * (3.2 * 4 * (3.2 * 4 * t / ((n : ℝ) - 3) + e) / ((n : ℝ) - 3) + e) := by
      intro a b ha hb va vb
      have a1 := lvl_le hmn hJn (fun R ↦ SwBad tA tB tA tB a b x R ∧ Setting.B9 x tC tB tC R)
      have a2 := p_inv_touch (m := m) hn3 hJ hX hx a b ha hb
      have a3 : Setting.prob (m := m) J (SwBad tA tB tA tB a b x)
          ≤ 3.2 * 4 * t / ((n : ℝ) - 3) + e := by
        have b1 : Setting.prob (m := m) J (SwBad tA tB tA tB a b x)
            ≤ Setting.prob (m := m) J (fun R ↦ Link R tA tB tA tB ∧ TouchPair a b tA tB x R) :=
          div_le_div_of_nonneg_right (by exact_mod_cast cnt_swBad_le va vb) (Nat.cast_nonneg _)
        exact (b1.trans (prob_mono J fun R _ h ↦ ⟨h.1, Or.inl h.2⟩)).trans (pT a b va vb)
      have a4 : 3.2 * 4 * Setting.prob (m := m) J (SwBad tA tB tA tB a b x) / ((n : ℝ) - 3)
          ≤ 3.2 * 4 * (3.2 * 4 * t / ((n : ℝ) - 3) + e) / ((n : ℝ) - 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a3 (by norm_num)) h3.le
      exact a1.trans (mul_le_mul_of_nonneg_left (by linarith) hl0)
    have s1 := hstep tC tB (by simp) (by simp) (by omega) (by omega)
    have s2 := hstep tB tC (by simp) (by simp) (by omega) (by omega)
    have hdm : (0 : ℝ) ≤ (n : ℝ) - m := by linarith
    have fq := fin_quad (lam := L) (t := t) (e := e) (d := (n : ℝ) - m) hnR hl0 hl he0 hdm hap
    have hsum : ((E1 : ℝ) + E2) / N
        ≤ L * (2 * (3.2 * 4 * (3.2 * 4 * t / ((n : ℝ) - 3) + e) / ((n : ℝ) - 3) + e)) := by
      rw [add_div]; linarith
    exact ((div_le_div_of_nonneg_right hDR hN.le).trans hsum).trans fq

end Erdos725Proof.Spectral
