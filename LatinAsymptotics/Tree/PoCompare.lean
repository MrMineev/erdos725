import LatinAsymptotics.Tree.Close

/-!
# The tree cost against the Poisson cost
-/

open scoped ENNReal

namespace LatinAsymptotics

theorem Law.Close.mono {L L' : Law} {η η' : ℝ} (h : L.Close L' η) (hη : η ≤ η') :
    L.Close L' η' := fun f B hf ↦
  (h f B hf).trans (mul_le_mul_of_nonneg_right hη ((abs_nonneg _).trans (hf 0)))

theorem Law.poSum_eq (L : Law) (lam : ℝ) (f : ℝ≥0∞ → ℝ) :
    L.poSum lam f = poE lam fun k ↦ L.listK k fun zs ↦ f zs.sum := by
  show ∑' k, poW lam k * L.sumN k f = ∑' k, poW lam k * L.listK k fun zs ↦ f zs.sum
  simp_rw [Law.sumN_eq_listK]

/-- One step of the comparison: a binomial sum of thinned variables against a Poisson sum. -/
theorem Law.Close.sum {L L' : Law} {η : ℝ} (h : L.Close L' η) (hη : 0 ≤ η) (hL : L.IsProb)
    (hL' : L'.IsProb) {s Λ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {n d : ℕ} (hnd : n ≤ d)
    (hd : d ≤ n + 2) (hΛ : d * s ≤ Λ) :
    Law.Close ((L.thin s).sumN n) (L'.poSum (d * s)) (Λ * η + (2 * Λ + 12) * s) := fun f B hf ↦ by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0)
  rw [Law.thin_sumN hL s n f ⟨B, hf⟩, Law.poSum_eq]
  simp_rw [Law.sumN_eq_listK]
  have key := binE_listK_poE h hL hL' hs0 hs1 hnd (F := fun zs ↦ f zs.sum) (B := B)
    fun zs ↦ hf _
  have hns : (n : ℝ) * s ≤ Λ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hnd) hs0).trans hΛ
  have ht : ((d - n : ℕ) : ℝ) * s ≤ 2 * s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d - n ≤ 2)) hs0
  have ht0 : 0 ≤ ((d - n : ℕ) : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0
  have hηB : 0 ≤ η * B := mul_nonneg hη hB
  have h1 : (n : ℝ) * s * (η * B) ≤ Λ * (η * B) := mul_le_mul_of_nonneg_right hns hηB
  have h2 : (n : ℝ) * (2 * s ^ 2 * B) ≤ 2 * Λ * s * B := by
    have : (n : ℝ) * s * (2 * s * B) ≤ Λ * (2 * s * B) :=
      mul_le_mul_of_nonneg_right hns (by positivity)
    nlinarith
  have h3 : 2 * (((d - n : ℕ) : ℝ) * s) * B ≤ 4 * s * B := by nlinarith
  have h4 : 2 * (((d - n : ℕ) : ℝ) * s) ^ 2 * B ≤ 8 * s * B := by
    have a : (((d - n : ℕ) : ℝ) * s) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have b : s ^ 2 ≤ s := by nlinarith
    have c : (((d - n : ℕ) : ℝ) * s) ^ 2 ≤ 4 * s := by nlinarith
    nlinarith
  nlinarith

/-- The error of the comparison at height `j`. -/
noncomputable def poErr (Λ s : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (1 + Λ) * poErr Λ s j + (2 * Λ + 12) * s

theorem poErr_nonneg {Λ s : ℝ} (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) : ∀ j, 0 ≤ poErr Λ s j
  | 0 => le_rfl
  | j + 1 => by
    have := poErr_nonneg hΛ hs j
    show 0 ≤ (1 + Λ) * poErr Λ s j + (2 * Λ + 12) * s
    positivity

/-- The laws of the messages on the binomial tree are close to those on the Poisson tree. -/
theorem msgLaw_close {s Λ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 2 ≤ d)
    (hΛ : d * s ≤ Λ) : ∀ j : ℕ,
    (msgLaw s d j).cp.Close (msgLawP (d * s) j).cp (poErr Λ s j) ∧
    (msgLaw s d j).cc.Close (msgLawP (d * s) j).cc (poErr Λ s j) ∧
    (msgLaw s d j).sp.Close (msgLawP (d * s) j).sp (poErr Λ s j) ∧
    (msgLaw s d j).sn.Close (msgLawP (d * s) j).sn (poErr Λ s j)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro f B hf <;> simp [msgLaw, msgLawP, poErr]
  | j + 1 => by
    have hΛ0 : 0 ≤ Λ := (mul_nonneg (Nat.cast_nonneg _) hs0).trans hΛ
    have hlam : 0 ≤ (d : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0
    obtain ⟨ccp, ccc, csp, csn⟩ := msgLaw_close hs0 hs1 hd hΛ j
    obtain ⟨pcp, pcc, psp, psn⟩ := msgLaw_isProb hs0 hs1 d j
    obtain ⟨qcp, qcc, qsp, qsn⟩ := msgLawP_isProb hlam j
    have hE := poErr_nonneg hΛ0 hs0 j
    have s1 := fun {L L' : Law} (h : L.Close L' (poErr Λ s j)) (hL : L.IsProb) (hL' : L'.IsProb) ↦
      h.sum hE hL hL' hs0 hs1 (n := d - 1) (d := d) (by omega) (by omega) hΛ
    have s2 := fun {L L' : Law} (h : L.Close L' (poErr Λ s j)) (hL : L.IsProb) (hL' : L'.IsProb) ↦
      h.sum hE hL hL' hs0 hs1 (n := d - 2) (d := d) (by omega) (by omega) hΛ
    have le1 : Λ * poErr Λ s j + (2 * Λ + 12) * s ≤ poErr Λ s (j + 1) := by
      show _ ≤ (1 + Λ) * poErr Λ s j + (2 * Λ + 12) * s
      linarith
    have eq1 : poErr Λ s j + (Λ * poErr Λ s j + (2 * Λ + 12) * s) = poErr Λ s (j + 1) := by
      show _ = (1 + Λ) * poErr Λ s j + (2 * Λ + 12) * s
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((s1 csn psn qsn).map _).mono le1
    · rw [← eq1]
      exact csp.bind psp
        (K := fun x f ↦ ((msgLaw s d j).sn.thin s).sumN (d - 2) fun y ↦ f (x + y)⁻¹)
        (K' := fun x f ↦ (msgLawP (d * s) j).sn.poSum (d * s) fun y ↦ f (x + y)⁻¹)
        (fun x ↦ ((psn.thin hs0 hs1).sumN (d - 2)).map _) (fun x ↦ (qsn.poSum hlam).map _)
        fun x ↦ (s2 csn psn qsn).map _
    · exact ((s1 ccc pcc qcc).map _).mono le1
    · rw [← eq1]
      exact ccp.bind pcp
        (K := fun x f ↦ ((msgLaw s d j).cc.thin s).sumN (d - 2) fun y ↦ f (x + y)⁻¹)
        (K' := fun x f ↦ (msgLawP (d * s) j).cc.poSum (d * s) fun y ↦ f (x + y)⁻¹)
        (fun x ↦ ((pcc.thin hs0 hs1).sumN (d - 2)).map _) (fun x ↦ (qcc.poSum hlam).map _)
        fun x ↦ (s2 ccc pcc qcc).map _

end LatinAsymptotics

namespace LatinAsymptotics

theorem wsum_nonneg : ∀ (c : ℝ≥0∞) (zs : List ℝ≥0∞), 0 ≤ wsum c zs
  | _, [] => le_rfl
  | c, z :: zs => add_nonneg ENNReal.toReal_nonneg (wsum_nonneg (c + z) zs)

/-- The cost at the root is bounded. -/
theorem rootCost_abs_le {m : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (x : ℝ≥0∞)
    (zs : List ℝ≥0∞) : |rootCost m ε x zs| ≤ Real.log (m / ε) := by
  unfold rootCost
  split_ifs with hm
  · set p := ((1 + zs.sum * x⁻¹)⁻¹).toReal with hp
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := by
      have : (1 + zs.sum * x⁻¹)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_self_add
      have h := ENNReal.toReal_mono ENNReal.one_ne_top this
      rwa [ENNReal.toReal_one] at h
    have hw := wsum_nonneg x zs
    have hmax : (0 : ℝ) < max 1 (p + wsum x zs) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hq0 : 0 ≤ p / max 1 (p + wsum x zs) := div_nonneg hp0 hmax.le
    have hq1 : p / max 1 (p + wsum x zs) ≤ 1 :=
      (div_le_one hmax).2 (hp1.trans (le_max_left _ _))
    have hl : (0 : ℝ) < ((zs.length + 1 : ℕ) : ℝ) := by positivity
    have hlm : ((zs.length + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hm
    have hm0 : (0 : ℝ) < m := hl.trans_le hlm
    have hA1 : (1 - ε) * (p / max 1 (p + wsum x zs)) + ε / ((zs.length + 1 : ℕ) : ℝ) ≤ 1 := by
      have a : (1 - ε) * (p / max 1 (p + wsum x zs)) ≤ (1 - ε) * 1 :=
        mul_le_mul_of_nonneg_left hq1 (by linarith)
      have b : ε / ((zs.length + 1 : ℕ) : ℝ) ≤ ε :=
        div_le_self hε0.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
      linarith
    have hA0 : ε / m ≤ (1 - ε) * (p / max 1 (p + wsum x zs)) + ε / ((zs.length + 1 : ℕ) : ℝ) := by
      have a : 0 ≤ (1 - ε) * (p / max 1 (p + wsum x zs)) := mul_nonneg (by linarith) hq0
      have b : ε / m ≤ ε / ((zs.length + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left hε0.le hl hlm
      linarith
    have hpos : 0 < ε / m := div_pos hε0 hm0
    have l1 := Real.log_le_log hpos hA0
    have l2 := Real.log_nonpos (hpos.le.trans hA0) hA1
    have e : Real.log (m / ε) = -Real.log (ε / m) := by
      rw [← Real.log_inv, inv_div]
    rw [abs_neg, abs_of_nonpos l2, e]
    linarith
  · rw [abs_zero]
    by_cases hm0 : m = 0
    · simp [hm0]
    · exact Real.log_nonneg ((one_le_div hε0).2
        (hε1.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0)))

/-- The cost on the tree of words is within `O(s)` of the cost on the Poisson tree. -/
theorem treeCost_poisson {d : ℕ} (o : Fin d) {N r : ℕ} (hr : r + 2 ≤ 2 * N) (m : ℕ) {ε s Λ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hd : 2 ≤ d) (hΛ : d * s ≤ Λ) :
    |treeCost o N r m ε s - costP r m ε (d * s)| ≤ poErr Λ s (r + 1) * Real.log (m / ε) := by
  set B := Real.log (m / ε) with hB
  have hΛ0 : 0 ≤ Λ := (mul_nonneg (Nat.cast_nonneg _) hs0).trans hΛ
  have hlam : 0 ≤ (d : ℝ) * s := mul_nonneg (Nat.cast_nonneg _) hs0
  obtain ⟨-, -, csp, csn⟩ := msgLaw_close hs0 hs1 hd hΛ r
  obtain ⟨-, -, psp, psn⟩ := msgLaw_isProb hs0 hs1 d r
  obtain ⟨-, -, qsp, qsn⟩ := msgLawP_isProb hlam r
  have hE := poErr_nonneg hΛ0 hs0 r
  have hF : ∀ x zs, |rootCost m ε x zs| ≤ B := rootCost_abs_le hε0 hε1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hF 0 [])
  rw [treeCost_law o hr]
  simp_rw [Law.listB_reduce psn s _ _ (hF _)]
  show |(msgLaw s d r).sp (fun x ↦ binE s (d - 1) fun k ↦ (msgLaw s d r).sn.listK k
      (rootCost m ε x)) - (msgLawP (d * s) r).sp (fun x ↦ poE (d * s) fun k ↦
      (msgLawP (d * s) r).sn.listK k (rootCost m ε x))| ≤ _
  set g : ℝ≥0∞ → ℝ := fun x ↦ binE s (d - 1) fun k ↦ (msgLaw s d r).sn.listK k (rootCost m ε x)
  set g' : ℝ≥0∞ → ℝ := fun x ↦ poE (d * s) fun k ↦ (msgLawP (d * s) r).sn.listK k
    (rootCost m ε x)
  have hg' : ∀ x, |g' x| ≤ B := fun x ↦ poE_abs_le hlam fun k ↦ qsn.listK_abs_le k _ (hF x)
  have hgg : ∀ x, |g x - g' x| ≤ (Λ * poErr Λ s r + (2 * Λ + 12) * s) * B := fun x ↦ by
    have key := binE_listK_poE csn psn qsn hs0 hs1 (n := d - 1) (d := d) (by omega) (hF x)
    have hns : ((d - 1 : ℕ) : ℝ) * s ≤ Λ :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hs0).trans hΛ
    have e1 : d - (d - 1) = 1 := by omega
    rw [e1] at key
    have hηB : 0 ≤ poErr Λ s r * B := mul_nonneg hE hB0
    have h1 := mul_le_mul_of_nonneg_right hns hηB
    have h2 : ((d - 1 : ℕ) : ℝ) * (2 * s ^ 2 * B) ≤ 2 * Λ * s * B := by
      have : ((d - 1 : ℕ) : ℝ) * s * (2 * s * B) ≤ Λ * (2 * s * B) :=
        mul_le_mul_of_nonneg_right hns (by positivity)
      nlinarith
    have b : s ^ 2 ≤ s := by nlinarith
    have h3 : 2 * (((1 : ℕ) : ℝ) * s) ^ 2 * B ≤ 2 * s * B := by
      have : s ^ 2 * B ≤ s * B := mul_le_mul_of_nonneg_right b hB0
      simp only [Nat.cast_one, one_mul]; linarith
    have h4 : 0 ≤ s * B := mul_nonneg hs0 hB0
    simp only [Nat.cast_one, one_mul] at key h3
    show |binE s (d - 1) (fun k ↦ (msgLaw s d r).sn.listK k (rootCost m ε x))
      - poE (d * s) fun k ↦ (msgLawP (d * s) r).sn.listK k (rootCost m ε x)| ≤ _
    nlinarith
  have hg : Bdd g := ⟨B + (Λ * poErr Λ s r + (2 * Λ + 12) * s) * B, fun x ↦ by
    have := abs_sub_le (g x) (g' x) 0
    have := hgg x
    have := hg' x
    simp only [sub_zero] at *
    linarith⟩
  have t1 := psp.abs_sub_le hg ⟨B, hg'⟩ hgg
  have t2 := csp g' B hg'
  have t3 := abs_sub_le ((msgLaw s d r).sp g) ((msgLaw s d r).sp g') ((msgLawP (d * s) r).sp g')
  have e : poErr Λ s (r + 1) = (1 + Λ) * poErr Λ s r + (2 * Λ + 12) * s := rfl
  rw [e]
  linarith

end LatinAsymptotics
