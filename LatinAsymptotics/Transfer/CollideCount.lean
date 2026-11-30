import LatinAsymptotics.Transfer.Collide
import LatinAsymptotics.Transfer.BadBound
import LatinAsymptotics.Transfer.PatternCount
import LatinAsymptotics.Intercalates

/-!
# The total charge for the repeated columns

The pairs of words of the exploration which end at the same column are counted by copies of
patterns (`sum_collW_le_copies`), and the copies are counted by Lemma "patcount". With the
bound of Kwan, Sah and Sawhney on the intercalates, the charge summed over the columns and
the Latin squares is at most `M (d + n / d) L_n`, where `d = n - k` and `M` depends only on the
radius and on the bound `Λ` for `s d` (`sum_coll_le`).
-/

open Finset

namespace LatinAsymptotics

/-- Comparison of two sums by a relation which determines the index of the first sum. -/
theorem sum_le_sum_of_rel {α β : Type*} (D : Finset α) (Z : Finset β) (g : α → ℝ) (w : β → ℝ)
    (R : α → β → Prop) (hw : ∀ z ∈ Z, 0 ≤ w z)
    (hR : ∀ x x' z, R x z → R x' z → x = x')
    (h : ∀ x ∈ D, g x ≠ 0 → ∃ z ∈ Z, R x z ∧ g x ≤ w z) :
    ∑ x ∈ D, g x ≤ ∑ z ∈ Z, w z := by
  classical
  have h' : ∀ x : {x // x ∈ D.filter (g · ≠ 0)}, ∃ z ∈ Z, R x.1 z ∧ g x.1 ≤ w z :=
    fun x ↦ h x.1 (mem_filter.1 x.2).1 (mem_filter.1 x.2).2
  choose F hFZ hFR hFw using h'
  calc ∑ x ∈ D, g x = ∑ x ∈ D.filter (g · ≠ 0), g x := (sum_filter_ne_zero D).symm
    _ = ∑ x ∈ (D.filter (g · ≠ 0)).attach, g x.1 := (sum_attach _ _).symm
    _ ≤ ∑ x ∈ (D.filter (g · ≠ 0)).attach, w (F x) := sum_le_sum fun x _ ↦ hFw x
    _ = ∑ z ∈ (D.filter (g · ≠ 0)).attach.image F, w z :=
      (sum_image fun x _ x' _ e ↦ Subtype.ext (hR _ _ _ (hFR x) (by rw [e]; exact hFR x'))).symm
    _ ≤ ∑ z ∈ Z, w z :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun x _ ↦ hFZ x) fun z hz _ ↦ hw z hz

variable {n K : ℕ}

noncomputable instance : Fintype (Pattern K) :=
  Fintype.ofInjective (fun P ↦ (P.T, P.f)) (by
    rintro ⟨T, f, _, _, _, _⟩ ⟨T', f', _, _, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl)

/-- The lists of at most `N` pairs. -/
noncomputable def codes (K N : ℕ) : Finset (List (Fin K × Fin K)) :=
  (range (N + 1)).biUnion fun i ↦ wordsOf i

/-- The data which, with a copy of a pattern, determine a pair of words. -/
noncomputable def codeSet (K N : ℕ) :
    Finset (Fin K × List (Fin K × Fin K) × List (Fin K × Fin K)) :=
  univ ×ˢ codes K N ×ˢ codes K N

/-- The colliding pairs of words are counted by copies of patterns. -/
theorem sum_collW_le_copies (X : Rect n n) (k : Fin n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (N : ℕ) :
    ∑ u : Fin n, ∑ x ∈ insert [] (Lset N) ×ˢ insert [] (Lset N),
        collW (rowZero k) s (posC (latinColouring X k).ρ u) x
      ≤ ∑ K ∈ range (4 * N + 2), ((codeSet K N).card : ℝ) *
          ∑ P : Pattern K, s ^ P.T.card * ((copies P X k).card : ℝ) := by
  classical
  set ρ := (latinColouring X k).ρ with hρ
  set o := rowZero k with ho
  set Q : Finset (List (Fin (n - k))) := insert [] (Lset N) with hQdef
  have hinj : ∀ c i j, ρ i c = ρ j c → i = j := (latinColouring X k).inj
  have hinj' : ∀ w i j, (ρ i).symm w = (ρ j).symm w → i = j :=
    fun w i j h ↦ (latinColouring X k).inj' w i j h
  have hQ : ∀ τ ∈ Q, Red τ ∧ τ.length % 2 = 0 ∧ τ.length ≤ 2 * N := by
    intro τ hτ
    rcases mem_insert.1 hτ with rfl | h
    · exact ⟨by simp [Red], by simp, by simp⟩
    · obtain ⟨hr, i, hi, hlen⟩ := mem_Lset.1 h
      exact ⟨hr, by omega, by omega⟩
  let cardV : Fin n × (List (Fin (n - k)) × List (Fin (n - k))) → ℕ := fun y ↦
    ((insert [] (need o y.2.1 ∪ need o y.2.2)).image (posC ρ y.1)).card
  let g : Fin n × (List (Fin (n - k)) × List (Fin (n - k))) → ℝ := fun y ↦
    collW o s (posC ρ y.1) y.2
  have hL : ∑ u : Fin n, ∑ x ∈ Q ×ˢ Q, collW o s (posC ρ u) x
      = ∑ y ∈ (univ : Finset (Fin n)) ×ˢ (Q ×ˢ Q), g y := by rw [sum_product]
  rw [hL]
  have hmaps : ∀ y ∈ (univ : Finset (Fin n)) ×ˢ (Q ×ˢ Q), cardV y ∈ range (4 * N + 2) := by
    rintro ⟨u, τ, τ'⟩ hy
    simp only [mem_product, mem_univ, true_and] at hy
    have h1 := (hQ τ hy.1).2.2
    have h2 := (hQ τ' hy.2).2.2
    have h3 := card_need_le o _ τ rfl
    have h4 := card_need_le o _ τ' rfl
    have h5 := card_union_le (need o τ) (need o τ')
    have h6 := card_insert_le ([] : List (Fin (n - k))) (need o τ ∪ need o τ')
    have h7 : cardV (u, τ, τ') ≤ (insert [] (need o τ ∪ need o τ')).card := card_image_le
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_le_sum fun K _ ↦ ?_
  let w : (Pattern K × (Fin K → Fin n)) ×
      (Fin K × List (Fin K × Fin K) × List (Fin K × Fin K)) → ℝ := fun z ↦
    if z.1.2 ∈ copies z.1.1 X k then s ^ z.1.1.T.card else 0
  have hR : ((codeSet K N).card : ℝ) * ∑ P : Pattern K, s ^ P.T.card * ((copies P X k).card : ℝ)
      = ∑ z ∈ ((univ : Finset (Pattern K)) ×ˢ (univ : Finset (Fin K → Fin n))) ×ˢ codeSet K N,
          w z := by
    rw [sum_product]
    simp only [w, sum_const, nsmul_eq_mul, ← mul_sum]
    congr 1
    rw [sum_product]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [eq_comm]
    show ∑ y, (if y ∈ copies P X k then s ^ P.T.card else 0) = _
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hR]
  refine sum_le_sum_of_rel _ _ g w (fun y z ↦ z.1.2 z.2.1 = y.1 ∧
      z.2.2.1.map (Prod.map z.1.2 z.1.2) = trace ρ o y.1 y.2.1 ∧
      z.2.2.2.map (Prod.map z.1.2 z.1.2) = trace ρ o y.1 y.2.2 ∧
      y.2.1.length % 2 = 0 ∧ y.2.2.length % 2 = 0) ?_ ?_ ?_
  · intro z _
    simp only [w]
    split_ifs
    · positivity
    · exact le_rfl
  · rintro ⟨u, τ, τ'⟩ ⟨u1, τ1, τ1'⟩ z ⟨h1, h2, h3, h4, h5⟩ ⟨h1', h2', h3', h4', h5'⟩
    simp only at h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
    have hu : u = u1 := h1.symm.trans h1'
    subst hu
    have e1 := trace_injective ρ o u hinj hinj' _ τ τ1 rfl h4 h4' (h2.symm.trans h2')
    have e2 := trace_injective ρ o u hinj hinj' _ τ' τ1' rfl h5 h5' (h3.symm.trans h3')
    rw [e1, e2]
  · rintro ⟨u, τ, τ'⟩ hy hg
    obtain ⟨hyD, hyK⟩ := mem_filter.1 hy
    simp only [mem_product, mem_univ, true_and] at hyD
    obtain ⟨hr, hev, hlen⟩ := hQ τ hyD.1
    obtain ⟨hr', hev', hlen'⟩ := hQ τ' hyD.2
    have hcond : τ ≠ τ' ∧ posC ρ u τ = posC ρ u τ' := by
      by_contra hc
      exact hg (if_neg hc)
    obtain ⟨P, c, u0, l, l', hcop, hPT, hu0, hl, hl', hll, hll'⟩ :=
      exists_copy X k u hr hr' hev hev' hcond.1 hcond.2 K hyK
    have hcode : ∀ {m : List (Fin K × Fin K)}, m.length ≤ N → m ∈ codes K N := fun {m} hm ↦
      mem_biUnion.2 ⟨m.length, mem_range.2 (by omega), (mem_wordsOf _ _).2 rfl⟩
    refine ⟨((P, c), (u0, l, l')), ?_, ⟨hu0, hl, hl', hev, hev'⟩, ?_⟩
    · simp only [codeSet, mem_product, mem_univ, true_and]
      exact ⟨hcode (by omega), hcode (by omega)⟩
    · have h1 : g (u, τ, τ') = s ^ ((need o τ ∪ need o τ').card - 1) := if_pos hcond
      have h2 : w ((P, c), (u0, l, l')) = s ^ P.T.card := if_pos hcop
      rw [h1, h2]
      exact pow_le_pow_of_le_one hs0 hs1 hPT

/-- The constant of `pattern_weight_le`. -/
noncomputable def patConst (N : ℕ) (Λm C' : ℝ) : ℝ :=
  Λm ^ ((4 * N + 2) ^ 2) * (1 + ((4 * N + 2) ^ 2 : ℕ) + (((4 * N + 2) ^ 2 : ℕ) : ℝ) ^ 2
    + 4 * ((4 * N + 2) ^ 2 : ℕ) * C')

theorem patConst_nonneg (N : ℕ) {Λm C' : ℝ} (hΛ1 : 1 ≤ Λm) (hC'0 : 0 ≤ C') :
    0 ≤ patConst N Λm C' := by
  unfold patConst
  have : (0 : ℝ) ≤ Λm := by linarith
  positivity

/-- The weighted number of copies of one pattern, by Lemma "patcount". -/
theorem pattern_weight_le (N : ℕ) {Λm C' : ℝ} (hΛ1 : 1 ≤ Λm) (hC'0 : 0 ≤ C') (k : Fin n)
    {s : ℝ} (hs0 : 0 ≤ s) (hsdm : s * ((n - k : ℕ) : ℝ) ≤ Λm)
    (hI : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C' * (n : ℝ) ^ 2 * Erdos725.L n n)
    (hK : K < 4 * N + 2) (P : Pattern K) :
    s ^ P.T.card * ∑ X : Rect n n, ((copies P X k).card : ℝ)
      ≤ (patConst N Λm 0 * (((n - k : ℕ) : ℝ) + n / ((n - k : ℕ) : ℝ))
          + 4 * ((4 * N + 2) ^ 2 : ℕ) * Λm ^ ((4 * N + 2) ^ 2) * C') * Erdos725.L n n := by
  unfold patConst
  set t0 : ℕ := (4 * N + 2) ^ 2 with ht0
  set B := Λm ^ t0 with hB
  have hΛ0 : (0 : ℝ) ≤ Λm := by linarith
  have hB0 : 0 ≤ B := by positivity
  set W := B * (1 + t0 + (t0 : ℝ) ^ 2 + 4 * t0 * 0) with hW
  have hW0 : 0 ≤ W := by positivity
  set d : ℝ := ((n - k : ℕ) : ℝ) with hd
  have hd1 : 1 ≤ d := by
    have : 1 ≤ n - (k : ℕ) := by have := k.2; omega
    rw [hd]
    exact_mod_cast this
  have hd0 : 0 < d := by linarith
  have hnd : d ≤ n := by
    rw [hd]; exact_mod_cast Nat.sub_le _ _
  set r : ℝ := n / d with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hd0]; linarith
  set q := d + r with hq
  have hLn : (0 : ℝ) ≤ Erdos725.L n n := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
  have hsd0 : 0 ≤ s * d := by positivity
  set t := P.T.card with ht
  have htt : t ≤ t0 := by
    have h1 : t ≤ Fintype.card (Fin K × Fin K) := card_le_univ _
    rw [Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : K * K ≤ (4 * N + 2) * (4 * N + 2) := Nat.mul_le_mul hK.le hK.le
    rw [ht0, sq]
    omega
  have httR : (t : ℝ) ≤ t0 := by exact_mod_cast htt
  have ht0R : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hE : (s * d) ^ t ≤ B :=
    (pow_le_pow_left₀ hsd0 hsdm t).trans (pow_le_pow_right₀ hΛ1 htt)
  have hE0 : 0 ≤ (s * d) ^ t := by positivity
  have hG : (t : ℝ) ^ 2 * (s ^ t * d ^ (t - 1)) ≤ (t0 : ℝ) ^ 2 * (B / d) := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      positivity
    · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have h1 : s ^ t * d ^ (t - 1) = (s * d) ^ t' * s := by
        rw [ht', Nat.add_sub_cancel, mul_pow, pow_succ]; ring
      have h2 : (s * d) ^ t' ≤ Λm ^ t' := pow_le_pow_left₀ hsd0 hsdm t'
      have h3 : s ≤ Λm / d := by rw [le_div_iff₀ hd0]; exact hsdm
      have h4 : (s * d) ^ t' * s ≤ Λm ^ t' * (Λm / d) :=
        mul_le_mul h2 h3 hs0 (by positivity)
      have h5 : Λm ^ t' * (Λm / d) = Λm ^ t / d := by rw [ht', pow_succ]; ring
      have h6 : Λm ^ t / d ≤ B / d := by
        have := pow_le_pow_right₀ hΛ1 htt
        gcongr
      have h7 : s ^ t * d ^ (t - 1) ≤ B / d := by rw [h1]; linarith
      have h8 : (0 : ℝ) ≤ s ^ t * d ^ (t - 1) := by positivity
      have h9 : (t : ℝ) ^ 2 ≤ (t0 : ℝ) ^ 2 := by gcongr
      exact mul_le_mul h9 h7 h8 (by positivity)
  have hmain := sum_copies_le P k
  rw [← ht, ← hd] at hmain
  have hst0 : 0 ≤ s ^ t := by positivity
  have e1 : s ^ t * d ^ (t + 1) = (s * d) ^ t * d := by rw [mul_pow, pow_succ]; ring
  have e2 : s ^ t * d ^ t = (s * d) ^ t := by rw [mul_pow]
  have hI' : 4 * (t : ℝ) * d ^ t / (n : ℝ) ^ 2 * ∑ X : Rect n n, (intercalates X.1 : ℝ)
      ≤ 4 * (t : ℝ) * d ^ t * C' * Erdos725.L n n := by
    have h1 : (0 : ℝ) ≤ 4 * (t : ℝ) * d ^ t / (n : ℝ) ^ 2 := by positivity
    calc 4 * (t : ℝ) * d ^ t / (n : ℝ) ^ 2 * ∑ X : Rect n n, (intercalates X.1 : ℝ)
        ≤ 4 * (t : ℝ) * d ^ t / (n : ℝ) ^ 2 * (C' * (n : ℝ) ^ 2 * Erdos725.L n n) :=
          mul_le_mul_of_nonneg_left hI h1
      _ = 4 * (t : ℝ) * d ^ t * C' * Erdos725.L n n := by field_simp
  have hstep : s ^ t * ∑ X : Rect n n, ((copies P X k).card : ℝ)
      ≤ ((s * d) ^ t * d + t * (s * d) ^ t + n * ((t : ℝ) ^ 2 * (s ^ t * d ^ (t - 1)))
          + 4 * t * (s * d) ^ t * C') * Erdos725.L n n := by
    calc s ^ t * ∑ X : Rect n n, ((copies P X k).card : ℝ)
        ≤ s ^ t * ((d ^ (t + 1) + t * d ^ t + (t : ℝ) ^ 2 * (n * d ^ (t - 1)))
            * Erdos725.L n n + 4 * (t : ℝ) * d ^ t * C' * Erdos725.L n n) :=
          mul_le_mul_of_nonneg_left (hmain.trans (by linarith)) hst0
      _ = (s ^ t * d ^ (t + 1) + t * (s ^ t * d ^ t)
            + n * ((t : ℝ) ^ 2 * (s ^ t * d ^ (t - 1)))
            + 4 * t * (s ^ t * d ^ t) * C') * Erdos725.L n n := by ring
      _ = _ := by rw [e1, e2]
  refine hstep.trans (mul_le_mul_of_nonneg_right ?_ hLn)
  have a1 : (s * d) ^ t * d ≤ B * d := mul_le_mul_of_nonneg_right hE hd0.le
  have a2 : (t : ℝ) * (s * d) ^ t ≤ t0 * B := mul_le_mul httR hE hE0 (by positivity)
  have a3 : (n : ℝ) * ((t : ℝ) ^ 2 * (s ^ t * d ^ (t - 1))) ≤ n * ((t0 : ℝ) ^ 2 * (B / d)) :=
    mul_le_mul_of_nonneg_left hG hn0.le
  have a3' : (n : ℝ) * ((t0 : ℝ) ^ 2 * (B / d)) = (t0 : ℝ) ^ 2 * B * r := by rw [hr]; ring
  have a4 : 4 * (t : ℝ) * (s * d) ^ t * C' ≤ 4 * t0 * B * C' := by
    calc 4 * (t : ℝ) * (s * d) ^ t * C' = 4 * ((t : ℝ) * (s * d) ^ t) * C' := by ring
      _ ≤ 4 * ((t0 : ℝ) * B) * C' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a2 (by norm_num)) hC'0
      _ = 4 * t0 * B * C' := by ring
  have hq1 : 1 ≤ q := by rw [hq]; linarith only [hd1, hr1]
  have b1 : B * d ≤ B * q :=
    mul_le_mul_of_nonneg_left (by rw [hq]; linarith only [hr1]) hB0
  have b2 : (t0 : ℝ) * B ≤ t0 * B * q := le_mul_of_one_le_right (by positivity) hq1
  have b3 : (t0 : ℝ) ^ 2 * B * r ≤ (t0 : ℝ) ^ 2 * B * q :=
    mul_le_mul_of_nonneg_left (by rw [hq]; linarith only [hd1]) (by positivity)
  have e : W * q = B * q + t0 * B * q + (t0 : ℝ) ^ 2 * B * q := by
    rw [hW]; ring
  rw [e]
  linarith only [a1, a2, a3, a3', a4, b1, b2, b3]

/-- **The charge for the repeated columns**, summed over the columns and the Latin squares. -/
theorem sum_coll_le (N : ℕ) (Λ : ℝ) :
    ∃ M M₁ : ℝ, 0 ≤ M ∧ 0 ≤ M₁ ∧ ∀ (n : ℕ) (C : ℝ), 0 ≤ C →
      ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n →
      ∀ (k : Fin n) (s : ℝ), 0 ≤ s → s ≤ 1 →
      s * ((n - k : ℕ) : ℝ) ≤ Λ →
      ∑ X : Rect n n, ∑ u : Fin n, ∑ x ∈ insert [] (Lset N) ×ˢ insert [] (Lset N),
          collW (rowZero k) s (posC (latinColouring X k).ρ u) x
        ≤ (M * (((n - k : ℕ) : ℝ) + n / ((n - k : ℕ) : ℝ)) + M₁ * C) * Erdos725.L n n := by
  have hΛ1 : 1 ≤ max 1 Λ := le_max_left _ _
  have hW0 := patConst_nonneg N hΛ1 (le_refl (0 : ℝ))
  have hΛ0 : (0 : ℝ) ≤ max 1 Λ := by linarith
  refine ⟨∑ K ∈ range (4 * N + 2),
    ((codeSet K N).card : ℝ) * (Fintype.card (Pattern K) * patConst N (max 1 Λ) 0),
    ∑ K ∈ range (4 * N + 2), ((codeSet K N).card : ℝ) * (Fintype.card (Pattern K) *
      (4 * ((4 * N + 2) ^ 2 : ℕ) * max 1 Λ ^ ((4 * N + 2) ^ 2))),
    sum_nonneg fun K _ ↦ by positivity, sum_nonneg fun K _ ↦ by positivity, ?_⟩
  intro n C hC0 hI k s hs0 hs1 hsd
  have h1 := sum_le_sum fun (X : Rect n n) (_ : X ∈ univ) ↦ sum_collW_le_copies X k hs0 hs1 N
  refine h1.trans ?_
  rw [sum_comm, sum_mul, sum_mul, ← sum_add_distrib, sum_mul]
  refine sum_le_sum fun K hK ↦ ?_
  rw [← mul_sum, sum_comm]
  have h2 : ∀ P : Pattern K, ∑ X : Rect n n, s ^ P.T.card * ((copies P X k).card : ℝ)
      ≤ (patConst N (max 1 Λ) 0 * (((n - k : ℕ) : ℝ) + n / ((n - k : ℕ) : ℝ))
          + 4 * ((4 * N + 2) ^ 2 : ℕ) * max 1 Λ ^ ((4 * N + 2) ^ 2) * C)
        * Erdos725.L n n := fun P ↦ by
    rw [← mul_sum]
    exact pattern_weight_le N hΛ1 hC0 k hs0 (hsd.trans (le_max_right _ _)) hI
      (mem_range.1 hK) P
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun P _ ↦ h2 P) (Nat.cast_nonneg _)).trans
    (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end LatinAsymptotics
