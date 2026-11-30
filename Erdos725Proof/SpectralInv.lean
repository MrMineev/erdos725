import Erdos725Proof.SpectralMeasure
import Erdos725Proof.ThmCDefs

/-!
# Section 8: invariance of `μ_K` and the a priori bound (Lemma `lem:apriori`)

The weight `m_K(B_R)` is invariant under all relabellings of columns and symbols
(`Spectral.Wt_act`), so `μ_K` is exchangeable over all vertices.  This gives
`Spectral.thmCApriori`, the a priori bound on the link probability in the directed
normalisation of `ThmC.ThmCApriori`.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

open Erdos725Proof.FixedSupport

variable {m n : ℕ}

theorem isMatching_map (π π' : Equiv.Perm (Fin n)) {H : Graph n} (hH : IsMatching H) :
    IsMatching (H.map (relabel π π').toEmbedding) := by
  constructor
  · intro p hp q hq h
    obtain ⟨p0, hp0, rfl⟩ := mem_map.1 (mem_coe.1 hp)
    obtain ⟨q0, hq0, rfl⟩ := mem_map.1 (mem_coe.1 hq)
    have h' : π p0.1 = π q0.1 := h
    rw [hH.1 (mem_coe.2 hp0) (mem_coe.2 hq0) (π.injective h')]
  · intro p hp q hq h
    obtain ⟨p0, hp0, rfl⟩ := mem_map.1 (mem_coe.1 hp)
    obtain ⟨q0, hq0, rfl⟩ := mem_map.1 (mem_coe.1 hq)
    have h' : π' p0.2 = π' q0.2 := h
    rw [hH.2 (mem_coe.2 hp0) (mem_coe.2 hq0) (π'.injective h')]

theorem card_kMatchings_map (π π' : Equiv.Perm (Fin n)) (G : Graph n) (K : ℕ) :
    (kMatchings (G.map (relabel π π').toEmbedding) K).card = (kMatchings G K).card := by
  symm
  refine card_bij (fun H _ ↦ H.map (relabel π π').toEmbedding) ?_ ?_ ?_
  · intro H hH
    rw [mem_kMatchings] at hH ⊢
    exact ⟨map_subset_map.2 hH.1, by rw [card_map]; exact hH.2.1, isMatching_map π π' hH.2.2⟩
  · intro H _ H' _ h
    exact map_injective _ h
  · intro H hH
    rw [mem_kMatchings] at hH
    have hsymm : ∀ T : Graph n, (T.map (relabel π⁻¹ π'⁻¹).toEmbedding).map
        (relabel π π').toEmbedding = T := by
      intro T
      ext p
      simp only [mem_map_equiv]
      have e : (relabel π⁻¹ π'⁻¹).symm ((relabel π π').symm p) = p := by
        show (π⁻¹⁻¹ (π⁻¹ p.1), π'⁻¹⁻¹ (π'⁻¹ p.2)) = p
        simp
      rw [e]
    refine ⟨H.map (relabel π⁻¹ π'⁻¹).toEmbedding, ?_, hsymm H⟩
    rw [mem_kMatchings]
    refine ⟨?_, by rw [card_map]; exact hH.2.1, isMatching_map _ _ hH.2.2⟩
    intro p hp
    rw [mem_map_equiv] at hp
    have := hH.1 hp
    rw [mem_map_equiv] at this
    have e : (relabel π π').symm ((relabel π⁻¹ π'⁻¹).symm p) = p := by
      show (π⁻¹ (π⁻¹⁻¹ p.1), π'⁻¹ (π'⁻¹⁻¹ p.2)) = p
      simp
    rwa [e] at this

theorem mK_act (π π' : Equiv.Perm (Fin n)) (K : ℕ) (R : PRect m n) :
    mK K (act π π' R) = mK K R := by
  unfold mK
  rw [leftover_act, card_kMatchings_map]

theorem isLatin_act_iff (π π' : Equiv.Perm (Fin n)) (R : PRect m n) :
    IsLatin (act π π' R) ↔ IsLatin R := by
  refine ⟨fun h ↦ ?_, isLatin_act π π'⟩
  have := isLatin_act π⁻¹ π'⁻¹ h
  rwa [act_act, inv_mul_cancel, inv_mul_cancel, act_one] at this

/-- **Invariance of `μ_K`** under all relabellings of the columns and of the symbols. -/
theorem Wt_act (π π' : Equiv.Perm (Fin n)) (K : ℕ) (P : PRect m n → Prop) :
    Wt K (fun R ↦ P (act π π' R)) = Wt K P := by
  classical
  unfold Wt
  refine sum_nbij' (act π π') (act π⁻¹ π'⁻¹) ?_ ?_ ?_ ?_ fun R _ ↦ (mK_act π π' K R).symm
  · intro R hR
    rw [mem_filter] at hR ⊢
    exact ⟨mem_univ _, (isLatin_act_iff π π' R).2 hR.2.1, hR.2.2⟩
  · intro R hR
    rw [mem_filter] at hR ⊢
    have e : act π π' (act π⁻¹ π'⁻¹ R) = R := by
      rw [act_act, mul_inv_cancel, mul_inv_cancel, act_one]
    refine ⟨mem_univ _, isLatin_act _ _ hR.2.1, ?_⟩
    show P (act π π' (act π⁻¹ π'⁻¹ R))
    rw [e]; exact hR.2.2
  · intro R _; rw [act_act, inv_mul_cancel, inv_mul_cancel, act_one]
  · intro R _; rw [act_act, mul_inv_cancel, mul_inv_cancel, act_one]

theorem Wt_congr (K : ℕ) {P Q : PRect m n → Prop} (h : ∀ R, IsLatin R → (P R ↔ Q R)) :
    Wt K P = Wt K Q :=
  le_antisymm (Wt_mono K fun R hR ↦ (h R hR).1) (Wt_mono K fun R hR ↦ (h R hR).2)

open scoped Classical in
theorem Wt_eq_ite (K : ℕ) (P : PRect m n → Prop) :
    Wt K P = ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R, if P R then mK K R else 0 := by
  unfold Wt
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun R _ ↦ ?_
  by_cases h1 : IsLatin R <;> by_cases h2 : P R <;> simp [h1, h2]

open scoped Classical in
/-- Double counting for `μ_K`: if at most `k` of the events `B v`, `v ∈ T`, hold for every
rectangle, then `∑_{v ∈ T} μ_K(Z ∩ B v) ≤ k μ_K(Z)`. -/
theorem sum_Wt_le (K : ℕ) (Z : PRect m n → Prop) (B : Fin n → PRect m n → Prop)
    (T : Finset (Fin n)) (k : ℕ)
    (hk : ∀ R : PRect m n, IsLatin R → Z R → (T.filter fun v ↦ B v R).card ≤ k) :
    ∑ v ∈ T, Wt K (fun R ↦ Z R ∧ B v R) ≤ k * Wt K Z := by
  simp_rw [Wt_eq_ite]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun R hR ↦ ?_
  have hR' := (mem_filter.1 hR).2
  by_cases hZ : Z R
  · simp only [hZ, true_and, if_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk R hR' hZ) (mK_nonneg _ _)
  · simp [hZ]

open scoped Classical in
theorem card_not_occ_aux {R : PRect m n} (hR : IsLatin R) (c : Fin n) :
    (univ.filter fun s : Fin n ↦ ¬ Occ c s R).card = n - m := by
  have h1 : (univ.filter fun s : Fin n ↦ Occ c s R) = univ.image fun r ↦ R r c := by
    ext s
    constructor
    · intro h
      obtain ⟨r, hr⟩ := (mem_filter.1 h).2
      exact mem_image.2 ⟨r, mem_univ _, hr⟩
    · intro h
      obtain ⟨r, -, hr⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_univ _, r, hr⟩
  have h2 : (univ.filter fun s : Fin n ↦ Occ c s R).card = m := by
    rw [h1, card_image_of_injective _ (hR c)]; simp
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun s : Fin n ↦ Occ c s R)
  rw [h2, card_univ, Fintype.card_fin] at h3
  omega

theorem card_not_occ {R : PRect m n} (hR : IsLatin R) (c : Fin n)
    {_ : DecidablePred fun s : Fin n ↦ ¬ Occ c s R} :
    (univ.filter fun s : Fin n ↦ ¬ Occ c s R).card = n - m := by
  classical
  convert card_not_occ_aux hR c

theorem sum_ite_const_zero {β : Type*} (s : Finset β) (p : β → Prop) {_ : DecidablePred p}
    (a : ℝ) : ∑ x ∈ s, (if p x then a else 0) = (s.filter p).card * a := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- Under `μ_K` a fixed symbol is absent from a fixed column with probability `(n-m)/n`. -/
theorem Wt_not_occ (K : ℕ) (c s : Fin n) :
    (n : ℝ) * Wt (m := m) K (fun R ↦ ¬ Occ c s R)
      = ((n - m : ℕ) : ℝ) * Wt (m := m) (n := n) K (fun _ ↦ True) := by
  classical
  have hsame : ∀ s' : Fin n, Wt (m := m) K (fun R ↦ ¬ Occ c s' R)
      = Wt (m := m) K (fun R ↦ ¬ Occ c s R) := by
    intro s'
    rw [← Wt_act 1 (Equiv.swap s s') K (fun R ↦ ¬ Occ c s R)]
    refine Wt_congr K fun R _ ↦ ?_
    rw [occ_act]
    simp
  have hsum : ∑ s' : Fin n, Wt (m := m) K (fun R ↦ ¬ Occ c s' R)
      = ((n - m : ℕ) : ℝ) * Wt (m := m) (n := n) K (fun _ ↦ True) := by
    simp_rw [Wt_eq_ite]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun R hR ↦ ?_
    rw [if_pos trivial]
    refine (sum_ite_const_zero univ (fun x ↦ ¬ Occ c x R) (mK K R)).trans ?_
    rw [card_not_occ (mem_filter.1 hR).2]
  rw [← hsum, sum_congr rfl fun s' _ ↦ hsame s', sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

theorem link_unique {R : PRect m n} (hR : IsLatin R) {c c' s g g' : Fin n}
    (h : Link R c c' s g) (h' : Link R c c' s g') : g = g' := by
  obtain ⟨r, h1, -, h3⟩ := h
  obtain ⟨r', h1', -, h3'⟩ := h'
  have : r = r' := hR c (h1.trans h1'.symm)
  rw [← h3, ← h3', this]

/-- Under `μ_K`, a directed link from `s` to a fixed symbol `g` has probability at most
`μ_K(s ∉ c') / (n - 1)`. -/
theorem Wt_link_le (K : ℕ) (c c' s g : Fin n) (hg : g ≠ s) :
    ((n : ℝ) - 1) * Wt (m := m) K (fun R ↦ Link R c c' s g)
      ≤ Wt (m := m) K (fun R ↦ ¬ Occ c' s R) := by
  classical
  have hsame : ∀ g' ∈ univ.erase s, Wt (m := m) K (fun R ↦ ¬ Occ c' s R ∧ Link R c c' s g')
      = Wt (m := m) K (fun R ↦ Link R c c' s g) := by
    intro g' hg'
    have hg's : g' ≠ s := (mem_erase.1 hg').1
    rw [← Wt_act 1 (Equiv.swap g g') K (fun R ↦ ¬ Occ c' s R ∧ Link R c c' s g')]
    refine Wt_congr K fun R hR ↦ ?_
    have := link_act_symbol hR (Equiv.swap g g') c c' s g
    rw [Equiv.swap_apply_of_ne_of_ne hg.symm hg's.symm, Equiv.swap_apply_left] at this
    rw [this]
    constructor
    · exact fun h ↦ h.2
    · intro h
      exact ⟨(this.2 h).not_occ, h⟩
  have hsum := sum_Wt_le (m := m) K (fun R ↦ ¬ Occ c' s R) (fun g' R ↦ Link R c c' s g')
    (univ.erase s) 1 fun R hR _ ↦ by
      refine card_le_one.2 fun a ha b hb ↦ ?_
      exact link_unique hR (mem_filter.1 ha).2 (mem_filter.1 hb).2
  rw [sum_congr rfl hsame, sum_const, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul] at hsum
  by_cases hn : n = 0
  · subst hn; exact s.elim0
  · rwa [Nat.cast_sub (by omega), Nat.cast_one] at hsum

/-- **Lemma `lem:apriori` (a priori bound)**, in the directed normalisation:
`ThmC.ThmCApriori` holds. -/
theorem thmCApriori : ThmC.ThmCApriori := by
  classical
  obtain ⟨n₃, h₃⟩ := transfer_bounds
  refine ⟨max n₃ 3, fun n hn m hmn hd hn3 K hK ↦ ?_⟩
  have hn3' : n₃ ≤ n := (le_max_left _ _).trans hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hrhs : 0 ≤ 2 * ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) + Real.exp (-(n : ℝ)) := by
    have : (m : ℝ) < n := by exact_mod_cast hmn
    have := Real.exp_pos (-(n : ℝ))
    have : 0 ≤ 2 * ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  set tA := top (two_le hn3) with htA
  set tB := top' (two_le hn3) with htB
  have hAB : tB ≠ tA := by
    intro h; have := congrArg Fin.val h; simp only [htA, htB, top_val, top'_val] at this; omega
  have htp : ThmC.tp m n hn3 K = Setting.prob K (fun R : PRect m n ↦ Link R tA tB tA tB) := rfl
  rw [htp]
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    have : cnt (m := 0) (n := n) K (fun R ↦ Link R tA tB tA tB) = 0 := by
      unfold cnt
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro R - ⟨r, -⟩
      exact r.elim0
    rw [Setting.prob, this]
    simpa using hrhs
  have hd' : (n : ℝ) ^ (11 / 20 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]; exact hd
  have hmem : ∀ x ∈ ({tA, tB} : Finset (Fin n)), K ≤ x.val := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [htA, top_val]; omega
    · rw [htB, top'_val]; omega
  have hcard : ({tA, tB} : Finset (Fin n)).card = 2 := card_pair hAB.symm
  obtain ⟨hw0, hle, -⟩ := h₃ n hn3' m hm1 hmn hd' K (by omega) {tA, tB} {tA, tB}
    (by omega) (by omega) (by omega) (by omega) hmem hmem
    (fun R ↦ Link R tA tB tA tB) (fun π π' hπ hπ' R hR ↦ by
      have := link_act (π := π) (π' := π') hR (c := tA) (c' := tB) (s := tA) (g := tB)
      rwa [hπ tA (by simp), hπ tB (by simp), hπ' tA (by simp), hπ' tB (by simp)] at this)
  set w := Wt (m := m) (n := n) K (fun _ ↦ True) with hw
  set x := Wt (m := m) K (fun R ↦ Link R tA tB tA tB) with hx
  have h1 := Wt_link_le (m := m) K tA tB tA tB hAB
  have h2 := Wt_not_occ (m := m) K tB tA
  rw [← hw] at h2
  rw [← hx] at h1
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hxw : x / w ≤ ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hw0 (mul_pos hn0 hn1)]
    have e : ((n - m : ℕ) : ℝ) = (n : ℝ) - m := Nat.cast_sub hmn.le
    rw [e] at h2
    have := mul_le_mul_of_nonneg_left h1 hn0.le
    nlinarith
  have hexp : Real.exp (-2 * (n : ℝ)) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have hq : 0 ≤ ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_nonneg (by have : (m : ℝ) < n := by exact_mod_cast hmn
                   linarith) (mul_pos hn0 hn1).le
  calc _ ≤ 16 / 9 * (x / w) + Real.exp (-2 * n) := hle
    _ ≤ 2 * (((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1))) + Real.exp (-(n : ℝ)) := by linarith
    _ = _ := by ring

end Erdos725Proof.Spectral
