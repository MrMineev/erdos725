import LatinAsymptotics.Transfer.Assemble
import LatinAsymptotics.Upper.Moments

/-!
# The cost when many symbols are available

The cost `-ln` of the tree guess is split into a bounded part `leafMain` (at most `m` available
symbols) and a tail `leafTail`. In the graph model the tail has expectation at most
`((d - 1) s (1 - s) + ((d - 1) s + 1)^2) / m` (`graphE_tail_le`).
-/

open Finset

namespace LatinAsymptotics

variable {I C S : Type*} [Fintype I] [DecidableEq I] (o : I)

/-- The number of the available letters at the root for the outcome `O`. -/
def availCard (O : Finset (List I)) : ℕ := (availT o fun τ ↦ decide (τ ∈ O)).card

/-- The bounded part of the cost. -/
noncomputable def leafMain (r m : ℕ) (ε : ℝ) (O : Finset (List I)) : ℝ :=
  if availCard o O ≤ m then -Real.log (guessT o (fun τ ↦ decide (τ ∈ O)) r m ε) else 0

/-- The tail of the cost. -/
noncomputable def leafTail (m : ℕ) (O : Finset (List I)) : ℝ :=
  if availCard o O ≤ m then 0 else Real.log (availCard o O)

theorem leaf_split (r m : ℕ) (ε : ℝ) (O : Finset (List I)) :
    -Real.log (guessT o (fun τ ↦ decide (τ ∈ O)) r m ε)
      = leafMain o r m ε O + leafTail o m O := by
  unfold leafMain leafTail
  by_cases h : availCard o O ≤ m
  · rw [if_pos h, if_pos h, add_zero]
  · rw [if_neg h, if_neg h, zero_add]
    have h' : ¬ (availT o fun τ ↦ decide (τ ∈ O)).card ≤ m := h
    rw [guessT, if_neg h', one_div, Real.log_inv, neg_neg]
    rfl

theorem availCard_pos (O : Finset (List I)) : 0 < availCard o O :=
  card_pos.2 ⟨o, by simp [availT]⟩

theorem leafTail_le {m : ℕ} (hm : 0 < m) (O : Finset (List I)) {j : ℕ}
    (hj : availCard o O ≤ 1 + j) : leafTail o m O ≤ (1 / m) * ((j : ℝ) + 1) ^ 2 := by
  unfold leafTail
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  split_ifs with h
  · positivity
  · push Not at h
    have hc : (m : ℝ) < availCard o O := by exact_mod_cast h
    have hcj : (availCard o O : ℝ) ≤ (j : ℝ) + 1 := by
      have : ((availCard o O : ℕ) : ℝ) ≤ ((1 + j : ℕ) : ℝ) := by exact_mod_cast hj
      push_cast at this; linarith
    have hc0 : (0 : ℝ) < availCard o O := by linarith
    have h1 := Real.log_le_sub_one_of_pos hc0
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm']
    nlinarith

/-- The bounded part of the cost lies in `[0, ln (m / ε)]`. -/
theorem leafMain_bdd (r : ℕ) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (O : Finset (List I)) :
    0 ≤ leafMain o r m ε O ∧ leafMain o r m ε O ≤ Real.log (m / ε) := by
  unfold leafMain
  by_cases h : availCard o O ≤ m
  · rw [if_pos h]
    set η : List I → Bool := fun τ ↦ decide (τ ∈ O) with hη
    have hA : 0 < (availT o η).card := availCard_pos o O
    have hA' : (1 : ℝ) ≤ (availT o η).card := by exact_mod_cast hA
    have hAm : ((availT o η).card : ℝ) ≤ m := by
      have h' : (availT o η).card ≤ m := h
      exact_mod_cast h'
    have hm0 : (0 : ℝ) < m := by linarith
    have hg : guessT o η r m ε = (1 - ε) * ((cavWT o η r o).toReal
        / max 1 (∑ b ∈ availT o η, (cavWT o η r b).toReal)) + ε / (availT o η).card := by
      have h' : (availT o η).card ≤ m := h
      rw [guessT, if_pos h']
    have ho : o ∈ availT o η := by simp [availT]
    have hw : (cavWT o η r o).toReal ≤ ∑ b ∈ availT o η, (cavWT o η r b).toReal :=
      single_le_sum (f := fun b ↦ (cavWT o η r b).toReal)
        (fun b _ ↦ ENNReal.toReal_nonneg) ho
    have hmax : (0 : ℝ) < max 1 (∑ b ∈ availT o η, (cavWT o η r b).toReal) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have hq1 : (cavWT o η r o).toReal / max 1 (∑ b ∈ availT o η, (cavWT o η r b).toReal) ≤ 1 :=
      (div_le_one hmax).2 (hw.trans (le_max_right _ _))
    have hq0 : 0 ≤ (cavWT o η r o).toReal
        / max 1 (∑ b ∈ availT o η, (cavWT o η r b).toReal) :=
      div_nonneg ENNReal.toReal_nonneg hmax.le
    have he1 : ε / (availT o η).card ≤ ε := div_le_self hε0.le hA'
    have he2 : ε / m ≤ ε / (availT o η).card :=
      div_le_div_of_nonneg_left hε0.le (by linarith) hAm
    have h1e : 0 ≤ 1 - ε := by linarith
    have hle1 : guessT o η r m ε ≤ 1 := by
      rw [hg]
      have := mul_le_mul_of_nonneg_left hq1 h1e
      linarith
    have hge : ε / m ≤ guessT o η r m ε := by
      rw [hg]
      have := mul_nonneg h1e hq0
      linarith
    have hpos : 0 < ε / (m : ℝ) := div_pos hε0 hm0
    refine ⟨neg_nonneg.2 (Real.log_nonpos (hpos.le.trans hge) hle1), ?_⟩
    have h3 := Real.log_le_log hpos hge
    have h4 : Real.log (ε / m) = -Real.log (m / ε) := by
      rw [← Real.log_inv, inv_div]
    linarith
  · rw [if_neg h]
    push Not at h
    refine ⟨le_rfl, Real.log_nonneg ?_⟩
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [le_div_iff₀ hε0]
    linarith

section graph

variable [Fintype C] [DecidableEq C] (ρ : I → C ≃ S) (u : C)

omit [Fintype C] in
theorem availCard_final_le (hinj : ∀ c i j, ρ i c = ρ j c → i = j) (N : ℕ) (B : Finset C) :
    availCard o (finalSet o (fun τ ↦ decide (posC ρ u τ ∉ B)) N)
      ≤ 1 + (((univ.erase o).image fun b ↦ posC ρ u [o, b]) \ B).card := by
  classical
  have hsub : (availT o fun τ ↦ decide (τ ∈ finalSet o (fun τ ↦ decide (posC ρ u τ ∉ B)) N))
      ⊆ insert o ((univ.erase o).filter fun b ↦ posC ρ u [o, b] ∉ B) := by
    intro b hb
    simp only [availT, mem_filter, mem_univ, true_and, decide_eq_true_eq] at hb
    by_cases hbo : b = o
    · rw [hbo]; exact mem_insert_self _ _
    · have h := hb.resolve_left hbo
      have h2 := ((mem_finalSet o).1 h).2.1
      simp only [decide_eq_true_eq] at h2
      exact mem_insert_of_mem (mem_filter.2 ⟨mem_erase.2 ⟨hbo, mem_univ _⟩, h2⟩)
  have h1 := (card_le_card hsub).trans (card_insert_le _ _)
  have hinjOn : Set.InjOn (fun b ↦ posC ρ u [o, b])
      ((univ.erase o).filter fun b ↦ posC ρ u [o, b] ∉ B : Finset I) := by
    intro b _ b' _ h
    exact hinj _ _ _ ((ρ o).symm.injective h)
  have h2 := card_image_of_injOn hinjOn
  have h3 : (((univ.erase o).filter fun b ↦ posC ρ u [o, b] ∉ B).image
      fun b ↦ posC ρ u [o, b]) ⊆ ((univ.erase o).image fun b ↦ posC ρ u [o, b]) \ B := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    exact mem_sdiff.2 ⟨mem_image_of_mem _ hb1, hb2⟩
  have h4 := card_le_card h3
  unfold availCard
  omega

/-- The expectation of the tail in the graph model. -/
theorem graphE_tail_le (hinj : ∀ c i j, ρ i c = ρ j c → i = j) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    DTree.graphE (1 - x) (posC ρ u) (fun c ↦ if c = u then some true else none)
        (DTree.map (leafTail o m) (DTree.run (Req o) (Llist o N) ∅))
      ≤ (1 / m) * (((Fintype.card I - 1 : ℕ) : ℝ) * (1 - x) * (1 - (1 - x))
          + (((Fintype.card I - 1 : ℕ) : ℝ) * (1 - x) + 1) ^ 2) := by
  classical
  set J : Finset C := (univ.erase o).image fun b ↦ posC ρ u [o, b] with hJ
  have hJV : J ⊆ univ.erase u := by
    intro c hc
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hc
    refine mem_erase.2 ⟨fun h ↦ (mem_erase.1 hb).1 ?_, mem_univ _⟩
    have h' : (ρ o).symm (ρ b u) = u := h
    exact hinj u b o (by rw [← h', Equiv.apply_symm_apply, h'])
  have hJc : J.card = Fintype.card I - 1 := by
    rw [hJ, card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ]
    intro b _ b' _ h
    exact hinj _ _ _ ((ρ o).symm.injective h)
  rw [← DTree.Eb_eval_root]
  have hs0 : 0 ≤ 1 - x := by linarith
  have hs1 : 1 - x ≤ 1 := by linarith
  have h1 : Eb x (univ.erase u) (fun B ↦ DTree.eval (fun τ ↦ decide (posC ρ u τ ∉ B))
      (DTree.map (leafTail o m) (DTree.run (Req o) (Llist o N) ∅)))
      ≤ Eb x (univ.erase u) (fun B ↦ (1 / m) * (((J \ B).card : ℝ) + 1) ^ 2) := by
    refine Eb_mono hx0 hx1 _ fun B _ ↦ ?_
    rw [DTree.eval_map, DTree.eval_run]
    exact leafTail_le o hm _ (availCard_final_le o ρ u hinj N B)
  refine h1.trans (le_of_eq ?_)
  rw [Eb_compl]
  have h2 : Eb (1 - x) (univ.erase u)
      (fun U ↦ (1 / m) * (((J \ (univ.erase u \ U)).card : ℝ) + 1) ^ 2)
      = Eb (1 - x) (univ.erase u) (fun U ↦ (fun j : ℕ ↦ (1 / (m : ℝ)) * ((j : ℝ) + 1) ^ 2)
          (U ∩ J).card) := by
    refine Eb_congr _ _ fun U hU ↦ ?_
    have : J \ (univ.erase u \ U) = U ∩ J := by
      ext c
      simp only [mem_sdiff, mem_inter, not_and, not_not]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2 (hJV h1), h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun _ ↦ h1⟩
    rw [this]
  rw [h2, Eb_card hs0 hs1 hJV (fun j : ℕ ↦ (1 / (m : ℝ)) * ((j : ℝ) + 1) ^ 2), hJc]
  have h3 := binE_cubic (1 - x) 0 0 (1 / (m : ℝ)) 0 (Fintype.card I - 1) (-1)
  simp only [zero_mul, zero_add, add_zero, sub_neg_eq_add] at h3
  rw [h3]

end graph

end LatinAsymptotics
