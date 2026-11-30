import Erdos725Proof.DegSeqRecursion

/-!
# The edge probability bound from one switching

Liebenau–Wormald (arXiv:2006.15797, cited as LW), Lemma 2.4, for bipartite graphs on `n + n`
vertices: in a uniformly random graph with degree sequence `(s, t)`, a given cell is present with
probability at most `Δ_S Δ_T / (M − Δ_S Δ_T)`, where `M = ∑ s`, `s ≤ Δ_S`, `t ≤ Δ_T`.

The proof is the double count of the switches `(a, v), (b, w) → (a, w), (b, v)` (the operation
`switch` of `Identities.lean`).

* `switch_colDeg`, `switch_symDeg`: a switch preserves all degrees.
* `edgeCount_mul_le`: the counting form.
* `edgeProb_le`: the bound on $P_{av}$.

See `docs/regular-count-plan.md`.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

theorem colDeg_erase {G : Graph n} {a v : Fin n} (h : (a, v) ∈ G) :
    colDeg (G.erase (a, v)) + Pi.single a 1 = colDeg G := by
  classical
  rw [← colDeg_insert (notMem_erase _ _), insert_erase h]

theorem symDeg_erase {G : Graph n} {a v : Fin n} (h : (a, v) ∈ G) :
    symDeg (G.erase (a, v)) + Pi.single v 1 = symDeg G := by
  classical
  rw [← symDeg_insert (notMem_erase _ _), insert_erase h]

theorem mem_switch {G : Graph n} {a b x y : Fin n} {p : Fin n × Fin n} :
    p ∈ switch G a b x y ↔ (p ∈ G ∧ p ≠ (a, x) ∧ p ≠ (b, y)) ∨ p = (a, y) ∨ p = (b, x) := by
  classical
  simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]

open scoped Classical in
theorem switch_eq_insert (G : Graph n) (a b x y : Fin n) :
    switch G a b x y = insert (a, y) (insert (b, x) ((G.erase (a, x)).erase (b, y))) := by
  ext p
  simp only [mem_switch, mem_insert, mem_erase]
  tauto

/-- A switch preserves the column degrees. -/
theorem switch_colDeg {G : Graph n} {a b x y : Fin n} (h : Switchable G a b x y) :
    colDeg (switch G a b x y) = colDeg G := by
  classical
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  have hne : ∀ {c d : Fin n}, x ≠ d → (c, d) ≠ (a, x) := fun hd e ↦ hd (Prod.ext_iff.mp e).2.symm
  have hne' : ∀ {c d : Fin n}, y ≠ d → (c, d) ≠ (b, y) := fun hd e ↦ hd (Prod.ext_iff.mp e).2.symm
  have m2 : (b, y) ∈ G.erase (a, x) := mem_erase.mpr ⟨hne hxy, h2⟩
  have n4 : (b, x) ∉ (G.erase (a, x)).erase (b, y) :=
    fun h ↦ h4 (mem_of_mem_erase (mem_of_mem_erase h))
  have n3 : (a, y) ∉ insert (b, x) ((G.erase (a, x)).erase (b, y)) := by
    simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨fun e ↦ hab (Prod.ext_iff.mp e).1, fun _ _ ↦ h3⟩
  rw [switch_eq_insert, colDeg_insert n3, colDeg_insert n4, ← colDeg_erase h1, ← colDeg_erase m2]

/-- A switch preserves the symbol degrees. -/
theorem switch_symDeg {G : Graph n} {a b x y : Fin n} (h : Switchable G a b x y) :
    symDeg (switch G a b x y) = symDeg G := by
  classical
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  have hne : ∀ {c d : Fin n}, x ≠ d → (c, d) ≠ (a, x) := fun hd e ↦ hd (Prod.ext_iff.mp e).2.symm
  have hne' : ∀ {c d : Fin n}, y ≠ d → (c, d) ≠ (b, y) := fun hd e ↦ hd (Prod.ext_iff.mp e).2.symm
  have m2 : (b, y) ∈ G.erase (a, x) := mem_erase.mpr ⟨hne hxy, h2⟩
  have n4 : (b, x) ∉ (G.erase (a, x)).erase (b, y) :=
    fun h ↦ h4 (mem_of_mem_erase (mem_of_mem_erase h))
  have n3 : (a, y) ∉ insert (b, x) ((G.erase (a, x)).erase (b, y)) := by
    simp only [mem_insert, mem_erase, not_or, not_and]
    exact ⟨fun e ↦ hab (Prod.ext_iff.mp e).1, fun _ _ ↦ h3⟩
  rw [switch_eq_insert, symDeg_insert n3, symDeg_insert n4, ← symDeg_erase h1, ← symDeg_erase m2]
  abel

/-- A graph is determined by its switch. -/
theorem switch_injective {G H : Graph n} {a b x y : Fin n} (hG : Switchable G a b x y)
    (hH : Switchable H a b x y) (h : switch G a b x y = switch H a b x y) : G = H := by
  ext p
  have hp := congrArg (p ∈ ·) h
  simp only [mem_switch, eq_iff_iff] at hp
  obtain ⟨-, -, g1, g2, g3, g4⟩ := hG
  obtain ⟨-, -, k1, k2, k3, k4⟩ := hH
  by_cases p1 : p = (a, x)
  · subst p1; exact iff_of_true g1 k1
  by_cases p2 : p = (b, y)
  · subst p2; exact iff_of_true g2 k2
  by_cases p3 : p = (a, y)
  · subst p3; exact iff_of_false g3 k3
  by_cases p4 : p = (b, x)
  · subst p4; exact iff_of_false g4 k4
  simpa [p1, p2, p3, p4] using hp

open scoped Classical in
/-- In a graph with degrees at most `Δs`, `Δt` containing `(a, v)`, all but `2 Δs Δt` cells
`(b, w)` can be switched with `(a, v)`. -/
theorem card_sub_le_card_switchable {s t : Fin n → ℕ} {Δs Δt : ℕ} (hs : ∀ c, s c ≤ Δs)
    (ht : ∀ w, t w ≤ Δt) {G : Graph n} (hG : G ∈ degGraphs s t) (a v : Fin n) :
    ∑ c, s c - 2 * (Δs * Δt) ≤ (G.filter fun p ↦ (p.1, v) ∉ G ∧ (a, p.2) ∉ G).card := by
  obtain ⟨hc, hy⟩ := mem_degGraphs.mp hG
  have hX : (G.filter fun p ↦ (p.1, v) ∈ G).card ≤ Δs * Δt := by
    have hsub : (G.filter fun p ↦ (p.1, v) ∈ G)
        ⊆ (univ.filter fun b ↦ (b, v) ∈ G).biUnion fun b ↦ colCells G b := by
      intro p hp
      simp only [mem_filter, mem_biUnion, mem_univ, true_and, colCells] at hp ⊢
      exact ⟨p.1, hp.2, hp.1, rfl⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ b with (b, v) ∈ G, (colCells G b).card := card_biUnion_le
      _ ≤ ∑ b with (b, v) ∈ G, Δs := sum_le_sum fun b _ ↦ by
          have := congrFun hc b
          rw [colDeg] at this
          rw [this]; exact hs b
      _ = symDeg G v * Δs := by rw [sum_const, smul_eq_mul, symDeg_eq_card_filter]
      _ ≤ Δt * Δs := Nat.mul_le_mul_right _ (by rw [hy]; exact ht v)
      _ = Δs * Δt := mul_comm _ _
  have hY : (G.filter fun p ↦ (a, p.2) ∈ G).card ≤ Δs * Δt := by
    have hsub : (G.filter fun p ↦ (a, p.2) ∈ G)
        ⊆ (univ.filter fun w ↦ (a, w) ∈ G).biUnion fun w ↦ symCells G w := by
      intro p hp
      simp only [mem_filter, mem_biUnion, mem_univ, true_and, symCells] at hp ⊢
      exact ⟨p.2, hp.2, hp.1, rfl⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ w with (a, w) ∈ G, (symCells G w).card := card_biUnion_le
      _ ≤ ∑ w with (a, w) ∈ G, Δt := sum_le_sum fun w _ ↦ by
          have := congrFun hy w
          rw [symDeg] at this
          rw [this]; exact ht w
      _ = colDeg G a * Δt := by rw [sum_const, smul_eq_mul, colDeg_eq_card_filter]
      _ ≤ Δs * Δt := Nat.mul_le_mul_right _ (by rw [hc]; exact hs a)
  have hcover : G ⊆ (G.filter fun p ↦ (p.1, v) ∉ G ∧ (a, p.2) ∉ G)
      ∪ ((G.filter fun p ↦ (p.1, v) ∈ G) ∪ G.filter fun p ↦ (a, p.2) ∈ G) := by
    intro p hp
    simp only [mem_union, mem_filter, hp, true_and]
    tauto
  have h1 := card_le_card hcover
  have h2 := card_union_le (G.filter fun p ↦ (p.1, v) ∉ G ∧ (a, p.2) ∉ G)
    ((G.filter fun p ↦ (p.1, v) ∈ G) ∪ G.filter fun p ↦ (a, p.2) ∈ G)
  have h3 := card_union_le (G.filter fun p ↦ (p.1, v) ∈ G) (G.filter fun p ↦ (a, p.2) ∈ G)
  have h4 : G.card = ∑ c, s c := by rw [← sum_colDeg, hc]
  omega

/-- **LW Lemma 2.4, counting form.** If `s ≤ Δs` and `t ≤ Δt` pointwise and `M = ∑ s`, then
$$\mathcal N_{av}\,(M-2\Delta_S\Delta_T)\le\Delta_S\Delta_T\,(\mathcal N-\mathcal N_{av}).$$
(LW state the weaker bound with $M-(\Delta_S+1)\Delta_T-\Delta_S(\Delta_T+1)$; the subtractions
are in `ℕ`, and `𝒩_{av} ≤ 𝒩`.) -/
theorem edgeCount_mul_le {s t : Fin n → ℕ} {Δs Δt : ℕ} (hs : ∀ c, s c ≤ Δs)
    (ht : ∀ w, t w ≤ Δt) (a v : Fin n) :
    edgeCount s t a v * (∑ c, s c - 2 * (Δs * Δt))
      ≤ Δs * Δt * (degCount s t - edgeCount s t a v) := by
  classical
  set D1 := (degGraphs s t).filter fun G ↦ (a, v) ∈ G with hD1
  set D0 := (degGraphs s t).filter fun G ↦ (a, v) ∉ G with hD0
  have hD0c : D0.card = degCount s t - edgeCount s t a v := by
    have := card_filter_add_card_filter_not (s := degGraphs s t) (fun G ↦ (a, v) ∈ G)
    rw [edgeCount, degCount, ← hD1, ← this, Nat.add_sub_cancel_left]
  let A : Finset (Σ _ : Graph n, Fin n × Fin n) :=
    D1.sigma fun G ↦ G.filter fun p ↦ (p.1, v) ∉ G ∧ (a, p.2) ∉ G
  let B : Finset (Σ _ : Graph n, Fin n × Fin n) :=
    D0.sigma fun G ↦ (univ.filter fun b ↦ (b, v) ∈ G) ×ˢ (univ.filter fun w ↦ (a, w) ∈ G)
  have hsw : ∀ (G : Graph n) (b w : Fin n), (⟨G, (b, w)⟩ : Σ _ : Graph n, Fin n × Fin n) ∈ A →
      Switchable G a b v w := by
    intro G b w hx
    simp only [A, mem_sigma, hD1, mem_filter] at hx
    obtain ⟨⟨-, hav⟩, hbw, hbv, haw⟩ := hx
    exact ⟨fun e ↦ hbv (by rw [← e]; exact hav), fun e ↦ haw (by rw [← e]; exact hav),
      hav, hbw, haw, hbv⟩
  have hAB : A.card ≤ B.card := by
    refine card_le_card_of_injOn (fun x ↦ ⟨switch x.1 a x.2.1 v x.2.2, x.2⟩) ?_ ?_
    · rintro ⟨G, b, w⟩ hx
      have hS := hsw G b w (mem_coe.mp hx)
      have hx' := mem_sigma.mp (mem_coe.mp hx)
      obtain ⟨hc, hy⟩ := mem_degGraphs.mp (mem_filter.mp hx'.1).1
      obtain ⟨hab, hvw, -, -, -, -⟩ := id hS
      dsimp only at hc hy ⊢
      refine mem_coe.mpr (mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_degGraphs.mpr
        ⟨by rw [switch_colDeg hS, hc], by rw [switch_symDeg hS, hy]⟩, ?_⟩, ?_⟩)
      · rw [mem_switch]
        rintro (⟨-, h, -⟩ | h | h)
        · exact h rfl
        · exact hvw (Prod.ext_iff.mp h).2
        · exact hab (Prod.ext_iff.mp h).1
      · simp [mem_switch]
    · rintro ⟨G, b, w⟩ hx ⟨H, b', w'⟩ hy h
      have hS := hsw G b w (mem_coe.mp hx)
      have hS' := hsw H b' w' (mem_coe.mp hy)
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl, rfl⟩ := h
      rw [switch_injective hS hS' h1]
  have hA : D1.card * (∑ c, s c - 2 * (Δs * Δt)) ≤ A.card := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun G hG ↦
      card_sub_le_card_switchable hs ht (mem_filter.mp hG).1 a v
  have hB : B.card ≤ D0.card * (Δs * Δt) := by
    rw [card_sigma, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun G hG ↦ ?_
    obtain ⟨hc, hy⟩ := mem_degGraphs.mp (mem_filter.mp hG).1
    rw [card_product, ← symDeg_eq_card_filter, ← colDeg_eq_card_filter, hc, hy, mul_comm]
    exact Nat.mul_le_mul (hs a) (ht v)
  calc edgeCount s t a v * (∑ c, s c - 2 * (Δs * Δt)) ≤ A.card := hA
    _ ≤ B.card := hAB
    _ ≤ D0.card * (Δs * Δt) := hB
    _ = Δs * Δt * (degCount s t - edgeCount s t a v) := by rw [hD0c, mul_comm]

/-- **LW Lemma 2.4.** If `s ≤ Δs` and `t ≤ Δt` pointwise and `2 Δs Δt < M = ∑ s`, then
$$P_{av}(\mathbf s,\mathbf t)\le\frac{\Delta_S\Delta_T}{M-\Delta_S\Delta_T}.$$
(This implies the bound $\Delta_S\Delta_T/(M(1-2(\Delta_S+1)(\Delta_T+1)/M))$ of LW.) -/
theorem edgeProb_le {s t : Fin n → ℕ} {Δs Δt : ℕ} (hs : ∀ c, s c ≤ Δs)
    (ht : ∀ w, t w ≤ Δt) (hM : 2 * (Δs * Δt) < ∑ c, s c) (a v : Fin n) :
    edgeProb s t a v ≤ (Δs * Δt : ℝ) / ((∑ c, s c : ℕ) - Δs * Δt) := by
  have h := edgeCount_mul_le hs ht a v
  have hle := edgeCount_le s t a v
  have h' : (edgeCount s t a v : ℝ) * ((∑ c, s c : ℕ) - 2 * (Δs * Δt))
      ≤ Δs * Δt * ((degCount s t : ℝ) - edgeCount s t a v) := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hM.le, Nat.cast_sub hle] at this
    push_cast at this ⊢
    exact this
  have hM' : (2 * (Δs * Δt) : ℝ) < (∑ c, s c : ℕ) := by exact_mod_cast hM
  have hpos : (0 : ℝ) < (∑ c, s c : ℕ) - Δs * Δt := by
    have : (0 : ℝ) ≤ Δs * Δt := by positivity
    linarith
  rw [edgeProb, le_div_iff₀ hpos]
  rcases Nat.eq_zero_or_pos (degCount s t) with h0 | hN
  · simp [h0]; positivity
  · have hN' : (0 : ℝ) < degCount s t := by exact_mod_cast hN
    rw [div_mul_eq_mul_div, div_le_iff₀ hN']
    nlinarith
