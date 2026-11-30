import Erdos725Proof.TwoRowFirst

/-!
# The number `Λ_h` (Definition 2.3)

* `decompCount_pos`: an `h`-regular bipartite graph on `n + n` has an ordered decomposition into
  `h` perfect matchings (König's theorem, from Hall's marriage theorem). The paper uses this
  implicitly whenever it divides by `f(G)`.
* `Lam n h`: the number `Λ_h`, the supremum of the switch ratios `f(G') / f(G)` over all `h`-regular
  graphs `G` on `n + n` and all switches `G → G'`, and `1` if there is no switch. It is defined as
  the supremum of the set of ratios together with the number `1`; this is the paper's value,
  because the ratios of a switch and of its reverse are inverse to each other.
* `Lam_le_iff : Lam n h ≤ Λ ↔ SwitchBound n h Λ`. All statements about `Λ_h` in this development
  are stated with `SwitchBound` (see `TwoRowSwitch.lean`); this equivalence translates them.
* `Lam_le_first`: **Theorem 3.7**, `Λ_h ≤ 1 + 2 (n - h) + 3 √n` for `2 ≤ h ≤ n`.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching

variable {n : ℕ}

/-- A regular bipartite graph of positive degree has a perfect matching. -/
theorem exists_perm_of_isRegular {h : ℕ} {G : Graph n} (hG : IsRegular (h + 1) G) :
    ∃ σ : Equiv.Perm (Fin n), ∀ c, (c, σ c) ∈ G := by
  classical
  let t : Fin n → Finset (Fin n) := fun c ↦ univ.filter fun s ↦ (c, s) ∈ G
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    have h1 : (G.filter fun p ↦ p.1 ∈ S).card = S.card * (h + 1) := by
      have hc : ∀ c ∈ S, ((G.filter fun p ↦ p.1 ∈ S).filter fun p ↦ p.1 = c).card = h + 1 := by
        intro c hc
        rw [← hG.1 c, colCells, filter_filter]
        refine congrArg card (filter_congr fun p _ ↦ ?_)
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hc, h⟩⟩
      refine (card_eq_sum_card_fiberwise (s := G.filter fun p ↦ p.1 ∈ S) (f := Prod.fst) (t := S)
        (fun p hp ↦ (mem_filter.mp hp).2)).trans ?_
      rw [sum_congr rfl hc, sum_const, smul_eq_mul]
    have h2 : (G.filter fun p ↦ p.1 ∈ S).card ≤ (S.biUnion t).card * (h + 1) := by
      have hsub : (G.filter fun p ↦ p.1 ∈ S) ⊆ G.filter fun p ↦ p.2 ∈ S.biUnion t := by
        intro p hp
        obtain ⟨hpG, hpS⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hpG, mem_biUnion.mpr ⟨p.1, hpS, mem_filter.mpr ⟨mem_univ _, hpG⟩⟩⟩
      have hs : ∀ s ∈ S.biUnion t,
          ((G.filter fun p ↦ p.2 ∈ S.biUnion t).filter fun p ↦ p.2 = s).card = h + 1 := by
        intro s hs
        rw [← hG.2 s, symCells, filter_filter]
        refine congrArg card (filter_congr fun p _ ↦ ?_)
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hs, h⟩⟩
      refine (card_le_card hsub).trans (le_of_eq ?_)
      refine (card_eq_sum_card_fiberwise (s := G.filter fun p ↦ p.2 ∈ S.biUnion t) (f := Prod.snd)
        (t := S.biUnion t)
        (fun p hp ↦ (mem_filter.mp hp).2)).trans ?_
      rw [sum_congr rfl hs, sum_const, smul_eq_mul]
    rw [h1] at h2
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos h)
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun c ↦ (mem_filter.mp (hft c)).2⟩

/-- Removing a perfect matching from an `(h + 1)`-regular graph leaves an `h`-regular graph. -/
theorem IsRegular.sdiff_cells {h : ℕ} {G : Graph n} (hG : IsRegular (h + 1) G)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ c, (c, σ c) ∈ G) : IsRegular h (G \ cells σ) := by
  classical
  constructor
  · intro c
    have e : colCells (G \ cells σ) c = (colCells G c).erase (c, σ c) := by
      ext ⟨c', s⟩
      simp only [colCells, mem_filter, mem_sdiff, mem_cells, mem_erase, ne_eq, Prod.mk.injEq,
        not_and]
      constructor
      · rintro ⟨⟨hp, hn⟩, rfl⟩
        exact ⟨fun _ e ↦ hn e.symm, hp, rfl⟩
      · rintro ⟨hn, hp, rfl⟩
        exact ⟨⟨hp, fun e ↦ hn rfl e.symm⟩, rfl⟩
    have hmem : (c, σ c) ∈ colCells G c := mem_filter.mpr ⟨hσ c, rfl⟩
    rw [e, card_erase_of_mem hmem, hG.1]
    rfl
  · intro s
    have e : symCells (G \ cells σ) s = (symCells G s).erase (σ.symm s, s) := by
      ext ⟨c', s'⟩
      simp only [symCells, mem_filter, mem_sdiff, mem_cells, mem_erase, ne_eq, Prod.mk.injEq,
        not_and]
      constructor
      · rintro ⟨⟨hp, hn⟩, rfl⟩
        exact ⟨fun e ↦ absurd (by rw [e, Equiv.apply_symm_apply]) hn, hp, rfl⟩
      · rintro ⟨hn, hp, rfl⟩
        refine ⟨⟨hp, fun e ↦ hn ?_ rfl⟩, rfl⟩
        rw [← e, Equiv.symm_apply_apply]
    have hmem : (σ.symm s, s) ∈ symCells G s := by
      refine mem_filter.mpr ⟨?_, rfl⟩
      have := hσ (σ.symm s)
      rwa [Equiv.apply_symm_apply] at this
    rw [e, card_erase_of_mem hmem, hG.2]
    rfl

/-- **König's theorem.** An `h`-regular bipartite graph on `n + n` has an ordered decomposition into
`h` perfect matchings: `f(G) > 0`. -/
theorem decompCount_pos : ∀ (h : ℕ) (G : Graph n), IsRegular h G → 0 < decompCount h G := by
  classical
  intro h
  induction h with
  | zero =>
    intro G hG
    have hG0 : G = ∅ := card_eq_zero.mp (by rw [hG.card_eq, Nat.mul_zero])
    refine card_pos.mpr ⟨fun i ↦ i.elim0, mem_decomps.mpr ⟨fun c i ↦ i.elim0, ?_⟩⟩
    rw [hG0]
    ext p
    simp [mem_supp]
  | succ h ih =>
    intro G hG
    obtain ⟨σ, hσ⟩ := exists_perm_of_isRegular hG
    have hsub : cells σ ⊆ G := fun p hp ↦ by
      have := hσ p.1
      rwa [mem_cells.mp hp] at this
    have e := card_decomps_head (m := h) hsub (fun _ : PRect h n ↦ True)
    exact (ih _ (hG.sdiff_cells hσ)).trans_le
      (((card_filter_of_forall fun _ _ ↦ trivial).symm.trans e.symm).le.trans
        card_filter_le_card)

/-- The set of switch ratios `f(G') / f(G)` at degree `h`. -/
def switchRatios (n h : ℕ) : Set ℝ :=
  {r | ∃ (G : Graph n) (a b x y : Fin n), IsRegular h G ∧ Switchable G a b x y ∧
    r = (decompCount h (switch G a b x y) : ℝ) / decompCount h G}

/-- The number `Λ_h` of Definition 2.3: the supremum of the switch ratios `f(G') / f(G)` over all
`h`-regular bipartite graphs `G` on `n + n` and all switches `G → G'`, and `1` if there is no
switch. -/
noncomputable def Lam (n h : ℕ) : ℝ := sSup (insert 1 (switchRatios n h))

theorem switchRatios_finite (n h : ℕ) : (switchRatios n h).Finite := by
  refine (Set.finite_range (fun q : Graph n × Fin n × Fin n × Fin n × Fin n ↦
    (decompCount h (switch q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) : ℝ) / decompCount h q.1)).subset
    ?_
  rintro r ⟨G, a, b, x, y, -, -, rfl⟩
  exact ⟨(G, a, b, x, y), rfl⟩

/-- `Λ_h ≤ Λ` if and only if `Λ ≥ 1` and `f(G') ≤ Λ f(G)` for every switch at degree `h`. -/
theorem Lam_le_iff {h : ℕ} {Λ : ℝ} : Lam n h ≤ Λ ↔ SwitchBound n h Λ := by
  have hb : BddAbove (insert 1 (switchRatios n h)) :=
    ((switchRatios_finite n h).insert 1).bddAbove
  rw [Lam, csSup_le_iff hb (Set.insert_nonempty _ _)]
  constructor
  · intro H
    refine ⟨H 1 (Set.mem_insert _ _), fun G hG a b x y hs ↦ ?_⟩
    have hpos : (0 : ℝ) < decompCount h G := by exact_mod_cast decompCount_pos h G hG
    have := H _ (Set.mem_insert_of_mem _ ⟨G, a, b, x, y, hG, hs, rfl⟩)
    rwa [div_le_iff₀ hpos] at this
  · rintro ⟨h1, H⟩ r hr
    rcases hr with rfl | ⟨G, a, b, x, y, hG, hs, rfl⟩
    · exact h1
    · have hpos : (0 : ℝ) < decompCount h G := by exact_mod_cast decompCount_pos h G hG
      rw [div_le_iff₀ hpos]
      exact H G hG a b x y hs

/-- `Λ_h` is a bound for the switch ratios at degree `h`. -/
theorem switchBound_Lam (n h : ℕ) : SwitchBound n h (Lam n h) := Lam_le_iff.mp le_rfl

theorem one_le_Lam (n h : ℕ) : 1 ≤ Lam n h := (switchBound_Lam n h).1

/-- **Theorem 3.7** (first bound): `Λ_h ≤ 1 + 2 (n - h) + 3 √n` for `2 ≤ h ≤ n`. -/
theorem Lam_le_first {h : ℕ} (h2 : 2 ≤ h) (hn : h ≤ n) :
    Lam n h ≤ 1 + 2 * ((n : ℝ) - h) + 3 * Real.sqrt n :=
  Lam_le_iff.mpr (switchBound_first h2 hn)

end Erdos725Proof
