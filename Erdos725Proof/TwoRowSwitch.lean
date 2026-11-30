import Erdos725Proof.Identities

/-!
# Switches of regular bipartite graphs and bounds for switch ratios

Section 2 (Definition 2.3) of the paper defines, for the degree `h`, the number
`Λ_h = sup f(G') / f(G)` over all `h`-regular bipartite graphs `G` on `n + n` and all switches
`G → G'`, with `Λ_h = 1` if there is no switch. Every later use of `Λ_h` in the paper has the form
"let `Λ' ≥ Λ_h`; then `f(G') ≤ Λ' f(G)` for every switch at degree `h`".

**Choice of definition.** The basic object here is therefore the proposition

`SwitchBound n h Λ` : `1 ≤ Λ` and `f(G') ≤ Λ f(G)` for every `h`-regular `G` and every switch,

which reads "`Λ_h ≤ Λ`". It needs no division and no positivity of `f`, and recursions of the form
"`Λ_{h-2} ≤ Λ'` implies `Λ_h ≤ F(Λ')`" are implications between two `SwitchBound`s. The real number
`Λ_h` itself is `Erdos725Proof.Lam n h` in `Erdos725Proof/TwoRowLam.lean`, with
`Lam_le_iff : Lam n h ≤ Λ ↔ SwitchBound n h Λ`.

Main statements:

* `IsRegular.switch`: a switch of an `h`-regular graph is `h`-regular.
* `Switchable.switch`, `Switchable.switch_switch`: the reverse switch leads back.
* `SwitchBound.le_both`: under `SwitchBound n h Λ`, both `f(G') ≤ Λ f(G)` and `f(G) ≤ Λ f(G')`
  for every switch of every graph `G` (for a graph which is not `h`-regular both counts are `0`).
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching

variable {n : ℕ}

theorem mem_switch {G : Graph n} {a b x y : Fin n} {p : Fin n × Fin n} :
    p ∈ switch G a b x y ↔ (p ∈ G ∧ p ≠ (a, x) ∧ p ≠ (b, y)) ∨ p = (a, y) ∨ p = (b, x) := by
  simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton, not_or]

/-- The new cells of a switch form a switchable pair of the new graph. -/
theorem Switchable.switch {G : Graph n} {a b x y : Fin n} (h : Switchable G a b x y) :
    Switchable (switch G a b x y) a b y x := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  refine ⟨hab, hxy.symm, ?_, ?_, ?_, ?_⟩
  · exact mem_switch.mpr (Or.inr (Or.inl rfl))
  · exact mem_switch.mpr (Or.inr (Or.inr rfl))
  · rw [mem_switch]
    simp [hab, hxy]
  · rw [mem_switch]
    simp [hab.symm, hxy.symm]

/-- Switching back on the new cells gives the original graph. -/
theorem Switchable.switch_switch {G : Graph n} {a b x y : Fin n} (h : Switchable G a b x y) :
    Erdos725Proof.switch (Erdos725Proof.switch G a b x y) a b y x = G := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  ext p
  rw [mem_switch, mem_switch]
  constructor
  · rintro (⟨h | h | h, h5, h6⟩ | rfl | rfl)
    · exact h.1
    · exact absurd h h5
    · exact absurd h h6
    · exact h1
    · exact h2
  · intro hp
    by_cases h5 : p = (a, x)
    · exact Or.inr (Or.inl h5)
    by_cases h6 : p = (b, y)
    · exact Or.inr (Or.inr h6)
    refine Or.inl ⟨Or.inl ⟨hp, h5, h6⟩, ?_, ?_⟩
    · rintro rfl; exact h3 hp
    · rintro rfl; exact h4 hp

private theorem card_filter_switch {G : Graph n} {a b x y : Fin n} (h : Switchable G a b x y)
    (q : Fin n × Fin n → Prop) [DecidablePred q]
    (hq : (({(a, x), (b, y)} : Finset (Fin n × Fin n)).filter q).card
      = (({(a, y), (b, x)} : Finset (Fin n × Fin n)).filter q).card) :
    ((Erdos725Proof.switch G a b x y).filter q).card = (G.filter q).card := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  have hD : ({(a, x), (b, y)} : Finset (Fin n × Fin n)) ⊆ G := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact h1
    · rw [mem_singleton.mp hp]; exact h2
  have hN : Disjoint (G \ {(a, x), (b, y)}) ({(a, y), (b, x)} : Finset (Fin n × Fin n)) := by
    rw [Finset.disjoint_right]
    intro p hp hp'
    rcases mem_insert.mp hp with rfl | hp
    · exact h3 (mem_sdiff.mp hp').1
    · rw [mem_singleton.mp hp] at hp'; exact h4 (mem_sdiff.mp hp').1
  rw [card_filter, card_filter] at hq
  rw [Erdos725Proof.switch, card_filter, card_filter, sum_union hN, ← sum_sdiff hD, hq]

/-- A switch of an `h`-regular graph is `h`-regular (Definition 2.3). -/
theorem IsRegular.switch {h : ℕ} {G : Graph n} {a b x y : Fin n} (hG : IsRegular h G)
    (hs : Switchable G a b x y) : IsRegular h (switch G a b x y) := by
  have hab := hs.1
  constructor
  · intro c
    rw [← hG.1 c]
    refine card_filter_switch hs _ ?_
    rw [card_filter, card_filter, sum_pair (by simp [hab]), sum_pair (by simp [hab])]
  · intro s
    rw [← hG.2 s]
    refine card_filter_switch hs _ ?_
    rw [card_filter, card_filter, sum_pair (by simp [hab]), sum_pair (by simp [hab]), add_comm]

/-- A graph with an ordered decomposition into `h` perfect matchings is `h`-regular. -/
theorem isRegular_of_decompCount_ne_zero {h : ℕ} {G : Graph n} (hG : decompCount h G ≠ 0) :
    IsRegular h G := by
  obtain ⟨R, hR⟩ := card_ne_zero.mp hG
  obtain ⟨hL, hs⟩ := mem_decomps.mp hR
  rw [← hs]
  exact isRegular_supp hL

theorem decompCount_eq_zero {h : ℕ} {G : Graph n} (hG : ¬ IsRegular h G) : decompCount h G = 0 := by
  by_contra h0
  exact hG (isRegular_of_decompCount_ne_zero h0)

/-- `SwitchBound n h Λ` says that `Λ` is an upper bound for the switch ratios at degree `h`
(the paper's `Λ_h ≤ Λ`, Definition 2.3): `1 ≤ Λ`, and `f(G') ≤ Λ f(G)` for every `h`-regular
bipartite graph `G` on `n + n` and every switch `G → G'`. -/
def SwitchBound (n h : ℕ) (Λ : ℝ) : Prop :=
  1 ≤ Λ ∧ ∀ G : Graph n, IsRegular h G → ∀ a b x y : Fin n, Switchable G a b x y →
    (decompCount h (switch G a b x y) : ℝ) ≤ Λ * decompCount h G

theorem SwitchBound.one_le {h : ℕ} {Λ : ℝ} (hΛ : SwitchBound n h Λ) : 1 ≤ Λ := hΛ.1

theorem SwitchBound.nonneg {h : ℕ} {Λ : ℝ} (hΛ : SwitchBound n h Λ) : 0 ≤ Λ :=
  zero_le_one.trans hΛ.1

theorem SwitchBound.mono {h : ℕ} {Λ Λ' : ℝ} (hΛ : SwitchBound n h Λ) (hle : Λ ≤ Λ') :
    SwitchBound n h Λ' :=
  ⟨hΛ.1.trans hle, fun G hG a b x y hs ↦
    (hΛ.2 G hG a b x y hs).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))⟩

/-- Every switch ratio lies in `[1/Λ, Λ]`: for every graph `G` and every switch `G → G'`,
`f(G') ≤ Λ f(G)` and `f(G) ≤ Λ f(G')`. No regularity is assumed: if `G` is not `h`-regular, both
counts vanish. -/
theorem SwitchBound.le_both {h : ℕ} {Λ : ℝ} (hΛ : SwitchBound n h Λ) {G : Graph n}
    {a b x y : Fin n} (hs : Switchable G a b x y) :
    (decompCount h (switch G a b x y) : ℝ) ≤ Λ * decompCount h G ∧
      (decompCount h G : ℝ) ≤ Λ * decompCount h (switch G a b x y) := by
  by_cases hG : IsRegular h G
  · refine ⟨hΛ.2 G hG a b x y hs, ?_⟩
    have := hΛ.2 _ (hG.switch hs) a b y x hs.switch
    rwa [hs.switch_switch] at this
  · have hG' : ¬ IsRegular h (switch G a b x y) := by
      intro h'
      have := h'.switch hs.switch
      rw [hs.switch_switch] at this
      exact hG this
    rw [decompCount_eq_zero hG, decompCount_eq_zero hG']
    simp

end Erdos725Proof
