import Erdos725Proof.Identities

/-!
# Switches and switch paths (Definition 2.3 and Lemma 2.4 of the paper)

A switch of a graph `G` replaces two cells `(a, x)`, `(b, y)` of `G` by `(a, y)`, `(b, x)`
(`Switchable`, `switch` in `Erdos725Proof.Identities`).

* `Switchable.isRegular`: a switch of a `d`-regular graph is `d`-regular.
* `Switchable.reverse`, `Switchable.switch_switch`: the reverse switch leads back.
* `Switchable.compl`, `Switchable.switch_compl`: a switch of `G` is a switch of `Gᶜ`.
* `SwitchPath d G H k`: `G` and `H` are joined by `k` switches through `d`-regular graphs.
* `exists_switchPath`: two `d`-regular graphs `B`, `B'` are joined by at most
  `|B \ B'| = |B ∆ B'| / 2 ≤ n d` switches (Lemma 2.4).
* `le_pow_mul_of_switch_le`, `div_mem_Icc_of_switch_div_le`: if `f` changes by a factor at most
  `ρ` under every switch of a `d`-regular graph, then `f H ≤ ρ ^ (n d) f G` for all `d`-regular
  `G`, `H`.

The proof of Lemma 2.4 does not decompose `B ∆ B'` into cycles as the paper does. It shows that
if `B ≠ B'` then one switch of `B` or one switch of `B'` makes `|B \ B'|` smaller, by taking a
shortest closed alternating walk in `B ∆ B'`; the bound `|B ∆ B'| / 2` is the same.
-/

open Finset

namespace Erdos725Proof

variable {n d : ℕ} {G H : Graph n} {a b x y : Fin n}

/- ### Switches -/

/-- The cells `(a, y)`, `(b, x)` form a switchable pair of the switched graph. -/
theorem Switchable.reverse (h : Switchable G a b x y) :
    Switchable (switch G a b x y) a b y x := by
  obtain ⟨hab, hxy, -, -, -, -⟩ := h
  refine ⟨hab, hxy.symm, ?_, ?_, ?_, ?_⟩ <;>
    simp [switch, hab, hxy, hab.symm, hxy.symm]

/-- The reverse switch leads back to `G`. -/
theorem Switchable.switch_switch (h : Switchable G a b x y) :
    switch (switch G a b x y) a b y x = G := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  ext p
  simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton]
  by_cases e1 : p = (a, x)
  · subst e1; simp [h1]
  by_cases e2 : p = (b, y)
  · subst e2; simp [h2]
  by_cases e3 : p = (a, y)
  · subst e3; simpa [h3] using ⟨hxy.symm, hab⟩
  by_cases e4 : p = (b, x)
  · subst e4; simpa [h4] using ⟨hab.symm, hxy⟩
  simp [e1, e2, e3, e4]

/-- The cells `(a, y)`, `(b, x)` form a switchable pair of the complement. -/
theorem Switchable.compl (h : Switchable G a b x y) : Switchable Gᶜ a b y x := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  exact ⟨hab, hxy.symm, mem_compl.mpr h3, mem_compl.mpr h4, by simpa using h1, by simpa using h2⟩

/-- A switch of `G` is a switch of the complement `Gᶜ`, on the pair `(a, y)`, `(b, x)`. -/
theorem Switchable.switch_compl (h : Switchable G a b x y) :
    switch Gᶜ a b y x = (switch G a b x y)ᶜ := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  ext p
  simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton, mem_compl]
  by_cases e1 : p = (a, x)
  · subst e1; simp [hxy, hab]
  by_cases e2 : p = (b, y)
  · subst e2; simp [hxy.symm, hab.symm]
  by_cases e3 : p = (a, y)
  · subst e3; simpa using ⟨hxy.symm, hab⟩
  by_cases e4 : p = (b, x)
  · subst e4; simpa using ⟨hab.symm, hxy⟩
  simp [e1, e2, e3, e4]

private theorem card_filter_switch (h : Switchable G a b x y) (P : Fin n × Fin n → Prop)
    [DecidablePred P] :
    ((switch G a b x y).filter P).card + (({(a, x), (b, y)} : Graph n).filter P).card
      = (G.filter P).card + (({(a, y), (b, x)} : Graph n).filter P).card := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := h
  rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← filter_union, ← filter_union]
  · congr 2
    ext p
    simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton]
    by_cases e1 : p = (a, x)
    · subst e1; simp [h1]
    by_cases e2 : p = (b, y)
    · subst e2; simp [h2]
    simp [e1, e2]
  · refine disjoint_filter_filter (disjoint_left.mpr fun p hp hp' ↦ ?_)
    simp only [mem_insert, mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · exact h3 hp
    · exact h4 hp
  · refine disjoint_filter_filter (disjoint_left.mpr fun p hp hp' ↦ ?_)
    simp only [mem_insert, mem_singleton] at hp'
    simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton] at hp
    rcases hp' with rfl | rfl
    · simp [hxy, hab] at hp
    · simp [hxy.symm, hab.symm] at hp

/-- **Definition 2.3.** A switch of a `d`-regular graph is `d`-regular. -/
theorem Switchable.isRegular (h : Switchable G a b x y) (hG : IsRegular d G) :
    IsRegular d (switch G a b x y) := by
  have hab := h.1
  have hxy := h.2.1
  constructor
  · intro c
    have key := card_filter_switch h fun p ↦ p.1 = c
    have e : (({(a, x), (b, y)} : Graph n).filter fun p ↦ p.1 = c).card
        = (({(a, y), (b, x)} : Graph n).filter fun p ↦ p.1 = c).card := by
      by_cases ha : a = c <;> by_cases hb : b = c <;>
        simp [filter_insert, filter_singleton, ha, hb, hxy, hxy.symm]
    have := hG.1 c
    unfold colCells at this ⊢
    omega
  · intro s
    have key := card_filter_switch h fun p ↦ p.2 = s
    have e : (({(a, x), (b, y)} : Graph n).filter fun p ↦ p.2 = s).card
        = (({(a, y), (b, x)} : Graph n).filter fun p ↦ p.2 = s).card := by
      by_cases hx : x = s <;> by_cases hy : y = s <;>
        simp [filter_insert, filter_singleton, hx, hy, hab]
    have := hG.2 s
    unfold symCells at this ⊢
    omega

/- ### Switch paths -/

/-- `SwitchPath d G H k`: the graph `H` is obtained from `G` by `k` successive switches, and all
graphs on the way (including `G` and `H`) are `d`-regular. -/
inductive SwitchPath (d : ℕ) : Graph n → Graph n → ℕ → Prop
  | refl {G : Graph n} : IsRegular d G → SwitchPath d G G 0
  | step {G H : Graph n} {a b x y : Fin n} {k : ℕ} : IsRegular d G → Switchable G a b x y →
      SwitchPath d (switch G a b x y) H k → SwitchPath d G H (k + 1)

namespace SwitchPath

variable {K : Graph n} {k l : ℕ}

theorem isRegular_left (h : SwitchPath d G H k) : IsRegular d G := by
  cases h with
  | refl hG => exact hG
  | step hG _ _ => exact hG

theorem isRegular_right (h : SwitchPath d G H k) : IsRegular d H := by
  induction h with
  | refl hG => exact hG
  | step _ _ _ ih => exact ih

/-- Switch paths can be concatenated; the lengths add. -/
theorem trans (h : SwitchPath d G H k) (h' : SwitchPath d H K l) : SwitchPath d G K (k + l) := by
  induction h with
  | refl _ => simpa using h'
  | step hG hs _ ih =>
    rw [Nat.add_right_comm]
    exact step hG hs (ih h')

/-- One switch of a `d`-regular graph is a switch path of length `1`. -/
theorem single (hG : IsRegular d G) (hs : Switchable G a b x y) :
    SwitchPath d G (switch G a b x y) 1 :=
  step hG hs (refl (hs.isRegular hG))

/-- A switch path can be reversed. -/
theorem symm (h : SwitchPath d G H k) : SwitchPath d H G k := by
  induction h with
  | refl hG => exact refl hG
  | step hG hs _ ih =>
    have h1 := single (hs.isRegular hG) hs.reverse
    rw [hs.switch_switch] at h1
    exact ih.trans h1

end SwitchPath

/- ### Existence of short switch paths -/

/-- One switch of `B` or of `B'` makes `B \ B'` smaller. -/
private def Good (B B' : Graph n) : Prop :=
  (∃ a b x y, Switchable B a b x y ∧ (switch B a b x y \ B').card < (B \ B').card) ∨
  (∃ a b x y, Switchable B' a b x y ∧ (B \ switch B' a b x y).card < (B \ B').card)

private theorem card_lt_of_subset {S T : Graph n} {p q c : Fin n × Fin n} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) (h : T ⊆ insert c ((S.erase p).erase q)) : T.card < S.card := by
  have h0 := card_le_card h
  have h1 := card_insert_le c ((S.erase p).erase q)
  have hq' : q ∈ S.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
  have h2 := card_erase_of_mem hq'
  have h3 := card_erase_of_mem hp
  have h4 : 0 < (S.erase p).card := card_pos.mpr ⟨q, hq'⟩
  omega

private theorem good_of_cells {B B' : Graph n} {a₁ a₂ x₁ x₂ : Fin n}
    (h1 : (a₁, x₁) ∈ B \ B') (h2 : (a₂, x₂) ∈ B \ B') (h3 : (a₂, x₁) ∈ B' \ B)
    (h4 : (a₁, x₂) ∉ B \ B') : Good B B' := by
  rw [mem_sdiff] at h1 h2 h3 h4
  have ha : a₁ ≠ a₂ := by rintro rfl; exact h3.2 h1.1
  have hx : x₁ ≠ x₂ := by rintro rfl; exact h3.2 h2.1
  have hne : ((a₁, x₁) : Fin n × Fin n) ≠ (a₂, x₂) := fun h ↦ ha (Prod.mk.inj h).1
  by_cases h5 : (a₁, x₂) ∈ B
  · have h6 : (a₁, x₂) ∈ B' := by tauto
    right
    refine ⟨a₁, a₂, x₂, x₁, ⟨ha, hx.symm, h6, h3.1, h1.2, h2.2⟩, ?_⟩
    refine card_lt_of_subset (c := (a₁, x₂)) (mem_sdiff.mpr h1) (mem_sdiff.mpr h2) hne ?_
    intro p hp
    simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase] at hp ⊢
    by_cases e : p = (a₁, x₂)
    · exact Or.inl e
    · right
      have e' : p ≠ (a₂, x₁) := by rintro rfl; exact h3.2 hp.1
      tauto
  · left
    refine ⟨a₁, a₂, x₁, x₂, ⟨ha, hx, h1.1, h2.1, h5, h3.2⟩, ?_⟩
    refine card_lt_of_subset (c := (a₁, x₂)) (mem_sdiff.mpr h1) (mem_sdiff.mpr h2) hne ?_
    intro p hp
    simp only [switch, mem_union, mem_sdiff, mem_insert, mem_singleton, mem_erase] at hp ⊢
    by_cases e : p = (a₁, x₂)
    · exact Or.inl e
    · right
      have e' : p ≠ (a₂, x₁) := by rintro rfl; exact hp.2 h3.1
      tauto

/-- An alternating walk: cells `p = p₀, p₁, …, p_k = q` of `D` such that the cell in the column
of `p_{i+1}` with the symbol of `p_i` is in `E`. -/
private inductive Chain (D E : Graph n) : Fin n × Fin n → Fin n × Fin n → ℕ → Prop
  | refl {p : Fin n × Fin n} : p ∈ D → Chain D E p p 0
  | cons {p p' q : Fin n × Fin n} {k : ℕ} : p ∈ D → (p'.1, p.2) ∈ E → Chain D E p' q k →
      Chain D E p q (k + 1)

private theorem Chain.mem_left {D E : Graph n} {p q : Fin n × Fin n} {k : ℕ}
    (h : Chain D E p q k) : p ∈ D := by
  cases h with
  | refl hp => exact hp
  | cons hp _ _ => exact hp

/-- A closed alternating walk gives a good switch (a shortest one has no chord in `B \ B'`). -/
private theorem good_of_chain {B B' : Graph n} (k : ℕ) :
    ∀ p q, Chain (B \ B') (B' \ B) p q k → (p.1, q.2) ∈ B' \ B → Good B B' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p q hc hE
    cases hc with
    | refl hp =>
      rw [mem_sdiff] at hp hE
      exact absurd hp.1 hE.2
    | @cons _ p' _ k' hp hE' hc' =>
      by_cases h4 : (p.1, p'.2) ∈ B \ B'
      · cases hc' with
        | refl hp' =>
          rw [mem_sdiff] at h4 hE
          exact absurd h4.1 hE.2
        | cons hp' hE'' hc'' =>
          exact ih _ (by omega) (p.1, p'.2) q (Chain.cons h4 hE'' hc'') hE
      · exact good_of_cells (a₁ := p.1) (x₁ := p.2) (a₂ := p'.1) (x₂ := p'.2) hp hc'.mem_left
          hE' h4

private theorem exists_succ {B B' : Graph n} (hB : IsRegular d B) (hB' : IsRegular d B')
    {p : Fin n × Fin n} (hp : p ∈ B \ B') : ∃ p' ∈ B \ B', (p'.1, p.2) ∈ B' \ B := by
  rw [mem_sdiff] at hp
  have hA : ∃ c, (c, p.2) ∈ B' \ B := by
    by_contra hcon
    push Not at hcon
    have hsub : symCells B' p.2 ⊆ symCells B p.2 := by
      rintro ⟨c, s⟩ hq
      simp only [symCells, mem_filter] at hq ⊢
      obtain ⟨hq, rfl⟩ := hq
      have := hcon c
      rw [mem_sdiff] at this
      exact ⟨by tauto, rfl⟩
    have heq := eq_of_subset_of_card_le hsub (by rw [hB.2, hB'.2])
    have : p ∈ symCells B' p.2 := by rw [heq]; simp [symCells, hp.1]
    exact hp.2 (mem_filter.mp this).1
  obtain ⟨c, hc⟩ := hA
  rw [mem_sdiff] at hc
  by_contra hcon
  push Not at hcon
  have hsub : colCells B c ⊆ colCells B' c := by
    rintro ⟨c', s⟩ hq
    simp only [colCells, mem_filter] at hq ⊢
    obtain ⟨hq, rfl⟩ := hq
    refine ⟨?_, rfl⟩
    by_contra hq'
    exact hcon (c', s) (mem_sdiff.mpr ⟨hq, hq'⟩) (mem_sdiff.mpr hc)
  have heq := eq_of_subset_of_card_le hsub (by rw [hB.1, hB'.1])
  have : (c, p.2) ∈ colCells B c := by rw [heq]; simp [colCells, hc.1]
  exact hc.2 (mem_filter.mp this).1

private theorem good_of_ne {B B' : Graph n} (hB : IsRegular d B) (hB' : IsRegular d B')
    (hne : (B \ B').Nonempty) : Good B B' := by
  classical
  obtain ⟨p₀, hp₀⟩ := hne
  choose! φ hφ hφE using fun p (hp : p ∈ B \ B') ↦ exists_succ hB hB' hp
  have hmem : ∀ i, φ^[i] p₀ ∈ B \ B' := by
    intro i
    induction i with
    | zero => exact hp₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact hφ _ ih
  have hchain : ∀ k p, p ∈ B \ B' → Chain (B \ B') (B' \ B) p (φ^[k] p) k := by
    intro k
    induction k with
    | zero => exact fun p hp ↦ Chain.refl hp
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply]
      exact Chain.cons hp (hφE p hp) (ih (φ p) (hφ p hp))
  have key : ∀ i m, φ^[i + (m + 1)] p₀ = φ^[i] p₀ → Good B B' := by
    intro i m h
    set q := φ^[i] p₀ with hq
    have hq' : φ^[m + 1] q = q := by
      rw [hq, ← Function.iterate_add_apply, Nat.add_comm (m + 1) i]; exact h
    have hqm := hmem (m + i)
    rw [Function.iterate_add_apply, ← hq] at hqm
    refine good_of_chain m q (φ^[m] q) (hchain m q (hmem i)) ?_
    have := hφE _ hqm
    rwa [← Function.iterate_succ_apply' φ m q, hq'] at this
  let f : ℕ → {p // p ∈ B \ B'} := fun i ↦ ⟨φ^[i] p₀, hmem i⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hf' : φ^[i] p₀ = φ^[j] p₀ := congrArg Subtype.val hf
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact key i m hf'.symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact key j m hf'

/-- **Lemma 2.4 (switch paths).** Any two `d`-regular graphs `B`, `B'` on `n + n` are joined by
at most `|B \ B'|` switches through `d`-regular graphs. See `card_symmDiff_of_isRegular` and
`exists_switchPath_symmDiff` for the bounds `|B \ B'| = |B ∆ B'| / 2 ≤ n d`. -/
theorem exists_switchPath {B B' : Graph n} (hB : IsRegular d B) (hB' : IsRegular d B') :
    ∃ k, k ≤ (B \ B').card ∧ SwitchPath d B B' k := by
  induction hm : (B \ B').card using Nat.strong_induction_on generalizing B B' with
  | _ m ih =>
    subst hm
    rcases (B \ B').eq_empty_or_nonempty with h0 | hne
    · have hsub : B ⊆ B' := sdiff_eq_empty_iff_subset.mp h0
      have heq := eq_of_subset_of_card_le hsub (by rw [hB.card_eq, hB'.card_eq])
      subst heq
      exact ⟨0, Nat.zero_le _, SwitchPath.refl hB⟩
    · rcases good_of_ne hB hB' hne with ⟨a, b, x, y, hs, hlt⟩ | ⟨a, b, x, y, hs, hlt⟩
      · obtain ⟨k, hk, hp⟩ := ih _ hlt (hs.isRegular hB) hB' rfl
        exact ⟨k + 1, by omega, SwitchPath.step hB hs hp⟩
      · obtain ⟨k, hk, hp⟩ := ih _ hlt hB (hs.isRegular hB') rfl
        exact ⟨k + 1, by omega, hp.trans (SwitchPath.single hB' hs).symm⟩

open scoped symmDiff in
/-- For `d`-regular graphs, `|B ∆ B'| = 2 |B \ B'|`. -/
theorem card_symmDiff_of_isRegular {B B' : Graph n} (hB : IsRegular d B)
    (hB' : IsRegular d B') : (B ∆ B').card = 2 * (B \ B').card := by
  have h1 := card_sdiff_add_card_inter B B'
  have h2 := card_sdiff_add_card_inter B' B
  rw [inter_comm] at h2
  rw [hB.card_eq] at h1
  rw [hB'.card_eq] at h2
  have h3 : (B ∆ B').card = (B \ B').card + (B' \ B).card := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint]
    exact disjoint_left.mpr fun p hp hp' ↦ (mem_sdiff.mp hp').2 (mem_sdiff.mp hp).1
  omega

open scoped symmDiff in
/-- **Lemma 2.4 (switch paths).** Any two `d`-regular graphs `B`, `B'` on `n + n` are joined by
a sequence of `k` switches through `d`-regular graphs, with `k ≤ |B ∆ B'| / 2 ≤ n d`. -/
theorem exists_switchPath_symmDiff {B B' : Graph n} (hB : IsRegular d B)
    (hB' : IsRegular d B') :
    ∃ k, 2 * k ≤ (B ∆ B').card ∧ (B ∆ B').card ≤ 2 * (n * d) ∧ SwitchPath d B B' k := by
  obtain ⟨k, hk, hp⟩ := exists_switchPath hB hB'
  have h1 := card_symmDiff_of_isRegular hB hB'
  have h2 := card_le_card (sdiff_subset : B \ B' ⊆ B)
  rw [hB.card_eq] at h2
  exact ⟨k, by omega, by omega, hp⟩

/-- Any two `d`-regular graphs on `n + n` are joined by at most `n d` switches through
`d`-regular graphs. -/
theorem exists_switchPath_le {B B' : Graph n} (hB : IsRegular d B) (hB' : IsRegular d B') :
    ∃ k, k ≤ n * d ∧ SwitchPath d B B' k := by
  obtain ⟨k, hk, hk', hp⟩ := exists_switchPath_symmDiff hB hB'
  exact ⟨k, by omega, hp⟩

/- ### Functions with bounded switch ratios -/

/-- If `f (G') ≤ ρ f (G)` for every switch `G → G'` of a `d`-regular graph, then
`f (H) ≤ ρ ^ k f (G)` along a switch path of length `k` from `G` to `H`. -/
theorem SwitchPath.le_pow_mul {f : Graph n → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ∀ (G : Graph n) (a b x y : Fin n), IsRegular d G → Switchable G a b x y →
      f (switch G a b x y) ≤ ρ * f G)
    {k : ℕ} (h : SwitchPath d G H k) : f H ≤ ρ ^ k * f G := by
  induction h with
  | refl _ => simp
  | step hG hs _ ih =>
    calc f _ ≤ ρ ^ _ * f _ := ih
      _ ≤ ρ ^ _ * (ρ * f _) := mul_le_mul_of_nonneg_left (hf _ _ _ _ _ hG hs) (pow_nonneg hρ _)
      _ = ρ ^ (_ + 1) * f _ := by ring

/-- **Consequence of Lemma 2.4.** Let `ρ ≥ 1` and let `f ≥ 0` on `d`-regular graphs. If
`f (G') ≤ ρ f (G)` for every switch `G → G'` of a `d`-regular graph, then
`f (H) ≤ ρ ^ (n d) f (G)` for all `d`-regular graphs `G`, `H` on `n + n`. -/
theorem le_pow_mul_of_switch_le {f : Graph n → ℝ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hf0 : ∀ G : Graph n, IsRegular d G → 0 ≤ f G)
    (hf : ∀ (G : Graph n) (a b x y : Fin n), IsRegular d G → Switchable G a b x y →
      f (switch G a b x y) ≤ ρ * f G)
    (hG : IsRegular d G) (hH : IsRegular d H) : f H ≤ ρ ^ (n * d) * f G := by
  obtain ⟨k, hk, hp⟩ := exists_switchPath_le hG hH
  calc f H ≤ ρ ^ k * f G := hp.le_pow_mul (zero_le_one.trans hρ) hf
    _ ≤ ρ ^ (n * d) * f G :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ hk) (hf0 G hG)

/-- **Consequence of Lemma 2.4, ratio form.** Let `ρ ≥ 1` and let `f > 0` on `d`-regular graphs.
If every switch ratio `f (G') / f (G)` of a `d`-regular graph `G` is at most `ρ` (then it is also
at least `1 / ρ`, by the reverse switch), then `f (H) / f (G)` lies in
`[ρ ^ (-N), ρ ^ N]`, `N = n d`, for all `d`-regular graphs `G`, `H` on `n + n`. -/
theorem div_mem_Icc_of_switch_div_le {f : Graph n → ℝ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hf0 : ∀ G : Graph n, IsRegular d G → 0 < f G)
    (hf : ∀ (G : Graph n) (a b x y : Fin n), IsRegular d G → Switchable G a b x y →
      f (switch G a b x y) / f G ≤ ρ)
    (hG : IsRegular d G) (hH : IsRegular d H) :
    f H / f G ∈ Set.Icc ((ρ ^ (n * d))⁻¹) (ρ ^ (n * d)) := by
  have hf' : ∀ (G : Graph n) (a b x y : Fin n), IsRegular d G → Switchable G a b x y →
      f (switch G a b x y) ≤ ρ * f G := fun G a b x y hG hs ↦
    (div_le_iff₀ (hf0 G hG)).mp (hf G a b x y hG hs)
  have hnn : ∀ G : Graph n, IsRegular d G → 0 ≤ f G := fun G hG ↦ (hf0 G hG).le
  have h1 := le_pow_mul_of_switch_le hρ hnn hf' hG hH
  have h2 := le_pow_mul_of_switch_le hρ hnn hf' hH hG
  have hpos : 0 < ρ ^ (n * d) := pow_pos (zero_lt_one.trans_le hρ) _
  constructor
  · rw [le_div_iff₀ (hf0 G hG), inv_mul_le_iff₀ hpos]
    exact h2
  · rw [div_le_iff₀ (hf0 G hG)]
    exact h1

/-- **Consequence of Lemma 2.4 for decomposition counts.** If
`decompCount h G' ≤ ρ · decompCount h G` for every switch `G → G'` of a `d`-regular graph, with
`ρ ≥ 1`, then `decompCount h H ≤ ρ ^ (n d) · decompCount h G` for all `d`-regular `G`, `H`. -/
theorem decompCount_le_pow_mul {h : ℕ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hf : ∀ (G : Graph n) (a b x y : Fin n), IsRegular d G → Switchable G a b x y →
      (decompCount h (switch G a b x y) : ℝ) ≤ ρ * decompCount h G)
    (hG : IsRegular d G) (hH : IsRegular d H) :
    (decompCount h H : ℝ) ≤ ρ ^ (n * d) * decompCount h G :=
  le_pow_mul_of_switch_le (f := fun G ↦ (decompCount h G : ℝ)) hρ
    (fun _ _ ↦ Nat.cast_nonneg _) hf hG hH

end Erdos725Proof
