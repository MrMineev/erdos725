import Erdos725Proof.TwoRowCycle

/-!
# The three masses (Lemma 3.2 and Corollary 3.3)

Setting of Section 3 of the paper: `G` is a bipartite graph on `n + n`, the degree is `h = k + 2`,
and `g₁ = (a, x)`, `g₂ = (b, y)` is a switchable pair with switch `G' = switch G a b x y`, whose
switchable pair is `g₃ = (a, y)`, `g₄ = (b, x)`.

For a configuration `(σ, τ) = (M₁, M₂)`:

* `zeta σ τ = τ⁻¹ σ` is the permutation `ζ = M₂⁻¹ M₁` of the columns;
* `TypeII a b σ τ`: `a ∼ b`, the columns `a`, `b` lie in one cycle of `ζ` (type `I` is the
  negation);
* `EvA a b x y σ τ`: `g₁, g₂ ∈ M₁` (the event `𝒜`); `EvB a b x y σ τ`: `g₁ ∈ M₁`, `g₂ ∈ M₂` (`ℬ`);
* `uMass k G a b x y = wt(𝒜 ∩ I)`, `vMass k G a b x y = wt(𝒜 ∩ II)`,
  `wMass k G a b x y = wt(ℬ ∩ II)` (natural numbers; see `mass` in `TwoRowConfig.lean`).

Main statements: `mass_evB_typeI` (`wt(ℬ ∩ I) = u`), `lemma_three` (the two formulas for `f(G)` and
`f(G')`), `uMass_switch`, `vMass_switch`, `wMass_switch` (`(u', v', w') = (v, u, w)`), and
Corollary 3.3 in division-free form (`cor_three_i`, `cor_three_ii`, `cor_three_iii`).
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

/-- The permutation `ζ = M₂⁻¹ M₁` of the columns; its cycles are the cycles of `M₁ ∪ M₂`. -/
def zeta (σ τ : Perm (Fin n)) : Perm (Fin n) := τ⁻¹ * σ

/-- Type `II`: the columns `a` and `b` lie in one cycle of `ζ`. Type `I` is the negation. -/
def TypeII (a b : Fin n) (σ τ : Perm (Fin n)) : Prop := (zeta σ τ).SameCycle a b

/-- The event `𝒜`: the cells `(a, x)` and `(b, y)` lie in the first row. -/
def EvA (a b x y : Fin n) (σ _τ : Perm (Fin n)) : Prop := σ a = x ∧ σ b = y

/-- The event `ℬ`: `(a, x)` lies in the first row and `(b, y)` in the second row. -/
def EvB (a b x y : Fin n) (σ τ : Perm (Fin n)) : Prop := σ a = x ∧ τ b = y

/-- `u = wt(𝒜 ∩ I)`. -/
noncomputable def uMass (k : ℕ) (G : Graph n) (a b x y : Fin n) : ℕ :=
  mass k G fun σ τ ↦ EvA a b x y σ τ ∧ ¬ TypeII a b σ τ

/-- `v = wt(𝒜 ∩ II)`. -/
noncomputable def vMass (k : ℕ) (G : Graph n) (a b x y : Fin n) : ℕ :=
  mass k G fun σ τ ↦ EvA a b x y σ τ ∧ TypeII a b σ τ

/-- `w = wt(ℬ ∩ II)`. -/
noncomputable def wMass (k : ℕ) (G : Graph n) (a b x y : Fin n) : ℕ :=
  mass k G fun σ τ ↦ EvB a b x y σ τ ∧ TypeII a b σ τ

/-- `wt(𝒜) = u + v`. -/
theorem mass_evA (k : ℕ) (G : Graph n) (a b x y : Fin n) :
    mass k G (EvA a b x y) = uMass k G a b x y + vMass k G a b x y := by
  rw [uMass, vMass, add_comm]
  exact (mass_add_mass_not k G (EvA a b x y) (TypeII a b)).symm

/-- Step (1) of Lemma 3.2: `f(G) = h wt(𝒜) + h (h - 1) wt(ℬ)`, for cells `(a, x)`, `(b, y)` of
`G`. -/
theorem decompCount_eq_mass {G : Graph n} {a b x y : Fin n} (ha : (a, x) ∈ G) (hb : (b, y) ∈ G) :
    decompCount (k + 2) G = (k + 2) * mass k G (EvA a b x y)
      + (k + 2) * (k + 1) * mass k G (EvB a b x y) := by
  classical
  have key : ∀ i j : Fin (k + 2),
      (((decomps (k + 2) G).filter fun R ↦ R i a = x).filter fun R ↦ R j b = y).card
        = if i = j then mass k G (EvA a b x y) else mass k G (EvB a b x y) := by
    intro i j
    rw [filter_filter]
    split_ifs with hij
    · subst hij
      rw [mass]
      refine (card_filter_iff fun R _ ↦ ?_).trans ((card_filter_comp (Equiv.swap 0 i)
        (fun R : PRect (k + 2) n ↦ EvA a b x y (R 0) (R 1))).trans
          (card_filter_iff fun R _ ↦ Iff.rfl))
      simp [EvA]
    · obtain ⟨π, h0, h1⟩ : ∃ π : Perm (Fin (k + 2)), π 0 = i ∧ π 1 = j := by
        refine ⟨swap (swap 0 i 1) j * swap 0 i, ?_, ?_⟩
        · rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ?_ hij]
          intro e
          have := congrArg (swap 0 i) e
          simp at this
        · rw [Perm.mul_apply, swap_apply_left]
      rw [mass]
      refine (card_filter_iff fun R _ ↦ ?_).trans ((card_filter_comp π
        (fun R : PRect (k + 2) n ↦ EvB a b x y (R 0) (R 1))).trans
          (card_filter_iff fun R _ ↦ Iff.rfl))
      simp [EvB, h0, h1]
  have hrow : ∀ i : Fin (k + 2), ((decomps (k + 2) G).filter fun R ↦ R i a = x).card
      = mass k G (EvA a b x y) + (k + 1) * mass k G (EvB a b x y) := by
    intro i
    rw [card_eq_sum_row (filter_subset _ _) hb]
    simp_rw [key]
    rw [← add_sum_erase univ _ (mem_univ i), if_pos rfl]
    congr 1
    rw [sum_congr rfl (fun j hj ↦ if_neg (ne_of_mem_erase hj).symm), sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul]
    simp
  rw [decompCount, card_eq_sum_row (subset_refl _) ha, sum_congr rfl (fun i _ ↦ hrow i), sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]
  ring

-- ### Step (2): interchanging the rows along the cycle through `b`

theorem cflip_isConfig {G : Graph n} {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (p : Fin n) :
    IsConfig G (cflip p σ τ).1 (cflip p σ τ).2 := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [cflip_fst_apply]
    split_ifs
    · exact hcf.snd c
    · exact hcf.fst c
  · rw [cflip_snd_apply]
    split_ifs
    · exact hcf.fst c
    · exact hcf.snd c
  · rw [cflip_fst_apply, cflip_snd_apply]
    split_ifs
    · exact (hcf.ne c).symm
    · exact hcf.ne c

theorem cflip_rest (G : Graph n) (σ τ : Perm (Fin n)) (p : Fin n) :
    rest G (cflip p σ τ).1 (cflip p σ τ).2 = rest G σ τ := by
  ext q
  rw [mem_rest, mem_rest, cflip_fst_apply, cflip_snd_apply]
  split_ifs <;> tauto

theorem typeII_cflip_right (σ τ : Perm (Fin n)) (a b : Fin n) :
    TypeII a b (cflip b σ τ).1 (cflip b σ τ).2 ↔ TypeII a b σ τ := by
  unfold TypeII zeta
  rw [Perm.sameCycle_comm, sameCycle_cflip, Perm.sameCycle_comm]

/-- Step (2) of Lemma 3.2: `wt(ℬ ∩ I) = wt(𝒜 ∩ I) = u`. -/
theorem mass_evB_typeI (k : ℕ) (G : Graph n) (a b x y : Fin n) :
    mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ ¬ TypeII a b σ τ) = uMass k G a b x y := by
  classical
  apply le_antisymm
  · refine mass_le_mass (fun ω ↦ cflip b ω.1 ω.2) (fun ω ↦ cflip b ω.1 ω.2)
      (fun σ τ _ _ ↦ cflip_cflip b σ τ) ?_
    rintro σ τ ⟨⟨h1, h2⟩, hT⟩ hcf
    have hT' : ¬ (τ⁻¹ * σ).SameCycle b a := fun h ↦ hT (Perm.sameCycle_comm.mp h)
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, cflip_isConfig hcf b, (cflip_rest G σ τ b).symm⟩
    · rw [cflip_fst_apply, if_neg hT']; exact h1
    · rw [cflip_fst_apply, if_pos Perm.SameCycle.rfl]; exact h2
    · rwa [typeII_cflip_right]
  · refine mass_le_mass (fun ω ↦ cflip b ω.1 ω.2) (fun ω ↦ cflip b ω.1 ω.2)
      (fun σ τ _ _ ↦ cflip_cflip b σ τ) ?_
    rintro σ τ ⟨⟨h1, h2⟩, hT⟩ hcf
    have hT' : ¬ (τ⁻¹ * σ).SameCycle b a := fun h ↦ hT (Perm.sameCycle_comm.mp h)
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, cflip_isConfig hcf b, (cflip_rest G σ τ b).symm⟩
    · rw [cflip_fst_apply, if_neg hT']; exact h1
    · rw [cflip_snd_apply, if_pos Perm.SameCycle.rfl]; exact h2
    · rwa [typeII_cflip_right]

/-- `wt(ℬ) = u + w`. -/
theorem mass_evB (k : ℕ) (G : Graph n) (a b x y : Fin n) :
    mass k G (EvB a b x y) = uMass k G a b x y + wMass k G a b x y := by
  rw [← mass_evB_typeI, wMass, add_comm]
  exact (mass_add_mass_not k G (EvB a b x y) (TypeII a b)).symm

-- ### Step (3): exchanging the entries of the first row in the columns `a`, `b`

theorem swapFst_spec {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (hA : EvA a b x y σ τ) :
    EvA a b y x (σ * swap a b) τ ∧ IsConfig (switch G a b x y) (σ * swap a b) τ ∧
      rest G σ τ = rest (switch G a b x y) (σ * swap a b) τ ∧
      (TypeII a b (σ * swap a b) τ ↔ ¬ TypeII a b σ τ) := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := hs
  obtain ⟨hA1, hA2⟩ := hA
  have hτa : τ a ≠ x := fun e ↦ hcf.ne a (hA1.trans e.symm)
  have hτb : τ b ≠ y := fun e ↦ hcf.ne b (hA2.trans e.symm)
  have hτa' : τ a ≠ y := fun e ↦ h3 (e ▸ hcf.snd a)
  have hτb' : τ b ≠ x := fun e ↦ h4 (e ▸ hcf.snd b)
  refine ⟨⟨?_, ?_⟩, ⟨fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩, ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left, hA2]
  · rw [Perm.mul_apply, swap_apply_right, hA1]
  · rw [mem_switch, Perm.mul_apply]
    by_cases hc : c = a
    · subst hc; rw [swap_apply_left, hA2]; exact Or.inr (Or.inl rfl)
    by_cases hc' : c = b
    · subst hc'; rw [swap_apply_right, hA1]; exact Or.inr (Or.inr rfl)
    rw [swap_apply_of_ne_of_ne hc hc']
    exact Or.inl ⟨hcf.fst c, fun e ↦ hc (Prod.mk.inj e).1, fun e ↦ hc' (Prod.mk.inj e).1⟩
  · rw [mem_switch]
    refine Or.inl ⟨hcf.snd c, fun e ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      subst e1; exact hτa e2
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      subst e1; exact hτb e2
  · rw [Perm.mul_apply]
    by_cases hc : c = a
    · subst hc; rw [swap_apply_left, hA2]; exact hτa'.symm
    by_cases hc' : c = b
    · subst hc'; rw [swap_apply_right, hA1]; exact hτb'.symm
    rw [swap_apply_of_ne_of_ne hc hc']
    exact hcf.ne c
  · ext ⟨c, s⟩
    rw [mem_rest, mem_rest, mem_switch]
    simp only [Perm.mul_apply, Prod.mk.injEq, ne_eq, not_and]
    by_cases hc : c = a
    · subst hc
      rw [swap_apply_left, hA1, hA2]
      constructor
      · rintro ⟨hG, hs1, hs2⟩
        exact ⟨Or.inl ⟨hG, fun _ e ↦ hs1 e.symm, fun e ↦ absurd e hab⟩,
          fun e ↦ h3 (e ▸ hG), hs2⟩
      · rintro ⟨⟨hG, hs1, -⟩ | ⟨-, e⟩ | ⟨e, -⟩, hs3, hs2⟩
        · exact ⟨hG, fun e ↦ hs1 rfl e.symm, hs2⟩
        · exact absurd e.symm hs3
        · exact absurd e hab
    by_cases hc' : c = b
    · subst hc'
      rw [swap_apply_right, hA1, hA2]
      constructor
      · rintro ⟨hG, hs1, hs2⟩
        exact ⟨Or.inl ⟨hG, fun e ↦ absurd e hc, fun _ e ↦ hs1 e.symm⟩,
          fun e ↦ h4 (e ▸ hG), hs2⟩
      · rintro ⟨⟨hG, -, hs1⟩ | ⟨e, -⟩ | ⟨-, e⟩, hs3, hs2⟩
        · exact ⟨hG, fun e ↦ hs1 rfl e.symm, hs2⟩
        · exact absurd e hc
        · exact absurd e.symm hs3
    rw [swap_apply_of_ne_of_ne hc hc']
    constructor
    · rintro ⟨hG, hs1, hs2⟩
      exact ⟨Or.inl ⟨hG, fun e ↦ absurd e hc, fun e ↦ absurd e hc'⟩, hs1, hs2⟩
    · rintro ⟨⟨hG, -, -⟩ | ⟨e, -⟩ | ⟨e, -⟩, hs1, hs2⟩
      · exact ⟨hG, hs1, hs2⟩
      · exact absurd e hc
      · exact absurd e hc'
  · unfold TypeII zeta
    rw [← mul_assoc, sameCycle_mul_swap_iff hab]

private theorem swapFst_inv (a b : Fin n) (σ τ : Perm (Fin n)) :
    (fun ω : Perm (Fin n) × Perm (Fin n) ↦ (ω.1 * swap a b, ω.2))
      ((fun ω : Perm (Fin n) × Perm (Fin n) ↦ (ω.1 * swap a b, ω.2)) (σ, τ)) = (σ, τ) := by
  simp [mul_assoc]

theorem vMass_le_uMass_switch {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    vMass k G a b x y ≤ uMass k (switch G a b x y) a b y x := by
  refine mass_le_mass (fun ω ↦ (ω.1 * swap a b, ω.2)) (fun ω ↦ (ω.1 * swap a b, ω.2))
    (fun σ τ _ _ ↦ swapFst_inv a b σ τ) ?_
  rintro σ τ ⟨hA, hT⟩ hcf
  obtain ⟨e1, e2, e3, e4⟩ := swapFst_spec hs hcf hA
  exact ⟨⟨e1, fun h ↦ e4.mp h hT⟩, e2, e3⟩

theorem uMass_le_vMass_switch {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    uMass k G a b x y ≤ vMass k (switch G a b x y) a b y x := by
  refine mass_le_mass (fun ω ↦ (ω.1 * swap a b, ω.2)) (fun ω ↦ (ω.1 * swap a b, ω.2))
    (fun σ τ _ _ ↦ swapFst_inv a b σ τ) ?_
  rintro σ τ ⟨hA, hT⟩ hcf
  obtain ⟨e1, e2, e3, e4⟩ := swapFst_spec hs hcf hA
  exact ⟨⟨e1, e4.mpr hT⟩, e2, e3⟩

/-- Step (3) of Lemma 3.2: `u' = v`. -/
theorem uMass_switch {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    uMass k (switch G a b x y) a b y x = vMass k G a b x y := by
  refine le_antisymm ?_ (vMass_le_uMass_switch hs)
  have := uMass_le_vMass_switch (k := k) hs.reverse
  rwa [hs.switch_switch] at this

/-- Step (3) of Lemma 3.2: `v' = u`. -/
theorem vMass_switch {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    vMass k (switch G a b x y) a b y x = uMass k G a b x y := by
  refine le_antisymm ?_ (uMass_le_vMass_switch hs)
  have := vMass_le_uMass_switch (k := k) hs.reverse
  rwa [hs.switch_switch] at this

-- ### Step (4): interchanging the rows along the path from `x` to `y`

/-- The map of step (4) of Lemma 3.2. With `ζ' = (a b) ζ` and `Q` the cycle of `ζ'` through `a`
(for type `II` these are the columns from `a` to the column before `b` along `ζ`): interchange
`σ` and `τ` on `Q ∖ {a}`, put `σ a = τ b` and `τ b = σ a`. -/
noncomputable def pflip (a b : Fin n) (ω : Perm (Fin n) × Perm (Fin n)) :
    Perm (Fin n) × Perm (Fin n) :=
  ((cflip a ω.1 (ω.2 * swap a b)).1, (cflip a ω.1 (ω.2 * swap a b)).2 * swap a b)

theorem pflip_pflip (a b : Fin n) (ω : Perm (Fin n) × Perm (Fin n)) :
    pflip a b (pflip a b ω) = ω := by
  simp only [pflip, mul_assoc, swap_mul_self, mul_one, cflip_cflip]

theorem pflip_spec {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (hB : EvB a b x y σ τ) (hT : TypeII a b σ τ) :
    EvB a b y x (pflip a b (σ, τ)).1 (pflip a b (σ, τ)).2 ∧
      TypeII a b (pflip a b (σ, τ)).1 (pflip a b (σ, τ)).2 ∧
      IsConfig (switch G a b x y) (pflip a b (σ, τ)).1 (pflip a b (σ, τ)).2 ∧
      rest G σ τ = rest (switch G a b x y) (pflip a b (σ, τ)).1 (pflip a b (σ, τ)).2 := by
  classical
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := hs
  obtain ⟨hB1, hB2⟩ := hB
  set ζ' : Perm (Fin n) := (τ * swap a b)⁻¹ * σ with hζ'
  have hζ : ζ' = swap a b * zeta σ τ := by
    rw [hζ', zeta, mul_inv_rev, swap_inv, mul_assoc]
  have hCb : ¬ ζ'.SameCycle a b := by
    rw [hζ]; exact not_sameCycle_swap_mul hab hT
  set σ' := (pflip a b (σ, τ)).1 with hσ'def
  set τ' := (pflip a b (σ, τ)).2 with hτ'def
  have hσ' : ∀ c, σ' c = if ζ'.SameCycle a c then τ (swap a b c) else σ c := fun c ↦ by
    rw [hσ'def, pflip, cflip_fst_apply]; rfl
  have hτ' : ∀ c, τ' c = if ζ'.SameCycle a (swap a b c) then σ (swap a b c) else τ c := fun c ↦ by
    rw [hτ'def, pflip]
    simp only [Perm.mul_apply]
    rw [cflip_snd_apply, Perm.mul_apply, swap_apply_self]
  have ha1 : σ' a = y := by
    rw [hσ', if_pos Perm.SameCycle.rfl, swap_apply_left, hB2]
  have ha2 : τ' a = τ a := by
    rw [hτ', swap_apply_left, if_neg hCb]
  have hb1 : σ' b = σ b := by
    rw [hσ', if_neg hCb]
  have hb2 : τ' b = x := by
    rw [hτ', swap_apply_right, if_pos Perm.SameCycle.rfl, hB1]
  have hoth : ∀ c, c ≠ a → c ≠ b → (σ' c = τ c ∧ τ' c = σ c) ∨ (σ' c = σ c ∧ τ' c = τ c) := by
    intro c hc hc'
    rw [hσ', hτ', swap_apply_of_ne_of_ne hc hc']
    by_cases hC : ζ'.SameCycle a c
    · rw [if_pos hC, if_pos hC]; exact Or.inl ⟨rfl, rfl⟩
    · rw [if_neg hC, if_neg hC]; exact Or.inr ⟨rfl, rfl⟩
  have hτa : τ a ≠ x := fun e ↦ hcf.ne a (hB1.trans e.symm)
  have hσb : σ b ≠ y := fun e ↦ hcf.ne b (e.trans hB2.symm)
  have hτa' : τ a ≠ y := fun e ↦ h3 (e ▸ hcf.snd a)
  have hσb' : σ b ≠ x := fun e ↦ h4 (e ▸ hcf.fst b)
  refine ⟨⟨ha1, hb2⟩, ?_, ⟨fun c ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩, ?_⟩
  · have e : zeta σ' τ'
        = swap a b * ((cflip a σ (τ * swap a b)).2⁻¹ * (cflip a σ (τ * swap a b)).1) := by
      rw [zeta, hσ'def, hτ'def, pflip, mul_inv_rev, swap_inv, mul_assoc]
    rw [TypeII, e, sameCycle_swap_mul_iff hab, sameCycle_cflip]
    exact hCb
  · rw [mem_switch]
    by_cases hc : c = a
    · subst hc; rw [ha1]; exact Or.inr (Or.inl rfl)
    by_cases hc' : c = b
    · subst hc'; rw [hb1]
      exact Or.inl ⟨hcf.fst c, fun e ↦ hc (Prod.mk.inj e).1, fun e ↦ hσb (Prod.mk.inj e).2⟩
    have hne : ∀ s, (c, s) ≠ (a, x) ∧ (c, s) ≠ (b, y) :=
      fun s ↦ ⟨fun e ↦ hc (Prod.mk.inj e).1, fun e ↦ hc' (Prod.mk.inj e).1⟩
    rcases hoth c hc hc' with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact Or.inl ⟨hcf.snd c, hne _⟩
    · rw [e]; exact Or.inl ⟨hcf.fst c, hne _⟩
  · rw [mem_switch]
    by_cases hc : c = a
    · subst hc; rw [ha2]
      exact Or.inl ⟨hcf.snd c, fun e ↦ hτa (Prod.mk.inj e).2, fun e ↦ hab (Prod.mk.inj e).1⟩
    by_cases hc' : c = b
    · subst hc'; rw [hb2]; exact Or.inr (Or.inr rfl)
    have hne : ∀ s, (c, s) ≠ (a, x) ∧ (c, s) ≠ (b, y) :=
      fun s ↦ ⟨fun e ↦ hc (Prod.mk.inj e).1, fun e ↦ hc' (Prod.mk.inj e).1⟩
    rcases hoth c hc hc' with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e]; exact Or.inl ⟨hcf.fst c, hne _⟩
    · rw [e]; exact Or.inl ⟨hcf.snd c, hne _⟩
  · by_cases hc : c = a
    · subst hc; rw [ha1, ha2]; exact hτa'.symm
    by_cases hc' : c = b
    · subst hc'; rw [hb1, hb2]; exact hσb'
    rcases hoth c hc hc' with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, e']; exact (hcf.ne c).symm
    · rw [e, e']; exact hcf.ne c
  · ext ⟨c, s⟩
    rw [mem_rest, mem_rest, mem_switch]
    simp only [Prod.mk.injEq, ne_eq, not_and]
    by_cases hc : c = a
    · subst hc
      rw [ha1, ha2, hB1]
      constructor
      · rintro ⟨hG, hs1, hs2⟩
        exact ⟨Or.inl ⟨hG, fun _ e ↦ hs1 e.symm, fun e ↦ absurd e hab⟩,
          fun e ↦ h3 (e ▸ hG), hs2⟩
      · rintro ⟨⟨hG, hs1, -⟩ | ⟨-, e⟩ | ⟨e, -⟩, hs3, hs2⟩
        · exact ⟨hG, fun e ↦ hs1 rfl e.symm, hs2⟩
        · exact absurd e.symm hs3
        · exact absurd e hab
    by_cases hc' : c = b
    · subst hc'
      rw [hb1, hb2, hB2]
      constructor
      · rintro ⟨hG, hs1, hs2⟩
        exact ⟨Or.inl ⟨hG, fun e ↦ absurd e hc, fun _ e ↦ hs2 e.symm⟩, hs1,
          fun e ↦ h4 (e ▸ hG)⟩
      · rintro ⟨⟨hG, -, hs1⟩ | ⟨e, -⟩ | ⟨-, e⟩, hs2, hs3⟩
        · exact ⟨hG, hs2, fun e ↦ hs1 rfl e.symm⟩
        · exact absurd e hc
        · exact absurd e.symm hs3
    have hsw : ((c, s) ∈ G ∧ (c = a → ¬s = x) ∧ (c = b → ¬s = y) ∨ c = a ∧ s = y ∨ c = b ∧ s = x)
        ↔ (c, s) ∈ G := by
      constructor
      · rintro (⟨hG, -, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
        · exact hG
        · exact absurd e hc
        · exact absurd e hc'
      · intro hG
        exact Or.inl ⟨hG, fun e ↦ absurd e hc, fun e ↦ absurd e hc'⟩
    rw [hsw]
    rcases hoth c hc hc' with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, e']; tauto
    · rw [e, e']

theorem wMass_le_wMass_switch {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    wMass k G a b x y ≤ wMass k (switch G a b x y) a b y x := by
  refine mass_le_mass (pflip a b) (pflip a b) (fun σ τ _ _ ↦ pflip_pflip a b (σ, τ)) ?_
  rintro σ τ ⟨hB, hT⟩ hcf
  obtain ⟨e1, e2, e3, e4⟩ := pflip_spec hs hcf hB hT
  exact ⟨⟨e1, e2⟩, e3, e4⟩

/-- Step (4) of Lemma 3.2: `w' = w`. -/
theorem wMass_switch {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    wMass k (switch G a b x y) a b y x = wMass k G a b x y := by
  refine le_antisymm ?_ (wMass_le_wMass_switch hs)
  have := wMass_le_wMass_switch (k := k) hs.reverse
  rwa [hs.switch_switch] at this

-- ### Lemma 3.2 and Corollary 3.3

/-- **Lemma 3.2** (three masses). For a switchable pair `(a, x)`, `(b, y)` of `G`, with `h = k + 2`,
`G' = switch G a b x y` and `u, v, w` the three masses of `(G; a, b, x, y)`:
`f(G) = h (u + v) + h (h - 1) (u + w)` and `f(G') = h (u + v) + h (h - 1) (v + w)`.
(`wt(ℬ ∩ I) = u` is `mass_evB_typeI`; `(u', v', w') = (v, u, w)` is `uMass_switch`, `vMass_switch`,
`wMass_switch`.) -/
theorem lemma_three {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    decompCount (k + 2) G = (k + 2) * (uMass k G a b x y + vMass k G a b x y)
        + (k + 2) * (k + 1) * (uMass k G a b x y + wMass k G a b x y) ∧
      decompCount (k + 2) (switch G a b x y) = (k + 2) * (uMass k G a b x y + vMass k G a b x y)
        + (k + 2) * (k + 1) * (vMass k G a b x y + wMass k G a b x y) := by
  constructor
  · rw [decompCount_eq_mass hs.2.2.1 hs.2.2.2.1, mass_evA, mass_evB]
  · rw [decompCount_eq_mass hs.reverse.2.2.1 hs.reverse.2.2.2.1, mass_evA, mass_evB,
      uMass_switch hs, vMass_switch hs, wMass_switch hs, add_comm (vMass k G a b x y)]

/-- **Corollary 3.3 (i)**, division-free: `f(G') - f(G) = h (h - 1) (v - u)`, and
`f(G') ≤ f(G) + (h - 1) · h (u + v)`, which is `r ≤ 1 + ς` for `r = f(G') / f(G)` and
`ς = (h - 1) p₌`, `p₌ = h (u + v) / f(G)`. -/
theorem cor_three_i {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    (decompCount (k + 2) (switch G a b x y) : ℝ) - decompCount (k + 2) G
        = (k + 2) * (k + 1) * ((vMass k G a b x y : ℝ) - uMass k G a b x y) ∧
      decompCount (k + 2) (switch G a b x y) ≤ decompCount (k + 2) G
        + (k + 1) * ((k + 2) * (uMass k G a b x y + vMass k G a b x y)) := by
  obtain ⟨e1, e2⟩ := lemma_three (k := k) hs
  constructor
  · rw [e1, e2]; push_cast; ring
  · have h := Nat.mul_le_mul_left ((k + 2) * (k + 1))
      (show vMass k G a b x y + wMass k G a b x y
        ≤ (uMass k G a b x y + wMass k G a b x y) + (uMass k G a b x y + vMass k G a b x y) by
          omega)
    rw [e1, e2]
    linarith

/-- **Corollary 3.3 (ii)**, division-free: `h (h - 1) u + h (u + v) ≤ f(G)` (that is
`γ ≤ 1 - p₌` for `γ = h (h - 1) u / f(G)`) and `h (h - 1) (u + w) ≤ f(G)` (that is
`γ ≤ u / (u + w)`). -/
theorem cor_three_ii {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) :
    (k + 2) * (k + 1) * uMass k G a b x y + (k + 2) * (uMass k G a b x y + vMass k G a b x y)
        ≤ decompCount (k + 2) G ∧
      (k + 2) * (k + 1) * (uMass k G a b x y + wMass k G a b x y) ≤ decompCount (k + 2) G := by
  obtain ⟨e1, -⟩ := lemma_three (k := k) hs
  constructor
  · have h := Nat.mul_le_mul_left ((k + 2) * (k + 1))
      (show uMass k G a b x y ≤ uMass k G a b x y + wMass k G a b x y by omega)
    rw [e1]
    linarith
  · rw [e1]; exact Nat.le_add_left _ _

/-- **Corollary 3.3 (iii)**, division-free: if `v ≤ u` then `f(G') ≤ f(G)` and
`(h - 1) (v + w) f(G) ≤ (h + 1) (u + w) f(G')`, that is
`r ≥ (h - 1) / (h + 1) · (v + w) / (u + w)`. -/
theorem cor_three_iii {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    (hvu : vMass k G a b x y ≤ uMass k G a b x y) :
    decompCount (k + 2) (switch G a b x y) ≤ decompCount (k + 2) G ∧
      (k + 1) * (vMass k G a b x y + wMass k G a b x y) * decompCount (k + 2) G
        ≤ (k + 3) * (uMass k G a b x y + wMass k G a b x y)
          * decompCount (k + 2) (switch G a b x y) := by
  obtain ⟨e1, e2⟩ := lemma_three (k := k) hs
  generalize uMass k G a b x y = u at *
  generalize vMass k G a b x y = v at *
  generalize wMass k G a b x y = w at *
  constructor
  · rw [e1, e2]
    have := Nat.mul_le_mul_left ((k + 2) * (k + 1)) hvu
    nlinarith
  · have h1 : (k + 1) * (v + w) ≤ u + (k + 2) * v + (k + 1) * w := by nlinarith
    have h2 : (k + 2) * u + v + (k + 1) * w ≤ (k + 3) * (u + w) := by nlinarith
    have h3 := Nat.mul_le_mul h1 h2
    calc (k + 1) * (v + w) * decompCount (k + 2) G
        = (k + 2) * ((k + 1) * (v + w) * ((k + 2) * u + v + (k + 1) * w)) := by rw [e1]; ring
      _ ≤ (k + 2) * ((u + (k + 2) * v + (k + 1) * w) * ((k + 3) * (u + w))) :=
          Nat.mul_le_mul_left _ h3
      _ = (k + 3) * (u + w) * decompCount (k + 2) (switch G a b x y) := by rw [e2]; ring

end Erdos725Proof
