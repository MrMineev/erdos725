import Erdos725Proof.TwoRowMasses

/-!
# Exchangeability of the rows and the first bound (Lemma 3.4 – Theorem 3.7)

Notation as in `TwoRowMasses.lean`: degree `h = k + 2`, switchable pair `(a, x)`, `(b, y)` of `G`,
masses `u, v, w`, and `h̄ = n - h`.

* `row_exchange`, `row_exchange_le`: **Lemma 3.4**.
* `Blocked`, `swap0_spec`, `mass_blocked_le`: **Lemma 3.5**.
* `cor_alpha_mul`, `cor_alpha`: **Corollary 3.6**.
* `first_bound`, `switchBound_first`: **Theorem 3.7**.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

open scoped Classical in
private theorem row_exchange_aux (G : Graph n) (P : Perm (Fin n) → Prop) (c z : Fin n)
    (j : Fin (k + 1)) :
    (((decomps (k + 2) G).filter fun R ↦ P (R 0)).filter fun R ↦ R j.succ c = z).card
      = mass k G (fun σ τ ↦ P σ ∧ τ c = z) := by
  rw [mass, filter_filter]
  refine (card_filter_iff fun R _ ↦ ?_).trans ((card_filter_comp (Equiv.swap 1 j.succ)
    (fun R : PRect (k + 2) n ↦ P (R 0) ∧ R 1 c = z)).trans (card_filter_iff fun R _ ↦ Iff.rfl))
  have h0 : Equiv.swap (1 : Fin (k + 2)) j.succ 0 = 0 :=
    swap_apply_of_ne_of_ne (by simp) (Fin.succ_ne_zero j).symm
  simp [h0]

/-- **Lemma 3.4** (exchangeability of the rows). Let `P` be a property of the first row `M₁` and
`(c, z)` a cell of `G` which lies in no first row with the property `P`. Then
`(h - 1) · wt(P(M₁), (c, z) ∈ M₂) = wt(P(M₁))`: conditionally on `M₁`, the cell lies in `M₂` with
probability `1 / (h - 1)`. (The paper's statement is the case `P = (· = M₁)`.) -/
theorem row_exchange {G : Graph n} {P : Perm (Fin n) → Prop} {c z : Fin n} (hcz : (c, z) ∈ G)
    (hP : ∀ σ, P σ → σ c ≠ z) :
    (k + 1) * mass k G (fun σ τ ↦ P σ ∧ τ c = z) = mass k G (fun σ _ ↦ P σ) := by
  classical
  have h1 := card_eq_sum_row (s := (decomps (k + 2) G).filter fun R ↦ P (R 0))
    (filter_subset _ _) hcz
  rw [Fin.sum_univ_succ, sum_congr rfl (fun j _ ↦ row_exchange_aux G P c z j), sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h0 : (((decomps (k + 2) G).filter fun R ↦ P (R 0)).filter fun R ↦ R 0 c = z).card = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun R hR h ↦ hP _ (mem_filter.mp hR).2 h)
  rw [h0, zero_add] at h1
  rw [← h1]
  exact card_filter_iff fun _ _ ↦ Iff.rfl

/-- **Lemma 3.4**, inequality without hypotheses on the cell:
`(h - 1) · wt(P(M₁), (c, z) ∈ M₂) ≤ wt(P(M₁))`. -/
theorem row_exchange_le (G : Graph n) (P : Perm (Fin n) → Prop) (c z : Fin n) :
    (k + 1) * mass k G (fun σ τ ↦ P σ ∧ τ c = z) ≤ mass k G (fun σ _ ↦ P σ) := by
  classical
  have h1 := sum_row_card_le (s := (decomps (k + 2) G).filter fun R ↦ P (R 0))
    (filter_subset _ _) c z
  rw [Fin.sum_univ_succ, sum_congr rfl (fun j _ ↦ row_exchange_aux G P c z j), sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at h1
  refine (Nat.le_add_left _ _).trans (h1.trans_eq ?_)
  exact card_filter_iff fun _ _ ↦ Iff.rfl

private theorem card_filter_fiber {γ β : Type*} [DecidableEq β] (s : Finset γ) (A : γ → Prop)
    [DecidablePred A] (g : γ → β) (T : Finset β) :
    (s.filter fun r ↦ A r ∧ g r ∈ T).card = ∑ z ∈ T, (s.filter fun r ↦ A r ∧ g r = z).card := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := T) (fun r hr ↦ (mem_filter.mp hr).2.2)]
  refine sum_congr rfl fun z hz ↦ ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun r _ ↦ ?_)
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hz⟩, h2⟩

/-- Splitting a mass according to the entry of the second row in the column `c`. -/
theorem mass_snd_mem (G : Graph n) (P : Perm (Fin n) → Prop) (c : Fin n) (T : Finset (Fin n)) :
    mass k G (fun σ τ ↦ P σ ∧ τ c ∈ T) = ∑ z ∈ T, mass k G (fun σ τ ↦ P σ ∧ τ c = z) := by
  classical
  unfold mass
  exact (card_filter_iff fun R _ ↦ Iff.rfl).trans
    ((card_filter_fiber (decomps (k + 2) G) (fun R ↦ P (R 0)) (fun R ↦ R 1 c) T).trans
      (sum_congr rfl fun z _ ↦ card_filter_iff fun R _ ↦ Iff.rfl))

open scoped Classical in
/-- In an `h`-regular graph a column has `n - h` non-neighbours. -/
theorem card_nonNbr_col {h : ℕ} {G : Graph n} (hG : IsRegular h G) (a : Fin n) :
    (univ.filter fun s : Fin n ↦ (a, s) ∉ G).card = n - h := by
  have h1 : (univ.filter fun s : Fin n ↦ (a, s) ∈ G).card = h := by
    rw [← hG.1 a]
    have : colCells G a = (univ.filter fun s : Fin n ↦ (a, s) ∈ G).image fun s ↦ (a, s) := by
      ext ⟨c, s⟩
      simp only [colCells, mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hG, rfl⟩; exact ⟨s, hG, rfl, rfl⟩
      · rintro ⟨s', hG, rfl, rfl⟩; exact ⟨hG, rfl⟩
    rw [this, card_image_of_injective _ (Prod.mk_right_injective a)]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun s : Fin n ↦ (a, s) ∈ G)
  rw [h1, card_univ, Fintype.card_fin] at h2
  omega

/-- A graph with a switchable pair is not complete: its degree is less than `n`. -/
theorem Switchable.lt_of_isRegular {h : ℕ} {G : Graph n} {a b x y : Fin n}
    (hs : Switchable G a b x y) (hG : IsRegular h G) : h < n := by
  have hsub : colCells G a ⊆ (colCells univ a).erase (a, y) := fun p hp ↦ by
    have hp' := mem_filter.mp hp
    exact mem_erase.mpr ⟨fun e ↦ hs.2.2.2.2.1 (e ▸ hp'.1), mem_filter.mpr ⟨mem_univ _, hp'.2⟩⟩
  have := card_le_card hsub
  rw [hG.1, card_erase_of_mem (show (a, y) ∈ colCells (univ : Graph n) a from
    mem_filter.mpr ⟨mem_univ _, rfl⟩), card_colCells_univ] at this
  have := Fin.pos a
  omega

/-- A configuration in `𝒜` is *blocked* if `(a, M₂(b)) ∉ G` or `(b, M₂(a)) ∉ G`. -/
def Blocked (G : Graph n) (a b : Fin n) (_σ τ : Perm (Fin n)) : Prop :=
  (a, τ b) ∉ G ∨ (b, τ a) ∉ G

/-- **Lemma 3.5 (i)**. On the unblocked part of `𝒜`, the map `swap₀` (exchange the entries of
`M₂` in the columns `a`, `b`) stays in the unblocked part of `𝒜`, changes the type, is an involution
(`τ ∘ (a b) ∘ (a b) = τ`), and satisfies the hypotheses of Fact 3.1, so that the weights of `ω` and
`swap₀ ω` are within a factor `Λ'` for every `Λ'` with `SwitchBound n k Λ'`. -/
theorem swap0_spec {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (hA : EvA a b x y σ τ)
    (hnb : ¬ Blocked G a b σ τ) :
    EvA a b x y σ (τ * swap a b) ∧ ¬ Blocked G a b σ (τ * swap a b) ∧
      (TypeII a b σ (τ * swap a b) ↔ ¬ TypeII a b σ τ) ∧
      IsConfig G σ (τ * swap a b) ∧
      τ * swap a b * swap a b = τ ∧
      ∀ Λ' : ℝ, SwitchBound n k Λ' →
        (wt k G σ τ : ℝ) ≤ Λ' * wt k G σ (τ * swap a b) ∧
        (wt k G σ (τ * swap a b) : ℝ) ≤ Λ' * wt k G σ τ := by
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := hs
  rw [Blocked, not_or, not_not, not_not] at hnb
  have h5 : σ a ≠ τ b := fun e ↦ h4 (by rw [← hA.1, e]; exact hcf.snd b)
  have h6 : σ b ≠ τ a := fun e ↦ h3 (by rw [← hA.2, e]; exact hcf.snd a)
  obtain ⟨e1, -, -, e4⟩ := fact_one_snd (k := k) hcf hab hnb.1 hnb.2 h5 h6
  refine ⟨hA, ?_, ?_, e1, ?_, e4⟩
  · rw [Blocked, not_or, not_not, not_not, Perm.mul_apply, Perm.mul_apply, swap_apply_left,
      swap_apply_right]
    exact ⟨hcf.snd a, hcf.snd b⟩
  · unfold TypeII zeta
    rw [mul_inv_rev, swap_inv, mul_assoc, sameCycle_swap_mul_iff hab]
  · rw [mul_assoc, swap_mul_self, mul_one]

/-- **Lemma 3.5 (ii)**: `wt(𝒜 ∩ blocked) ≤ ψ (u + v)` with `ψ = 2 h̄ / (h - 1)`, in the form
`(h - 1) · wt(𝒜 ∩ blocked) ≤ 2 (n - h) (u + v)`. -/
theorem mass_blocked_le (k : ℕ) (G : Graph n) (a b x y : Fin n) :
    (k + 1) * mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ Blocked G a b σ τ)
      ≤ 2 * (n - (k + 2)) * (uMass k G a b x y + vMass k G a b x y) := by
  classical
  rw [← mass_evA]
  by_cases hG : IsRegular (k + 2) G
  swap
  · have := mass_le_decompCount k G (fun σ τ ↦ EvA a b x y σ τ ∧ Blocked G a b σ τ)
    rw [decompCount_eq_zero hG] at this
    rw [Nat.le_zero.mp this]
    simp
  have key : ∀ c d : Fin n,
      (k + 1) * mass k G (fun σ τ ↦ (σ a = x ∧ σ b = y) ∧ τ d ∈ univ.filter fun s ↦ (c, s) ∉ G)
        ≤ (n - (k + 2)) * mass k G (EvA a b x y) := by
    intro c d
    rw [mass_snd_mem, mul_sum, ← card_nonNbr_col hG c, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun z _ ↦ row_exchange_le G (fun σ ↦ σ a = x ∧ σ b = y) d z
  have hle : mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ Blocked G a b σ τ)
      ≤ mass k G (fun σ τ ↦ (σ a = x ∧ σ b = y) ∧ τ b ∈ univ.filter fun s ↦ (a, s) ∉ G)
        + mass k G (fun σ τ ↦ (σ a = x ∧ σ b = y) ∧ τ a ∈ univ.filter fun s ↦ (b, s) ∉ G) := by
    refine le_trans (mass_mono fun σ τ _ h ↦ ?_) (mass_or_le k G _ _)
    rcases h.2 with h' | h'
    · exact Or.inl ⟨h.1, mem_filter.mpr ⟨mem_univ _, h'⟩⟩
    · exact Or.inr ⟨h.1, mem_filter.mpr ⟨mem_univ _, h'⟩⟩
  have h1 := key a b
  have h2 := key b a
  have h3 := Nat.mul_le_mul_left (k + 1) hle
  rw [mul_add] at h3
  linarith

/-- **Corollary 3.6**, multiplied by `h - 1`:
`(h - 1) v ≤ (h - 1) Λ' u + 2 h̄ (u + v)` and `(h - 1) u ≤ (h - 1) Λ' v + 2 h̄ (u + v)`, for every
`Λ'` with `SwitchBound n k Λ'` (that is, `Λ' ≥ Λ_{h-2}`). -/
theorem cor_alpha_mul {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') :
    ((k : ℝ) + 1) * vMass k G a b x y ≤ ((k : ℝ) + 1) * Λ' * uMass k G a b x y
        + 2 * ((n : ℝ) - (k + 2)) * ((uMass k G a b x y : ℝ) + vMass k G a b x y) ∧
      ((k : ℝ) + 1) * uMass k G a b x y ≤ ((k : ℝ) + 1) * Λ' * vMass k G a b x y
        + 2 * ((n : ℝ) - (k + 2)) * ((uMass k G a b x y : ℝ) + vMass k G a b x y) := by
  by_cases hG : IsRegular (k + 2) G
  swap
  · have hu := mass_le_decompCount k G (fun σ τ ↦ EvA a b x y σ τ ∧ ¬ TypeII a b σ τ)
    have hv := mass_le_decompCount k G (fun σ τ ↦ EvA a b x y σ τ ∧ TypeII a b σ τ)
    rw [decompCount_eq_zero hG] at hu hv
    rw [uMass, vMass, Nat.le_zero.mp hu, Nat.le_zero.mp hv]
    simp
  have hlt := hs.lt_of_isRegular hG
  have hbl := mass_blocked_le k G a b x y
  have hbl' : ((k : ℝ) + 1) * mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ Blocked G a b σ τ)
      ≤ 2 * ((n : ℝ) - (k + 2)) * ((uMass k G a b x y : ℝ) + vMass k G a b x y) := by
    have : ((n - (k + 2) : ℕ) : ℝ) = (n : ℝ) - (k + 2) := by
      rw [Nat.cast_sub hlt.le]; push_cast; ring
    rw [← this]
    exact_mod_cast hbl
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  -- the unblocked part of each type is mapped into the other type by `swap₀`
  have hun : ∀ (T T' : Perm (Fin n) → Perm (Fin n) → Prop),
      (∀ σ τ, EvA a b x y σ τ → IsConfig G σ τ → ¬ Blocked G a b σ τ → T σ τ →
        T' σ (τ * swap a b)) →
      (mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ T σ τ) : ℝ)
        ≤ Λ' * mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ T' σ τ)
          + mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ Blocked G a b σ τ) := by
    intro T T' hT
    have e := mass_add_mass_not k G (fun σ τ ↦ EvA a b x y σ τ ∧ T σ τ) (Blocked G a b)
    have h1 : mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ T σ τ) ∧ Blocked G a b σ τ)
        ≤ mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ Blocked G a b σ τ) :=
      mass_mono fun σ τ _ h ↦ ⟨h.1.1, h.2⟩
    have h2 : (mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ T σ τ) ∧ ¬ Blocked G a b σ τ) : ℝ)
        ≤ Λ' * mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ T' σ τ) := by
      refine mass_le_mul_mass hΛ.nonneg (fun ω ↦ (ω.1, ω.2 * swap a b))
        (fun ω ↦ (ω.1, ω.2 * swap a b)) ?_ ?_
      · intro σ τ _ _
        simp [mul_assoc]
      · rintro σ τ ⟨⟨hA, hTT⟩, hnb⟩ hcf
        obtain ⟨e1, -, -, -, -, e6⟩ := swap0_spec (k := k) hs hcf hA hnb
        exact ⟨⟨e1, hT σ τ hA hcf hnb hTT⟩, (e6 Λ' hΛ).1⟩
    have h1' : (mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ T σ τ) ∧ Blocked G a b σ τ) : ℝ)
        ≤ mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ Blocked G a b σ τ) := by exact_mod_cast h1
    have e' : (mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ T σ τ) : ℝ)
        = mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ T σ τ) ∧ Blocked G a b σ τ)
          + mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ T σ τ) ∧ ¬ Blocked G a b σ τ) := by
      exact_mod_cast e.symm
    linarith
  have hv := hun (TypeII a b) (fun σ τ ↦ ¬ TypeII a b σ τ) (fun σ τ hA hcf hnb hT ↦ by
    obtain ⟨-, -, e3, -⟩ := swap0_spec (k := k) hs hcf hA hnb
    exact fun h ↦ e3.mp h hT)
  have hu := hun (fun σ τ ↦ ¬ TypeII a b σ τ) (TypeII a b) (fun σ τ hA hcf hnb hT ↦ by
    obtain ⟨-, -, e3, -⟩ := swap0_spec (k := k) hs hcf hA hnb
    exact e3.mpr hT)
  have hv' := mul_le_mul_of_nonneg_left hv hk
  have hu' := mul_le_mul_of_nonneg_left hu hk
  rw [uMass, vMass] at hbl' ⊢
  constructor <;> linarith

/-- **Corollary 3.6**: `v ≤ Λ' u + ψ (u + v)` and `u ≤ Λ' v + ψ (u + v)` with
`ψ = 2 h̄ / (h - 1) = 2 (n - h) / (h - 1)`, for every `Λ'` with `SwitchBound n k Λ'`. -/
theorem cor_alpha {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') :
    (vMass k G a b x y : ℝ) ≤ Λ' * uMass k G a b x y
        + 2 * ((n : ℝ) - (k + 2)) / ((k : ℝ) + 1)
          * ((uMass k G a b x y : ℝ) + vMass k G a b x y) ∧
      (uMass k G a b x y : ℝ) ≤ Λ' * vMass k G a b x y
        + 2 * ((n : ℝ) - (k + 2)) / ((k : ℝ) + 1)
          * ((uMass k G a b x y : ℝ) + vMass k G a b x y) := by
  obtain ⟨h1, h2⟩ := cor_alpha_mul hs hΛ
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  constructor
  · refine le_of_mul_le_mul_left ?_ hk
    calc _ ≤ _ := h1
      _ = _ := by field_simp
  · refine le_of_mul_le_mul_left ?_ hk
    calc _ ≤ _ := h2
      _ = _ := by field_simp

/-- The bound `T_h = 2 (n - h) + 3 √n` of Theorem 3.7. -/
noncomputable def firstBound (n h : ℕ) : ℝ := 2 * ((n : ℝ) - h) + 3 * Real.sqrt n

private theorem first_bound_algebra {hR N s u v F Λ' : ℝ} (hs : s ^ 2 = N) (hs0 : 0 ≤ s)
    (hhN : hR + 1 ≤ N) (hbase : 2 * N + 1 < 3 * hR) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hΛ : Λ' = 1 + (2 * (N - (hR - 2)) + 3 * s))
    (hc : (hR - 1) * v ≤ (hR - 1) * Λ' * u + 2 * (N - hR) * (u + v))
    (hF : hR * (hR - 1) * u + hR * (u + v) ≤ F) :
    (hR - 1) * (hR * (u + v)) ≤ (2 * (N - hR) + 3 * s) * F := by
  subst hΛ
  have hR3 : 3 < hR := by linarith
  have hD : 0 < hR - 1 - 2 * (N - hR) + (2 * (N - hR) + 3 * s + 6) := by linarith
  have hR0 : 0 ≤ hR := by linarith
  have hR1 : 0 ≤ hR - 1 := by linarith
  have hF0 : 0 ≤ F := by
    have a1 := mul_nonneg (mul_nonneg hR0 hR1) hu
    have a2 := mul_nonneg hR0 (add_nonneg hu hv)
    linarith
  have h1 : (hR - 1 - 2 * (N - hR)) * (u + v) ≤ (hR - 1) * (2 * (N - hR) + 3 * s + 6) * u := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hR0 hR1)
  have h3 : (hR - 1) * (2 * (N - hR) + 3 * s + 6) * (hR * (hR - 1) * u)
      ≤ (hR - 1) * (2 * (N - hR) + 3 * s + 6) * (F - hR * (u + v)) :=
    mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (by linarith) (by linarith))
  have h4 : (2 * (N - hR) + 3 * s + 6) * (hR - 1)
      ≤ (2 * (N - hR) + 3 * s) * (hR - 1 - 2 * (N - hR) + (2 * (N - hR) + 3 * s + 6)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ N - hR) hs0]
  have h5 := mul_le_mul_of_nonneg_right h4 hF0
  refine le_of_mul_le_mul_right ?_ hD
  linarith

/-- **Theorem 3.7** (first bound), first part: for every graph `G` on `n + n`, every degree
`h = k + 2 ≥ 2` and every switchable pair, `(h - 1) · h (u + v) ≤ (2 (n - h) + 3 √n) f(G)`, that is
`ς ≤ 2 h̄ + 3 √n` for `ς = (h - 1) p₌`, `p₌ = h (u + v) / f(G)`. (The paper states this for
`(2 n + 1) / 3 < h ≤ n`; for smaller `h` it is the trivial bound `ς ≤ h - 1`.) -/
theorem first_bound (n : ℕ) : ∀ (k : ℕ) (G : Graph n) (a b x y : Fin n), Switchable G a b x y →
    ((k : ℝ) + 1) * (((k : ℝ) + 2) * ((uMass k G a b x y : ℝ) + vMass k G a b x y))
      ≤ firstBound n (k + 2) * decompCount (k + 2) G := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro G a b x y hs
  have hii := (cor_three_ii (k := k) hs).1
  have hF : ((k : ℝ) + 2) * ((k : ℝ) + 1) * uMass k G a b x y
      + ((k : ℝ) + 2) * ((uMass k G a b x y : ℝ) + vMass k G a b x y)
        ≤ decompCount (k + 2) G := by exact_mod_cast hii
  have hu : (0 : ℝ) ≤ uMass k G a b x y := Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤ vMass k G a b x y := Nat.cast_nonneg _
  have hF0 : (0 : ℝ) ≤ decompCount (k + 2) G := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h1 : ((k : ℝ) + 2) * ((uMass k G a b x y : ℝ) + vMass k G a b x y)
      ≤ decompCount (k + 2) G := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + 2)
      (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)) hu
    linarith
  by_cases hbase : 3 * (k + 2) ≤ 2 * n + 1
  · have hT : (k : ℝ) + 1 ≤ firstBound n (k + 2) := by
      have : (3 * ((k : ℝ) + 2)) ≤ 2 * n + 1 := by exact_mod_cast hbase
      unfold firstBound
      push_cast
      linarith
    calc ((k : ℝ) + 1) * (((k : ℝ) + 2) * ((uMass k G a b x y : ℝ) + vMass k G a b x y))
        ≤ ((k : ℝ) + 1) * decompCount (k + 2) G :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ firstBound n (k + 2) * decompCount (k + 2) G := mul_le_mul_of_nonneg_right hT hF0
  · rw [not_le] at hbase
    by_cases hG : IsRegular (k + 2) G
    swap
    · rw [decompCount_eq_zero hG] at h1 ⊢
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1)
      simpa using this
    have hlt := hs.lt_of_isRegular hG
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hΛ : SwitchBound n (k' + 2) (1 + firstBound n (k' + 2)) := by
      have hT0 : 0 ≤ firstBound n (k' + 2) := by
        have : ((k' : ℝ) + 2) ≤ n := by exact_mod_cast (by omega : k' + 2 ≤ n)
        unfold firstBound
        push_cast
        linarith
      refine ⟨by linarith, fun G' _ a' b' x' y' hs' ↦ ?_⟩
      have e1 := (cor_three_i (k := k') hs').2
      have e2 := ih k' (by omega) G' a' b' x' y' hs'
      have e1' : (decompCount (k' + 2) (switch G' a' b' x' y') : ℝ) ≤ decompCount (k' + 2) G'
          + ((k' : ℝ) + 1) * (((k' : ℝ) + 2)
            * ((uMass k' G' a' b' x' y' : ℝ) + vMass k' G' a' b' x' y')) := by
        exact_mod_cast e1
      linarith
    obtain ⟨c1, -⟩ := cor_alpha_mul hs hΛ
    have hN : ((k' : ℝ) + 4) + 1 ≤ n := by exact_mod_cast (by omega : k' + 4 + 1 ≤ n)
    have hb : 2 * (n : ℝ) + 1 < 3 * ((k' : ℝ) + 4) := by
      exact_mod_cast (by omega : 2 * n + 1 < 3 * (k' + 4))
    have key := first_bound_algebra (hR := (k' : ℝ) + 4) (N := n) (s := Real.sqrt n)
      (u := uMass (k' + 2) G a b x y) (v := vMass (k' + 2) G a b x y)
      (F := decompCount (k' + 2 + 2) G) (Λ' := 1 + firstBound n (k' + 2))
      (Real.sq_sqrt (Nat.cast_nonneg n)) hsq hN hb hu hv
      (by unfold firstBound; push_cast; ring)
      (by push_cast at c1; linarith)
      (by push_cast at hF; linarith)
    unfold firstBound
    push_cast
    linarith

/-- **Theorem 3.7** (first bound): `Λ_h ≤ 1 + 2 (n - h) + 3 √n` for `2 ≤ h ≤ n`. (The paper states
this for `(2 n + 1) / 3 < h ≤ n`.) -/
theorem switchBound_first {h : ℕ} (h2 : 2 ≤ h) (hn : h ≤ n) :
    SwitchBound n h (1 + 2 * ((n : ℝ) - h) + 3 * Real.sqrt n) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  have hT0 : 0 ≤ 2 * ((n : ℝ) - (k + 2 : ℕ)) + 3 * Real.sqrt n := by
    have : (((k + 2 : ℕ) : ℝ)) ≤ n := by exact_mod_cast hn
    have := Real.sqrt_nonneg (n : ℝ)
    linarith
  refine ⟨by linarith, fun G _ a b x y hs ↦ ?_⟩
  have e1 := (cor_three_i (k := k) hs).2
  have e2 := first_bound n k G a b x y hs
  have e1' : (decompCount (k + 2) (switch G a b x y) : ℝ) ≤ decompCount (k + 2) G
      + ((k : ℝ) + 1) * (((k : ℝ) + 2) * ((uMass k G a b x y : ℝ) + vMass k G a b x y)) := by
    exact_mod_cast e1
  unfold firstBound at e2
  linarith

end Erdos725Proof
