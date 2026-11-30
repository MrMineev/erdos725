import Erdos725Proof.BoundedSwap

/-!
# The odds lemma (Section 4, Lemma 4.2 and Corollary 4.3)

Notation as in `BoundedSwap.lean`: degree `h = k + 2`, `h̄ = n - h`, configuration
`(σ, τ) = (M₁, M₂)` in `ℬ`, `z = σ b`, `c_x = τ⁻¹(x)`, `q = τ⁻¹(z)`.

* `sum_exchange_le`, `mass_exchange_le`: the double counting behind both maps of Lemma 4.2. A
  configuration `ω ∈ P` and an admissible column `d` give the configuration `ω* ∈ Q` obtained by
  exchanging the entries of `M₂` in the columns `c₀(ω)` and `d`; if every `ω` has at least `N`
  admissible columns, `wt(ω) ≤ Λ' wt(ω*)`, the column `d` can be read off from `ω*`, and `c₀(ω)`
  lies in a set of at most `M` columns determined by `ω*`, then `N wt(P) ≤ Λ' M wt(Q)`.
* `admCols`, `le_card_admCols`: the admissible columns; at least `n - 3 h̄ - 5` of them.
* `mass_evX1_le` (first map), `mass_evX23_le` (second map).
* `kappa`, `Kh`: the constants `κ = Λ'(h̄ + 1)/(n - 3h̄ - 5)` and `K_h = (1 + Λ')(1 + κ)²`.
* `lemma_odds`: **Lemma 4.2**, `wt(ℬ) ≤ (1 + κ)² wt(𝒰)`.
* `cor_z`, `cor_z_div`: **Corollary 4.3**, `u + w ≤ K_h w`, i.e. `w/(u + w) ≥ 1/K_h`.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

/-- Abstract double counting: see the module docstring. -/
theorem sum_exchange_le {α ι : Type*} [DecidableEq α] [DecidableEq ι] (S Q : Finset α)
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (A T : α → Finset ι) (Φ : α → ι → α) (c0 key : α → ι)
    (Ψ : α → ι → ι → α) {N Λ : ℝ} {M : ℕ} (hΛ : 0 ≤ Λ)
    (hN : ∀ ω ∈ S, N ≤ (A ω).card)
    (hΦ : ∀ ω ∈ S, ∀ d ∈ A ω, Φ ω d ∈ Q ∧ w ω ≤ Λ * w (Φ ω d) ∧ key (Φ ω d) = d ∧
      c0 ω ∈ T (Φ ω d) ∧ Ψ (Φ ω d) (c0 ω) d = ω)
    (hM : ∀ ω ∈ Q, (T ω).card ≤ M) :
    N * ∑ ω ∈ S, w ω ≤ Λ * M * ∑ ω ∈ Q, w ω := by
  have h1 : N * ∑ ω ∈ S, w ω ≤ ∑ ω ∈ S, ∑ d ∈ A ω, Λ * w (Φ ω d) := by
    rw [mul_sum]
    refine sum_le_sum fun ω hω ↦ ?_
    calc N * w ω ≤ (A ω).card * w ω := mul_le_mul_of_nonneg_right (hN ω hω) (hw ω)
      _ = ∑ _d ∈ A ω, w ω := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun d hd ↦ (hΦ ω hω d hd).2.1
  have h2 : ∑ ω ∈ S, ∑ d ∈ A ω, Λ * w (Φ ω d) = Λ * ∑ p ∈ S.sigma A, w (Φ p.1 p.2) := by
    rw [mul_sum, sum_sigma]
  let g : (Σ _ : α, ι) → (Σ _ : α, ι) := fun p ↦ ⟨Φ p.1 p.2, c0 p.1⟩
  have hinj : Set.InjOn g (S.sigma A) := by
    rintro ⟨ω, d⟩ hp ⟨ω', d'⟩ hp' he
    rw [mem_coe, mem_sigma] at hp hp'
    have he1 : Φ ω d = Φ ω' d' := congrArg Sigma.fst he
    have he2 : c0 ω = c0 ω' := by
      have := congrArg Sigma.snd he
      exact this
    obtain ⟨-, -, k1, -, r1⟩ := hΦ ω hp.1 d hp.2
    obtain ⟨-, -, k2, -, r2⟩ := hΦ ω' hp'.1 d' hp'.2
    have hd : d = d' := by rw [← k1, ← k2, he1]
    have hω : ω = ω' := by rw [← r1, ← r2, he1, he2, hd]
    rw [hd, hω]
  have h3 : ∑ p ∈ S.sigma A, w (Φ p.1 p.2) ≤ M * ∑ ω ∈ Q, w ω := by
    calc ∑ p ∈ S.sigma A, w (Φ p.1 p.2) = ∑ r ∈ (S.sigma A).image g, w r.1 :=
          (sum_image (f := fun r : (Σ _ : α, ι) ↦ w r.1) hinj).symm
      _ ≤ ∑ r ∈ Q.sigma T, w r.1 := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ hw _
          intro r hr
          obtain ⟨⟨ω, d⟩, hp, rfl⟩ := mem_image.mp hr
          rw [mem_sigma] at hp
          obtain ⟨q1, -, -, q4, -⟩ := hΦ ω hp.1 d hp.2
          exact mem_sigma.mpr ⟨q1, q4⟩
      _ = ∑ ω ∈ Q, ∑ _c ∈ T ω, w ω := sum_sigma ..
      _ ≤ ∑ ω ∈ Q, M * w ω := by
          refine sum_le_sum fun ω hω ↦ ?_
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM ω hω) (hw ω)
      _ = M * ∑ ω ∈ Q, w ω := (mul_sum ..).symm
  calc N * ∑ ω ∈ S, w ω ≤ Λ * ∑ p ∈ S.sigma A, w (Φ p.1 p.2) := h1.trans h2.le
    _ ≤ Λ * (M * ∑ ω ∈ Q, w ω) := mul_le_mul_of_nonneg_left h3 hΛ
    _ = Λ * M * ∑ ω ∈ Q, w ω := (mul_assoc ..).symm

open scoped Classical in
/-- `wt(P)` as a real sum over the configurations with the property `P`. -/
theorem mass_cast_eq_sum (k : ℕ) (G : Graph n) (P : Perm (Fin n) → Perm (Fin n) → Prop) :
    (mass k G P : ℝ) = ∑ ω ∈ univ.filter
      (fun ω : Perm (Fin n) × Perm (Fin n) ↦ P ω.1 ω.2 ∧ IsConfig G ω.1 ω.2),
        (wt k G ω.1 ω.2 : ℝ) := by
  rw [mass_congr (Q := fun σ τ ↦ P σ τ ∧ IsConfig G σ τ)
    (fun σ τ hc ↦ ⟨fun h ↦ ⟨h, hc⟩, fun h ↦ h.1⟩), mass_eq_sum]
  push_cast
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext ω
  simp only [mem_filter]

/-- Double counting for exchanges in the second row: see the module docstring. -/
theorem mass_exchange_le {G : Graph n} {P Q : Perm (Fin n) → Perm (Fin n) → Prop}
    (c0 key : Perm (Fin n) → Perm (Fin n) → Fin n)
    (A T : Perm (Fin n) → Perm (Fin n) → Finset (Fin n)) {N Λ' : ℝ} {M : ℕ} (hΛ : 0 ≤ Λ')
    (hN : ∀ σ τ, P σ τ → IsConfig G σ τ → N ≤ (A σ τ).card)
    (hΦ : ∀ σ τ, P σ τ → IsConfig G σ τ → ∀ d ∈ A σ τ,
      Q σ (τ * swap (c0 σ τ) d) ∧
      (wt k G σ τ : ℝ) ≤ Λ' * wt k G σ (τ * swap (c0 σ τ) d) ∧
      key σ (τ * swap (c0 σ τ) d) = d ∧ c0 σ τ ∈ T σ (τ * swap (c0 σ τ) d))
    (hM : ∀ σ τ, (T σ τ).card ≤ M) :
    N * mass k G P ≤ Λ' * M * mass k G Q := by
  classical
  have hQ : (mass k G Q : ℝ) = ∑ ω ∈ univ.filter
      (fun ω : Perm (Fin n) × Perm (Fin n) ↦ Q ω.1 ω.2), (wt k G ω.1 ω.2 : ℝ) := by
    rw [mass_eq_sum]
    push_cast
    rfl
  rw [mass_cast_eq_sum, hQ]
  refine sum_exchange_le _ _ (fun ω ↦ (wt k G ω.1 ω.2 : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (fun ω ↦ A ω.1 ω.2) (fun ω ↦ T ω.1 ω.2) (fun ω d ↦ (ω.1, ω.2 * swap (c0 ω.1 ω.2) d))
    (fun ω ↦ c0 ω.1 ω.2) (fun ω ↦ key ω.1 ω.2) (fun ω c d ↦ (ω.1, ω.2 * swap c d)) hΛ ?_ ?_ ?_
  · intro ω hω
    obtain ⟨h1, h2⟩ := (mem_filter.mp hω).2
    exact hN ω.1 ω.2 h1 h2
  · intro ω hω d hd
    obtain ⟨h1, h2⟩ := (mem_filter.mp hω).2
    obtain ⟨q1, q2, q3, q4⟩ := hΦ ω.1 ω.2 h1 h2 d hd
    refine ⟨mem_filter.mpr ⟨mem_univ _, q1⟩, q2, q3, q4, ?_⟩
    show (ω.1, ω.2 * swap (c0 ω.1 ω.2) d * swap (c0 ω.1 ω.2) d) = ω
    rw [mul_assoc, swap_mul_self, mul_one]
  · intro ω _
    exact hM ω.1 ω.2

open scoped Classical in
/-- In an `h`-regular graph a symbol has `n - h` non-neighbours. -/
theorem card_nonNbr_sym {h : ℕ} {G : Graph n} (hG : IsRegular h G) (s : Fin n) :
    (univ.filter fun c : Fin n ↦ (c, s) ∉ G).card = n - h := by
  have h1 : (univ.filter fun c : Fin n ↦ (c, s) ∈ G).card = h := by
    rw [← hG.2 s]
    have : symCells G s = (univ.filter fun c : Fin n ↦ (c, s) ∈ G).image fun c ↦ (c, s) := by
      ext ⟨c, s'⟩
      simp only [symCells, mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨hG, rfl⟩; exact ⟨c, hG, rfl, rfl⟩
      · rintro ⟨c', hG, rfl, rfl⟩; exact ⟨hG, rfl⟩
    rw [this, card_image_of_injective _ (Prod.mk_left_injective s)]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun c : Fin n ↦ (c, s) ∈ G)
  rw [h1, card_univ, Fintype.card_fin] at h2
  omega

open scoped Classical in
/-- The admissible columns `d` for the exchange of the entries of `M₂ = τ` in the columns `c₀`
and `d` (with `c₀ = c_x` in the first map and `c₀ = q` in the second map of Lemma 4.2):
`d ∉ {a, b, c_x, q}`, `(d, x) ∈ G`, `(d, z) ∈ G`, `(c₀, t) ∈ G` and `t ≠ M₁(c₀)`, where
`t = M₂(d)`. -/
noncomputable def admCols (G : Graph n) (a b x c0 : Fin n) (σ τ : Perm (Fin n)) :
    Finset (Fin n) :=
  univ.filter fun d ↦ d ≠ a ∧ d ≠ b ∧ d ≠ τ.symm x ∧ d ≠ τ.symm (σ b) ∧ (d, x) ∈ G ∧
    (d, σ b) ∈ G ∧ (c0, τ d) ∈ G ∧ τ d ≠ σ c0

theorem mem_admCols {G : Graph n} {a b x c0 d : Fin n} {σ τ : Perm (Fin n)} :
    d ∈ admCols G a b x c0 σ τ ↔ d ≠ a ∧ d ≠ b ∧ d ≠ τ.symm x ∧ d ≠ τ.symm (σ b) ∧ (d, x) ∈ G ∧
      (d, σ b) ∈ G ∧ (c0, τ d) ∈ G ∧ τ d ≠ σ c0 := by
  classical
  simp [admCols]

/-- At least `n - 3 h̄ - 5` columns are admissible. -/
theorem le_card_admCols {G : Graph n} (hG : IsRegular (k + 2) G) (a b x c0 : Fin n)
    (σ τ : Perm (Fin n)) :
    n ≤ (admCols G a b x c0 σ τ).card + (3 * (n - (k + 2)) + 5) := by
  classical
  set F0 : Finset (Fin n) := {a, b, τ.symm x, τ.symm (σ b)} with hF0
  set F1 : Finset (Fin n) := univ.filter fun d ↦ (d, x) ∉ G with hF1
  set F2 : Finset (Fin n) := univ.filter fun d ↦ (d, σ b) ∉ G with hF2
  set F3 : Finset (Fin n) := univ.filter fun d ↦ (c0, τ d) ∉ G with hF3
  have c0' : F0.card ≤ 4 := card_le_four
  have c1 : F1.card = n - (k + 2) := card_nonNbr_sym hG x
  have c2 : F2.card = n - (k + 2) := card_nonNbr_sym hG (σ b)
  have c3 : F3.card ≤ n - (k + 2) := by
    rw [← card_nonNbr_col hG c0]
    refine card_le_card_of_injOn τ ?_ τ.injective.injOn
    intro d hd
    rw [mem_coe, mem_filter] at hd ⊢
    exact ⟨mem_univ _, hd.2⟩
  have hsub : (univ : Finset (Fin n)) ⊆
      admCols G a b x c0 σ τ ∪ (F0 ∪ (F1 ∪ (F2 ∪ (F3 ∪ {τ.symm (σ c0)})))) := by
    intro d _
    by_contra hd
    simp only [mem_union, not_or, hF0, hF1, hF2, hF3, mem_insert, mem_singleton, mem_filter,
      mem_univ, true_and, not_not] at hd
    obtain ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := hd
    refine h1 (mem_admCols.mpr ⟨h2, h3, h4, h5, h6, h7, h8, fun e ↦ h9 ?_⟩)
    rw [← e, Equiv.symm_apply_apply]
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at this
  have u1 := card_union_le (admCols G a b x c0 σ τ) (F0 ∪ (F1 ∪ (F2 ∪ (F3 ∪ {τ.symm (σ c0)}))))
  have u2 := card_union_le F0 (F1 ∪ (F2 ∪ (F3 ∪ {τ.symm (σ c0)})))
  have u3 := card_union_le F1 (F2 ∪ (F3 ∪ {τ.symm (σ c0)}))
  have u4 := card_union_le F2 (F3 ∪ {τ.symm (σ c0)})
  have u5 := card_union_le F3 {τ.symm (σ c0)}
  rw [card_singleton] at u5
  omega

/-- **Lemma 4.2, first map** (exchange the entries of `M₂` in the columns `c_x` and `c''`). For
every property `F` of the column `q`,
`(n - 3h̄ - 5) wt(ℬ ∩ 𝒳₁ ∩ {F q}) ≤ Λ' h̄ wt((ℬ ∖ 𝒳₁) ∩ {F q})`; the paper uses
`{F q} = 𝒳₂₃` and its complement. -/
theorem mass_evX1_le {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ') (F : Fin n → Prop) :
    ((n : ℝ) - 3 * (n - (k + 2) : ℕ) - 5) *
        mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ EvX1 G b x σ τ ∧ F (τ.symm (σ b)))
      ≤ Λ' * (n - (k + 2) : ℕ) *
        mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ ¬ EvX1 G b x σ τ ∧ F (τ.symm (σ b))) := by
  classical
  refine mass_exchange_le (fun _ τ ↦ τ.symm x) (fun _ τ ↦ τ.symm x)
    (fun σ τ ↦ admCols G a b x (τ.symm x) σ τ)
    (fun σ _ ↦ univ.filter fun c ↦ (c, σ b) ∉ G) hΛ.nonneg ?_ ?_ ?_
  · intro σ τ _ _
    have := le_card_admCols hG a b x (τ.symm x) σ τ
    have h' : (n : ℝ) ≤ (admCols G a b x (τ.symm x) σ τ).card + (3 * (n - (k + 2) : ℕ) + 5) := by
      exact_mod_cast this
    linarith
  · rintro σ τ ⟨hB, hX1, hF⟩ hcf d hd
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := mem_admCols.mp hd
    obtain ⟨c1, c2, c3, c4⟩ := hB.cols hs.1 hs.2.1 hcf
    obtain ⟨-, -, -, f4⟩ := fact_one_snd (k := k) hcf (c := τ.symm x) (c' := d) d3.symm d7
      (by rw [Equiv.apply_symm_apply]; exact d5) d8.symm
      (by rw [Equiv.apply_symm_apply, ← hB.1]; exact fun e ↦ d1 (σ.injective e))
    have hx' : (τ * swap (τ.symm x) d).symm x = d := by
      rw [symm_mul_swap_apply, swap_apply_left]
    have hq' : (τ * swap (τ.symm x) d).symm (σ b) = τ.symm (σ b) := by
      rw [symm_mul_swap_apply, swap_apply_of_ne_of_ne c4 d4.symm]
    refine ⟨⟨⟨hB.1, (mul_swap_apply_of_ne τ c2.symm d2.symm).trans hB.2⟩, ?_, ?_⟩,
      (f4 Λ' hΛ).1, hx', mem_filter.mpr ⟨mem_univ _, hX1⟩⟩
    · show ¬ ((τ * swap (τ.symm x) d).symm x, σ b) ∉ G
      rw [hx', not_not]
      exact d6
    · rw [hq']
      exact hF
  · intro σ _
    exact (card_nonNbr_sym hG (σ b)).le

/-- **Lemma 4.2, second map** (exchange the entries of `M₂` in the columns `q` and `c'''`). For
every property `F` of the column `c_x`,
`(n - 3h̄ - 5) wt(ℬ ∩ 𝒳₂₃ ∩ {F c_x}) ≤ Λ' (h̄ + 1) wt((ℬ ∖ 𝒳₂₃) ∩ {F c_x})`; the paper uses
`{F c_x} = 𝒳₁` and its complement. -/
theorem mass_evX23_le {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ') (F : Fin n → Prop) :
    ((n : ℝ) - 3 * (n - (k + 2) : ℕ) - 5) *
        mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ EvX23 G a b x σ τ ∧ F (τ.symm x))
      ≤ Λ' * ((n - (k + 2) : ℕ) + 1 : ℕ) *
        mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ ¬ EvX23 G a b x σ τ ∧ F (τ.symm x)) := by
  classical
  refine mass_exchange_le (fun σ τ ↦ τ.symm (σ b)) (fun σ τ ↦ τ.symm (σ b))
    (fun σ τ ↦ admCols G a b x (τ.symm (σ b)) σ τ)
    (fun _ _ ↦ insert a (univ.filter fun c ↦ (c, x) ∉ G)) hΛ.nonneg ?_ ?_ ?_
  · intro σ τ _ _
    have := le_card_admCols hG a b x (τ.symm (σ b)) σ τ
    have h' : (n : ℝ) ≤ (admCols G a b x (τ.symm (σ b)) σ τ).card
        + (3 * (n - (k + 2) : ℕ) + 5) := by
      exact_mod_cast this
    linarith
  · rintro σ τ ⟨hB, hX23, hF⟩ hcf d hd
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := mem_admCols.mp hd
    obtain ⟨c1, c2, c3, c4⟩ := hB.cols hs.1 hs.2.1 hcf
    obtain ⟨-, -, -, f4⟩ := fact_one_snd (k := k) hcf (c := τ.symm (σ b)) (c' := d) d4.symm d7
      (by rw [Equiv.apply_symm_apply]; exact d6) d8.symm
      (by rw [Equiv.apply_symm_apply]; exact fun e ↦ d2 (σ.injective e))
    have hq' : (τ * swap (τ.symm (σ b)) d).symm (σ b) = d := by
      rw [symm_mul_swap_apply, swap_apply_left]
    have hx' : (τ * swap (τ.symm (σ b)) d).symm x = τ.symm x := by
      rw [symm_mul_swap_apply, swap_apply_of_ne_of_ne c4.symm d3.symm]
    refine ⟨⟨⟨hB.1, (mul_swap_apply_of_ne τ c3.symm d2.symm).trans hB.2⟩, ?_, ?_⟩,
      (f4 Λ' hΛ).1, hq', ?_⟩
    · show ¬ (((τ * swap (τ.symm (σ b)) d).symm (σ b), x) ∉ G ∨
        (τ * swap (τ.symm (σ b)) d).symm (σ b) = a)
      rw [hq']
      exact fun h ↦ h.elim (fun h ↦ h d5) d1
    · rw [hx']
      exact hF
    · rw [mem_insert, mem_filter]
      exact hX23.elim (fun h ↦ Or.inr ⟨mem_univ _, h⟩) Or.inl
  · intro _ _
    refine (card_insert_le _ _).trans ?_
    rw [card_nonNbr_sym hG x]

/-- `κ = Λ' (h̄ + 1) / (n - 3 h̄ - 5)`, `h̄ = n - h`. -/
noncomputable def kappa (n h : ℕ) (Λ' : ℝ) : ℝ :=
  Λ' * ((n : ℝ) - h + 1) / ((n : ℝ) - 3 * ((n : ℝ) - h) - 5)

/-- `K_h = (1 + Λ') (1 + κ)²`. -/
noncomputable def Kh (n h : ℕ) (Λ' : ℝ) : ℝ := (1 + Λ') * (1 + kappa n h Λ') ^ 2

theorem kappa_nonneg {h : ℕ} (hn : h ≤ n) {Λ' : ℝ} (hΛ : 0 ≤ Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - h) - 5) : 0 ≤ kappa n h Λ' := by
  have : (h : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (mul_nonneg hΛ (by linarith)) hpos.le

/-- **Lemma 4.2** (odds). Let `G` be `h`-regular, `h = k + 2`, `h̄ = n - h`, `n - 3h̄ - 5 > 0`,
`Λ' ≥ Λ_{h-2}` and `κ = Λ'(h̄ + 1)/(n - 3h̄ - 5)`. Then `wt(ℬ) ≤ (1 + κ)² wt(𝒰)`. -/
theorem lemma_odds {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5) :
    (mass k G (EvB a b x y) : ℝ) ≤ (1 + kappa n (k + 2) Λ') ^ 2 * mass k G (EvU G a b x y) := by
  have hkn : k + 2 ≤ n := (hs.lt_of_isRegular hG).le
  have hcast : ((n - (k + 2) : ℕ) : ℝ) = (n : ℝ) - (k + 2 : ℕ) := Nat.cast_sub hkn
  have hκ0 := kappa_nonneg hkn hΛ.nonneg hpos
  have hhb : (0 : ℝ) ≤ (n : ℝ) - (k + 2 : ℕ) := by rw [← hcast]; exact Nat.cast_nonneg _
  set N : ℝ := (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5 with hN
  set κ := kappa n (k + 2) Λ' with hκ
  have hκN : κ * N = Λ' * ((n : ℝ) - (k + 2 : ℕ) + 1) := by
    rw [hκ, kappa, div_mul_cancel₀ _ hpos.ne']
  -- the four masses
  set B1 := mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ EvX23 G a b x σ τ) with hB1
  set B2 := mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ ¬ EvX23 G a b x σ τ) with hB2
  set C1 := mass k G (fun σ τ ↦ (EvB a b x y σ τ ∧ ¬ EvX23 G a b x σ τ) ∧ EvX1 G b x σ τ)
    with hC1
  set U := mass k G (EvU G a b x y) with hU
  have e1 : (mass k G (EvB a b x y) : ℝ) = B1 + B2 := by
    exact_mod_cast (mass_add_mass_not k G (EvB a b x y) (EvX23 G a b x)).symm
  have e2 : (B2 : ℝ) = C1 + U := by
    have h := mass_add_mass_not k G (fun σ τ ↦ EvB a b x y σ τ ∧ ¬ EvX23 G a b x σ τ)
      (EvX1 G b x)
    have hU' : mass k G (fun σ τ ↦ (EvB a b x y σ τ ∧ ¬ EvX23 G a b x σ τ) ∧ ¬ EvX1 G b x σ τ)
        = U := mass_congr fun σ τ _ ↦ by simp only [EvU]; tauto
    rw [hU'] at h
    exact_mod_cast h.symm
  have i1 : N * B1 ≤ Λ' * ((n : ℝ) - (k + 2 : ℕ) + 1) * B2 := by
    have h := mass_evX23_le hG hs hΛ (fun _ ↦ True)
    have g1 : mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ EvX23 G a b x σ τ ∧ True) = B1 :=
      mass_congr fun σ τ _ ↦ by tauto
    have g2 : mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ ¬ EvX23 G a b x σ τ ∧ True) = B2 :=
      mass_congr fun σ τ _ ↦ by tauto
    rw [g1, g2] at h
    push_cast at h
    rw [hcast] at h
    exact h
  have i2 : N * C1 ≤ Λ' * ((n : ℝ) - (k + 2 : ℕ)) * U := by
    have h := mass_evX1_le hG hs hΛ (fun q ↦ ¬ ((q, x) ∉ G ∨ q = a))
    have g1 : mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ EvX1 G b x σ τ ∧
        ¬ ((τ.symm (σ b), x) ∉ G ∨ τ.symm (σ b) = a)) = C1 :=
      mass_congr fun σ τ _ ↦ by simp only [EvX23]; tauto
    have g2 : mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ ¬ EvX1 G b x σ τ ∧
        ¬ ((τ.symm (σ b), x) ∉ G ∨ τ.symm (σ b) = a)) = U :=
      mass_congr fun σ τ _ ↦ by simp only [EvU, EvX23]
    rw [g1, g2, hcast] at h
    exact h
  have hB1 : (B1 : ℝ) ≤ κ * B2 := by
    have h0 : (0 : ℝ) ≤ B2 := Nat.cast_nonneg _
    have : N * B1 ≤ N * (κ * B2) := by
      calc N * B1 ≤ Λ' * ((n : ℝ) - (k + 2 : ℕ) + 1) * B2 := i1
        _ = N * (κ * B2) := by rw [← hκN]; ring
    exact le_of_mul_le_mul_left this hpos
  have hC1 : (C1 : ℝ) ≤ κ * U := by
    have h0 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
    have : N * C1 ≤ N * (κ * U) := by
      calc N * C1 ≤ Λ' * ((n : ℝ) - (k + 2 : ℕ)) * U := i2
        _ ≤ Λ' * ((n : ℝ) - (k + 2 : ℕ) + 1) * U :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΛ.nonneg) h0
        _ = N * (κ * U) := by rw [← hκN]; ring
    exact le_of_mul_le_mul_left this hpos
  calc (mass k G (EvB a b x y) : ℝ) = B1 + B2 := e1
    _ ≤ (1 + κ) * B2 := by linarith
    _ = (1 + κ) * (C1 + U) := by rw [e2]
    _ ≤ (1 + κ) * ((1 + κ) * U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = (1 + κ) ^ 2 * U := by ring

/-- **Corollary 4.3**, division-free: `u + w ≤ K_h w`, where `K_h = (1 + Λ')(1 + κ)²`. -/
theorem cor_z {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5) :
    (uMass k G a b x y : ℝ) + wMass k G a b x y ≤ Kh n (k + 2) Λ' * wMass k G a b x y := by
  have h1 := lemma_odds hG hs hΛ hpos
  have h2 := mass_evU_le hs hΛ
  have h3 : (mass k G (EvB a b x y) : ℝ) = uMass k G a b x y + wMass k G a b x y := by
    exact_mod_cast mass_evB k G a b x y
  rw [← h3, Kh]
  calc (mass k G (EvB a b x y) : ℝ) ≤ (1 + kappa n (k + 2) Λ') ^ 2 * mass k G (EvU G a b x y) := h1
    _ ≤ (1 + kappa n (k + 2) Λ') ^ 2 * ((1 + Λ') * wMass k G a b x y) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-- **Corollary 4.3**: `w/(u + w) ≥ 1/K_h` (when `u + w > 0`; for `u + w = 0` the quotient is not
defined in the paper). -/
theorem cor_z_div {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5)
    (huw : 0 < (uMass k G a b x y : ℝ) + wMass k G a b x y) :
    1 / Kh n (k + 2) Λ' ≤ (wMass k G a b x y : ℝ) / ((uMass k G a b x y : ℝ) + wMass k G a b x y) := by
  have h := cor_z hG hs hΛ hpos
  have hK : 0 < Kh n (k + 2) Λ' := by
    have := hΛ.one_le
    have hκ := kappa_nonneg (hs.lt_of_isRegular hG).le hΛ.nonneg hpos
    unfold Kh
    positivity
  rw [div_le_div_iff₀ hK huw]
  linarith

end Erdos725Proof
