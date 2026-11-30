import Erdos725Proof.TwoRowSwitch

/-!
# Configurations: the first two rows of a decomposition

Setting of Section 3 of the paper. `G` is a bipartite graph on `n + n` and the degree is
`h = k + 2`. A *configuration* is a pair `(σ, τ)` of permutations (the first two rows `M₁`, `M₂`
of a decomposition, read as bijections from columns to symbols).

* `wt k G σ τ` is the weight of the configuration: the number of ordered decompositions of `G` into
  `k + 2` perfect matchings whose rows `0` and `1` are `σ` and `τ`.
* `IsConfig G σ τ`: `σ` and `τ` are disjoint perfect matchings of `G`; `rest G σ τ` is `G - σ - τ`.
  `wt_eq`: for a configuration, `wt k G σ τ = f(G - σ - τ)` (`decompCount k`); `wt_eq_zero`: the
  weight of a pair which is not a configuration is `0`.
* `mass k G P` is the weight `wt(P)` of the set of configurations with the property `P`: the number
  of decompositions `R` of `G` with `P (R 0) (R 1)`; `mass_eq_sum` writes it as a sum of weights.
  The probability of the paper is `ℙ(P) = mass k G P / decompCount (k + 2) G`.
* `mass_le_mul_mass`: the comparison principle for a map of configurations which is injective and
  changes the weight by at most a factor `c`.
* `card_filter_comp`: the row labels of a decomposition are symmetric.
* `fact_one_snd`, `fact_one_fst`: **Fact 3.1** (one-switch principle).
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching

variable {n m k : ℕ}

/-- The cells of a perfect matching given as a bijection from columns to symbols. -/
def cells (σ : Equiv.Perm (Fin n)) : Graph n := univ.filter fun p ↦ σ p.1 = p.2

theorem mem_cells {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} : p ∈ cells σ ↔ σ p.1 = p.2 := by
  simp [cells]

theorem supp_cons (σ : Equiv.Perm (Fin n)) (S : PRect m n) :
    supp (Fin.cons σ S : PRect (m + 1) n) = cells σ ∪ supp S := by
  ext p
  simp only [mem_supp, mem_union, mem_cells, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]

theorem isLatin_cons (σ : Equiv.Perm (Fin n)) (S : PRect m n) :
    IsLatin (Fin.cons σ S : PRect (m + 1) n) ↔ IsLatin S ∧ Disjoint (cells σ) (supp S) := by
  constructor
  · intro h
    refine ⟨fun c r r' hr ↦ ?_, ?_⟩
    · have := @h c r.succ r'.succ (by simpa using hr)
      exact Fin.succ_injective _ this
    · rw [Finset.disjoint_left]
      rintro p hp hp'
      obtain ⟨r, hr⟩ := mem_supp.mp hp'
      have := @h p.1 0 r.succ (by simp [mem_cells.mp hp, hr])
      exact (Fin.succ_ne_zero r) this.symm
  · rintro ⟨hS, hd⟩ c i j hij
    rw [Finset.disjoint_left] at hd
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact hd (mem_cells.mpr hij) ((mem_supp (p := (c, S j c))).mpr ⟨j, rfl⟩)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact hd (mem_cells.mpr hij.symm) ((mem_supp (p := (c, S i c))).mpr ⟨i, rfl⟩)
      | succ j =>
        simp only [Fin.cons_succ] at hij
        exact congrArg _ (hS c hij)

open scoped Classical in
/-- Removing the first row: the decompositions of `G` into `m + 1` matchings with first row `σ`
correspond to the decompositions of `G - σ` into `m` matchings. -/
theorem card_decomps_head {G : Graph n} {σ : Equiv.Perm (Fin n)} (hσ : cells σ ⊆ G)
    (Q : PRect m n → Prop) :
    ((decomps (m + 1) G).filter fun R ↦ R 0 = σ ∧ Q (Fin.tail R)).card
      = ((decomps m (G \ cells σ)).filter Q).card := by
  refine card_bij' (fun R _ ↦ Fin.tail R) (fun S _ ↦ (Fin.cons σ S : PRect (m + 1) n))
    ?_ ?_ ?_ ?_
  · intro R hR
    simp only [mem_filter, mem_decomps] at hR ⊢
    obtain ⟨⟨hL, hs⟩, h0, hQ⟩ := hR
    have e : (Fin.cons σ (Fin.tail R) : PRect (m + 1) n) = R := by
      rw [← h0]; exact Fin.cons_self_tail R
    rw [← e, isLatin_cons] at hL
    rw [← e, supp_cons] at hs
    refine ⟨⟨hL.1, ?_⟩, hQ⟩
    rw [← hs, union_sdiff_cancel_left hL.2]
  · intro S hS
    simp only [mem_filter, mem_decomps] at hS ⊢
    obtain ⟨⟨hL, hs⟩, hQ⟩ := hS
    refine ⟨⟨(isLatin_cons _ _).mpr ⟨hL, ?_⟩, ?_⟩, Fin.cons_zero .., ?_⟩
    · rw [hs]; exact disjoint_sdiff
    · rw [supp_cons, hs]; exact union_sdiff_of_subset hσ
    · rwa [Fin.tail_cons]
  · intro R hR
    have h0 := (mem_filter.mp hR).2.1
    rw [← h0]
    exact Fin.cons_self_tail R
  · intro S _
    exact Fin.tail_cons ..

open scoped Classical in
/-- `Finset.filter_congr` for cardinalities, with the decidability instances found by
unification. -/
theorem card_filter_iff {β : Type*} {s : Finset β} {p q : β → Prop} {_ : DecidablePred p}
    {_ : DecidablePred q} (h : ∀ x ∈ s, p x ↔ q x) : (s.filter p).card = (s.filter q).card :=
  congrArg card (filter_congr h)

theorem card_filter_of_forall {β : Type*} {s : Finset β} {p : β → Prop} {_ : DecidablePred p}
    (h : ∀ x ∈ s, p x) : (s.filter p).card = s.card :=
  congrArg card (filter_true_of_mem h)

theorem card_filter_le_card {β : Type*} {s : Finset β} {p : β → Prop} {_ : DecidablePred p} :
    (s.filter p).card ≤ s.card :=
  card_filter_le _ _

open scoped Classical in
/-- The weight of the pair `(σ, τ)`: the number of ordered decompositions of `G` into `k + 2`
perfect matchings with rows `0` and `1` equal to `σ` and `τ`. -/
noncomputable def wt (k : ℕ) (G : Graph n) (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  ((decomps (k + 2) G).filter fun R ↦ R 0 = σ ∧ R 1 = τ).card

/-- A configuration: `σ` and `τ` are disjoint perfect matchings of `G`. -/
structure IsConfig (G : Graph n) (σ τ : Equiv.Perm (Fin n)) : Prop where
  fst : ∀ c, (c, σ c) ∈ G
  snd : ∀ c, (c, τ c) ∈ G
  ne : ∀ c, σ c ≠ τ c

theorem IsConfig.symm {G : Graph n} {σ τ : Equiv.Perm (Fin n)} (h : IsConfig G σ τ) :
    IsConfig G τ σ :=
  ⟨h.snd, h.fst, fun c ↦ (h.ne c).symm⟩

/-- The graph `G - σ - τ`. -/
def rest (G : Graph n) (σ τ : Equiv.Perm (Fin n)) : Graph n := (G \ cells σ) \ cells τ

theorem mem_rest {G : Graph n} {σ τ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} :
    p ∈ rest G σ τ ↔ p ∈ G ∧ σ p.1 ≠ p.2 ∧ τ p.1 ≠ p.2 := by
  simp [rest, mem_cells, and_assoc]

theorem rest_comm (G : Graph n) (σ τ : Equiv.Perm (Fin n)) : rest G σ τ = rest G τ σ := by
  ext p
  rw [mem_rest, mem_rest]
  tauto

theorem isConfig_of_mem_decomps {G : Graph n} {R : PRect (k + 2) n}
    (hR : R ∈ decomps (k + 2) G) : IsConfig G (R 0) (R 1) := by
  obtain ⟨hL, hs⟩ := mem_decomps.mp hR
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun c h ↦ ?_⟩
  · rw [← hs]; exact mem_supp.mpr ⟨0, rfl⟩
  · rw [← hs]; exact mem_supp.mpr ⟨1, rfl⟩
  · have := @hL c 0 1 h
    simp at this

theorem wt_eq_zero {G : Graph n} {σ τ : Equiv.Perm (Fin n)} (h : ¬ IsConfig G σ τ) :
    wt k G σ τ = 0 := by
  classical
  rw [wt, card_eq_zero, filter_eq_empty_iff]
  rintro R hR ⟨rfl, rfl⟩
  exact h (isConfig_of_mem_decomps hR)

/-- The weight of a configuration `(σ, τ)` of `G` is `f(G - σ - τ)`. -/
theorem wt_eq {G : Graph n} {σ τ : Equiv.Perm (Fin n)} (h : IsConfig G σ τ) :
    wt k G σ τ = decompCount k (rest G σ τ) := by
  classical
  have h1 : cells σ ⊆ G := fun p hp ↦ by
    have := h.fst p.1
    rwa [mem_cells.mp hp] at this
  have h2 : cells τ ⊆ G \ cells σ := fun p hp ↦ by
    rw [mem_sdiff, mem_cells]
    refine ⟨?_, fun h' ↦ h.ne p.1 (h'.trans (mem_cells.mp hp).symm)⟩
    have := h.snd p.1
    rwa [mem_cells.mp hp] at this
  have e1 := card_decomps_head (m := k + 1) h1 (fun S : PRect (k + 1) n ↦ S 0 = τ ∧ True)
  have e2 := card_decomps_head (m := k) h2 (fun _ : PRect k n ↦ True)
  rw [wt, decompCount, rest]
  refine (card_filter_iff fun R _ ↦ ?_).trans (e1.trans ((card_filter_iff fun S _ ↦ ?_).trans
    (e2.trans (card_filter_of_forall fun _ _ ↦ trivial))))
  · simp [Fin.tail]
  · simp

theorem wt_eq_of_rest_eq {G G' : Graph n} {σ τ σ' τ' : Equiv.Perm (Fin n)} (h : IsConfig G σ τ)
    (h' : IsConfig G' σ' τ') (hr : rest G σ τ = rest G' σ' τ') :
    wt k G σ τ = wt k G' σ' τ' := by
  rw [wt_eq h, wt_eq h', hr]

open scoped Classical in
/-- The weight of the set of configurations with the property `P`: the number of ordered
decompositions `R` of `G` into `k + 2` perfect matchings with `P (R 0) (R 1)`. -/
noncomputable def mass (k : ℕ) (G : Graph n) (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :
    ℕ :=
  ((decomps (k + 2) G).filter fun R ↦ P (R 0) (R 1)).card

open scoped Classical in
/-- `wt(P)` is the sum of the weights of the pairs with the property `P`. -/
theorem mass_eq_sum (k : ℕ) (G : Graph n) (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :
    mass k G P = ∑ ω ∈ univ.filter (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ P ω.1 ω.2),
      wt k G ω.1 ω.2 := by
  rw [mass, card_eq_sum_card_fiberwise (f := fun R ↦ (R 0, R 1))
    (t := univ.filter fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ P ω.1 ω.2)]
  · refine sum_congr rfl fun ω hω ↦ ?_
    rw [wt, filter_filter]
    refine congrArg card (filter_congr fun R _ ↦ ?_)
    have := (mem_filter.mp hω).2
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]; exact ⟨this, rfl⟩
  · intro R hR
    simpa using (mem_filter.mp hR).2

/-- Only configurations matter in `mass`. -/
theorem mass_mono {G : Graph n} {P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop}
    (h : ∀ σ τ, IsConfig G σ τ → P σ τ → Q σ τ) : mass k G P ≤ mass k G Q := by
  classical
  refine card_le_card fun R hR ↦ ?_
  rw [mem_filter] at hR ⊢
  exact ⟨hR.1, h _ _ (isConfig_of_mem_decomps hR.1) hR.2⟩

theorem mass_congr {G : Graph n} {P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop}
    (h : ∀ σ τ, IsConfig G σ τ → (P σ τ ↔ Q σ τ)) : mass k G P = mass k G Q :=
  le_antisymm (mass_mono fun σ τ hc ↦ (h σ τ hc).mp) (mass_mono fun σ τ hc ↦ (h σ τ hc).mpr)

theorem mass_true (k : ℕ) (G : Graph n) : mass k G (fun _ _ ↦ True) = decompCount (k + 2) G := by
  classical
  rw [mass, decompCount]
  exact card_filter_of_forall fun _ _ ↦ trivial

theorem mass_le_decompCount (k : ℕ) (G : Graph n)
    (P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) : mass k G P ≤ decompCount (k + 2) G := by
  classical
  exact card_le_card (filter_subset _ _)

/-- `wt(P) = wt(P ∩ T) + wt(P ∖ T)`. -/
theorem mass_add_mass_not (k : ℕ) (G : Graph n)
    (P T : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :
    mass k G (fun σ τ ↦ P σ τ ∧ T σ τ) + mass k G (fun σ τ ↦ P σ τ ∧ ¬ T σ τ) = mass k G P := by
  classical
  rw [mass, mass, mass, ← card_filter_add_card_filter_not
    (s := (decomps (k + 2) G).filter fun R ↦ P (R 0) (R 1)) (fun R ↦ T (R 0) (R 1))]
  congr 1 <;> refine congrArg card ?_ <;> ext R <;> simp [mem_filter, and_assoc]

theorem mass_or_le (k : ℕ) (G : Graph n)
    (P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) :
    mass k G (fun σ τ ↦ P σ τ ∨ Q σ τ) ≤ mass k G P + mass k G Q := by
  classical
  rw [mass, mass, mass]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro R
  simp only [mem_filter, mem_union]
  tauto

/-- **Comparison principle.** Let `Φ` be a map of pairs which has a left inverse on the
configurations of `G` with the property `P`, maps them to pairs with the property `Q`, and satisfies
`wt_G(ω) ≤ c · wt_{G'}(Φ ω)`. Then `wt_G(P) ≤ c · wt_{G'}(Q)`. -/
theorem mass_le_mul_mass {G G' : Graph n}
    {P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop} {c : ℝ} (hc : 0 ≤ c)
    (Φ Φ' : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (hinv : ∀ σ τ, P σ τ → IsConfig G σ τ → Φ' (Φ (σ, τ)) = (σ, τ))
    (h : ∀ σ τ, P σ τ → IsConfig G σ τ → Q (Φ (σ, τ)).1 (Φ (σ, τ)).2 ∧
      (wt k G σ τ : ℝ) ≤ c * wt k G' (Φ (σ, τ)).1 (Φ (σ, τ)).2) :
    (mass k G P : ℝ) ≤ c * mass k G' Q := by
  classical
  rw [mass_eq_sum, mass_eq_sum]
  set S := univ.filter
    (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ P ω.1 ω.2 ∧ IsConfig G ω.1 ω.2) with hS
  have hmem : ∀ ω ∈ S, P ω.1 ω.2 ∧ IsConfig G ω.1 ω.2 := fun ω hω ↦ (mem_filter.mp hω).2
  have e1 : ∑ ω ∈ univ.filter (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ P ω.1 ω.2),
      wt k G ω.1 ω.2 = ∑ ω ∈ S, wt k G ω.1 ω.2 := by
    symm
    apply sum_subset
    · intro ω hω
      exact mem_filter.mpr ⟨mem_univ _, (hmem ω hω).1⟩
    · intro ω hω hω'
      apply wt_eq_zero
      intro hcf
      exact hω' (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2, hcf⟩)
  rw [e1]
  push_cast
  have hinj : ∀ ω ∈ S, ∀ ω' ∈ S, Φ ω = Φ ω' → ω = ω' := by
    intro ω hω ω' hω' he
    have h1 := hinv ω.1 ω.2 (hmem ω hω).1 (hmem ω hω).2
    have h2 := hinv ω'.1 ω'.2 (hmem ω' hω').1 (hmem ω' hω').2
    calc ω = Φ' (Φ ω) := h1.symm
      _ = Φ' (Φ ω') := by rw [he]
      _ = ω' := h2
  calc ∑ ω ∈ S, (wt k G ω.1 ω.2 : ℝ)
      ≤ ∑ ω ∈ S, c * (wt k G' (Φ ω).1 (Φ ω).2 : ℝ) :=
        sum_le_sum fun ω hω ↦ (h ω.1 ω.2 (hmem ω hω).1 (hmem ω hω).2).2
    _ = c * ∑ ω ∈ S.image Φ, (wt k G' ω.1 ω.2 : ℝ) := by
        rw [mul_sum, sum_image hinj]
    _ ≤ c * ∑ ω ∈ univ.filter
          (fun ω : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦ Q ω.1 ω.2), (wt k G' ω.1 ω.2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.cast_nonneg _) hc
        intro ω hω
        obtain ⟨ω0, h0, rfl⟩ := mem_image.mp hω
        exact mem_filter.mpr ⟨mem_univ _, (h ω0.1 ω0.2 (hmem ω0 h0).1 (hmem ω0 h0).2).1⟩

/-- The comparison principle for a weight-preserving map. -/
theorem mass_le_mass {G G' : Graph n}
    {P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop}
    (Φ Φ' : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (hinv : ∀ σ τ, P σ τ → IsConfig G σ τ → Φ' (Φ (σ, τ)) = (σ, τ))
    (h : ∀ σ τ, P σ τ → IsConfig G σ τ → Q (Φ (σ, τ)).1 (Φ (σ, τ)).2 ∧
      IsConfig G' (Φ (σ, τ)).1 (Φ (σ, τ)).2 ∧
      rest G σ τ = rest G' (Φ (σ, τ)).1 (Φ (σ, τ)).2) :
    mass k G P ≤ mass k G' Q := by
  have := mass_le_mul_mass (k := k) (G := G) (G' := G') (P := P) (Q := Q) zero_le_one Φ Φ' hinv
    (fun σ τ hP hcf ↦ ⟨(h σ τ hP hcf).1, by
      rw [one_mul, wt_eq_of_rest_eq hcf (h σ τ hP hcf).2.1 (h σ τ hP hcf).2.2]⟩)
  rw [one_mul] at this
  exact_mod_cast this

-- ### Symmetry of the row labels

theorem supp_comp (R : PRect m n) (π : Equiv.Perm (Fin m)) : supp (R ∘ π) = supp R := by
  ext p
  simp only [mem_supp, Function.comp]
  exact ⟨fun ⟨r, h⟩ ↦ ⟨π r, h⟩, fun ⟨r, h⟩ ↦ ⟨π.symm r, by simpa using h⟩⟩

theorem isLatin_comp (R : PRect m n) (π : Equiv.Perm (Fin m)) : IsLatin (R ∘ π) ↔ IsLatin R := by
  constructor
  · intro h c r r' e
    have := @h c (π.symm r) (π.symm r') (by simpa using e)
    exact π.symm.injective this
  · intro h c r r' e
    exact π.injective (h c e)

open scoped Classical in
/-- Permuting the rows is a bijection of the set of decompositions of `G`. -/
theorem card_filter_comp {G : Graph n} (π : Equiv.Perm (Fin m)) (P : PRect m n → Prop) :
    ((decomps m G).filter fun R ↦ P (R ∘ π)).card = ((decomps m G).filter P).card := by
  refine card_bij' (fun R _ ↦ R ∘ π) (fun R _ ↦ R ∘ π.symm) ?_ ?_ ?_ ?_
  · intro R hR
    simp only [mem_filter, mem_decomps] at hR ⊢
    exact ⟨⟨(isLatin_comp R π).mpr hR.1.1, by rw [supp_comp]; exact hR.1.2⟩, hR.2⟩
  · intro R hR
    simp only [mem_filter, mem_decomps] at hR ⊢
    refine ⟨⟨(isLatin_comp R π.symm).mpr hR.1.1, by rw [supp_comp]; exact hR.1.2⟩, ?_⟩
    have : (R ∘ π.symm) ∘ π = R := by funext r; simp
    rw [this]
    exact hR.2
  · intro R _; funext r; simp
  · intro R _; funext r; simp

theorem wt_comm (k : ℕ) (G : Graph n) (σ τ : Equiv.Perm (Fin n)) : wt k G σ τ = wt k G τ σ := by
  classical
  rw [wt, wt]
  refine (card_filter_iff fun R _ ↦ ?_).trans ((card_filter_comp (Equiv.swap 0 1)
    (fun R : PRect (k + 2) n ↦ R 0 = τ ∧ R 1 = σ)).trans (card_filter_iff fun R _ ↦ Iff.rfl))
  simp [and_comm]

-- ### Each cell of `G` lies in exactly one row

theorem sum_row_le {R : PRect m n} (hR : IsLatin R) (c z : Fin n) :
    ∑ i : Fin m, (if R i c = z then 1 else 0) ≤ 1 := by
  classical
  rw [← card_filter]
  refine card_le_one.mpr fun i hi j hj ↦ ?_
  exact hR c (((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2).symm)

theorem sum_row_eq {R : PRect m n} (hR : IsLatin R) {c z : Fin n} (h : (c, z) ∈ supp R) :
    ∑ i : Fin m, (if R i c = z then 1 else 0) = 1 := by
  classical
  refine le_antisymm (sum_row_le hR c z) ?_
  rw [← card_filter]
  obtain ⟨r, hr⟩ := mem_supp.mp h
  exact card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩

open scoped Classical in
/-- A set of decompositions of `G` splits according to the row which contains a given cell of
`G`. -/
theorem card_eq_sum_row {G : Graph n} {s : Finset (PRect m n)} (hs : s ⊆ decomps m G)
    {c z : Fin n} (hcz : (c, z) ∈ G) :
    s.card = ∑ i : Fin m, (s.filter fun R ↦ R i c = z).card := by
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl fun R hR ↦ ?_
  obtain ⟨hL, hsupp⟩ := mem_decomps.mp (hs hR)
  exact (sum_row_eq hL (hsupp ▸ hcz)).symm

open scoped Classical in
theorem sum_row_card_le {G : Graph n} {s : Finset (PRect m n)} (hs : s ⊆ decomps m G)
    (c z : Fin n) : ∑ i : Fin m, (s.filter fun R ↦ R i c = z).card ≤ s.card := by
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_le_sum fun R hR ↦ ?_
  exact sum_row_le (mem_decomps.mp (hs hR)).1 c z

-- ### Fact 3.1

/-- **Fact 3.1** (one-switch principle), second row. Let `(σ, τ)` be a configuration of `G`,
`c ≠ c'` columns, and let `τ* = τ ∘ (c c')` be `τ` with the entries of the columns `c`, `c'`
exchanged. If the new cells `(c, τ c')`, `(c', τ c)` lie in `G` and not in `σ`, then `(σ, τ*)` is a
configuration, `G - σ - τ*` is the switch of `G - σ - τ` on the cells `(c, τ c')`, `(c', τ c)`, and
for every `Λ'` with `SwitchBound n k Λ'` (i.e. `Λ' ≥ Λ_{h-2}`, `h = k + 2`) the two weights are
within a factor `Λ'` of each other. -/
theorem fact_one_snd {G : Graph n} {σ τ : Equiv.Perm (Fin n)} (hcf : IsConfig G σ τ)
    {c c' : Fin n} (hc : c ≠ c') (h1 : (c, τ c') ∈ G) (h2 : (c', τ c) ∈ G)
    (h3 : σ c ≠ τ c') (h4 : σ c' ≠ τ c) :
    IsConfig G σ (τ * Equiv.swap c c') ∧
      Switchable (rest G σ τ) c c' (τ c') (τ c) ∧
      rest G σ (τ * Equiv.swap c c') = switch (rest G σ τ) c c' (τ c') (τ c) ∧
      ∀ Λ' : ℝ, SwitchBound n k Λ' →
        (wt k G σ τ : ℝ) ≤ Λ' * wt k G σ (τ * Equiv.swap c c') ∧
        (wt k G σ (τ * Equiv.swap c c') : ℝ) ≤ Λ' * wt k G σ τ := by
  have hτ : τ c' ≠ τ c := fun h ↦ hc (τ.injective h).symm
  have hcf' : IsConfig G σ (τ * Equiv.swap c c') := by
    refine ⟨hcf.fst, fun d ↦ ?_, fun d ↦ ?_⟩
    · rw [Equiv.Perm.mul_apply]
      by_cases hd : d = c
      · subst hd; rwa [Equiv.swap_apply_left]
      by_cases hd' : d = c'
      · subst hd'; rwa [Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne hd hd']
      exact hcf.snd d
    · rw [Equiv.Perm.mul_apply]
      by_cases hd : d = c
      · subst hd; rwa [Equiv.swap_apply_left]
      by_cases hd' : d = c'
      · subst hd'; rwa [Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne hd hd']
      exact hcf.ne d
  have hsw : Switchable (rest G σ τ) c c' (τ c') (τ c) := by
    refine ⟨hc, hτ, ?_, ?_, ?_, ?_⟩
    · exact mem_rest.mpr ⟨h1, h3, hτ.symm⟩
    · exact mem_rest.mpr ⟨h2, h4, hτ⟩
    · rw [mem_rest]; simp
    · rw [mem_rest]; simp
  have hrest : rest G σ (τ * Equiv.swap c c') = switch (rest G σ τ) c c' (τ c') (τ c) := by
    ext ⟨d, s⟩
    rw [mem_switch, mem_rest, mem_rest]
    simp only [Equiv.Perm.mul_apply, Prod.mk.injEq, ne_eq, not_and]
    by_cases hd : d = c
    · subst hd
      rw [Equiv.swap_apply_left]
      constructor
      · rintro ⟨hG, hs1, hs2⟩
        by_cases hs : s = τ d
        · exact Or.inr (Or.inl ⟨rfl, hs⟩)
        · exact Or.inl ⟨⟨hG, hs1, fun e ↦ hs e.symm⟩, fun _ e ↦ hs2 e.symm, fun e ↦ absurd e hc⟩
      · rintro (⟨⟨hG, hs1, hs2⟩, hs3, -⟩ | ⟨-, rfl⟩ | ⟨e, -⟩)
        · exact ⟨hG, hs1, fun e ↦ hs3 rfl e.symm⟩
        · exact ⟨hcf.snd d, hcf.ne d, hτ⟩
        · exact absurd e hc
    by_cases hd' : d = c'
    · subst hd'
      rw [Equiv.swap_apply_right]
      constructor
      · rintro ⟨hG, hs1, hs2⟩
        by_cases hs : s = τ d
        · exact Or.inr (Or.inr ⟨rfl, hs⟩)
        · exact Or.inl ⟨⟨hG, hs1, fun e ↦ hs e.symm⟩, fun e ↦ absurd e hd, fun _ e ↦ hs2 e.symm⟩
      · rintro (⟨⟨hG, hs1, hs2⟩, -, hs3⟩ | ⟨e, -⟩ | ⟨-, rfl⟩)
        · exact ⟨hG, hs1, fun e ↦ hs3 rfl e.symm⟩
        · exact absurd e hd
        · exact ⟨hcf.snd d, hcf.ne d, hτ.symm⟩
    rw [Equiv.swap_apply_of_ne_of_ne hd hd']
    constructor
    · rintro ⟨hG, hs1, hs2⟩
      exact Or.inl ⟨⟨hG, hs1, hs2⟩, fun e ↦ absurd e hd, fun e ↦ absurd e hd'⟩
    · rintro (⟨h, -, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
      · exact h
      · exact absurd e hd
      · exact absurd e hd'
  refine ⟨hcf', hsw, hrest, fun Λ' hΛ ↦ ?_⟩
  rw [wt_eq hcf, wt_eq hcf', hrest]
  exact ⟨(hΛ.le_both hsw).2, (hΛ.le_both hsw).1⟩

/-- **Fact 3.1** (one-switch principle), first row: the same statement with the entries of `σ` in
the columns `c`, `c'` exchanged. -/
theorem fact_one_fst {G : Graph n} {σ τ : Equiv.Perm (Fin n)} (hcf : IsConfig G σ τ)
    {c c' : Fin n} (hc : c ≠ c') (h1 : (c, σ c') ∈ G) (h2 : (c', σ c) ∈ G)
    (h3 : τ c ≠ σ c') (h4 : τ c' ≠ σ c) :
    IsConfig G (σ * Equiv.swap c c') τ ∧
      Switchable (rest G σ τ) c c' (σ c') (σ c) ∧
      rest G (σ * Equiv.swap c c') τ = switch (rest G σ τ) c c' (σ c') (σ c) ∧
      ∀ Λ' : ℝ, SwitchBound n k Λ' →
        (wt k G σ τ : ℝ) ≤ Λ' * wt k G (σ * Equiv.swap c c') τ ∧
        (wt k G (σ * Equiv.swap c c') τ : ℝ) ≤ Λ' * wt k G σ τ := by
  obtain ⟨e1, e2, e3, e4⟩ := fact_one_snd (k := k) hcf.symm hc h1 h2 h3 h4
  refine ⟨e1.symm, ?_, ?_, fun Λ' hΛ ↦ ?_⟩
  · rwa [rest_comm]
  · rw [rest_comm, e3, rest_comm]
  · rw [wt_comm k G σ τ, wt_comm k G (σ * Equiv.swap c c') τ]
    exact e4 Λ' hΛ

end Erdos725Proof
