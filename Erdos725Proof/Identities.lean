import LatinAsymptotics

/-!
# Exact identities: Latin rectangles and decompositions of regular bipartite graphs

A bipartite graph on `n + n` vertices (columns and symbols) is a set of cells
`Finset (Fin n × Fin n)`. `decompCount h G` is the number of ordered decompositions of `G` into
`h` perfect matchings, that is, the number of `h × n` Latin rectangles with support `G`.

* `L_eq_sum_decompCount`: `L(d, n) = ∑_{B d-regular} f(B)`.
* `L_eq_sum_decompCount_compl`: `L(n - d, n) = ∑_{B d-regular} f(Bᶜ)`.
* `L_square_eq_sum`: `L(a + b, a + b) = ∑_{B b-regular} f(B) f(Bᶜ)`.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching

variable {m n : ℕ}

/-- A bipartite graph with parts `Fin n` (columns) and `Fin n` (symbols), as a set of cells. -/
abbrev Graph (n : ℕ) := Finset (Fin n × Fin n)

/-- The cells of `G` in column `c`. -/
def colCells (G : Graph n) (c : Fin n) : Finset (Fin n × Fin n) := G.filter fun p ↦ p.1 = c

/-- The cells of `G` with symbol `s`. -/
def symCells (G : Graph n) (s : Fin n) : Finset (Fin n × Fin n) := G.filter fun p ↦ p.2 = s

/-- Every column and every symbol has degree `d`. -/
def IsRegular (d : ℕ) (G : Graph n) : Prop :=
  (∀ c, (colCells G c).card = d) ∧ ∀ s, (symCells G s).card = d

open scoped Classical in
/-- The set of `d`-regular bipartite graphs on `n + n`. -/
noncomputable def regGraphs (n d : ℕ) : Finset (Graph n) := univ.filter (IsRegular d)

theorem mem_regGraphs {d : ℕ} {G : Graph n} : G ∈ regGraphs n d ↔ IsRegular d G := by
  classical simp [regGraphs]

/-- The support of a rectangle: the cells (column, symbol) that occur. -/
def supp (R : PRect m n) : Graph n := univ.filter fun p ↦ ∃ r, R r p.1 = p.2

theorem mem_supp {R : PRect m n} {p : Fin n × Fin n} : p ∈ supp R ↔ ∃ r, R r p.1 = p.2 := by
  simp [supp]

open scoped Classical in
/-- The ordered decompositions of `G` into `h` perfect matchings. -/
noncomputable def decomps (h : ℕ) (G : Graph n) : Finset (PRect h n) :=
  univ.filter fun R ↦ IsLatin R ∧ supp R = G

theorem mem_decomps {h : ℕ} {G : Graph n} {R : PRect h n} :
    R ∈ decomps h G ↔ IsLatin R ∧ supp R = G := by
  classical simp [decomps]

/-- The number of ordered decompositions of `G` into `h` perfect matchings. -/
noncomputable def decompCount (h : ℕ) (G : Graph n) : ℕ := (decomps h G).card

theorem colCells_supp (R : PRect m n) (c : Fin n) :
    colCells (supp R) c = univ.image fun r ↦ (c, R r c) := by
  ext ⟨a, s⟩
  simp only [colCells, mem_filter, mem_supp, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    exact ⟨r, rfl, hr⟩
  · rintro ⟨r, rfl, hr⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem symCells_supp (R : PRect m n) (s : Fin n) :
    symCells (supp R) s = univ.image fun r ↦ ((R r).symm s, s) := by
  ext ⟨c, t⟩
  simp only [symCells, mem_filter, mem_supp, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    exact ⟨r, by rw [← hr, Equiv.symm_apply_apply], rfl⟩
  · rintro ⟨r, rfl, rfl⟩
    exact ⟨⟨r, Equiv.apply_symm_apply _ _⟩, rfl⟩

/-- The support of a Latin rectangle with `m` rows is `m`-regular. -/
theorem isRegular_supp {R : PRect m n} (hR : IsLatin R) : IsRegular m (supp R) := by
  constructor
  · intro c
    rw [colCells_supp, card_image_of_injective, card_univ, Fintype.card_fin]
    intro r r' h
    exact hR c (Prod.mk.inj h).2
  · intro s
    rw [symCells_supp, card_image_of_injective, card_univ, Fintype.card_fin]
    intro r r' h
    have h1 : (R r).symm s = (R r').symm s := (Prod.mk.inj h).1
    refine hR ((R r).symm s) ?_
    change R r ((R r).symm s) = R r' ((R r).symm s)
    rw [Equiv.apply_symm_apply, h1, Equiv.apply_symm_apply]

/-- A `d`-regular graph has `n d` cells. -/
theorem IsRegular.card_eq {d : ℕ} {G : Graph n} (hG : IsRegular d G) : G.card = n * d := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
  have h : ∀ c ∈ (univ : Finset (Fin n)), (G.filter fun p ↦ p.1 = c).card = d := fun c _ ↦ hG.1 c
  rw [sum_congr rfl h]
  simp

theorem card_colCells_univ (c : Fin n) : (colCells (univ : Graph n) c).card = n := by
  have : colCells (univ : Graph n) c = univ.image fun s ↦ (c, s) := by
    ext ⟨a, s⟩
    simp [colCells, eq_comm]
  rw [this, card_image_of_injective _ (Prod.mk_right_injective c), card_univ, Fintype.card_fin]

theorem card_symCells_univ (s : Fin n) : (symCells (univ : Graph n) s).card = n := by
  have : symCells (univ : Graph n) s = univ.image fun c ↦ (c, s) := by
    ext ⟨c, t⟩
    simp [symCells, eq_comm]
  rw [this, card_image_of_injective _ (Prod.mk_left_injective s), card_univ, Fintype.card_fin]

/-- The complement of a `d`-regular graph is `(n - d)`-regular. -/
theorem IsRegular.compl {d : ℕ} {G : Graph n} (hG : IsRegular d G) : IsRegular (n - d) Gᶜ := by
  classical
  constructor
  · intro c
    have h : colCells Gᶜ c = colCells univ c \ colCells G c := by
      ext p; simp [colCells]; tauto
    rw [h, card_sdiff_of_subset (by intro p; simp [colCells]), card_colCells_univ, hG.1]
  · intro s
    have h : symCells Gᶜ s = symCells univ s \ symCells G s := by
      ext p; simp [symCells]; tauto
    rw [h, card_sdiff_of_subset (by intro p; simp [symCells]), card_symCells_univ, hG.2]

theorem IsRegular.le {d : ℕ} {G : Graph n} (hG : IsRegular d G) (hn : 0 < n) : d ≤ n := by
  have h := card_le_card (show colCells G ⟨0, hn⟩ ⊆ colCells univ ⟨0, hn⟩ from
    fun p ↦ by simp [colCells])
  rwa [hG.1, card_colCells_univ] at h

open scoped Classical in
/-- The number of Latin rectangles as a count of rectangles of permutations. -/
theorem L_eq_card_filter (m n : ℕ) :
    Erdos725.L m n = (univ.filter fun R : PRect m n ↦ IsLatin R).card := by
  rw [← card_Om_zero]
  congr 1
  ext R
  simp [mem_Om, Avoids]

/-- **Lemma (rectangles and decompositions).** `L(d, n) = ∑_{B ∈ 𝒢_d} f(B)`. -/
theorem L_eq_sum_decompCount (d n : ℕ) :
    Erdos725.L d n = ∑ B ∈ regGraphs n d, decompCount d B := by
  classical
  rw [L_eq_card_filter, card_eq_sum_card_fiberwise (f := supp) (t := regGraphs n d)]
  · refine sum_congr rfl fun B _ ↦ ?_
    rw [decompCount, decomps, filter_filter]
  · intro R hR
    exact mem_regGraphs.mpr (isRegular_supp (mem_filter.mp hR).2)

/-- **Duality, second identity.** `L(n - d, n) = ∑_{B ∈ 𝒢_d} f(Bᶜ)`. -/
theorem L_eq_sum_decompCount_compl {d n : ℕ} (hd : d ≤ n) :
    Erdos725.L (n - d) n = ∑ B ∈ regGraphs n d, decompCount (n - d) Bᶜ := by
  classical
  rw [L_eq_sum_decompCount]
  refine sum_nbij' (fun G ↦ Gᶜ) (fun B ↦ Bᶜ) ?_ ?_ ?_ ?_ ?_
  · intro G hG
    have := (mem_regGraphs.mp hG).compl
    rw [Nat.sub_sub_self hd] at this
    exact mem_regGraphs.mpr this
  · intro B hB
    exact mem_regGraphs.mpr (mem_regGraphs.mp hB).compl
  · intro G _; exact compl_compl G
  · intro B _; exact compl_compl B
  · intro G _; rw [compl_compl]

/-- Stacking two rectangles gives a Latin rectangle if and only if both are Latin and their
supports are disjoint. -/
theorem isLatin_append {a b : ℕ} (T : PRect a n) (B : PRect b n) :
    IsLatin (Fin.append T B) ↔ IsLatin T ∧ IsLatin B ∧ Disjoint (supp T) (supp B) := by
  constructor
  · intro h
    refine ⟨fun c r r' hr ↦ ?_, fun c r r' hr ↦ ?_, ?_⟩
    · have := @h c (Fin.castAdd b r) (Fin.castAdd b r') (by simpa using hr)
      exact Fin.castAdd_injective a b this
    · have := @h c (Fin.natAdd a r) (Fin.natAdd a r') (by simpa using hr)
      exact Fin.natAdd_injective b a this
    · rw [Finset.disjoint_left]
      rintro p hp hp'
      obtain ⟨r, hr⟩ := mem_supp.mp hp
      obtain ⟨r', hr'⟩ := mem_supp.mp hp'
      have := @h p.1 (Fin.castAdd b r) (Fin.natAdd a r') (by simp [hr, hr'])
      have hv := congrArg Fin.val this
      simp at hv
      omega
  · rintro ⟨hT, hB, hd⟩ c i j hij
    rw [Finset.disjoint_left] at hd
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        exact congrArg _ (hT c (by simpa using hij))
      | right j =>
        exfalso
        simp only [Fin.append_left, Fin.append_right] at hij
        exact hd ((mem_supp (p := (c, T i c))).mpr ⟨i, rfl⟩) (mem_supp.mpr ⟨j, hij.symm⟩)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        exfalso
        simp only [Fin.append_left, Fin.append_right] at hij
        exact hd ((mem_supp (p := (c, T j c))).mpr ⟨j, rfl⟩) (mem_supp.mpr ⟨i, hij⟩)
      | right j =>
        exact congrArg _ (hB c (by simpa using hij))

/-- For Latin rectangles with `a` and `b` rows and `a + b` columns, disjoint supports are
complementary. -/
theorem disjoint_supp_iff {a b : ℕ} {T : PRect a (a + b)} {B : PRect b (a + b)}
    (hT : IsLatin T) (hB : IsLatin B) :
    Disjoint (supp T) (supp B) ↔ supp T = (supp B)ᶜ := by
  constructor
  · intro h
    refine eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
    · exact mem_compl.mpr fun hp' ↦ (Finset.disjoint_left.mp h) hp hp'
    · rw [(isRegular_supp hT).card_eq, (isRegular_supp hB).compl.card_eq]
      simp
  · intro h
    rw [h]
    exact disjoint_compl_left

/-- **Duality, third identity.** `L(n, n) = ∑_{B ∈ 𝒢_b} f(B) f(Bᶜ)` for `n = a + b`. -/
theorem L_square_eq_sum (a b : ℕ) :
    Erdos725.L (a + b) (a + b)
      = ∑ B ∈ regGraphs (a + b) b, decompCount b B * decompCount a Bᶜ := by
  classical
  rw [L_eq_card_filter]
  have h1 : (univ.filter fun R : PRect (a + b) (a + b) ↦ IsLatin R).card
      = (univ.filter fun p : PRect a (a + b) × PRect b (a + b) ↦
          IsLatin p.1 ∧ IsLatin p.2 ∧ Disjoint (supp p.1) (supp p.2)).card := by
    symm
    refine card_bij (fun p _ ↦ Fin.append p.1 p.2) ?_ ?_ ?_
    · intro p hp
      simpa [isLatin_append] using hp
    · intro p _ q _ h
      exact (Fin.appendEquiv a b).injective h
    · intro R hR
      obtain ⟨p, rfl⟩ := (Fin.appendEquiv a b).surjective R
      refine ⟨p, ?_, rfl⟩
      have : IsLatin (Fin.append p.1 p.2) := (mem_filter.mp hR).2
      simpa [isLatin_append] using this
  rw [h1, card_eq_sum_card_fiberwise (f := fun p ↦ supp p.2) (t := regGraphs (a + b) b)]
  · refine sum_congr rfl fun B _ ↦ ?_
    rw [decompCount, decompCount, mul_comm, ← card_product]
    congr 1
    ext ⟨T, Bo⟩
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_decomps]
    constructor
    · rintro ⟨⟨hT, hB, hd⟩, rfl⟩
      exact ⟨⟨hT, (disjoint_supp_iff hT hB).mp hd⟩, hB, rfl⟩
    · rintro ⟨⟨hT, hs⟩, hB, rfl⟩
      exact ⟨⟨hT, hB, (disjoint_supp_iff hT hB).mpr hs⟩, rfl⟩
  · intro p hp
    exact mem_regGraphs.mpr (isRegular_supp (mem_filter.mp hp).2.2.1)

/-- Cells `(a, x)`, `(b, y)` of `G` form a switchable pair: `a ≠ b`, `x ≠ y`, and `(a, y)`,
`(b, x)` are not cells of `G`. -/
def Switchable (G : Graph n) (a b x y : Fin n) : Prop :=
  a ≠ b ∧ x ≠ y ∧ (a, x) ∈ G ∧ (b, y) ∈ G ∧ (a, y) ∉ G ∧ (b, x) ∉ G

/-- The switch of `G` on the cells `(a, x)`, `(b, y)`: they are replaced by `(a, y)`, `(b, x)`. -/
def switch (G : Graph n) (a b x y : Fin n) : Graph n :=
  (G \ {(a, x), (b, y)}) ∪ {(a, y), (b, x)}

end Erdos725Proof
