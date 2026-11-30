import Erdos725Proof.Identities

/-!
# The pairing model for regular bipartite graphs

A *pairing* is a permutation `σ` of the set of points `Fin n × Fin j`. The point `p` gives the
edge `edge σ p = (p.1, (σ p).1)` between the column `p.1` and the symbol `(σ p).1`. A pairing is
*simple* if `edge σ` is injective; its edges then form a `j`-regular bipartite graph.

* `card_fibre`: every `j`-regular graph is the graph of exactly `(j!)^(2n)` pairings.
* `card_simple`: the number of simple pairings is `(j!)^(2n)` times the number of `j`-regular
  graphs.
-/

open Finset

namespace Erdos725Proof

namespace Pairing

variable {n j : ℕ}

/-- The points of the pairing model: `j` points for each of the `n` vertices. -/
abbrev Pt (n j : ℕ) := Fin n × Fin j

/-- The edge (column, symbol) given by the point `p` in the pairing `σ`. -/
def edge (σ : Equiv.Perm (Pt n j)) (p : Pt n j) : Fin n × Fin n := (p.1, (σ p).1)

/-- The graph of a pairing: the set of its edges. -/
def graph (σ : Equiv.Perm (Pt n j)) : Graph n := univ.image (edge σ)

/-- The symbols adjacent to the column `c`. -/
def nbrS (G : Graph n) (c : Fin n) : Finset (Fin n) := univ.filter fun s ↦ (c, s) ∈ G

/-- The columns adjacent to the symbol `s`. -/
def nbrC (G : Graph n) (s : Fin n) : Finset (Fin n) := univ.filter fun c ↦ (c, s) ∈ G

theorem card_nbrS (G : Graph n) (c : Fin n) : (nbrS G c).card = (colCells G c).card := by
  refine card_bij (fun s _ ↦ (c, s)) ?_ ?_ ?_
  · intro s hs
    simpa [nbrS, colCells] using hs
  · intro s _ s' _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨c', s⟩ h
    simp only [colCells, mem_filter] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨s, by simpa [nbrS] using h1, rfl⟩

theorem card_nbrC (G : Graph n) (s : Fin n) : (nbrC G s).card = (symCells G s).card := by
  refine card_bij (fun c _ ↦ (c, s)) ?_ ?_ ?_
  · intro c hc
    simpa [nbrC, symCells] using hc
  · intro c _ c' _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨c, s'⟩ h
    simp only [symCells, mem_filter] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨c, by simpa [nbrC] using h1, rfl⟩

/-- The number of injective maps from `Fin j` into a set with `j` elements is `j!`. -/
theorem card_inj_into {β : Type*} [DecidableEq β] [Fintype β] (S : Finset β) (hS : S.card = j) :
    (univ.filter fun f : Fin j → β ↦ Function.Injective f ∧ ∀ i, f i ∈ S).card
      = j.factorial := by
  classical
  have h : Fintype.card (Fin j ↪ S) = j.factorial := by
    rw [Fintype.card_embedding_eq]
    simp [hS, Nat.descFactorial_self]
  rw [← h, ← Finset.card_univ]
  symm
  refine card_bij (fun e _ ↦ fun i ↦ (e i : β)) ?_ ?_ ?_
  · intro e _
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun i i' hi ↦ e.injective (Subtype.ext hi), fun i ↦ (e i).2⟩
  · intro e _ e' _ he
    ext i
    exact congrFun he i
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf
    exact ⟨⟨fun i ↦ ⟨f i, hf.2 i⟩, fun i i' hi ↦ hf.1 (Subtype.ext_iff.mp hi)⟩, mem_univ _, rfl⟩

/-- An injective map from `Fin j` into a set with `j` elements is onto. -/
theorem exists_of_inj_into {β : Type*} [DecidableEq β] {S : Finset β} (hS : S.card = j)
    {f : Fin j → β} (hf : Function.Injective f) (hfS : ∀ i, f i ∈ S) {x : β} (hx : x ∈ S) :
    ∃ i, f i = x := by
  have h : univ.image f = S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      exact hfS i
    · rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin, hS]
  rw [← h] at hx
  obtain ⟨i, -, hi⟩ := mem_image.mp hx
  exact ⟨i, hi⟩

theorem card_pt : Fintype.card (Pt n j) = n * j := by simp

/-- If the graph of `σ` is `j`-regular then `σ` is simple. -/
theorem edge_injective_of_graph {σ : Equiv.Perm (Pt n j)} {G : Graph n} (hG : IsRegular j G)
    (h : graph σ = G) : Function.Injective (edge σ) := by
  have h1 : (univ.image (edge σ)).card = (univ : Finset (Pt n j)).card := by
    change (graph σ).card = _
    rw [h, hG.card_eq, card_univ, card_pt]
  exact fun p q hpq ↦ card_image_iff.mp h1 (mem_univ _) (mem_univ _) hpq

/-- The graph of a simple pairing is `j`-regular. -/
theorem isRegular_graph {σ : Equiv.Perm (Pt n j)} (hσ : Function.Injective (edge σ)) :
    IsRegular j (graph σ) := by
  constructor
  · intro c
    have h : colCells (graph σ) c = univ.image fun i : Fin j ↦ edge σ (c, i) := by
      ext ⟨c', s⟩
      simp only [colCells, graph, mem_filter, mem_image, mem_univ, true_and, edge, Prod.mk.injEq,
        Prod.exists]
      constructor
      · rintro ⟨⟨a, i, rfl, h2⟩, rfl⟩
        exact ⟨i, rfl, h2⟩
      · rintro ⟨i, rfl, h2⟩
        exact ⟨⟨c, i, rfl, h2⟩, rfl⟩
    rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i i' hi
    exact (Prod.mk.inj (hσ hi)).2
  · intro s
    have h : symCells (graph σ) s = univ.image fun i : Fin j ↦ edge σ (σ.symm (s, i)) := by
      ext ⟨c, s'⟩
      simp only [symCells, graph, mem_filter, mem_image, mem_univ, true_and, edge, Prod.mk.injEq,
        Equiv.apply_symm_apply]
      constructor
      · rintro ⟨⟨p, rfl, h2⟩, rfl⟩
        refine ⟨(σ p).2, ?_, rfl⟩
        rw [← h2, Prod.mk.eta, Equiv.symm_apply_apply]
      · rintro ⟨i, rfl, rfl⟩
        exact ⟨⟨σ.symm (s, i), rfl, by simp⟩, rfl⟩
    rw [h, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i i' hi
    have := σ.symm.injective (hσ hi)
    exact (Prod.mk.inj this).2

open scoped Classical in
/-- **Fibres of the pairing model.** A `j`-regular bipartite graph on `n + n` vertices is the
graph of exactly `(j!)^(2n)` pairings. -/
theorem card_fibre {G : Graph n} (hG : IsRegular j G) :
    (univ.filter fun σ : Equiv.Perm (Pt n j) ↦ graph σ = G).card = j.factorial ^ (2 * n) := by
  set A : Finset (Fin n → Fin j → Fin n) :=
    Fintype.piFinset fun c ↦ univ.filter fun f : Fin j → Fin n ↦
      Function.Injective f ∧ ∀ i, f i ∈ nbrS G c with hA
  set B : Finset (Fin n → Fin j → Fin n) :=
    Fintype.piFinset fun s ↦ univ.filter fun f : Fin j → Fin n ↦
      Function.Injective f ∧ ∀ i, f i ∈ nbrC G s with hB
  have hcA : A.card = j.factorial ^ n := by
    rw [hA, Fintype.card_piFinset]
    rw [prod_congr rfl fun c _ ↦ card_inj_into _ ((card_nbrS G c).trans (hG.1 c))]
    simp
  have hcB : B.card = j.factorial ^ n := by
    rw [hB, Fintype.card_piFinset]
    rw [prod_congr rfl fun s _ ↦ card_inj_into _ ((card_nbrC G s).trans (hG.2 s))]
    simp
  have hAB : (A ×ˢ B).card = j.factorial ^ (2 * n) := by
    rw [card_product, hcA, hcB, two_mul, pow_add]
  have memA : ∀ a, a ∈ A ↔ ∀ c, Function.Injective (a c) ∧ ∀ i, (c, a c i) ∈ G := by
    intro a
    simp [hA, Fintype.mem_piFinset, nbrS]
  have memB : ∀ b, b ∈ B ↔ ∀ s, Function.Injective (b s) ∧ ∀ i, (b s i, s) ∈ G := by
    intro b
    simp [hB, Fintype.mem_piFinset, nbrC]
  rw [← hAB]
  refine card_bij
    (fun σ _ ↦ (fun c i ↦ (σ (c, i)).1, fun s i ↦ (σ.symm (s, i)).1)) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    have hinj := edge_injective_of_graph hG hσ
    have hmem : ∀ p, edge σ p ∈ G := fun p ↦ by
      rw [← hσ]; exact mem_image_of_mem _ (mem_univ _)
    rw [mem_product, memA, memB]
    refine ⟨fun c ↦ ⟨fun i i' hi ↦ ?_, fun i ↦ hmem (c, i)⟩, fun s ↦ ⟨fun i i' hi ↦ ?_, fun i ↦ ?_⟩⟩
    · have : edge σ (c, i) = edge σ (c, i') := Prod.ext rfl hi
      exact (Prod.mk.inj (hinj this)).2
    · have : edge σ (σ.symm (s, i)) = edge σ (σ.symm (s, i')) := by
        simp only [edge, Equiv.apply_symm_apply]
        exact Prod.ext hi rfl
      exact (Prod.mk.inj (σ.symm.injective (hinj this))).2
    · have := hmem (σ.symm (s, i))
      simpa [edge] using this
  · intro σ hσ τ hτ h
    simp only [mem_filter, mem_univ, true_and] at hσ hτ
    have hinj := edge_injective_of_graph hG hτ
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext1 p
    obtain ⟨c, i⟩ := p
    have e1 : (σ (c, i)).1 = (τ (c, i)).1 := congrFun (congrFun h1 c) i
    have e2 := congrFun (congrFun h2 (σ (c, i)).1) (σ (c, i)).2
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at e2
    -- `e2 : c = (τ.symm (σ (c, i))).1`
    have e3 : edge τ (τ.symm (σ (c, i))) = edge τ (c, i) := by
      simp only [edge, Equiv.apply_symm_apply]
      exact Prod.ext e2.symm e1
    have e4 := hinj e3
    rw [Equiv.symm_apply_eq] at e4
    exact e4
  · rintro ⟨a, b⟩ hab
    rw [mem_product, memA, memB] at hab
    obtain ⟨ha, hb⟩ := hab
    have exB : ∀ p : Pt n j, ∃ i', b (a p.1 p.2) i' = p.1 := fun p ↦
      exists_of_inj_into ((card_nbrC G _).trans (hG.2 _)) (hb _).1
        (fun i ↦ by simpa [nbrC] using (hb (a p.1 p.2)).2 i)
        (by simpa [nbrC] using (ha p.1).2 p.2)
    have exA : ∀ q : Pt n j, ∃ i, a (b q.1 q.2) i = q.1 := fun q ↦
      exists_of_inj_into ((card_nbrS G _).trans (hG.1 _)) (ha _).1
        (fun i ↦ by simpa [nbrS] using (ha (b q.1 q.2)).2 i)
        (by simpa [nbrS] using (hb q.1).2 q.2)
    choose fB hfB using exB
    choose fA hfA using exA
    let F : Pt n j → Pt n j := fun p ↦ (a p.1 p.2, fB p)
    let F' : Pt n j → Pt n j := fun q ↦ (b q.1 q.2, fA q)
    have hl : Function.LeftInverse F' F := by
      intro p
      have h1 : b (a p.1 p.2) (fB p) = p.1 := hfB p
      have h2 : a (b (a p.1 p.2) (fB p)) (fA (F p)) = a p.1 p.2 := hfA (F p)
      refine Prod.ext h1 ?_
      rw [h1] at h2
      exact (ha p.1).1 h2
    have hr : Function.RightInverse F' F := by
      intro q
      have h1 : a (b q.1 q.2) (fA q) = q.1 := hfA q
      have h2 : b (a (b q.1 q.2) (fA q)) (fB (F' q)) = b q.1 q.2 := hfB (F' q)
      refine Prod.ext h1 ?_
      rw [h1] at h2
      exact (hb q.1).1 h2
    let σ : Equiv.Perm (Pt n j) := ⟨F, F', hl, hr⟩
    have hedge : ∀ p, edge σ p = (p.1, a p.1 p.2) := fun p ↦ rfl
    refine ⟨σ, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    have hinj : Function.Injective (edge σ) := by
      intro p q hpq
      rw [hedge, hedge] at hpq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
      refine Prod.ext h1 ?_
      rw [← h1] at h2
      exact (ha p.1).1 h2
    refine eq_of_subset_of_card_le ?_ ?_
    · intro e he
      obtain ⟨p, -, rfl⟩ := mem_image.mp he
      rw [hedge]
      exact (ha p.1).2 p.2
    · rw [graph, card_image_of_injective _ hinj, card_univ, card_pt, hG.card_eq]

open scoped Classical in
/-- The simple pairings. -/
noncomputable def simple (n j : ℕ) : Finset (Equiv.Perm (Pt n j)) :=
  univ.filter fun σ ↦ Function.Injective (edge σ)

/-- **Counting by the pairing model.** The number of simple pairings is `(j!)^(2n)` times the
number of `j`-regular bipartite graphs on `n + n` vertices. -/
theorem card_simple (n j : ℕ) :
    (simple n j).card = (regGraphs n j).card * j.factorial ^ (2 * n) := by
  classical
  have hmaps : ∀ σ ∈ simple n j, graph σ ∈ regGraphs n j := by
    intro σ hσ
    rw [mem_regGraphs]
    exact isRegular_graph (by simpa [simple] using hσ)
  rw [card_eq_sum_card_fiberwise hmaps]
  have h : ∀ G ∈ regGraphs n j, ((simple n j).filter fun σ ↦ graph σ = G).card
      = j.factorial ^ (2 * n) := by
    intro G hG
    rw [mem_regGraphs] at hG
    rw [← card_fibre hG]
    congr 1
    ext σ
    simp only [simple, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact edge_injective_of_graph hG
  rw [sum_congr rfl h, sum_const, smul_eq_mul]

end Pairing

end Erdos725Proof
