import Erdos725Proof.Identities

/-!
# Bipartite graphs with a given degree sequence

`degGraphs s t` is the set of bipartite graphs on `n + n` vertices in which column `a` has degree
`s a` and symbol `v` has degree `t v`; `degCount s t` is its cardinality, the quantity
$\mathcal N(\mathbf s,\mathbf t)$ of Liebenau–Wormald (arXiv:2006.15797, cited as LW).

* `regGraphs_eq_degGraphs`: `d`-regular graphs are the graphs with constant degree sequence.
* `sum_degCount`: the numbers `degCount s t` over all degree sequences add up to `C(n², m)`.
* `degCount_swap`: `degCount s t = degCount t s`.
* `card_insert_filter`: the edge-removal bijection behind LW Lemma 2.3.

This file is not used by `erdos725_statement`: the count of dense regular graphs is taken from
the Goel–Sah formalisation of Liebenau–Wormald (`RegDenseInput.lean`).
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

/-- The degree of column `a` in `G`. -/
def colDeg (G : Graph n) (a : Fin n) : ℕ := (colCells G a).card

/-- The degree of symbol `v` in `G`. -/
def symDeg (G : Graph n) (v : Fin n) : ℕ := (symCells G v).card

theorem colDeg_eq_card_filter (G : Graph n) (a : Fin n) :
    colDeg G a = (univ.filter fun v ↦ (a, v) ∈ G).card := by
  refine card_nbij' Prod.snd (fun v ↦ (a, v)) ?_ ?_ ?_ ?_
  · rintro ⟨c, v⟩ h
    simp only [colCells, coe_filter, Set.mem_ofPred_eq] at h
    obtain ⟨h, rfl⟩ := h
    simpa using h
  · intro v h
    simpa [colCells] using h
  · rintro ⟨c, v⟩ h
    simp only [colCells, coe_filter, Set.mem_ofPred_eq] at h
    simp [h.2]
  · intro v _
    rfl

theorem symDeg_eq_card_filter (G : Graph n) (v : Fin n) :
    symDeg G v = (univ.filter fun a ↦ (a, v) ∈ G).card := by
  refine card_nbij' Prod.fst (fun a ↦ (a, v)) ?_ ?_ ?_ ?_
  · rintro ⟨a, w⟩ h
    simp only [symCells, coe_filter, Set.mem_ofPred_eq] at h
    obtain ⟨h, rfl⟩ := h
    simpa using h
  · intro a h
    simpa [symCells] using h
  · rintro ⟨a, w⟩ h
    simp only [symCells, coe_filter, Set.mem_ofPred_eq] at h
    simp [h.2]
  · intro a _
    rfl

theorem sum_colDeg (G : Graph n) : ∑ a, colDeg G a = G.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
  rfl

theorem sum_symDeg (G : Graph n) : ∑ v, symDeg G v = G.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ ↦ mem_univ _)]
  rfl

theorem colDeg_insert {G : Graph n} {a v : Fin n} (h : (a, v) ∉ G) :
    colDeg (insert (a, v) G) = colDeg G + Pi.single a 1 := by
  classical
  funext c
  simp only [colDeg, colCells, Pi.add_apply]
  by_cases hc : a = c
  · subst hc
    rw [filter_insert, if_pos rfl, card_insert_of_notMem (by simp [h])]
    simp
  · rw [filter_insert, if_neg hc, Pi.single_eq_of_ne' hc]
    simp

theorem symDeg_insert {G : Graph n} {a v : Fin n} (h : (a, v) ∉ G) :
    symDeg (insert (a, v) G) = symDeg G + Pi.single v 1 := by
  classical
  funext c
  simp only [symDeg, symCells, Pi.add_apply]
  by_cases hc : v = c
  · subst hc
    rw [filter_insert, if_pos rfl, card_insert_of_notMem (by simp [h])]
    simp
  · rw [filter_insert, if_neg hc, Pi.single_eq_of_ne' hc]
    simp

/-- `G` has column degrees `s` and symbol degrees `t`. -/
def HasDegrees (s t : Fin n → ℕ) (G : Graph n) : Prop := colDeg G = s ∧ symDeg G = t

open scoped Classical in
/-- The set of bipartite graphs with degree sequence `(s, t)`. -/
noncomputable def degGraphs (s t : Fin n → ℕ) : Finset (Graph n) := univ.filter (HasDegrees s t)

theorem mem_degGraphs {s t : Fin n → ℕ} {G : Graph n} :
    G ∈ degGraphs s t ↔ colDeg G = s ∧ symDeg G = t := by
  classical simp [degGraphs, HasDegrees]

/-- The number $\mathcal N(\mathbf s,\mathbf t)$ of bipartite graphs with degree sequence
`(s, t)`. -/
noncomputable def degCount (s t : Fin n → ℕ) : ℕ := (degGraphs s t).card

/-- The `d`-regular graphs are the graphs with all degrees equal to `d`. -/
theorem regGraphs_eq_degGraphs (n d : ℕ) :
    regGraphs n d = degGraphs (fun _ : Fin n ↦ d) (fun _ ↦ d) := by
  ext G
  rw [mem_regGraphs, mem_degGraphs]
  simp only [IsRegular, colDeg, symDeg, funext_iff]

theorem card_regGraphs_eq_degCount (n d : ℕ) :
    (regGraphs n d).card = degCount (fun _ : Fin n ↦ d) (fun _ ↦ d) := by
  rw [regGraphs_eq_degGraphs, degCount]

/-- Every graph with `m` cells has exactly one degree sequence: if the finite set `D` contains
the degree sequences of all graphs with `m` cells and only sequences with `∑ s = m`, then
`∑_{(s,t) ∈ D} 𝒩(s,t) = C(n², m)`. -/
theorem sum_degCount (m : ℕ) (D : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
    (hD : ∀ G : Graph n, G.card = m → (colDeg G, symDeg G) ∈ D)
    (hm : ∀ p ∈ D, ∑ a, p.1 a = m) :
    ∑ p ∈ D, degCount p.1 p.2 = (n * n).choose m := by
  classical
  have h1 : (powersetCard m (univ : Graph n)).card = (n * n).choose m := by
    rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← h1, card_eq_sum_card_fiberwise (f := fun G : Graph n ↦ (colDeg G, symDeg G)) (t := D)
    (fun G hG ↦ hD G (mem_powersetCard.mp hG).2)]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [degCount]
  congr 1
  ext G
  simp only [mem_degGraphs, mem_filter, mem_powersetCard, subset_univ, true_and, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1, h2⟩
    rw [← sum_colDeg, h1, hm p hp]
  · exact fun h ↦ h.2

/-- The transpose of a graph. -/
def transpose (G : Graph n) : Graph n := G.map (Equiv.prodComm _ _).toEmbedding

theorem mem_transpose {G : Graph n} {a v : Fin n} : (a, v) ∈ transpose G ↔ (v, a) ∈ G := by
  simp only [transpose, mem_map_equiv]
  rfl

theorem transpose_transpose (G : Graph n) : transpose (transpose G) = G := by
  ext ⟨a, v⟩
  simp [mem_transpose]

theorem colDeg_transpose (G : Graph n) : colDeg (transpose G) = symDeg G := by
  funext a
  rw [colDeg_eq_card_filter, symDeg_eq_card_filter]
  simp [mem_transpose]

theorem symDeg_transpose (G : Graph n) : symDeg (transpose G) = colDeg G := by
  funext a
  rw [colDeg_eq_card_filter, symDeg_eq_card_filter]
  simp [mem_transpose]

/-- Exchanging the two sides: `𝒩(s, t) = 𝒩(t, s)`. -/
theorem degCount_swap (s t : Fin n → ℕ) : degCount s t = degCount t s := by
  refine card_nbij' transpose transpose ?_ ?_ ?_ ?_
  · intro G hG
    have := mem_degGraphs.mp hG
    exact mem_degGraphs.mpr ⟨by rw [colDeg_transpose, this.2], by rw [symDeg_transpose, this.1]⟩
  · intro G hG
    have := mem_degGraphs.mp hG
    exact mem_degGraphs.mpr ⟨by rw [colDeg_transpose, this.2], by rw [symDeg_transpose, this.1]⟩
  · exact fun G _ ↦ transpose_transpose G
  · exact fun G _ ↦ transpose_transpose G

open scoped Classical in
/-- **Edge removal.** Removing the cell `(a, v)` is a bijection from the graphs with degree
sequence `(s + e_a, t + e_v)` that contain `(a, v)` to the graphs with degree sequence `(s, t)`
that do not; `Q` is any property of the smaller graph. -/
theorem card_insert_filter (s t : Fin n → ℕ) (a v : Fin n) (Q : Graph n → Prop) :
    ((degGraphs (s + Pi.single a 1) (t + Pi.single v 1)).filter
        fun G ↦ (a, v) ∈ G ∧ Q (G.erase (a, v))).card
      = ((degGraphs s t).filter fun G ↦ (a, v) ∉ G ∧ Q G).card := by
  refine card_nbij' (fun G ↦ G.erase (a, v)) (fun G ↦ insert (a, v) G) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_degGraphs] at hG ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hG
    have hi : insert (a, v) (G.erase (a, v)) = G := insert_erase h3
    have hn : (a, v) ∉ G.erase (a, v) := notMem_erase _ _
    have e1 := colDeg_insert hn
    have e2 := symDeg_insert hn
    rw [hi] at e1 e2
    exact ⟨⟨add_right_cancel (e1.symm.trans h1), add_right_cancel (e2.symm.trans h2)⟩, hn, h4⟩
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq, mem_degGraphs] at hG ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hG
    refine ⟨⟨by rw [colDeg_insert h3, h1], by rw [symDeg_insert h3, h2]⟩, mem_insert_self _ _, ?_⟩
    rwa [erase_insert h3]
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq] at hG
    exact insert_erase hG.2.1
  · intro G hG
    simp only [coe_filter, Set.mem_ofPred_eq] at hG
    exact erase_insert hG.2.1

end Erdos725Proof
