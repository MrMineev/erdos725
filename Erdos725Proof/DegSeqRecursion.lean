import Erdos725Proof.DegSeq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exact recursions for graphs with given degrees

The exact identities of Liebenau–Wormald (arXiv:2006.15797, cited as LW), Section 2, for bipartite
graphs on `n + n` vertices. LW write the recursions with `𝐝 − 𝐞_a`; here they are stated
additively (with `s + e_a`), where `e_a = Pi.single a 1`.

* `edgeCount s t a v` — the number $\mathcal N_{av}$ of graphs with degrees `(s, t)` containing the
  cell `(a, v)`; `pathCount s t a v b` — the number $\mathcal N_{av,bv}$ of those containing
  `(a, v)` and `(b, v)`.
* `edgeCount_add`, `pathCount_add`: LW Lemma 2.3.
* `sum_edgeCount_col`, `sum_edgeCount_sym`: degree sums.
* `edgeCount_sub_pathCount`, `ratio_counting`, `ratio_mul`: LW Proposition 2.8(b).
* `pathProb_mul`: LW Proposition 2.8(c).
* `edge_recursion_counting`: LW Proposition 2.8(a), counting form.

This file is not used by `erdos725_statement`: the count of dense regular graphs is taken from
the Goel–Sah formalisation of Liebenau–Wormald (`RegDenseInput.lean`).
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

open scoped Classical in
/-- The number $\mathcal N_{av}(\mathbf s,\mathbf t)$ of graphs with degree sequence `(s, t)`
containing the cell `(a, v)`. -/
noncomputable def edgeCount (s t : Fin n → ℕ) (a v : Fin n) : ℕ :=
  ((degGraphs s t).filter fun G ↦ (a, v) ∈ G).card

open scoped Classical in
/-- The number $\mathcal N_{av,bv}(\mathbf s,\mathbf t)$ of graphs with degree sequence `(s, t)`
containing the cells `(a, v)` and `(b, v)`. -/
noncomputable def pathCount (s t : Fin n → ℕ) (a v b : Fin n) : ℕ :=
  ((degGraphs s t).filter fun G ↦ (a, v) ∈ G ∧ (b, v) ∈ G).card

theorem edgeCount_le (s t : Fin n → ℕ) (a v : Fin n) : edgeCount s t a v ≤ degCount s t :=
  card_filter_le _ _

theorem pathCount_comm (s t : Fin n → ℕ) (a v b : Fin n) :
    pathCount s t a v b = pathCount s t b v a := by
  simp only [pathCount, and_comm]

theorem pathCount_le (s t : Fin n → ℕ) (a v b : Fin n) :
    pathCount s t a v b ≤ edgeCount s t b v := by
  classical
  exact card_le_card fun G hG ↦ by
    simp only [mem_filter] at hG ⊢
    exact ⟨hG.1, hG.2.2⟩

/-- **LW Lemma 2.3.** $\mathcal N_{av}(\mathbf s+\mathbf e_a,\mathbf t+\mathbf e_v)
+\mathcal N_{av}(\mathbf s,\mathbf t)=\mathcal N(\mathbf s,\mathbf t)$: removing the cell
`(a, v)` is a bijection onto the graphs with degrees `(s, t)` not containing it. -/
theorem edgeCount_add (s t : Fin n → ℕ) (a v : Fin n) :
    edgeCount (s + Pi.single a 1) (t + Pi.single v 1) a v + edgeCount s t a v = degCount s t := by
  classical
  have h := card_insert_filter s t a v fun _ ↦ True
  simp only [and_true] at h
  rw [edgeCount, h, edgeCount, degCount, add_comm]
  exact card_filter_add_card_filter_not _

/-- **LW Lemma 2.3, with a second cell.** For `a ≠ b`,
$\mathcal N_{av,bv}(\mathbf s+\mathbf e_a,\mathbf t+\mathbf e_v)
+\mathcal N_{av,bv}(\mathbf s,\mathbf t)=\mathcal N_{bv}(\mathbf s,\mathbf t)$. -/
theorem pathCount_add (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) (v : Fin n) :
    pathCount (s + Pi.single a 1) (t + Pi.single v 1) a v b + pathCount s t a v b
      = edgeCount s t b v := by
  classical
  have h := card_insert_filter s t a v fun G ↦ (b, v) ∈ G
  have hne : (b, v) ≠ (a, v) := fun h ↦ hab (Prod.ext_iff.mp h).1.symm
  simp only [mem_erase, ne_eq, hne, not_false_eq_true, true_and] at h
  have e : (((degGraphs s t).filter fun G ↦ (b, v) ∈ G).filter fun G ↦ (a, v) ∈ G).card
      + (((degGraphs s t).filter fun G ↦ (b, v) ∈ G).filter fun G ↦ (a, v) ∉ G).card
      = ((degGraphs s t).filter fun G ↦ (b, v) ∈ G).card := card_filter_add_card_filter_not _
  simp only [filter_filter] at e
  rw [pathCount, h, pathCount, edgeCount, add_comm]
  simp only [and_comm] at e ⊢
  convert e using 3
  ext G
  simp only [mem_filter]

/-- Degree sum at a column: $\sum_v\mathcal N_{av}(\mathbf s,\mathbf t)=s_a\,\mathcal N$. -/
theorem sum_edgeCount_col (s t : Fin n → ℕ) (a : Fin n) :
    ∑ v, edgeCount s t a v = s a * degCount s t := by
  classical
  simp only [edgeCount, card_filter]
  rw [sum_comm]
  have : ∀ G ∈ degGraphs s t, (∑ v, if (a, v) ∈ G then 1 else 0) = s a := by
    intro G hG
    rw [← card_filter, ← colDeg_eq_card_filter, (mem_degGraphs.mp hG).1]
  rw [sum_congr rfl this, sum_const, smul_eq_mul, degCount, mul_comm]

/-- Degree sum at a symbol: $\sum_a\mathcal N_{av}(\mathbf s,\mathbf t)=t_v\,\mathcal N$. -/
theorem sum_edgeCount_sym (s t : Fin n → ℕ) (v : Fin n) :
    ∑ a, edgeCount s t a v = t v * degCount s t := by
  classical
  simp only [edgeCount, card_filter]
  rw [sum_comm]
  have : ∀ G ∈ degGraphs s t, (∑ a, if (a, v) ∈ G then 1 else 0) = t v := by
    intro G hG
    rw [← card_filter, ← symDeg_eq_card_filter, (mem_degGraphs.mp hG).2]
  rw [sum_congr rfl this, sum_const, smul_eq_mul, degCount, mul_comm]

open scoped Classical in
/-- The number of graphs with degrees `(s + e_a, t)` containing `(a, v)` and not `(b, v)`. -/
theorem card_filter_mem_notMem (s t : Fin n → ℕ) (a b v : Fin n) :
    ((degGraphs (s + Pi.single a 1) t).filter fun G ↦ (a, v) ∈ G ∧ (b, v) ∉ G).card
      + pathCount (s + Pi.single a 1) t a v b = edgeCount (s + Pi.single a 1) t a v := by
  have e : (((degGraphs (s + Pi.single a 1) t).filter fun G ↦ (a, v) ∈ G).filter
        fun G ↦ (b, v) ∈ G).card
      + (((degGraphs (s + Pi.single a 1) t).filter fun G ↦ (a, v) ∈ G).filter
        fun G ↦ (b, v) ∉ G).card
      = ((degGraphs (s + Pi.single a 1) t).filter fun G ↦ (a, v) ∈ G).card :=
    card_filter_add_card_filter_not _
  simp only [filter_filter] at e
  rw [pathCount, edgeCount, add_comm]
  exact e

open scoped Classical in
/-- Moving the cell `(a, v)` to `(b, v)` is a bijection. -/
theorem card_move (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) (v : Fin n) :
    ((degGraphs (s + Pi.single a 1) t).filter fun G ↦ (a, v) ∈ G ∧ (b, v) ∉ G).card
      = ((degGraphs (s + Pi.single b 1) t).filter fun G ↦ (b, v) ∈ G ∧ (a, v) ∉ G).card := by
  rcases Nat.eq_zero_or_pos (t v) with h0 | hpos
  · have key : ∀ (s' : Fin n → ℕ) (c : Fin n) (G : Graph n), G ∈ degGraphs s' t → (c, v) ∉ G := by
      intro s' c G hG h
      have h1 : symDeg G v = 0 := by rw [(mem_degGraphs.mp hG).2, h0]
      rw [symDeg, card_eq_zero] at h1
      have : (c, v) ∈ symCells G v := by simp [symCells, h]
      simp [h1] at this
    rw [card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G hG h ↦ key _ a G hG h.1),
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G hG h ↦ key _ b G hG h.1)]
  · obtain ⟨t0, rfl⟩ : ∃ t0 : Fin n → ℕ, t = t0 + Pi.single v 1 := by
      refine ⟨t - Pi.single v 1, ?_⟩
      funext w
      by_cases hw : w = v
      · subst hw; simp; omega
      · simp [Pi.single_eq_of_ne hw]
    have hne : (b, v) ≠ (a, v) := fun h ↦ hab (Prod.ext_iff.mp h).1.symm
    have h1 := card_insert_filter s t0 a v fun G ↦ (b, v) ∉ G
    have h2 := card_insert_filter s t0 b v fun G ↦ (a, v) ∉ G
    simp only [mem_erase, ne_eq, hne, hne.symm, not_false_eq_true, true_and] at h1 h2
    rw [h1, h2]
    congr 1
    ext G
    simp only [mem_filter]
    tauto

/-- **LW Proposition 2.8(b), for one symbol.** For `a ≠ b`,
$\mathcal N_{av}(\mathbf s+\mathbf e_a)-\mathcal N_{av,bv}(\mathbf s+\mathbf e_a)
=\mathcal N_{bv}(\mathbf s+\mathbf e_b)-\mathcal N_{av,bv}(\mathbf s+\mathbf e_b)$. -/
theorem edgeCount_sub_pathCount (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) (v : Fin n) :
    edgeCount (s + Pi.single a 1) t a v + pathCount (s + Pi.single b 1) t a v b
      = edgeCount (s + Pi.single b 1) t b v + pathCount (s + Pi.single a 1) t a v b := by
  classical
  have h1 := card_filter_mem_notMem s t a b v
  have h2 := card_filter_mem_notMem s t b a v
  have h3 := card_move s t hab v
  rw [pathCount_comm _ _ b v a] at h2
  omega

/-- **LW Proposition 2.8(b), counting form.** For `a ≠ b`,
$$(s_a+1)\,\mathcal N(\mathbf s+\mathbf e_a,\mathbf t)
-\sum_v\mathcal N_{av,bv}(\mathbf s+\mathbf e_a,\mathbf t)
=(s_b+1)\,\mathcal N(\mathbf s+\mathbf e_b,\mathbf t)
-\sum_v\mathcal N_{av,bv}(\mathbf s+\mathbf e_b,\mathbf t).$$ -/
theorem ratio_counting (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    (s a + 1) * degCount (s + Pi.single a 1) t + ∑ v, pathCount (s + Pi.single b 1) t a v b
      = (s b + 1) * degCount (s + Pi.single b 1) t
        + ∑ v, pathCount (s + Pi.single a 1) t a v b := by
  have h := sum_congr rfl fun v (_ : v ∈ univ) ↦ edgeCount_sub_pathCount s t hab v
  rw [sum_add_distrib, sum_add_distrib, sum_edgeCount_col, sum_edgeCount_col] at h
  simpa using h

/-- The probability $P_{av}(\mathbf s,\mathbf t)=\mathcal N_{av}/\mathcal N$ that a uniformly
random graph with degrees `(s, t)` contains `(a, v)`. -/
noncomputable def edgeProb (s t : Fin n → ℕ) (a v : Fin n) : ℝ :=
  (edgeCount s t a v : ℝ) / degCount s t

/-- The probability $Y_{avb}(\mathbf s,\mathbf t)=\mathcal N_{av,bv}/\mathcal N$ that a uniformly
random graph with degrees `(s, t)` contains `(a, v)` and `(b, v)`. -/
noncomputable def pathProb (s t : Fin n → ℕ) (a v b : Fin n) : ℝ :=
  (pathCount s t a v b : ℝ) / degCount s t

/-- LW's $\mathrm{bad}(a,b,(\mathbf s,\mathbf t))=\frac1{s_a}\sum_v Y_{avb}(\mathbf s,\mathbf t)$
(bipartite case). -/
noncomputable def bad (s t : Fin n → ℕ) (a b : Fin n) : ℝ :=
  (∑ v, pathProb s t a v b) / s a

/-- The ratio $R_{ab}=\mathcal N(\mathbf s+\mathbf e_b,\mathbf t)/
\mathcal N(\mathbf s+\mathbf e_a,\mathbf t)$; this is LW's $R_{ab}(\mathbf d)$ for
$\mathbf d=(\mathbf s+\mathbf e_a+\mathbf e_b,\mathbf t)$. -/
noncomputable def ratio (s t : Fin n → ℕ) (a b : Fin n) : ℝ :=
  (degCount (s + Pi.single b 1) t : ℝ) / degCount (s + Pi.single a 1) t

theorem edgeProb_nonneg (s t : Fin n → ℕ) (a v : Fin n) : 0 ≤ edgeProb s t a v := by
  unfold edgeProb; positivity

theorem edgeProb_le_one (s t : Fin n → ℕ) (a v : Fin n) : edgeProb s t a v ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast edgeCount_le s t a v) (by positivity)

/-- **LW Proposition 2.8(b).** For `a ≠ b` and both sequences realisable,
$$R_{ab}\cdot(s_b+1)\bigl(1-\mathrm{bad}(b,a,\mathbf s+\mathbf e_b)\bigr)
=(s_a+1)\bigl(1-\mathrm{bad}(a,b,\mathbf s+\mathbf e_a)\bigr).$$ -/
theorem ratio_mul (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b)
    (ha : degCount (s + Pi.single a 1) t ≠ 0) (hb : degCount (s + Pi.single b 1) t ≠ 0) :
    ratio s t a b * ((s b + 1) * (1 - bad (s + Pi.single b 1) t b a))
      = (s a + 1) * (1 - bad (s + Pi.single a 1) t a b) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (ratio_counting s t hab)
  push_cast at h
  have ha' : (degCount (s + Pi.single a 1) t : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (degCount (s + Pi.single b 1) t : ℝ) ≠ 0 := by exact_mod_cast hb
  have hsa : ((s a : ℝ) + 1) ≠ 0 := by positivity
  have hsb : ((s b : ℝ) + 1) ≠ 0 := by positivity
  simp only [ratio, bad, pathProb, ← sum_div, Pi.add_apply, Pi.single_eq_same, Nat.cast_add,
    Nat.cast_one]
  simp only [pathCount_comm _ _ b _ a]
  field_simp
  linarith

/-- **LW Proposition 2.8(c).** For `a ≠ b` and `(s, t)` realisable,
$$Y_{avb}(\mathbf s+\mathbf e_a,\mathbf t+\mathbf e_v)\,(1-P_{av}(\mathbf s,\mathbf t))
=P_{av}(\mathbf s+\mathbf e_a,\mathbf t+\mathbf e_v)\,
\bigl(P_{bv}(\mathbf s,\mathbf t)-Y_{avb}(\mathbf s,\mathbf t)\bigr).$$ -/
theorem pathProb_mul (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) (v : Fin n)
    (h : degCount s t ≠ 0) :
    pathProb (s + Pi.single a 1) (t + Pi.single v 1) a v b * (1 - edgeProb s t a v)
      = edgeProb (s + Pi.single a 1) (t + Pi.single v 1) a v
        * (edgeProb s t b v - pathProb s t a v b) := by
  have h1 := congrArg (Nat.cast : ℕ → ℝ) (edgeCount_add s t a v)
  have h2 := congrArg (Nat.cast : ℕ → ℝ) (pathCount_add s t hab v)
  push_cast at h1 h2
  have h' : (degCount s t : ℝ) ≠ 0 := by exact_mod_cast h
  have e1 : 1 - edgeProb s t a v
      = (edgeCount (s + Pi.single a 1) (t + Pi.single v 1) a v : ℝ) / degCount s t := by
    unfold edgeProb; field_simp; linarith
  have e2 : edgeProb s t b v - pathProb s t a v b
      = (pathCount (s + Pi.single a 1) (t + Pi.single v 1) a v b : ℝ) / degCount s t := by
    unfold edgeProb pathProb; field_simp; linarith
  rw [e1, e2, pathProb, edgeProb]
  ring

/-- **LW Proposition 2.8(a), counting form.**
$$(t_v+1)\,\mathcal N(\mathbf s,\mathbf t+\mathbf e_v)
=\sum_{b:\,s_b\ge1}\bigl(\mathcal N(\mathbf s-\mathbf e_b,\mathbf t)
-\mathcal N_{bv}(\mathbf s-\mathbf e_b,\mathbf t)\bigr).$$ -/
theorem edge_recursion_counting (s t : Fin n → ℕ) (v : Fin n) :
    (t v + 1) * degCount s (t + Pi.single v 1)
        + ∑ b with 1 ≤ s b, edgeCount (s - Pi.single b 1) t b v
      = ∑ b with 1 ≤ s b, degCount (s - Pi.single b 1) t := by
  classical
  have h := sum_edgeCount_sym s (t + Pi.single v 1) v
  simp only [Pi.add_apply, Pi.single_eq_same] at h
  rw [← h, ← sum_filter_add_sum_filter_not univ (fun b ↦ 1 ≤ s b)]
  have h0 : ∑ b with ¬ 1 ≤ s b, edgeCount s (t + Pi.single v 1) b v = 0 := by
    refine sum_eq_zero fun b hb ↦ ?_
    simp only [mem_filter, mem_univ, true_and, not_le, Nat.lt_one_iff] at hb
    rw [edgeCount, card_eq_zero]
    refine filter_eq_empty_iff.mpr fun G hG hm ↦ ?_
    have h1 : colDeg G b = 0 := by rw [(mem_degGraphs.mp hG).1, hb]
    rw [colDeg, card_eq_zero] at h1
    have : (b, v) ∈ colCells G b := by simp [colCells, hm]
    simp [h1] at this
  rw [h0, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun b hb ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hb
  have hs : s - Pi.single b 1 + Pi.single b 1 = s := by
    funext w
    by_cases hw : w = b
    · subst hw; simp; omega
    · simp [Pi.single_eq_of_ne hw]
  have := edgeCount_add (s - Pi.single b 1) t b v
  rwa [hs] at this

end Erdos725Proof
