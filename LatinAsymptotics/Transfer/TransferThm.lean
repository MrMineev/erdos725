import LatinAsymptotics.Transfer.Tail

/-!
# The transfer theorem

`transfer`: assuming the theorem of Kwan, Sah and Sawhney, the cost of the mixed cavity rule on
the row `k` at time `x`, summed over the columns and the Latin squares, is at most `n L_n` times
the cost of the bounded part on the tree of words, plus a tail and the charge for the repeated
columns.
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- The cost of the bounded part of the rule on the tree of words in `Fin d`. -/
noncomputable def treeCost {d : ℕ} (o : Fin d) (N r m : ℕ) (ε s : ℝ) : ℝ :=
  DTree.treeE s (DTree.map (leafMain o r m ε) (DTree.run (Req o) (Llist o N) ∅))

/-- The bound for the tail. -/
noncomputable def tailBound (d m : ℕ) (s : ℝ) : ℝ :=
  (1 / m) * (((d - 1 : ℕ) : ℝ) * s * (1 - s) + (((d - 1 : ℕ) : ℝ) * s + 1) ^ 2)

theorem cavTree_split {d : ℕ} (o : Fin d) (N r m : ℕ) (ε : ℝ) :
    cavTree o N r m ε = DTree.map (fun O ↦ leafMain o r m ε O + leafTail o m O)
      (DTree.run (Req o) (Llist o N) ∅) := by
  unfold cavTree
  congr 1
  funext O
  exact leaf_split o r m ε O

theorem costAt_le (X : Rect n n) (k u : Fin n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {N r : ℕ}
    (hr : r + 2 ≤ 2 * N) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((leftover (trunc X k k.2.le).1).cavGuess r m ε hε0.le hε1).costAt (X.1 k) u x
      ≤ treeCost (rowZero k) N r m ε (1 - x) + tailBound (n - k) m (1 - x)
        + Real.log (m / ε) * (2 * ∑ y ∈ insert [] (Lset N) ×ˢ insert [] (Lset N),
            collW (rowZero k) (1 - x) (posC (latinColouring X k).ρ u) y) := by
  rw [costAt_cavGuess X k u x hr m ε hε0.le hε1, cavTree_split, DTree.graphE_map_add]
  have hB : 0 ≤ Real.log (m / ε) :=
    ((leafMain_bdd (rowZero k) r hm hε0 hε1 ∅).1).trans
      (leafMain_bdd (rowZero k) r hm hε0 hε1 ∅).2
  have h1 := graphE_run_le (rowZero k) (by linarith : (0 : ℝ) ≤ 1 - x) (by linarith) hB
    (posC (latinColouring X k).ρ u) N (leafMain (rowZero k) r m ε)
    (leafMain_bdd (rowZero k) r hm hε0 hε1)
  have h2 := graphE_tail_le (rowZero k) (latinColouring X k).ρ u (latinColouring X k).inj
    hx0 hx1 hm N
  rw [Fintype.card_fin] at h2
  have e : posC (latinColouring X k).ρ u [] = u := rfl
  rw [e] at h1
  unfold treeCost tailBound
  linarith

/-- **Transfer theorem.** -/
theorem transfer {N r : ℕ} (hr : r + 2 ≤ 2 * N) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (Λ : ℝ) :
    ∃ M M₁ : ℝ, 0 ≤ M ∧ 0 ≤ M₁ ∧ ∀ (n : ℕ) (C : ℝ), 0 ≤ C →
      ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n →
      ∀ (k : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      (1 - x) * ((n - k : ℕ) : ℝ) ≤ Λ →
      ∑ X : Rect n n, ∑ u,
          ((leftover (trunc X k k.2.le).1).cavGuess r m ε hε0.le hε1).costAt (X.1 k) u x
        ≤ Erdos725.L n n * (n * (treeCost (rowZero k) N r m ε (1 - x)
              + tailBound (n - k) m (1 - x))
            + (M * (((n - k : ℕ) : ℝ) + n / ((n - k : ℕ) : ℝ)) + M₁ * C)) := by
  obtain ⟨M, M₁, hM0, hM10, hM⟩ := sum_coll_le N Λ
  have hB : 0 ≤ Real.log (m / ε) :=
    ((leafMain_bdd (⟨0, Nat.one_pos⟩ : Fin 1) r hm hε0 hε1 ∅).1).trans
      (leafMain_bdd (⟨0, Nat.one_pos⟩ : Fin 1) r hm hε0 hε1 ∅).2
  refine ⟨Real.log (m / ε) * (2 * M), Real.log (m / ε) * (2 * M₁), by positivity, by positivity,
    fun n C hC0 hI k x hx0 hx1 hxΛ ↦ ?_⟩
  have hc := hM n C hC0 hI k (1 - x) (by linarith) (by linarith) hxΛ
  have h1 : ∑ X : Rect n n, ∑ u,
      ((leftover (trunc X k k.2.le).1).cavGuess r m ε hε0.le hε1).costAt (X.1 k) u x
      ≤ ∑ X : Rect n n, ∑ u : Fin n, (treeCost (rowZero k) N r m ε (1 - x)
          + tailBound (n - k) m (1 - x)
          + Real.log (m / ε) * (2 * ∑ y ∈ insert [] (Lset N) ×ˢ insert [] (Lset N),
            collW (rowZero k) (1 - x) (posC (latinColouring X k).ρ u) y)) :=
    sum_le_sum fun X _ ↦ sum_le_sum fun u _ ↦ costAt_le X k u hx0 hx1 hr hm hε0 hε1
  refine h1.trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  have hL : (Fintype.card (Rect n n) : ℝ) = Erdos725.L n n := by
    rw [show Erdos725.L n n = Fintype.card (Rect n n) from Nat.card_eq_fintype_card]
  rw [hL]
  have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ Real.log (m / ε) * 2)
  linarith

end LatinAsymptotics
