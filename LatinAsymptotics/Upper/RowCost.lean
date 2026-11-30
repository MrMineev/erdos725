import LatinAsymptotics.Upper.Entropy
import LatinAsymptotics.Upper.TimedRule

/-!
# The cost of a rule, row by row
-/

open Finset

namespace LatinAsymptotics

variable {n : ℕ}

/-- The first `k` rows of a Latin square. -/
def trunc (X : Rect n n) (k : ℕ) (hk : k ≤ n) : Rect k n :=
  ⟨fun i ↦ X.1 (Fin.castLE hk i), fun _ ↦ X.2.1 _, fun j _ _ h ↦
    Fin.castLE_injective hk (X.2.2 j h)⟩

theorem RowRule.cost_trunc (R : RowRule n) (X : Rect n n) : ∀ (m : ℕ) (hm : m ≤ n),
    R.cost m (trunc X m hm)
      = ∑ k : Fin m, -Real.log (R.q k (trunc X k (k.2.le.trans hm)) (X.1 (Fin.castLE hm k)))
  | 0, _ => by simp [RowRule.cost]
  | m + 1, hm => by
    rw [RowRule.cost, Fin.sum_univ_castSucc]
    show R.cost m (trunc X m (Nat.le_of_succ_le hm))
        - Real.log (R.q m (trunc X m (Nat.le_of_succ_le hm)) (X.1 (Fin.castLE hm (Fin.last m))))
      = _
    rw [R.cost_trunc X m (Nat.le_of_succ_le hm), sub_eq_add_neg]
    rfl

/-- Chain rule and Gibbs' inequality for Latin squares, row by row. -/
theorem RowRule.log_L_le_sum (R : RowRule n) :
    Real.log (Erdos725.L n n)
      ≤ (∑ X : Rect n n, ∑ k : Fin n, -Real.log (R.q k (trunc X k k.2.le) (X.1 k)))
        / Erdos725.L n n := by
  refine (R.log_L_le n).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun X _ ↦ ?_
  have : X = trunc X n le_rfl := rfl
  conv_lhs => rw [this]
  rw [R.cost_trunc X n le_rfl]
  rfl

open intervalIntegral in
/-- A family of time-dependent guesses, one for each partial Latin square, gives a `RowRule`
whose cost is given by the formula of `exists_timed_rule`. -/
theorem exists_rowRule (r : ℕ) (a : ℕ → ℕ → ℝ) (ha : ∀ k, Monotone (a k)) (ha0 : ∀ k, a k 0 = 0)
    (har : ∀ k, a k r = 1)
    (g : ∀ k, Rect k n → ℕ → Guess (Fin n) (Fin n))
    (hpos : ∀ k (M : Rect k n), ∀ i < r, ∀ σ : Ext M.1, ∀ u R, u ∉ R →
      0 < (g k M i).ρ u R σ.1 (σ.1 u)) :
    ∃ R : RowRule n, ∀ k (M : Rect k n) (σ : Ext M.1),
      -Real.log (R.q k M σ.1) = ∑ u, ∑ i ∈ range r, ∫ x in (a k i)..(a k (i + 1)),
        ∑ B ∈ (univ.erase u).powerset,
          x ^ B.card * (1 - x) ^ (n - 1 - B.card) * -Real.log ((g k M i).ρ u B σ.1 (σ.1 u)) := by
  classical
  have key : ∀ k (M : Rect k n), ∃ Q : (Fin n → Fin n) → ℝ, (∀ σ, 0 ≤ Q σ) ∧ ∑ σ, Q σ ≤ 1 ∧
      ∀ σ : Ext M.1, 0 < Q σ.1 ∧
        -Real.log (Q σ.1) = ∑ u, ∑ i ∈ range r, ∫ x in (a k i)..(a k (i + 1)),
          ∑ B ∈ (univ.erase u).powerset,
            x ^ B.card * (1 - x) ^ (n - 1 - B.card)
              * -Real.log ((g k M i).ρ u B σ.1 (σ.1 u)) := by
    intro k M
    obtain ⟨Q, h0, h1, h2⟩ := exists_timed_rule r (a k) (ha k) (ha0 k) (har k) (g k M)
      (univ.filter fun σ : Fin n → Fin n ↦ Function.Injective σ ∧ ∀ i j, σ j ≠ M.1 i j)
      (fun i hi σ hσ u R hu ↦ hpos k M i hi ⟨σ, (mem_filter.1 hσ).2⟩ u R hu)
    refine ⟨Q, h0, h1, fun σ ↦ ?_⟩
    have := h2 σ.1 (mem_filter.2 ⟨mem_univ _, σ.2⟩)
    simpa using this
  choose Q hQ0 hQ1 hQ using key
  refine ⟨⟨fun k M σ ↦ Q k M σ, fun k M σ ↦ (hQ k M σ).1, fun k M ↦ ?_⟩, fun k M σ ↦ (hQ k M σ).2⟩
  refine le_trans ?_ (hQ1 k M)
  rw [← Finset.sum_subtype (univ.filter fun σ : Fin n → Fin n ↦
    Function.Injective σ ∧ ∀ i j, σ j ≠ M.1 i j) (fun σ ↦ by simp) (Q k M)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun σ _ _ ↦ hQ0 k M σ

/-- Row `k` of a Latin square extends its first `k` rows. -/
def rowExt (X : Rect n n) (k : Fin n) : Ext (trunc X k k.2.le).1 :=
  ⟨X.1 k, X.2.1 k, fun i j h ↦ by
    have := X.2.2 j h
    have hv := congrArg Fin.val this
    simp only [Fin.val_castLE] at hv
    exact absurd hv (Nat.ne_of_gt i.2)⟩

open intervalIntegral in
/-- **Master inequality**: for every family of time-dependent guesses (the break points `a k i`
of the time axis may depend on the row `k`),
`ln L_n ≤ E Σ_rows Σ_u Σ_i ∫ E_x[-ln ρ] dx`, the expectation being over a uniformly random Latin
square. -/
theorem log_L_le_of_guesses (r : ℕ) (a : ℕ → ℕ → ℝ) (ha : ∀ k, Monotone (a k)) (ha0 : ∀ k, a k 0 = 0)
    (har : ∀ k, a k r = 1)
    (g : ∀ k, Rect k n → ℕ → Guess (Fin n) (Fin n))
    (hpos : ∀ k (M : Rect k n), ∀ i < r, ∀ σ : Ext M.1, ∀ u R, u ∉ R →
      0 < (g k M i).ρ u R σ.1 (σ.1 u)) :
    Real.log (Erdos725.L n n)
      ≤ (∑ X : Rect n n, ∑ k : Fin n, ∑ u, ∑ i ∈ range r, ∫ x in (a k i)..(a k (i + 1)),
          ∑ B ∈ (univ.erase u).powerset, x ^ B.card * (1 - x) ^ (n - 1 - B.card)
            * -Real.log ((g k (trunc X k k.2.le) i).ρ u B (X.1 k) (X.1 k u)))
        / Erdos725.L n n := by
  obtain ⟨R, hR⟩ := exists_rowRule r a ha ha0 har g hpos
  refine R.log_L_le_sum.trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun X _ ↦ sum_congr rfl fun k _ ↦ ?_
  exact hR k (trunc X k k.2.le) (rowExt X k)

end LatinAsymptotics
