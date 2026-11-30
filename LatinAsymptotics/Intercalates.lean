import LatinAsymptotics.Statement

/-!
# Intercalates

The upper bound of the paper uses a bound on the expected number of intercalates of a uniformly
random Latin square of order `n`. Kwan, Sah and Sawhney (*Large deviations in random Latin
squares*, Bull. LMS 54 (2022)) proved that it is `O(n^2)`; that theorem is stated here as
`IntercalateBound` and is **not** used by the main theorem. The project proves the weaker bound
`O(n^2 log^2 n)` (`intercalate_log_bound`, `Inter/Bound.lean`), which suffices.
-/

open Finset

namespace LatinAsymptotics

/-- The number of intercalates of an array: pairs of rows `i < i'` and columns `j < j'` whose
`2 × 2` subarray contains only two symbols. -/
def intercalates {n : ℕ} (M : Fin n → Fin n → Fin n) : ℕ :=
  ((univ : Finset ((Fin n × Fin n) × (Fin n × Fin n))).filter fun q ↦
    q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧
      M q.1.1 q.2.1 = M q.1.2 q.2.2 ∧ M q.1.1 q.2.2 = M q.1.2 q.2.1).card

/-- The total number of intercalates over all Latin squares of order `n` is at most
`C n^2` times the number of Latin squares. -/
def IntercalateBound : Prop :=
  ∃ C : ℝ, ∀ n : ℕ,
    (∑ᶠ M : {M : Fin n → Fin n → Fin n // Erdos725.IsLatinRectangle M}, (intercalates M.1 : ℝ))
      ≤ C * (n : ℝ) ^ 2 * Erdos725.L n n

/-- The theorem of Kwan, Sah and Sawhney implies the main statement. Superseded by the
unconditional `mainStatement` in `Tree/PoFinal.lean`. -/
def ConditionalStatement : Prop := IntercalateBound → MainStatement

end LatinAsymptotics
