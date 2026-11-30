import FormalConjectures.ErdosProblems.«725»

/-!
# Second-order asymptotics of the number of Latin squares

The number of Latin squares of order `n` is `Erdos725.L n n`, the counting function of
Erdős Problem 725 in `google-deepmind/formal-conjectures`. No new definition is introduced.
-/

open Filter Asymptotics

namespace LatinAsymptotics

/-- The statement
$\ln L_n = n^2(\ln n - 2) + (\tfrac32 + o(1))\, n \ln n$. -/
def MainStatement : Prop :=
  (fun n : ℕ ↦ Real.log (Erdos725.L n n : ℝ)
      - ((n : ℝ) ^ 2 * (Real.log n - 2) + 3 / 2 * (n : ℝ) * Real.log n))
    =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n

end LatinAsymptotics
