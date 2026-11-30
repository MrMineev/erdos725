import LatinAsymptotics

/-!
# Erdős Problem 725: the target statement

The formal statement of the problem is `Erdos725.erdos_725` in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/725.lean`):

```
theorem erdos_725 (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (fun n ↦ (L (k n) n : ℝ)) ~[atTop] fun n ↦ erdos_725.answer (k n) n
```

where `erdos_725.answer : ℕ → ℕ → ℝ` is left open there. This file gives the proposed value
`Erdos725Target.answer` and states the problem for it as the proposition
`Erdos725Target.Statement`. The proposition is the statement of `Erdos725.erdos_725` with
`erdos_725.answer` replaced by `answer`, and with the same `Erdos725.L`.

`Statement` is proved as `Erdos725Proof.erdos725_statement` (`Erdos725Proof/Remaining.lean`).
-/

open Filter Asymptotics

namespace Erdos725Target

/-- The closed form
$(n!)^k\,(n!/(n-k)!)^{2n}\,((n-k)n)!/(n^2)!\;e^{-k/2+k/(3n)}$. -/
noncomputable def closedForm (k n : ℕ) : ℝ :=
  (n.factorial : ℝ) ^ k
    * ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) ^ (2 * n)
    * ((((n - k) * n).factorial : ℕ) : ℝ)
    / (((n * n).factorial : ℕ) : ℝ)
    * Real.exp (-(k : ℝ) / 2 + k / (3 * (n : ℝ)))

/-- The proposed answer: the closed form for `k < n`, and its value at `k = n - 1` for `k = n`
(every `(n-1) × n` Latin rectangle has exactly one completion, so `L(n,n) = L(n-1,n)`; the closed
form itself is too small by the factor $e^{1/2}$ at `k = n`). -/
noncomputable def answer (k n : ℕ) : ℝ :=
  if k < n then closedForm k n else closedForm (n - 1) n

/-- Erdős Problem 725 for `answer`: the statement of `Erdos725.erdos_725`. -/
def Statement : Prop :=
  ∀ k : ℕ → ℕ, (∀ n, k n ≤ n) →
    (fun n ↦ (Erdos725.L (k n) n : ℝ)) ~[atTop] fun n ↦ answer (k n) n

end Erdos725Target
