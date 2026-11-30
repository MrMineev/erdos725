# erdos725

A Lean 4 proof of an asymptotic formula for the number `L(k,n)` of `k × n` Latin rectangles, for
every `k ≤ n`, including Latin squares. This is the question of
[Erdős Problem 725](https://www.erdosproblems.com/725).

## The theorem

For `0 ≤ k ≤ n` put

$$\Phi(k,n)=(n!)^k\left(\frac{n!}{(n-k)!}\right)^{2n}\frac{((n-k)n)!}{(n^2)!}\,
\exp\left(-\frac k2+\frac k{3n}\right).$$

**Theorem.** As $n\to\infty$, uniformly in $0\le k\le n-1$,

$$L(k,n)\sim\Phi(k,n).$$

**Corollary (Latin squares).** Since $L(n,n)=L(n-1,n)$,

$$L(n,n)\sim\Phi(n-1,n)\sim e^{5/6-n/2}\,\frac{(n!)^{3n}}{(n^2)!}.$$

($\Phi(n,n)$ itself is too small by the factor $e^{1/2}$, so the case $k=n$ uses $\Phi(n-1,n)$.)

## The Lean statement

The problem is stated in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/725.lean`), where the formula `erdos_725.answer` is left open:

```lean
theorem erdos_725 (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (fun n ↦ (L (k n) n : ℝ)) ~[atTop] fun n ↦ erdos_725.answer (k n) n
```

[`Erdos725Target.lean`](Erdos725Target.lean) fills in the formula and states the same proposition
with the same `Erdos725.L`:

```lean
noncomputable def closedForm (k n : ℕ) : ℝ :=          -- Φ(k,n)
  (n.factorial : ℝ) ^ k
    * ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) ^ (2 * n)
    * ((((n - k) * n).factorial : ℕ) : ℝ) / (((n * n).factorial : ℕ) : ℝ)
    * Real.exp (-(k : ℝ) / 2 + k / (3 * (n : ℝ)))

noncomputable def answer (k n : ℕ) : ℝ :=
  if k < n then closedForm k n else closedForm (n - 1) n

def Statement : Prop :=
  ∀ k : ℕ → ℕ, (∀ n, k n ≤ n) →
    (fun n ↦ (Erdos725.L (k n) n : ℝ)) ~[atTop] fun n ↦ answer (k n) n
```

The theorem, in [`Erdos725Proof/Remaining.lean`](Erdos725Proof/Remaining.lean):

```lean
theorem Erdos725Proof.erdos725_statement : Erdos725Target.Statement
```

It has no hypotheses. Because `k` is an arbitrary sequence with `k n ≤ n`, it is equivalent to the
uniform statement above.
