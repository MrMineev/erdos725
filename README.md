# erdos725

Lean 4 formalisation of an asymptotic formula for the number `L(k,n)` of `k × n` Latin rectangles
(Erdős Problem 725).

**Status: the problem is not formally solved here yet.** The target statement is written down; its
proof is in progress.

## Target

The problem is formalised in `google-deepmind/formal-conjectures` as `Erdos725.erdos_725`:

```lean
theorem erdos_725 (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n) :
    (fun n ↦ (L (k n) n : ℝ)) ~[atTop] fun n ↦ erdos_725.answer (k n) n
```

`Erdos725Target.lean` defines the proposed `answer` and the proposition `Erdos725Target.Statement`,
which is that statement for this `answer`, with the same `Erdos725.L`:

- for `k < n`: `(n!)^k (n!/(n-k)!)^(2n) ((n-k)n)!/(n²)! · exp(-k/2 + k/(3n))`;
- for `k = n`: the same expression at `k = n - 1` (since `L(n,n) = L(n-1,n)`).

The goal is a proof of `Erdos725Target.Statement` with no `sorry`, no hypothesis, and only the axioms
`propext`, `Classical.choice`, `Quot.sound`.

## What is proved in Lean now

`MainResults.lean` (no `sorry`). In particular `MainResults.latinRectangle_closedForm`: for `k < n`,
`n ≥ 3`, `ln L(k,n)` equals the logarithm of the closed form up to
`450 λ⁶ e^{8λ} (1 + ln n)/(n − 1)`, `λ = n/(n − k)`. This gives the target for `k ≤ (1 − η) n`.
See `docs/earlier-results.md` for the full list.

`Erdos725Proof/Half.lean`: `Erdos725Proof.statement_of_dense`, the target statement for every `k`
with `n ≤ Λ (n − k(n))` eventually, `Λ` fixed; `statement_of_le_half` is the case `2 k(n) ≤ n`.

`Erdos725Proof/Identities.lean`: regular bipartite graphs, decomposition counts, and the three
duality identities of the paper (Section 2).

## Paper

`paper/erdos725.pdf` is a written proof of the target for all `k`. It was produced by AI, has not been
verified by a human expert, and lists on its first page the points it is conditional on. The
formalisation follows it.

## Build

`lake exe cache get && lake build`
