# erdos725

Lean 4 formalisation of an asymptotic formula for the number `L(k,n)` of `k × n` Latin rectangles
(Erdős Problem 725).

**Status: the target statement is proved.** `Erdos725Proof.erdos725_statement :
Erdos725Target.Statement` (`Erdos725Proof/Remaining.lean`) has no hypotheses, and `#print axioms`
reports `propext`, `Classical.choice`, `Quot.sound` only. The proof was produced by AI and is
checked by Lean. Whether the `answer` below is an acceptable answer to the problem is a human
judgement that Lean does not make.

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

To check: `lake --wfail build`, then `#print axioms Erdos725Proof.erdos725_statement`.

## Structure of the proof

`Erdos725Proof/Remaining.lean` assembles the target from four inputs, each a theorem:

- `sharp_flatness` (Sections 2–5 of the paper): switch ratios and flatness;
- `ThmC.theoremC_of`, `Spectral.thmCApriori`, `Spectral.thmCFour` (Sections 6–9): Theorem C;
- `regCountSparse`: the number of `d`-regular bipartite graphs for small `d`;
- `regCountDense` (`Erdos725Proof/RegDenseInput.lean`): the same for larger `d`. This is the
  regular case of Theorem 1.1 of Liebenau and Wormald. It is not proved in this repository: it is
  `LW.Bip.theorem_1_1` from the Lean development of G. Goel and A. Sah, *Majority dynamics on
  sparse random graphs* (arXiv:2609.14957),
  <https://github.com/gopalkgoel/sparse-majority-dynamics-lean>, used as a pinned dependency.

The analytic inputs (van der Waerden/Egorychev–Falikman, Brègman, Talagrand, an operator-norm
bound) are proved in `Erdos725Proof/`.

## Earlier results

`MainResults.lean` (no `sorry`). In particular `MainResults.latinRectangle_closedForm`: for `k < n`,
`n ≥ 3`, `ln L(k,n)` equals the logarithm of the closed form up to
`450 λ⁶ e^{8λ} (1 + ln n)/(n − 1)`, `λ = n/(n − k)`. This gives the target for `k ≤ (1 − η) n`.
See `docs/earlier-results.md` for the full list.

`Erdos725Proof/Half.lean`: `Erdos725Proof.statement_of_dense`, the target statement for every `k`
with `n ≤ Λ (n − k(n))` eventually, `Λ` fixed; `statement_of_le_half` is the case `2 k(n) ≤ n`.

`Erdos725Proof/Identities.lean`: regular bipartite graphs, decomposition counts, and the three
duality identities of the paper (Section 2).

## Paper

`paper/erdos725.pdf` (source `paper/erdos725.tex`) is the written proof. It is self-contained: it
cites only published literature and this repository. Its Section 12 states the Lean theorem, lists
which Lean file checks each section, and lists every point where the text and the Lean proof
differ. The text was produced by AI and has not been verified by a human expert; where it differs
from the Lean proof, the Lean proof is the authority.

## Build

`lake exe cache get && lake --wfail build`
