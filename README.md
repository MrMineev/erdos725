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

## Build and verify

You need git, [elan](https://github.com/leanprover/elan) (the Lean installer) and about 12 GB of
free disk. Linux, macOS and Windows (WSL) all work.

**Step 1. Install elan**, if `lake --version` does not already work:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Open a new terminal afterwards. The right Lean version (the one in `lean-toolchain`) is downloaded
automatically in Step 3.

**Step 2. Clone the repository.**

```bash
git clone https://github.com/MrMineev/erdos725
cd erdos725
```

**Step 3. Download the compiled Mathlib.** Without this step Mathlib is compiled from source,
which takes hours.

```bash
lake exe cache get
```

**Step 4. Build.** This compiles every file of the project and of the Goel–Sah dependency.
`--wfail` makes any warning an error. It ends with `Build completed successfully`.

```bash
lake --wfail build
```

**Step 5. Check the theorem.**

```bash
lake env lean Verify.lean
```

It prints the theorem, the statement, the formula, and finally

```
'Erdos725Proof.erdos725_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. A proof with a gap would list `sorryAx`
here, and one using `native_decide` would list `Lean.ofReduceBool`.

**Step 6 (optional). Check the earlier results** in `MainResults.lean` the same way:

```bash
lake env lean Check.lean
```

**Step 7 (optional). Build the PDF.** Needs a LaTeX installation with `pdflatex`.

```bash
cd paper
pdflatex erdos725.tex && pdflatex erdos725.tex && pdflatex erdos725.tex
```

### What to read to trust the result

No proof has to be read, only:

1. the definition of `Erdos725.L` in formal-conjectures (the number of `k × n` Latin rectangles);
2. [`Erdos725Target.lean`](Erdos725Target.lean) (the formula and the statement, under 50 lines);
3. the output of Step 5.

Everything else is checked by the Lean kernel. CI runs Steps 3 and 4 on every commit.

## What is and is not claimed

- Lean certifies that `L(k(n),n) / answer(k(n),n) → 1` for every sequence `k(n) ≤ n`.
- That this `answer` is "an asymptotic formula" in the sense of the problem is a human judgement.
- The proof was found and formalised by AI agents (Devin, Cognition AI) directed by the author.
- One input is not proved here but imported: the Liebenau–Wormald count of regular bipartite
  graphs, from the Lean development of Goel and Sah (see below). It is compiled and checked as
  part of the build, at a pinned commit. That repository has no licence file at present.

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

[`paper/erdos725.pdf`](paper/erdos725.pdf) (source `paper/erdos725.tex`) is the written proof. It is self-contained: it
cites only published literature and this repository. Its Section 12 states the Lean theorem, lists
which Lean file checks each section, and lists every point where the text and the Lean proof
differ. The text was produced by AI and has not been verified by a human expert; where it differs
from the Lean proof, the Lean proof is the authority.

## References

- Problem: T. F. Bloom, [Erdős Problem #725](https://www.erdosproblems.com/725).
- Formal statement: Google DeepMind,
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
  `FormalConjectures/ErdosProblems/725.lean` (pinned in `lakefile.toml`).
- Regular bipartite graphs: A. Liebenau, N. Wormald, *Asymptotic enumeration of digraphs and
  bipartite graphs by degree sequence*, [arXiv:2006.15797](https://arxiv.org/abs/2006.15797),
  Random Structures & Algorithms 62 (2023).
- Its Lean formalisation, used here as a dependency: G. Goel, A. Sah, *Majority dynamics on
  sparse random graphs*, [arXiv:2609.14957](https://arxiv.org/abs/2609.14957);
  [sparse-majority-dynamics-lean](https://github.com/gopalkgoel/sparse-majority-dynamics-lean)
  (pinned in `lakefile.toml`).
- Earlier results on Latin rectangles: Erdős–Kaplansky (1946), Yamamoto (1951), Stein (1978),
  Godsil–McKay (1990), and E. Li, [arXiv:2608.01671](https://arxiv.org/abs/2608.01671) (2026),
  for `k = o(n)`. Full references are in the paper.
- [Lean 4](https://lean-lang.org) and [Mathlib](https://github.com/leanprover-community/mathlib4).

The paper's bibliography lists all other results used (van der Waerden's conjecture, Brègman,
Talagrand, Latała, Kwan–Sudakov, Ryser, McKay).
