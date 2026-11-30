import Erdos725Proof.Identities
import Erdos725Proof.Half

/-!
# The inputs of the final deduction

The final deduction of the paper (Sections 10 and 11) uses, besides the machine-checked closed
form for a linear number of missing rows, three statements. They are stated here as propositions
(definitions, not axioms), each in two forms.

*Paper forms*, as close to the paper as possible:

* `Flatness`: Corollary `cor:flat` (first display), with `ϱ_d = switchErr C n d`;
* `RegCountDense`, `RegCountSparse`: the Liebenau–Wormald asymptotics of the number
  `(regGraphs n d).card` of `d`-regular bipartite graphs, Inputs `in:lw` and `in:lwsparse`;
* `TheoremC`: Theorem `thm:C`.

*Uniform forms*, which are what the deduction really uses: `FlatnessUniform`, `RegCountUniform`,
`TheoremCUniform`. Each says that an error is at most `ε n` with `ε n → 0`, for all large `n` and
all values of the second parameter in the range `1 ≤ d ≤ ⌈n^{0.55}⌉` (respectively
`n/2 ≤ k ≤ n - n^{0.55}`).

`Erdos725Proof/AssemblyUniform.lean` proves the uniform forms from the paper forms, and
`Erdos725Proof/AssemblyMain.lean` proves `Erdos725Target.Statement` from the uniform forms.

Choices made where the paper is not explicit are listed in the docstrings.
-/

open Finset Filter Topology

namespace Erdos725Proof

open Erdos725Target

/-- $X(n) = e^{5/6 - n/2}\,(n!)^{3n}/(n^2)!$, the asymptotic value of `L(n, n)`
(Theorem `thm:squares`). -/
noncomputable def squareForm (n : ℕ) : ℝ :=
  Real.exp (5 / 6 - (n : ℝ) / 2) * (n.factorial : ℝ) ^ (3 * n) / ((n * n).factorial : ℝ)

/-- $\binom nd^{2n}\binom{n^2}{nd}^{-1}$. -/
noncomputable def regMain (n d : ℕ) : ℝ :=
  (n.choose d : ℝ) ^ (2 * n) / ((n * n).choose (n * d) : ℝ)

/-- $\binom nd^{2n}\binom{n^2}{nd}^{-1}e^{-1/2}$, the asymptotic value of the number of
`d`-regular bipartite graphs on `n + n` vertices. -/
noncomputable def regForm (n d : ℕ) : ℝ := regMain n d * Real.exp (-1 / 2)

/-- The quantity $\varrho_d = C\big((d+25\ln n)^4/n^4+(d+25\ln n)^2/n^3\big)+n^{-3}$ of
Theorem `thm:sharp`. -/
noncomputable def switchErr (C : ℝ) (n d : ℕ) : ℝ :=
  C * (((d : ℝ) + 25 * Real.log n) ^ 4 / (n : ℝ) ^ 4
      + ((d : ℝ) + 25 * Real.log n) ^ 2 / (n : ℝ) ^ 3) + 1 / (n : ℝ) ^ 3

/- ### Paper forms -/

/-- **Corollary `cor:flat`** (first display): there are `C ≥ 0` and `n₀` such that for `n ≥ n₀`
and `1 ≤ d ≤ n^{3/5}/4 - 25 ln n`, any two `d`-regular graphs `B`, `B'` satisfy
`f(B'ᶜ) ≤ (1 + ϱ_d)^{nd} f(Bᶜ)`, where `f = decompCount (n - d)`.

Choices: the paper has `n₀ = 10^20`; here `n₀` is existentially quantified. The inequality
between the maximum and the minimum is written for all pairs. -/
def Flatness : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n ≥ n₀, ∀ d : ℕ, 1 ≤ d →
    (d : ℝ) + 25 * Real.log n ≤ (n : ℝ) ^ (3 / 5 : ℝ) / 4 →
    ∀ B ∈ regGraphs n d, ∀ B' ∈ regGraphs n d,
      (decompCount (n - d) B'ᶜ : ℝ) ≤ (1 + switchErr C n d) ^ (n * d) * decompCount (n - d) Bᶜ

/-- **Input `in:lw`** (Liebenau–Wormald, Theorem 1.1, regular case): for `1/2 < φ < 3/5` there is
`μ₀ > 0` such that for every sequence `d(n)` with `d/n < μ₀` eventually and
`d / log^K n → ∞` for every `K`,
`N_d = C(n,d)^{2n} C(n²,nd)^{-1} exp(-1/2 + θ_n)` with
`|θ_n| ≤ C (log² n / √n + d^{5φ-3})` for all large `n`.

Choices: `μ₀` may depend on `φ`; the constant `C` of the `O(·)` may depend on `φ` and on the
sequence `d`, and so may the threshold for `n`. This is the weakest reading of the `O(·)`. -/
def RegCountDense : Prop :=
  ∀ φ : ℝ, 1 / 2 < φ → φ < 3 / 5 → ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ d : ℕ → ℕ,
    (∀ᶠ n : ℕ in atTop, (d n : ℝ) / n < μ₀) →
    (∀ K : ℕ, Tendsto (fun n ↦ (d n : ℝ) / Real.log n ^ K) atTop atTop) →
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ θ : ℝ,
      |θ| ≤ C * (Real.log n ^ 2 / Real.sqrt n + (d n : ℝ) ^ (5 * φ - 3)) ∧
      ((regGraphs n (d n)).card : ℝ) = regMain n (d n) * Real.exp (-1 / 2 + θ)

/-- **Input `in:lwsparse`** (Liebenau–Wormald, Theorem 1.3, regular case): for `0 < ε < 1/2` and
every sequence `j(n) ≥ 1` with `j⁴ = o(n^{1-ε})`,
`N_j = C(n,j)^{2n} C(n²,nj)^{-1} e^{-1/2} (1 + θ_n)` with
`|θ_n| ≤ C (j⁴ n^{ε-1} + n^{ε-1/2})` for all large `n`.

Choices: the constant `C` of the `O(·)` and the threshold for `n` may depend on `ε` and on the
sequence `j`. -/
def RegCountSparse : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ j : ℕ → ℕ, (∀ n, 1 ≤ j n) →
    Tendsto (fun n ↦ (j n : ℝ) ^ 4 / (n : ℝ) ^ (1 - ε)) atTop (𝓝 0) →
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |((regGraphs n (j n)).card : ℝ) - regForm n (j n)|
        ≤ C * ((j n : ℝ) ^ 4 * (n : ℝ) ^ (ε - 1) + (n : ℝ) ^ (ε - 1 / 2)) * regForm n (j n)

/-- **Theorem `thm:C`**: there are `C` and `n₀` such that for `n ≥ n₀` and
`⌈n/2⌉ ≤ k ≤ n - n^{0.55}`,
`|ln L(k,n) - ln Φ(k,n)| ≤ C n/(n-k)² + C ln n / n`. Here `Φ = Erdos725Target.closedForm`, and
`⌈n/2⌉ ≤ k` is written `n ≤ 2 k`. -/
def TheoremC : Prop :=
  ∃ (C : ℝ) (n₀ : ℕ), ∀ n ≥ n₀, ∀ k : ℕ, n ≤ 2 * k → (k : ℝ) ≤ n - (n : ℝ) ^ (11 / 20 : ℝ) →
    |Real.log (Erdos725.L k n : ℝ) - Real.log (closedForm k n)|
      ≤ C * (n / ((n : ℝ) - k) ^ 2) + C * (Real.log n / n)

/- ### Uniform forms -/

/-- Flatness, uniform form: `f(B'ᶜ) ≤ (1 + ε n) f(Bᶜ)` for all `d`-regular `B`, `B'`, all
`1 ≤ d ≤ ⌈n^{0.55}⌉` and all large `n`, with `ε n → 0`. -/
def FlatnessUniform : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d →
    d ≤ ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ →
    ∀ B ∈ regGraphs n d, ∀ B' ∈ regGraphs n d,
      (decompCount (n - d) B'ᶜ : ℝ) ≤ (1 + ε n) * decompCount (n - d) Bᶜ

/-- The number of regular graphs, uniform form (Lemma `lem:Nj`, extended to `d = ⌈n^{0.55}⌉`):
`|N_d - regForm n d| ≤ ε n · regForm n d` for all `1 ≤ d ≤ ⌈n^{0.55}⌉` and all large `n`, with
`ε n → 0`. -/
def RegCountUniform : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d →
    d ≤ ⌈(n : ℝ) ^ (11 / 20 : ℝ)⌉₊ →
    |((regGraphs n d).card : ℝ) - regForm n d| ≤ ε n * regForm n d

/-- Theorem C, uniform form: `|ln L(k,n) - ln Φ(k,n)| ≤ ε n` for all
`n/2 ≤ k ≤ n - n^{0.55}` and all large `n`, with `ε n → 0`. -/
def TheoremCUniform : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ 2 * k →
    (k : ℝ) ≤ n - (n : ℝ) ^ (11 / 20 : ℝ) →
    |Real.log (Erdos725.L k n : ℝ) - Real.log (closedForm k n)| ≤ ε n

end Erdos725Proof
