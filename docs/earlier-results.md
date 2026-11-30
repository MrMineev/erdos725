# Earlier results in this repository

This file documents the Lean theorems proved before the main theorem. They are weaker than, and
not needed to state, `Erdos725Proof.erdos725_statement`, which is described in the README.

`L` is `Erdos725.L` from `google-deepmind/formal-conjectures`: `L k n` is the number of `k × n` Latin
rectangles, and `L n n` the number of Latin squares. No new definition of a Latin square or rectangle
is introduced.

**Main results** (`MainResults.lean`, stated with Mathlib and `Erdos725.L` only):

| Theorem | Statement |
|---|---|
| `MainResults.latinSquare_asymptotic` | `ln L(n,n) − (n² (ln n − 2) + (3/2) n ln n) = o(n ln n)` |
| `MainResults.latinRectangle_asymptotic` | for `k n < n`: `ln L(k n, n) − ln[(n!)^k ((n)_k / n^k)^n (1 − k/n)^(−n/2) e^(−k/2)] = o(n ln n)` |
| `MainResults.latinRectangle_explicit` | for `k < n`: the absolute value of the same difference is at most `(303/2) n ln n + 198 n` |
| `MainResults.latinRectangle_sharp` | for `k ≤ n − 3`: the absolute value of the same difference is at most `137 n ln(n / (n − k))` |
| `MainResults.latinRectangle_linear` | for `k ≤ n − 3` and `2k ≤ n`: the absolute value of the same difference is at most `274 k` |

They are `LatinAsymptotics.mainStatement` (`LatinAsymptotics/Tree/PoFinal.lean`, for the definition
`MainStatement` in `LatinAsymptotics/Statement.lean`), `LatinAsymptotics.latinRectangle_asymptotic` and
`LatinAsymptotics.log_L_sub_log_godsilMcKay_le` (`LatinAsymptotics/GodsilMcKay.lean`) with the
definitions unfolded.

Status: all are proved, with no hypothesis. No file contains `sorry`, and the theorems depend only on
the axioms `propext`, `Classical.choice`, `Quot.sound`.

To check: `lake exe cache get && lake build`. The build prints the axioms of the three theorems of
`MainResults.lean`. Then read `Erdos725.L` in formal-conjectures and the statements in
`MainResults.lean`. `lake env lean Check.lean` prints the axioms of the intermediate theorems.

The theorem of Kwan, Sah and Sawhney (2022), that the expected number of intercalates of a uniformly
random Latin square is `O(n²)`, is not formalized and not used. The Lean proof and the paper (Section 12)
use instead **`intercalate_log_bound`** (`Inter/Bound.lean`): the Latin squares of order `n` contain at
most `496 n² (1 + ln n)² L(n,n)` intercalates. It is proved in `Inter/`:

## Latin rectangles

The main statement for rectangles is `latinRectangle_asymptotic` in `LatinAsymptotics/GodsilMcKay.lean`:
for every `k : ℕ → ℕ` with `k n < n` for all `n ≥ 1`,

    ln L(k n, n) - ln godsilMcKay (k n) n = o(n ln n),

where `godsilMcKay k n = (n!)^k ((n)_k / n^k)^n (1 - k/n)^(-n/2) e^(-k/2)` is the Godsil–McKay formula
(`(n)_k` is `Nat.descFactorial n k`). The explicit version `log_L_sub_log_godsilMcKay_le` says that for all
`k < n`, `|ln L(k,n) − ln godsilMcKay k n| ≤ (303/2) n ln n + 198 n`. For `k = n` the formula is not
defined and the statement is `mainStatement`. To check these, read `Erdos725.L`, `godsilMcKay` and the
two statements. They follow from the finer statements below.

A sharper bound away from squares is in `LatinAsymptotics/RectSharp.lean`: for `k + 3 ≤ n`,

    |ln L(k,n) − ln godsilMcKay k n| ≤ 137 n ln(n / (n − k))        (`log_L_sub_log_godsilMcKay_le_log`)

so the error is `O(n)` for `k ≤ (1 − η) n`, and at most `274 k` for `k ≤ n/2`
(`log_L_sub_log_godsilMcKay_le_linear`). The proof adds one row at a time. The lower bound for one
row is `L_succ_ge`. The upper bound is `log_L_succ_le_denseRow` (`Upper/RectStep.lean`): the dense row
bound applied to the last row of a uniformly random `(k+1) × n` Latin rectangle. It needs a bound for
the number of certain `4`-cycles through the last row, `sum_rect_QR_le` (`Upper/RectQ.lean`), which
follows from the Cauchy–Schwarz inequality and the symmetry between the rows of a rectangle.

For rectangles, `LatinAsymptotics/Rectangles.lean` and `LatinAsymptotics/RectanglesClosed.lean` prove the
following for `Erdos725.L k n`, with no hypothesis. Write

    P_d = d^n · d!/d^d · ((d-1)/d)^((d-1)(n-d))        (`rectP n d`)

for the lower bound on the number of ways to add a row when every column has `d` unused symbols, and

    F(k,n) = k ln n! + n ln( n! / ((n-k)! n^k) ) + (n (H_n - H_{n-k}) - k) / 2        (`rectClosed n k`)

with `H_m` the harmonic number (Mathlib's `harmonic`). In the Lean statements the product over
`d = n-k+1, …, n` is written `∏ j ∈ range k, rectP n (n - j)`, and the one over `d = 1, …, n-k` is
`∏ j ∈ Ico k n, rectP n (n - j)`.

| Theorem | Statement |
|---|---|
| `rect_lower` | for `k ≤ n`: `∏_{d=n-k+1}^{n} P_d ≤ L(k,n)` |
| `rect_upper` | for `k ≤ n`: `L(k,n) · ∏_{d=1}^{n-k} P_d ≤ L(n,n)` |
| `rect_log_sandwich` | for `k ≤ n`: `0 ≤ ln L(k,n) − Σ_{d=n-k+1}^{n} ln P_d ≤ ln L(n,n) − Σ_{d=1}^{n} ln P_d` |
| `rect_log_explicit` | for `1 ≤ n`, `k ≤ n`: `0 ≤ ln L(k,n) − Σ_{d=n-k+1}^{n} ln P_d ≤ (303/2) n ln n + 194 n` |
| **`rect_asymptotic`** | for every `ε > 0`, for all large `n` and all `k ≤ n`: `|ln L(k,n) − Σ_{d=n-k+1}^{n} ln P_d| ≤ ε n ln n` |
| `sum_log_rectP_closed` | for `1 ≤ n`, `k ≤ n`: `|Σ_{d=n-k+1}^{n} ln P_d − F(k,n)| ≤ 3n` |
| `rect_closed_explicit` | for `1 ≤ n`, `k ≤ n`: `|ln L(k,n) − F(k,n)| ≤ (303/2) n ln n + 197 n` |
| **`rect_closed_asymptotic`** | for every `ε > 0`, for all large `n` and all `k ≤ n`: `|ln L(k,n) − F(k,n)| ≤ ε n ln n` |
| `rect_closed_isLittleO` | for every `k : ℕ → ℕ` with `k n ≤ n`: `ln L(k n, n) − F(k n, n) = o(n ln n)` |

The two inequalities `rect_lower`, `rect_upper` use only the row-extension bound `L_succ_ge` (Gurvits);
the asymptotic statements combine them with `mainStatement` and `log_L_two_sided`. The constants are not
optimized. These theorems are in `Check.lean` and depend only on `propext`, `Classical.choice`,
`Quot.sound`. They determine `ln L(k,n)` up to `o(n ln n)`; they do not give `L(k,n)` up to a factor
`1 + o(1)`, which is what Erdős Problem 725 (`Erdos725.erdos_725`) asks for. They are earlier, weaker results;
the theorem that answers Problem 725 is `Erdos725Proof.erdos725_statement` (see the README).

| File | Content |
|---|---|
| `Inter/Bregman.lean` | `card_ext_le`: a `k × n` Latin rectangle has at most `exp(n ln((n-k)!)/(n-k))` extensions by one row (Brègman's bound, by the entropy argument of the project) |
| `Inter/Complete.lean` | `sum_restr_le`: the average over Latin squares of a nonnegative function of the first `k` rows is at most `exp(n (1 + ln n)²)` times its average over `k × n` Latin rectangles |
| `Inter/PermSwap.lean` | two-cycles of a permutation after multiplication by a transposition |
| `Inter/Switch.lean` | `switch_exp`: for `4(k+1) ≤ n`, `Σ_Q 2^{T(Q)} ≤ (120k+1) 2^{120k} L(k+1,n)`, `T` = number of columns in intercalates through row 0 (switching two entries of a row) |
| `Inter/Bound.lean` | `intercalate_log_bound` |

Chain: `intercalate_log_bound`, `poissonLimit → MainStatement` (`mainStatement_of_poissonLimit`), with
`poissonLimit : PoissonLimit` proved in `Tree/` (by a route through laws of
likelihood ratios on `[0, ∞]` instead of random trees). The statement
`IntercalateBound` (Kwan, Sah, Sawhney) remains in `Intercalates.lean` but the main theorem does not use it.

**`log_L_two_sided` is proved with no hypothesis: for all `n ≥ 1`, `n²(ln n − 2) + (3/2) n ln n − n ≤ ln L(n,n) ≤ n²(ln n − 2) + 153 n ln n + 193 n`** (`Upper/Uncond.lean`; the intercalate bound is replaced by the trivial `I ≤ n³`; the constant is not optimized and the paper's `4.86` is not formalized).

**`upper_bound_nlogn` is proved: `IntercalateBound → ∃ K, ∀ n ≥ 1, ln L(n,n) ≤ n²(ln n − 2) + K n (1 + ln n)`**
(`K = 103 + 20 C`, not optimized). It does not use `MiddleBound`. The constant `3.53` of the paper and the constants
`2.76`, `2.32`, `1.953` of its companion note (`writeup/latin_constants.pdf`) are not formalized.
No file contains `sorry`.

| File | Content |
|---|---|
| `Statement.lean` | the target statement (a definition) |
| `RowExtension.lean` | adding a row to a Latin rectangle = permanent of a 0-1 matrix with all line sums `n - k` |
| `Gurvits/*.lean` | `gurvits_permanent`: Gurvits's permanent inequality in the Laurent–Schrijver form |
| `ProductAsymptotics.lean` | elementary estimates (Stirling, harmonic sums, `ln g(d) ≥ -1 + 1/(2d)`) |
| `Reduction.lean` | `mainStatement_of_upperBound`: the main statement follows from `UpperBound` (`ln L(n,n) ≤ n²(ln n − 2) + (3/2 + ε) n ln n` eventually, for every `ε > 0`) |
| `Intercalates.lean` | `intercalates`; `IntercalateBound`: the theorem of Kwan–Sah–Sawhney (statement only; not used by `mainStatement`) |
| `Upper/Entropy.lean` | Section 3: chain rule and Gibbs' inequality for a uniformly random Latin rectangle (`RowRule.log_L_le`) |
| `Upper/Bernoulli.lean` | independent Bernoulli variables on a finite set; the covariance lemma (`cov_lemma`, Lemma "cov") |
| `Upper/Sequential.lean` | guessing a function one value at a time in a fixed order is a sub-probability (`Guess.sum_seqProb_le_one`) |
| `Upper/RandomOrder.lean`, `Upper/Beta.lean` | the set of points before `u` in a uniformly random order is a mixture over `s ∈ [0,1]` of independent Bernoulli sets (`avg_before_eq_integral`); Beta integral |
| `Upper/OrderGibbs.lean` | Step 1 of the row bound (`exists_order_rule`): the random-order rule is a sub-probability and its cost is `Σ_u ∫_0^1 E_s[-ln ρ] ds` |
| `Upper/TimedRule.lean` | the same for rules that depend on the time `t_u` of the column, piecewise constant in time (`exists_timed_rule`) |
| `Upper/RowCost.lean` | `log_L_le_of_guesses`: the master inequality `ln L_n ≤ E Σ_rows Σ_u Σ_i ∫ E_x[-ln ρ] dx` for any family of guesses (this is Step 1 of every row bound of the paper) |
| `Upper/RowBound.lean`, `Upper/RowBoundMain.lean` | Steps 2–5 of Proposition "row" for one column and fixed `s` (`BGraph.row_cost_le`), for any regular bipartite graph |
| `Upper/Leftover.lean` | the leftover graph of a Latin rectangle is regular; `row_cost_le_latin` |
| `Upper/PermCount.lean` | counting the orders of the rows (`card_perm_rows`, eq. "prob" of the paper) |
| `Upper/RowPerm.lean` | row permutations of Latin squares (`permRows`, `sum_rect_eq_sum_perm`) |
| `Upper/Exch.lean`, `Upper/ExchQ.lean`, `Upper/ExchQ0.lean` | Lemma "exch": `sum_Qrow_le` (`E Q ≤ d³ + d²`), `sum_Q0row_le` (`E Q⁰ ≤ d² + 4d E I / n²`), `Q0row_le_mul` |
| `Upper/MatchGuess.lean`, `Upper/Russo.lean`, `Upper/Trunc.lean` | Lemma "alt" (`BGraph.extCount_le`) and the second part of Proposition "trunc" (`BGraph.block_cost_le`): the columns revealed last cost at most `ln 2 · Σ_ℓ s₀^ℓ a_ℓ` |
| `Upper/CycleCount.lean`, `Upper/AltCount.lean` | counting alternating cycles by walks (`BGraph.sum_altCycles_le`); a weaker form of Lemma "altcount" that suffices for `3/2` (see `PLAN.md`) |
| `Upper/Consts.lean`, `Upper/InvMoments.lean` | Section 6, elementary part: `(d-1) s e₂ = 1 - e₁`, eq. (b), `κ ≤ 1/36`, `κ₀ ≤ 1/4`, binomial inverse moments (`binE_invProd_le`) |
| `Upper/KappaBound.lean` | eq. (kappa): `κ ≤ 1/((d-2)(d-1)d(d+1)s⁴)`, `κ₀ ≤ 6/((d-1)d(d+1)(d+2)s⁴)` |
| `Upper/Assemble.lean`, `Upper/RowSum.lean`, `Upper/Frame.lean` | frame of Theorem "transfer" (`log_L_le_frame`): row rule before time `a₁`, an arbitrary rule on `[a₁, a₂]`, uniform matching after `a₂`, summed over columns and Latin squares |
| `Upper/E1.lean`, `Upper/Moments.lean`, `Upper/PhiBound.lean` | `RowConst.Phi_le`: `Φ_d(s) ≤ ln(ds) + 16/(ds)²` for `ds ≥ 4` (replaces the constants `K_0^*`, `I(θ)` of the paper; see `PLAN.md`) |
| `Upper/ErrBound.lean` | `RowConst.errT_le`: `errT C s d ≤ (9+3C)/s` for `ds ≥ 4` |
| `Upper/DensePair.lean`, `Upper/DenseConsts.lean`, `Upper/DenseTerm.lean`, `Upper/DenseRow.lean`, `Upper/DenseCost.lean`, `Upper/DenseSum.lean`, `Upper/DensePos.lean`, `Upper/DenseF.lean`, `Upper/DenseG.lean` | dense row bound (Proposition "dense"), Steps A–E for fixed `s`: `BGraph.dense_term_le`, `BGraph.dense_cost_le`, and summed over columns and Latin squares `sum_dense_le'`; Steps F, G in `Upper/DenseF.lean`, `Upper/DenseG.lean`: `PsiD_le`, `integral_log_PsiD_le` (`∫₀¹ ln Ψ ≤ ln(n/d) - (1/d - 1/n) ln d + 135/d`); `Upper/DenseInt.lean`: `sum_integral_dense_le`, the integrated dense row bound `n(ln d - 1) + ln d - ½ ln n + 137 n/d` per row (`d = n - k ≥ 4`); it is useful only for rows with `d ≥ εn` |
| `Upper/FrameDense.lean`, `Upper/EarlyInt.lean`, `Upper/Crude.lean`, `Upper/RowKinds.lean` | the frame with dense rows (`log_L_le_frame_dense`); `∫_{Λ/d}^1 (nΦ + errT)` (`integral_rowBound_le`); the crude guess for the boundedly many rows with small `d`; the bound for each kind of row |
| `Upper/Final.lean` | `log_L_le_final`: the sum over the rows, for fixed `n`, given the cost of the middle rule |
| `Upper/Main.lean` | `MiddleBound` (hypothesis: the middle rule costs at most `(n/d)(Λ ln Λ − Λ + 1/2 + δ)` on rows with `d₀ ≤ d ≤ ηn`), `upperBound_of_middleBound`, **`mainStatement_of_middleBound`** |
| `Upper/Middle.lean` | `PointwiseMiddle` (hypothesis: at each time `x = 1 − s`, `θ/d ≤ s ≤ Λ/d`, the middle rule costs at most `n (c(ds) + δ/(2Λ))` with `∫_θ^Λ c ≤ Λ ln Λ − Λ + 1/2 + δ/2`), `middleBound_of_pointwise : PointwiseMiddle → MiddleBound`, `mainStatement_of_pointwiseMiddle` |
| `Transfer/Pattern.lean`, `Transfer/PatternCount.lean` | patterns and their copies in a row of a Latin square; **`sum_copies_le`** (Lemma "patcount": expected number of copies), first step towards `PointwiseMiddle` |
| `Upper/Weak.lean` | **`upper_bound_nlogn`**: the upper bound with error `O(n ln n)` from `IntercalateBound` alone (row rule for `s ≥ 1/(2d)`, uniform matching afterwards; no tree argument) |
| `Upper/Uncond.lean` | **`upper_bound_nlogn_unconditional`**, **`log_L_two_sided`**: the `O(n ln n)` upper bound with no hypothesis (uses `intercalates ≤ n³` instead of `IntercalateBound`) |
| `LowerBound.lean` | `lower_bound`: for all `n ≥ 1`, `ln L(n,n) ≥ n²(ln n − 2) + (3/2) n ln n − n` |
| `Rectangles.lean`, `RectanglesClosed.lean`, `GodsilMcKay.lean` | Latin rectangles: **`latinRectangle_asymptotic`**, `rect_lower`, `rect_upper`, **`rect_asymptotic`**, **`rect_closed_asymptotic`** (see the section above) |
| `Upper/RectQ.lean`, `Upper/RectStep.lean`, `RectSharp.lean` | Latin rectangles, sharper bound: `sum_rect_QR_le`, `log_L_succ_le_denseRow`, **`log_L_sub_log_godsilMcKay_le_log`**, **`log_L_sub_log_godsilMcKay_le_linear`** |

`lower_bound`, `upper_bound_nlogn`, `mainStatement_of_middleBound` and `mainStatement` depend only on the axioms `propext`,
`Classical.choice`, `Quot.sound` (check with `#print axioms`).

`Transfer/*.lean`: the transfer from the leftover graph of a Latin square to the tree of words (pattern
counts, coupling lemma, collisions). `Tree/*.lean`: binomial to Poisson, the likelihood-ratio laws, the
Bethe inequality, the large-rate estimate, and `poissonLimit`. The table above does not list these files
one by one.

Section numbers and paper names in this file refer to `writeup/latin_squares.pdf` and its companion
notes in [MrMineev/latin-squares-asymptotics](https://github.com/MrMineev/latin-squares-asymptotics),
where these results were first developed, not to `paper/erdos725.pdf`.

Build: `lake exe cache get && lake build` (Lean `v4.33.1`; revisions pinned in `lake-manifest.json`).
