# Formalization plan

Target: `LatinAsymptotics.MainStatement`. Definitions in the statement come only from Mathlib and
`google-deepmind/formal-conjectures` (`Erdos725.L`). Scope: the coefficient 3/2 only (no intermediate
constants 2.76 / 2.32 / 1.953, no 1-factorizations).

## Lower bound (`LowerBound.lean`)

DONE, no `sorry`: `lower_bound`.

1. `gurvits_permanent`: DONE (`Gurvits/`, axioms: propext, Classical.choice, Quot.sound). It was proved following Follow Laurent–Schrijver (M. Laurent, A. Schrijver, *On Leonid Gurvits's proof for permanents*, Amer. Math. Monthly 117 (2010))
   (Section 3, eqs. (17)–(28) and what follows). Suggested Lean design:
   - polynomials: `MvPolynomial (Fin (n+1)) ℝ`, last variable split off with `MvPolynomial.finSuccEquiv`
     (or work with `Polynomial (MvPolynomial (Fin n) ℝ)`); `p' = coeff 1`;
   - `HStable p`: no zero of the complexified polynomial with all coordinates of positive real part;
   - `cap p = ⨅ x > 0, p(x) / ∏ x_i`;
   - DONE (`Gurvits/Univariate.lean`, `gurvits_univariate`): if `c t ≤ ∏ (1 + a_i t)` for all `t > 0`,
     `a_i ≥ 0`, then `c g(k) ≤ ∑ a_i` (the AM–GM step at the end of the proof of Theorem 1);
   - Lemma 1 `|p(x)| ≥ |p(Re x)|` (factor `s ↦ p(x + s Re x)` over ℂ);
   - Theorem 1: `p'` is zero or H-stable, and `cap p' ≥ g(deg_{x_n} p) cap p`
     (three cases: `p(y,0)=0`; degree ≤ 1 in `t`; general case via (27), (28) and AM–GM);
   - Proposition 1: `cap p_A = 1` for doubly stochastic `A` (weighted AM–GM), `p_A` is H-stable,
     `q_0 = per A`, degree of `x_i` in `q_i` is at most `min(i, #nonzeros of column i)`.
2. `log_prod_rowBound`: DONE (`ProductAsymptotics.lean`, explicit constant `C = 1`). Was: elementary asymptotics, see the paper, "Proof of Proposition lower".

## Upper bound (not started)

Goal: `IntercalateBound → UpperBound` (`Intercalates.lean`, `Reduction.lean`); then
`mainStatement_of_upperBound` gives `IntercalateBound → MainStatement`.

External input: Theorem KSS (Kwan–Sah–Sawhney), used in Lemma `patcount` and eq. (Q0). It is a
hypothesis; formalizing it is out of scope.

Dependency chain of Theorem `threehalves` in the paper (all of it has to be formalized):

1. DONE (`Upper/Entropy.lean`, counting form). Entropy set-up (Section 3): chain rule `ln L_n = Σ_i H(σ_i | σ_<i)`, Gibbs' inequality.
   Mathlib has no Shannon entropy of finite random variables with a chain rule in usable form;
   to be done by hand for uniform measures on finite types (counting form).
   Design for the rows: no continuous random times. A row is guessed along a uniformly random
   order of the columns (finite average); the rule is the geometric mean over orders, which is a
   sub-probability by Jensen. The link to the paper's `∫ ds` is the identity
   `avg over orders of F(columns before u) = ∫_0^1 E_s F ds` (Beta integral). DONE
   (`Upper/OrderGibbs.lean`). Rules depending on the time `t_u` (thresholds `s_0`, `s_1` of the paper)
   are handled by `Upper/TimedRule.lean`: the rule may only be piecewise constant in time; the
   combined guess is a weighted geometric mean with Beta weights.
   DONE: Lemma `cov` (`Upper/Bernoulli.lean`, `cov_lemma`).
   DONE: master inequality `log_L_le_of_guesses` (`Upper/RowCost.lean`). Every row bound of the
   paper is now: choose guesses `g k M i` (piece `i` of the time axis, `x = t_u = 1 - s` is the
   probability that another column is revealed), and bound
   `Σ_u Σ_i ∫_{a i}^{a (i+1)} Σ_{B ⊆ C \ u} x^|B| (1-x)^(n-1-|B|) (-ln ρ_i(u, B, σ, σ u)) dx`.
   Design decisions for what follows:
   - Block steps (Proposition `trunc`: the columns with `t_c ≥ 1 - s_0` are guessed as one block,
     cost `ln pm(H)`) are NOT in the framework. Replace the block by the per-column posterior rule
     `ρ(u, B, σ, w) = pm(H_B with u ↦ w) / pm(H_B)` on the time piece `[1 - s_0, 1]`; its total cost
     telescopes to `E_{s_0} ln pm(H)` by Russo's formula
     `d/dx Σ_B x^|B| (1-x)^(|V|-|B|) f(B) = Σ_u Σ_{B ⊆ V \ u} x^|B| (1-x)^(|V|-1-|B|) (f(B ∪ u) - f(B))`
     (to prove by induction with `Eb_insert`) and the fundamental theorem of calculus.
   - Needed `Eb` utilities: reindex `Σ_{B ⊆ V} x^|B| (1-x)^(..) F(B)` as `Eb`; `Eb (g |U ∩ I|) = binE`
     (special case of `cov_lemma` with `I₂ = ∅`); conditioning on one variable;
     `binE (k+1) (j ↦ j g(j)) = (k+1) s binE k (g ∘ succ)`.
   IN PROGRESS: `Upper/RowBound.lean`. Done there: constants `RowConst.beta/e1/e2/cE/kappa0/kappa`
   (with `cE = e1^2 + (d-1) s e2^2`, so `b cE = 1` by definition), `Eb_inv_one_add_mul_le`,
   `Eb_inv_two_add_mul_le` (from `cov_lemma`), `BGraph.unrev_sdiff`, `avail_sdiff`,
   `card_avail_sdiff`, `Z_sdiff`, `BGraph.c0`, `BGraph.cw`, `binE_pos`, `cE_pos`.
   DONE: `BGraph.row_cost_le` (`Upper/RowBoundMain.lean`, Steps 2-5 for fixed `u`, `s`) and its
   specialization `row_cost_le_latin` to the leftover graph of a Latin square (`Upper/Leftover.lean`):
   the integrand of `log_L_le_of_guesses` for `rowGuess` at time `x = 1 - s` is at most
   `2 beta + ln cE + (1/cE) x (c0 (1-x) kappa0 + (Σ_w cw) (1-x)^2 kappa)`.
   DONE (`Upper/PermCount.lean`): eq. (prob) in counting form, `card_perm_rows`:
   `n^(|J|+1) * #{π : π k = m ∧ ∀ a ∈ J, k < π⁻¹ a} ≤ n! * (n-k)^|J|` (also needed for Lemmas
   `altcount`, `patcount`).
   Plan for `exch`: row permutations act on `Rect n n` by `X ∘ π`, so `n! Σ_X f X = Σ_X Σ_π f (X ∘ π)`.
   Adjacency in the leftover graph of the first `k` rows of `X ∘ π`: `c ∼ X (π a) c` iff `k ≤ a`.
   `Q_k(X) = #{(u, y, a, b, c) : y ≠ u, a, b, c > k, a ≠ b, a ≠ c, X b u = X k y, X c y = X a u}`
   (`w = X a u`, `w' = X k y`); for `X ∘ π` substitute `m = π k`, `a' = π a`, ...; given `(m, u, y, a')`
   the rows `b'`, `c'` are determined; `J = {a', b', c'}` has 3 elements (bound `n^4 · n!/n · (d/n)^3`)
   or `b' = c'` and then `a'` is determined by `(m, u, y)` (bound `n^3 · n!/n · (d/n)^2`).
   DONE (`Upper/RowPerm.lean`): `permRows`, `sum_rect_eq_sum_perm`, `rowOf`, `rowOf_permRows`,
   `leftover_adj_iff` (`c ∼ w` iff `k ≤ rowOf X c w`).
   Simplified tuple set for `Q` (file `Upper/Exch.lean`, to write):
   `QT X k = {(u, y, a) : y ≠ u ∧ k < a ∧ k < rowOf X u (X k y) ∧ k < rowOf X y (X a u) ∧ X a u ≠ X k y}`.
   (i) `Σ_u Σ_{w ∈ W_u} cw ≤ |QT X k|` by the injection `(u, w, x) ↦ (u, x, rowOf X u w)`.
   (ii) `n^4 Σ_π |QT (permRows π X) k| ≤ n^4 n! (d^3 + d^2)`: fibre the set of `(π, u, y, a)` over
   `(m, u, y, a') = (π k, u, y, π a)`; the fibre injects into
   `{π : π k = m ∧ ∀ x ∈ {a', b', c'}, k < π⁻¹ x}`, `b' = rowOf X u (X m y)`, `c' = rowOf X y (X a' u)`;
   `a' ≠ b'`, `a' ≠ c'`; if `b' = c'` then `a' = rowOf X u (X b' y)` is determined by `(m, u, y)`.
   DONE (`Upper/Exch.lean`): `QT`, `card_perm_Q`, `sum_perm_card_QT`
   (`Σ_π |QT (permRows π X) k| ≤ n! (d^3 + d^2)`), i.e. step (ii).
   DONE (`Upper/ExchQ.lean`): `Qrow`, `Qrow_le`, `sum_Qrow_le` (`Σ_X Q ≤ (d^3+d^2) L`). TODO: Q0:
   `Σ_X Σ_u Σ_w cw ≤ (d^3 + d^2) L` by `sum_rect_eq_sum_perm`; then the same for `c0`/`Q0` with
   intercalates (pairs `(u, y)`, `y ≠ u`, `k < rowOf X u (X k y)`, `k < rowOf X y (X k u)`; rows
   `f1 = rowOf X u (X m y)`, `f2 = rowOf X y (X m u)`; `f1 = f2` gives an intercalate of rows `m, f1`,
   columns `u, y`; compare with `intercalates` in `Intercalates.lean`).
   DONE (`Upper/ExchQ0.lean`): `Q0row`, `sum_Q0row_le`
   (`n^2 Σ_X Q0 ≤ n^2 d^2 L + 4 d Σ_X I(X)`), `Q0row_le_mul` (`Q0 ≤ n (d-1)`). Lemma `exch` is complete.
   NEXT: sum `row_cost_le_latin` over `u`, `X` (uses `sum_Qrow_le`, `sum_Q0row_le`, `IntercalateBound`),
   integrate over `x` and plug into `log_L_le_of_guesses`; then the asymptotics of `beta`, `cE`, `kappa`.
   DONE (`Upper/MatchGuess.lean`, `Upper/Russo.lean`, `Upper/Trunc.lean`): Lemma `alt` and the second
   part of Prop. `trunc`: `BGraph.matchGuess` (conditional law of a uniform perfect matching),
   `BGraph.extCount_le` (`≤ 2^c`), Russo's formula `integral_sum_Eb_diff`, `BGraph.block_cost_le`
   (cost of the columns after time `a` is `≤ ln 2 Σ_γ (1-a)^{|supp γ|}`). Alternating cycles are cyclic
   permutations `γ` of the columns with `c ∼ σ (γ c)` on the support (`BGraph.altCycles`).
   DONE (`Upper/CycleCount.lean`, `Upper/AltCount.lean`): `BGraph.sum_altCycles_le`:
   `Σ_γ t^{ℓ(γ)} ≤ |C| t r/(1-r)`, `r = t(d-1)`, pointwise (no averaging over Latin squares).
   DEVIATION FROM THE PAPER: this replaces Lemma `altcount`/Cor. `alt` (bound `θ²/(1-θ) + 1 + O(n/d²)`
   per row) by the weaker `(n/d) θ²/(1-θ)` per row, i.e. an extra `ln 2 · θ²/(1-θ) · n ln n` in total.
   This suffices for `3/2` because `θ` is arbitrary in Theorem `transfer` and `κ_ψ(θ,Λ)` is bounded by a
   quantity independent of `θ` in the proof of Theorem `threehalves`; let `θ → 0` at the end.
   DONE (`Upper/Consts.lean`): `RowConst.e2_eq` (`(d-1) s e2 = 1 - e1`), `RowConst.one_le_mul_cE`
   (eq. (b): `1/cE ≤ 1 + (d-1)s`), `kappa_le` (`≤ 1/36`), `kappa0_le` (`≤ 1/4`), `binE_le_const`.
   DONE (`Upper/InvMoments.lean`): `binE_invProd_le` (binomial inverse moments), `binE_mono`.
   DONE (`Upper/KappaBound.lean`): `RowConst.kappa_mul_le`, `RowConst.kappa0_mul_le` (eq. (kappa) is complete).
   Eqs. (kappa), (b) are now fully formalized. NEXT: closed form `e1 = (1-(1-s)^d)/(d s)`, Lemmas `comp`, `K0`, `A`
   restricted to `s ≥ Λ/d`. (done item:) the `s^{-4}` halves of eq. (kappa) from `binE_invProd_le` with `r = 4`
   (`kappa`: `(j+2)(j+3) ≥ (j+1)(j+4)`; `kappa0`: `(j+3)(j+4) ≤ 6 (j+1)(j+2)`); closed form `e1 = (1-(1-s)^d)/(d s)`; Lemmas `comp`, `K0`, `A`.
   Only the range `s ≥ Λ/d` of the row rule is used by Theorem `transfer`, so of Lemma `A` only
   `∫_{Λ/d}^1` is needed, and of Lemma `K0` the integral `∫_{s_1}^1 (2β + ln cE)`.
   LATER: assemble the truncated row bound in the form of `log_L_le_of_guesses` with `r = 2` intervals
   (`rowGuess` on `[0, 1-s₀]`, `matchGuess` on `[1-s₀, 1]`), using `row_cost_le_latin`, `sum_Qrow_le`,
   `sum_Q0row_le`, `BGraph.block_cost_le`, `BGraph.sum_altCycles_le`.
   (old note) Lemma `exch` in counting form (`Σ_X Σ_u Σ_w cw ≤ (d^3 + d^2) L`, `Σ_X Σ_u c0 ≤ d^2 L + (4d/n^2) Σ_X I(X)`)
   via the action of row permutations on `Rect n n`; then the constants (kappa), (b), `(d-1) s e2 = 1 - e1`
   (`binE_mul_self`), closed form of `e1`; Lemmas `comp`, `K0`, `A`; Sections 7-11.
   NOTE: the transfer theorem only uses the row rule for `s ≥ Λ/d` (pieces of the time axis), so the
   integrated Proposition `row` itself is not needed, only `row_cost_le_latin` integrated over a piece.
   DONE (`Upper/RowCost.lean`): `log_L_le_of_guesses` now allows break points `a k i` depending on the row `k`.
   DONE (`Upper/Assemble.lean`, `Upper/RowSum.lean`, `Upper/Frame.lean`): **frame of Theorem `transfer`**,
   `log_L_le_frame`: for `0 ≤ a₁ k ≤ a₂ k ≤ 1`, any guess `mid` (positive at the truth) and `(1-a₂)(d-1) < 1`,
   `ln L_n ≤ Σ_k [ ∫_0^{a₁} (n Φ_d(1-x) + errT C (1-x) d) dx + midCost mid a₁ a₂ k
                   + ln 2 · n t r/(1-r) ]`, `t = 1-a₂`, `r = t(d-1)`, `d = n-k`,
   given `Σ_X I(X) ≤ C n² L_n` (the KSS hypothesis; convert `∑ᶠ` to `∑` when applying).
   `Phi s d = 2 beta + ln cE`, `errT C s d = (1/cE)(1-s)(s κ0 (d²+4Cd) + s² κ (d³+d²))`,
   `Guess.costAt g σ u x` = the Bernoulli(x) expectation of `-ln ρ`, `midCost` = its average over squares.

   ## DONE: `upper_bound_nlogn` (`Upper/Weak.lean`): `IntercalateBound → ln L_n ≤ n²(ln n − 2) + K n (1 + ln n)`,
   `K = 103 + 20 C`, without `MiddleBound`. Constants 3.53 / 2.76 / 2.32 / 1.953 are not formalized.

   ## STATE (27 Nov, evening): `mainStatement_of_middleBound : IntercalateBound → MiddleBound → MainStatement`
   is proved (`Upper/Main.lean`). (R1), (R2), (R3), (R6) below are done; the weaker cycle count suffices
   (it enters only through `ln 2 · θ²/(1-θ) ≤ δ`). THE ONLY REMAINING OBLIGATION is `MiddleBound`
   = (R4) + (R5): for every `δ > 0` find `θ, Λ, d₀, η` and guesses `mid` with
   `midCost mid (1 - Λ/d) (1 - θ/d) k ≤ (n/d)(Λ ln Λ - Λ + 1/2 + δ)` for `d₀ ≤ d = n-k ≤ η n`.
   In the paper: Theorem `transfer` gives `(n/d)(∫_θ^Λ C_∞ + small)` with errors `O(√(n/d) + n d^{-3/2})`
   (absorbed for `δ^{-2} ≤ d ≤ δ² n`), and Section 11 gives `∫_θ^Λ C_∞ ≤ Λ ln Λ - Λ + 1/2 + δ`.
   CHECK when formalizing: that the paper's statements give `MiddleBound` exactly in this form.

   ## REMAINING OBLIGATIONS FOR 3/2 (decided 27 Nov; use `a₁ = 1 - Λ/d`, `a₂ = 1 - θ/d`)

   (R1) **Analytic inequality replacing Lemmas `comp`, `K0`, `I`, `Fpois` and Prop. `bayes`(c).**
        Numerically (d = 2..5000, all s) `Phi s d ≤ ln(d s) + 1/(d s)²` (sup of `(Φ - ln(ds))(ds)²` is ≈ 0.91,
        attained at `ds ≈ 3.2`; equality `Φ = ln d` at `s = 1`). NOT YET PROVED, not in the paper. If proved,
        `n ∫_{Λ/d}^1 Φ_d ≤ n(ln d - 1) - (n/d)(Λ ln Λ - Λ) + n/(dΛ)`, so `K_0^*` and `I(Λ)` never appear
        (in the paper they cancel through Prop. `bayes`(c): `I(Λ) = Λ ln Λ - Λ + K_0^* + O(1/Λ)`).
        Ingredients: closed form `e1 = (1-(1-s)^d)/(ds)`, `(d-1)s e2 = 1 - e1` (done), Jensen-type bound for
        `beta = E ln(1+Bin(d-1,s))`.
        DONE (`Upper/E1.lean`): `RowConst.e1_eq`: `d s e1 = 1 - (1-s)^d`.
        Only the range `ds ≥ Λ₀` is needed, with any constant `c` in place of 1. PROOF SKETCH (`μ = ds`, `q = 1-s`,
        `m = (d-1)s = μ - s`, so `1 + m = μ + q`):
        (i) `ln(1+x) ≤ x - x²/2 + x³/3` for `x > -1`, with `x = (B-m)/(1+m)`, `B ~ Bin(d-1,s)`
            (`E(B-m) = 0`, `E(B-m)² = mq`, `E(B-m)³ = mq(1-2s)`; needs first three central moments via `binE`):
            `2β ≤ 2 ln(1+m) - q/(1+m) + q/(1+m)² + 2/(3(1+m)²)`.
            DONE (`Upper/Moments.lean`): `binE_cubic`, `log_one_add_le_cubic`, `binE_log_le`
            (`E ln(1+B_k) ≤ ln(1+m) - mq/(2(1+m)²) + mq(1-2s)/(3(1+m)³)`, `m = ks`). NEXT: (ii), (iii).
        (ii) `cE = e1² + (1-e1)²/m ≤ 1/μ² + (1 - 1/μ + δ)²/m`, `δ = (1-s)^d/μ ≤ e^{-μ}/μ`.
        (iii) `ln A ≤ A - 1` for `A = (1+m)² cE/μ`, and `A - 1 ≤ q/(1+m) + c₁/μ²` is a rational inequality
            (`(μ+q)²/(μ(μ-s)) = 1 + (1+q)/μ + O(μ⁻²)`, times `(1-1/μ)² `, plus `(1+m)²/μ³ = 1/μ + O(μ⁻²)`).
        Hence `Φ - ln μ = 2β + ln cE - ln μ ≤ ln A - q/(1+m) + O(μ⁻²) ≤ c/μ²`.
        **(R1) DONE** (`Upper/PhiBound.lean`): `RowConst.Phi_le`: `Phi s d ≤ ln(ds) + 16/(ds)²` for `d ≥ 2`, `0 < s ≤ 1`, `ds ≥ 4`.
   (R2) `∫_{Λ/d}^1 errT ≤ ln d + O(1)` (Lemma `A`; from `kappa_mul_le`, `kappa0_mul_le`, `one_le_mul_cE`).
        **(R2) DONE in pointwise form** (`Upper/ErrBound.lean`): `RowConst.errT_le`: `errT C s d ≤ (9+3C)/s` for `d ≥ 4`, `ds ≥ 4`;
        so `∫_{Λ/d}^1 errT ≤ (9+3C) ln d`, which is enough on the rows `d < η n` (total `≤ (9+3C) η n ln n`).
   (R3) **Dense row bound, Prop. `dense` (Section 8, lines 658-806 of the paper)**: for `d ≥ η n`,
        `H ≤ n(ln d - 1) + ln d - ½ ln n + 29 n/d`. NEEDED: the frame gives `+ ln d` per row from (R2), i.e.
        coefficient `1/2 (Stirling) + 1 + κ`; the paper gets `1 + κ` only by using Prop. `dense` on the rows
        `d ≥ η n` (proof of Theorem `improved`). This is a separate rule (predictor `N/|U|`) and a separate
        master inequality per row range (choose the guess by `k`: allowed, `g` depends on `k`).
        PLAN FOR (R3) (same guess `rowGuess`; only the analysis differs, so `log_L_le_frame` is used with
        `a₁ = a₂ = 1` on the dense rows — the frame needs a variant where the early bound depends on the row):
        notation of `RowBoundMain.lean`: `V = univ.erase u`, `W = (nbrC u).erase (σ u)`, `IN = W.image σ.symm`,
        `I0 = (nbrS (σ u)).erase u`, `I_w = (nbrS w).erase u`, `x_w = σ.symm w`; `N = 1+|U∩IN|`, `M0 = 1+|U∩I0|`,
        `M_w = 1+|U∩I_w|`, `T = 1+|U|`, `n = card C`.
        (a) pointwise: `ln M0 + ln Z = 2 ln N... ` precisely `ln M0 + ln Z ≤ ln M0 + ln N - ln T + ln c - 1 + (1/c) Z T / N`
            for any `c > 0`; `E ln T = beta s n` (`Eb_card` with `I = V`), `E ln M0 = E ln N = beta s d`.
        (b) identity `Z T / N = 1 + T'_0/(N M0) + Σ_{w∈W} [x_w ∈ U] T'_w/(N M_w)`, `T'_w = |U \ I_w| = Σ_{x ∈ V \ I_w} [x ∈ U]`.
        (c) DONE (`Upper/DensePair.lean`): `Eb_sum_mem_pair_le` bounds `Σ_{x ∈ V \ I₂} E [x∈U] f₁|U∩I₁| f₂|U∩I₂|` by
            `s((|V\I₂| - |I₁\I₂|)(E f₁ E f₂ + c s(1-s)√(Dsq f₁ · Dsq f₂)) + |I₁\I₂|(E f₁(·+1) E f₂ + c s(1-s)√(Dsq f₁(·+1) · Dsq f₂)))`.
            Step D: apply with `I₁ = IN`, `I₂ = I0`, `f = 1/(1+j)`: `|V\I0| = n-d`, `|IN\I0| = d-1-c0`:
            `E T'_0/(N M0) ≤ e1[s(n-2d+1)e1 + 1 - e1] + c0 s[e1(e1-e2) + s(1-s)(n-d)κ0]` (uses `(d-1)s e2 = 1-e1`, `√(κκ0) ≤ κ0`).
            Step C: `Eb_ite_mem` at `x_w`, then the lemma on `V.erase x_w` with `IN.erase x_w`, `I_w.erase x_w`, `f = 1/(2+j)`:
            `|…\…| = n-d`, `|IN'\I_w'| = d-2-c_w`:
            `≤ s( e2[s(n-2d+2)e2 + 1 - 2e2] + c_w s[e2(e2-e3) + s(1-s)(n-d)κ] )` (uses `(d-2)s e3 = 1-2e2`, `√(κ3 κ) ≤ κ`).
            Needs: `e3 = binE s (d-3) 1/(3+j)`, `κ3 ≤ κ ≤ κ0` (lemma: `g` antitone ⇒ `binE s k g(·+1) ≤ binE s (k+1) g`).
        (d) Step E/F/G of the paper (lines 745-790): `Ψ = Φ_D + (d-1)a0 + (d³+d²)/n · a`, estimate (eq. Psi), integrate;
            `∫_0^1 beta s n ds = ln n!/n` (needed exactly; Beta integral, cf. `Upper/Beta.lean`).
        STATUS OF (R3):
        DONE `Upper/DenseConsts.lean`: `e3`, `kappa3`, `e3_eq`, `kappa3_le_kappa`, `kappa_le_kappa0`, `e1_sub_e2_le`,
            `e2_sub_e3_le`, `e2_le_e1`, `e3_le_e2` (Lemma `binid`).
        DONE `Upper/DenseTerm.lean`: `dense_stepD`, `dense_stepC` (finset form).
        DONE `Upper/DenseRow.lean`: `BGraph.dense_term_le`:
            `Eb s V (Z(V\U) (1+|U|) / (1+|U∩IN|)) ≤ PhiD s d n + c0 · a0D s d n + (Σ_w c_w) · aD s d n` (`d ≥ 4`).
        DONE per column (`Upper/DenseCost.lean`); summation over `u`, `X` still TODO. (A) `BGraph.dense_cost_le` (no Jensen needed): for every `c > 0`,
            `Eb (1-s) V (ln unrev + ln Z) ≤ 2 beta s d - beta s n + ln c - 1 + (1/c)(PhiD + c0 a0D + Σ c_w aD)`
            (pointwise `ln Z ≤ ln N - ln T + ln c - 1 + ZT/(N c)`, as in `row_cost_le`; `Eb ln(1+|U|) = beta s n` by `Eb_card` with `I = V`).
            Then sum over `u`, `X` with `c = Ψ := PhiD + (d-1) a0D + (d³+d²)/n · aD` using `Q0 ≤ n(d-1)` (pointwise),
            `Σ_X Q ≤ |X|(d³+d²)` (`ExchQ`), `a0D, aD ≥ 0`: average cost `≤ n(2 beta s d - beta s n + ln Ψ)`.
        DONE (`Upper/DenseSum.lean`): `sum_dense_le`: for `d = n-k ≥ 4`, `0 ≤ x ≤ 1`, and UNDER THE HYPOTHESIS `0 < PsiD (1-x) d n`,
            `Σ_X Σ_u costAt(rowGuess, x) ≤ L_n · n (2 beta (1-x) d - beta (1-x) n + ln PsiD (1-x) d n)`.
            DONE (`Upper/DensePos.lean`): `PhiD_pos`, `PsiD_pos`, and `sum_dense_le'` (no positivity hypothesis).
            NEXT: (F), (G) below; statement to aim for: `∫_0^1 n(2 beta s d - beta s n + ln PsiD s d n) ds ≤ n(ln d - 1) + ln d - ½ ln n + 29 n/d`.
        DONE (F) `Upper/DenseF.lean`: `PsiD_le_small` (`Ψ ≤ 30 n/d` for `ds ≤ 4`), `PsiD_le`
            (`Ψ ≤ (n/d)(1 - (1-d/n)/m + 13/m² + 12/d)` for `m = ds ≥ 4`). Constants differ from the paper.
        DONE (G, first half) `Upper/DenseG.lean`: `integral_log_PsiD_le`:
            `∫_0^1 ln PsiD ≤ ln(n/d) - (1/d - 1/n) ln d + 135/d` for `4 ≤ d ≤ n`.
        DONE (R3) `Upper/DenseInt.lean`: `integral_binE`, `integral_beta` (`∫_0^1 β = ln d!/d`), `log_factorial_le`,
            `integral_denseF_le`, and `sum_integral_dense_le`:
            `Σ_X Σ_u ∫_0^1 costAt ≤ L · (n(ln d - 1) + ln d - ½ ln n + 137 n/d)` for `d = n - k ≥ 4`.
            NOTE: summed over all rows the `137 n/d` term is `137 n ln n`, so this is only used for `d ≥ εn`
            (contribution `137 n ln(1/ε) = o(n ln n)`); rows with `d < εn` need the sharp `n/(2d)` from Sections 10-11.
        (old notes:)
        TODO (F) `Ψ ≤ ρ(3+m)³` on `(0,1)`, `Ψ ≤ ρ[1 - (1-δ)/m + 11/m² + 11/d]` for `m = ds ≥ 2`.
        TODO (G) integrate: `∫ beta s d = ln d!/d`, `∫ beta s n = ln n!/n`, `∫ ln Ψ ≤ ln(n/d) - (1/d - 1/n) ln d + 27/d`;
            a frame variant where dense rows use `rowGuess` on all of `[0,1]`.
   (R4) Transfer for the middle interval: `midCost ≤ (n/d) ∫_θ^Λ c_r(λ) dλ + (n/d) Λ ln(1/(1-ε)) + O(√(n/d) + n d^{-3/2})`
        for the ε-mixed radius-`r` cavity rule (Lemmas `couple`, `patterns`, `patcount`, `payment`, Poisson comparison).
   (R5) Tree: `-Λ ln Λ + Λ + ∫_θ^Λ c_r(λ) dλ ≤ 1/2 + ε` for suitable `Λ`, `r` (Section 11).
   (R6) Sum over rows (Stirling, harmonic sums), small rows `d < d₀` (any crude bound, e.g. `rowGuess` on `[0,1]`
        or `matchGuess`), limits `θ → 0`, `η → 0`, `ε → 0`; combine with `lower_bound`.
2. Row bound and its refinements (Sections 4, 5, 7, 8): random order exposure of a row, binomial
   expectations, exchangeability (Lemma `exch`), alternating cycles (Lemma `altcount`), truncated
   row bound, dense rows, Poisson comparison (Lemmas `comp`, `Fpois`), the constants `K_0^*`, `I`.
3. Transfer theorem (Section 10): universal cover, exploration, coupling (Lemma `couple`), patterns
   (Lemmas `patterns`, `patcount`, `payment`), Theorem `transfer`.
4. Tree analysis (Section 11): planted matching on the two-type Poisson Galton–Watson tree, cavity
   rule = posterior (Lemma `posterior`), Proposition `bayes`, large-Λ limit (Lemma `moments`,
   Proposition `largeL`), stationarity, telescoping, martingale in λ (Lemma `mart`), kernels,
   remainder, concavity, Bethe form, Bethe inequality (Proposition `BIineq`), Theorem `threehalves`.

None of the objects in 2–4 exist in Mathlib or formal-conjectures.

## Detailed design for `gurvits_permanent` (decided, not yet implemented)

Work in `MvPolynomial (Fin (m+1)) ℝ` and peel off variable `0` with
`MvPolynomial.finSuccEquiv ℝ m : MvPolynomial (Fin (m+1)) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin m) ℝ)`.
The order of the variables is irrelevant because the column bound `d` is uniform.

- `HStable p := ∀ z : Fin m → ℂ, (∀ i, 0 < (z i).re) → MvPolynomial.aeval z p ≠ 0`.
- `NonnegCoeff p := ∀ s, 0 ≤ p.coeff s`.
- Avoid `iInf`: `CapGe p c := ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → c * ∏ i, x i ≤ MvPolynomial.eval x p`.
- `deriv0 p := (finSuccEquiv ℝ m p).coeff 1` (this is `p'` of Laurent–Schrijver).
- Theorem 1 (to prove): `p` homogeneous of degree `m+1`, `NonnegCoeff p`, `HStable p`, `0 ≤ c`, `CapGe p c`,
  `degreeOf 0 p ≤ k` ⟹ `deriv0 p = 0 ∨ HStable (deriv0 p)`, and `CapGe (deriv0 p) (c * gurvitsG k)`.
  Also `deriv0 p` is homogeneous of degree `m` with nonnegative coefficients, and
  `degreeOf j (deriv0 p) ≤ degreeOf j.succ p`.
  Real part (ii): for real `y > 0`, the roots of `t ↦ p(y,t)` are real and `≤ 0` (rotate by `e^{iθ}`, using
  homogeneity and H-stability), so `p(y,t) = p(y,0) ∏ (1 + a_i t)` with `a_i ≥ 0`; then `gurvits_univariate`.
  Cases `p(y,0) = 0` and degree ≤ 1 as in eqs. (23)–(26) of the reference text.
- `p_A := ∏ i, ∑ j, C (A i j) * X j`: homogeneous of degree `n`, nonnegative coefficients, H-stable
  (each linear form has positive real part), `CapGe p_A 1` for doubly stochastic `A` (weighted AM–GM,
  `Real.geom_mean_le_arith_mean_weighted`), `degreeOf j p_A ≤ #{i | A i j ≠ 0}`, and `degreeOf ≤ totalDegree`.
- Coefficient extraction: `coeff s (deriv0 p) = coeff (Finsupp.cons 1 s) p`
  (`MvPolynomial.finSuccEquiv_coeff_coeff`), so `n` steps give the constant `coeff (fun _ ↦ 1) p_A`, and
  `coeff (fun _ ↦ 1) p_A = A.permanent` (expand with `Finset.prod_univ_sum`).
- On `Fin 0`: `CapGe (C a) c ↔ c ≤ a`. Induction over `m` gives
  `∏ i : Fin n, gurvitsG (min (i+1) d) ≤ A.permanent`.

## Survey of existing Lean 4 formalizations for `MiddleBound` (27 Nov; READMEs and file lists read, nothing built)

| Project | Lean | What it has that Sections 10-11 need | Usable |
|---|---|---|---|
| `shkroby/free-energy-assignment-lean` (39k lines) | 4.33.0 | Bethe formula for the random assignment problem on a Poisson tree: cavity messages, Mecke identity on exponential spacings, cavity-law existence; `Certificate.Overlap.simplexEntropy_concave` = our Lemma `concave` (same `betheAtom`) | closest in kind, but a different model (weighted tree, no planted matching); no licence file; Mathlib `v4.33.0` vs ours `v4.33.1` |
| `or4nge19/SpinGlass` (73k lines) | 4.34.0-rc2 | Poisson point processes with finite intensity, Mecke equation (`Common/Mathlib/Probability/PointProcess/`) | version mismatch |
| `igor-kortchemski/random-trees-lean` (905 files) | 4.35.0 | single-type Bienaymé–Galton–Watson trees (finite and locally finite), weak convergence tools | version mismatch; our tree has two types (encodable as marks) |
| `karlesmarin/formalizations` | 4.35.0 | Brégman's bound, Ihara–Bass (non-backtracking walks) | not needed / version mismatch |
| `mathcommunity/oai-math-revised` (docs/113) | ? | entropy of perfect-matching laws vs marginals `F(x) - (2-2/m)B(x) ≤ H(x) ≤ F(x)` | too weak for 3/2 |
| Mathlib | ours | Poisson and binomial laws, conditional expectation, martingale convergence, weak convergence of probability measures | yes |

Not found anywhere: the planted matching model on a tree, likelihood-ratio messages, the martingale in `λ`,
universal covers / exploration couplings, pattern counts in Latin squares.

### Second, wider search (27 Nov; READMEs, docs and file lists only)

| Project | Lean | Relevant content |
|---|---|---|
| `openai/math` (`lean/`, 248 results, ~200k files) | 4.34.1 | #229 reconstruction on Poisson Galton–Watson trees (`OAI/Probability/ThreeStateClauses`), #221 Mézard��Parisi for diluted spin glasses (`OAI/Probability/DilutedSpin`, Poisson thinning), `OAI/Probability/BenjaminiSchramm`, #113 entropy of perfect-matching laws (`OAI/Combinatorics/MatchingCount`) |
| `nimaanari/formalization-beyond-bethe` | 4.30.0 | Bethe permanent: Vontobel's concavity, Gurvits's lower Bethe bound, upper Bethe bound `per ≤ √2ⁿ per_B` (too weak for us) |
| `ericlisg/erdos725partial-lean` | 4.27.0 | Latin rectangles: `L(k,n)` asymptotically for every `k = o(n)` (Erdős 725, sublinear range). Not the square case. |
| `jtraverso/latinon-entropy-ldp` | ? | large deviation principle for uniform Latin squares in cut distance; dense pattern counts (not intercalates) |
| `sascha2718/qi-trees-and-matching-lean` | 4.35.0-rc2 | Galton–Watson trees from i.i.d. offspring fields, bounded offspring support |

Still not found: planted matching on a tree, the martingale in `λ`, exploration couplings for sparse subgraphs,
pattern counts or intercalates (Kwan–Sah–Sawhney) for Latin squares. All of the above are monorepo-internal
modules on other Lean versions: reuse means porting files, not importing a library.

## STATE (28 Nov): `MiddleBound` reduced to `PointwiseMiddle` (`Upper/Middle.lean`)

`middleBound_of_pointwise` does the integration over `s` (substitution `λ = d s`). What remains is
`PointwiseMiddle`: a function `c` (tree cost of a local rule plus error) and rules `mid` with, for every time,
`∑_X ∑_u costAt ≤ L n (c(d s) + δ/(2Λ))`. Next blocks, in order:
1. Transfer (finite): for a local rule, `∑_X ∑_u costAt ≤ L n (C_d(s) + pattern error)`; needs the exploration,
   the coupling lemma and pattern counts in Latin squares (Lemmas `couple`, `patterns`).
2. `C_d(s) → C_∞(ds)` (binomial to Poisson on the tree).
3. Tree limit: `∫_θ^Λ c_* ≤ Λ ln Λ − Λ + 1/2 + δ/2` (Section 11).

## STATE (28 Nov, later): pattern counts done (`Transfer/Pattern.lean`, `Transfer/PatternCount.lean`)

`sum_copies_le` = Lemma `patcount`, for patterns given as a connected set `T` of ordered pairs plus one pair `f`
(any connected pattern with a cycle contains one on the same vertices; for a spanning tree `t + 1 = K`):
`∑_X N ≤ (d^(t+1) + t d^t + t² n d^(t-1)) L + 4 t d^t / n² ∑_X I(X)`. Proof differs from the paper: no sum over
partitions; split by (rows of `T` not distinct: deterministic count) / (all rows distinct) / (`f` in the row of
`g ∈ T`: exchange lemma `exists_exchange`, or intercalate). Next: exploration as a decision tree, coupling lemma
by induction on the tree (`E_ξ f ≤ E_η' f + B·bad`), then Lemma `patterns` to feed `sum_copies_le`.

## STATE (28 Nov, later): coupling lemma done abstractly (`Transfer/Decision.lean`)

`DTree V` = adaptive algorithm querying `V` (cover vertices), bits answered either by `ξ ∘ φ` (graph model,
`graphE`) or by fresh Bernoulli(s) bits (tree model, `treeE`). Proved: `graphE_le` (`graphE ≤ treeE + B·bad`,
leaves in `[0,B]`) and `bad_le` (`bad ≤ badBound` = sums of tree-model probabilities `reach`, `reach1`, `hit` over
pairs of queries with the same image). This is Lemma `couple`.

Design for the rest of the transfer block (not yet written):
* Unbounded cost `ln(|A|/ε)`: `B` must be a constant, otherwise the error is `d ln d` per row. Use the rule
  "if `|A| > m` guess uniformly on `A`, else ε-mixed ψ"; then `B = ln(m/ε)` on `|A| ≤ m`, and the part `|A| > m`
  is a binomial tail (`|A| - 1 ~ Bin(d-1, s)` exactly in the graph model), small for `m` large. This replaces the
  Cauchy–Schwarz step of Lemma `payment`.
* Cover addresses: `V` = words over `Fin d` of length `≤ 2r+2` (child 0 = partner where it exists); for each
  `(G, σ, u)` choose bijections of the non-matching neighbours with `Fin (d-1)`; this defines `φ`. The decision
  tree `t_d` is then the same for all `(G, σ, u)`, and `C_d(s) := treeE s t_d`.
* The rule itself must be a function of `(G, B, σ|_B)`: it sees the unfolding of the residual graph (ordered by
  `Fin n`), not the matching. So `ψ` has to be invariant under reordering children; need
  `eval (ξ∘φ) t_d = cost of the rule` from this invariance.
* Lemma `patterns`: every pair `τ ≠ τ'` with `φ τ = φ τ'` (or `φ τ = u`) gives a copy of a `Pattern` with
  `c_0 = u`, and `hit ≤ s^(K-1)`; then `sum_copies_le`.

## DESIGN (28 Nov, evening) for the rest of the transfer block — supersedes the "Design" list above

Done so far in `Transfer/`: `Pattern`, `PatternCount` (`sum_copies_le`), `Decision` (`graphE_le`, `bad_le`),
`Cavity` (`BGraph.cavGuess r m ε`: cavity rule `m_v = 1/∑ m_w` in `ℝ≥0∞`, ε-mixed, uniform if `|A| > m`).

Key idea: the universal cover of the leftover graph of a Latin square is labelled by ROWS. Alphabet `Fin d`
(letter 0 = the row `k` being guessed, letters 1..d-1 = the later rows, via an order iso). Cover vertices =
reduced words (consecutive letters distinct); even length = column vertex, odd = symbol vertex; root `[]`;
`φ_u(word)` = apply the rows alternately (`c ↦ X_i c`, `w ↦ X_i⁻¹ w`). The partner of a symbol vertex `q` is
`q·0` (or its parent if the last letter of `q` is 0). So the abstract tree does not depend on `(X, k, u)`;
only `φ` does. No choice of bijections, no isomorphism-invariance of the rule needed.

Steps (T1..T9):
* Generic guarded program: `run : List V → Finset V → DTree V (Finset V)`,
  `run (τ::L) O = if Req τ ⊆ O then node τ (run L O) (run L (insert τ O)) else run L O`. Needs `DTree` generalised
  to leaves of type `α` (real-valued lemmas for `α = ℝ`, plus `map`). Generic lemmas (L nodup, O disjoint from L):
  `reach s τ ≤ s^#(Req τ \ O)`, `reach1 ≤ s^#((Req τ ∪ {τ}) \ O)`,
  `hit s τ' τ ≤ s^#((Req τ ∪ Req τ' ∪ {τ'}) \ O) + s^#((Req τ ∪ Req τ' ∪ {τ}) \ O)`; all by induction on `L` using
  `(1-s) s^a + s s^(a-1) ≤ s^a`. Final state: `τ ∈ O ↔ τ ∈ L ∧ η τ ∧ Req τ ⊆ O` (if `Req τ` precedes `τ` in `L`).
* `V` = reduced even words of length `2..2R` over `Fin d` (Fintype), `L` = all of them sorted by length,
  `Req τ` = nonempty proper even prefixes ∪ {`p·0` : `p` odd prefix with last letter ≠ 0} minus `τ`.
* T1: leaf function `F(O)` = truncated cost `1[|A| ≤ m] · (-ln((1-ε) cavP + ε/|A|))` computed by the cavity
  recursion on words (child `p·b` of a column vertex available iff `b = 0` or `p·b·0 ∈ O`). Show
  `eval (τ ↦ φ τ ∉ B) t_d = ` cost of `cavGuess` on the leftover graph (sum over letters ↔ sum over neighbours by
  `b ↦ X_b c`; `O` may be replaced by `{τ : φ τ ∉ B}` on reached vertices).
* T2: `Eb x (univ.erase u) (B ↦ eval (φ· ∉ B) t) = graphE (1-x) φ h₀ t` with `h₀ u = some true`, else `none`.
* T3: `graphE_le`, `bad_le` (done). T4: `C_d(s) := treeE s t_d` (definition; depends on `d, r, m, ε` only).
* T5: from the generic lemmas, `badBound ≤ ∑_{τ: φτ=u} s^|Req τ| + 2 ∑_{τ≠τ', φτ=φτ'} s^|Req τ ∪ Req τ' ∪ {τ}|`
  (`τ = τ'` terms vanish since `L` is nodup).
* T6 (Lemma `patterns`): for `(u, τ, τ')` let `V = {u} ∪ φ(Req τ ∪ Req τ' ∪ {τ})`, `K = |V| ≤ exponent + 1`,
  `c = V.orderEmbOfFin`. Each letter `i ≠ 0` of a walk step `c' → w = X_i c'` gives the ordered pair
  `(idx c', idx π(w))` with `erow = i` late; steps `w → c''` likewise `(idx c'', idx π(w))`. `E` = set of these
  pairs. `(u, τ, τ') ↦ (K, c, index sequences)` is injective (letters are recovered as `erow`). `pairGraph E` is
  connected; `|E| ≥ K` because otherwise the graph on columns+symbols is a tree and reduced walks from `u` are
  determined by their end point (HARD part: use `IsAcyclic`/`isTree_iff_connected_and_card`, or a depth
  argument). Then choose a `Pattern` `(T, f)` inside `E` with `|T| = K - 1` (`Connected.exists_isTree_le`), so
  `c ∈ copies P X k`, and apply `sum_copies_le` + `IntercalateBound`: error `≤ C_r Λ^(K-1) (d + n/d) L`.
* T8: part `|A| > m`: cost `ln |A|`, `|A| - 1 ~ Bin(d-1, s)` in the graph model (`Eb` of a function of a count =
  `binE`), `E[ln|A| 1(|A|>m)] ≤ E|A|²/m`.
* T9: hypothesis `TreeLimit` (purely about `C_d`): `∀ δ ∃ θ Λ r ε m c d₀, ∫_θ^Λ c ≤ Λ ln Λ − Λ + 1/2 + δ/2` and
  `C_d(s) ≤ c(d s) + δ/(4Λ)` for `d ≥ d₀`, `s ∈ [θ/d, Λ/d]`. Prove `IntercalateBound → TreeLimit → PointwiseMiddle`.
  Afterwards: binomial → Poisson and Section 11 prove `TreeLimit`.

### Status of the transfer block (28 Nov, night)
Done: `Guarded` (generic guarded program `run`, `reach_run_le`/`reach1_run_le`/`hit_run_le` with the bound `pb`,
`mem_runSet`), `Cover` (`Colouring`, `posC`, `msgT`, `guessT`, `Colouring.cavGuess_eq`: graph rule = tree-of-words
rule with answers `κ.ans u B τ = (posC τ ∉ B)`), `Words` (`Req`, `need`, `act`, `Llist`, `guessT_eq_eval`: the tree rule
is `eval η (map F (run (Req o) (Llist o N) ∅))` for `r + 2 ≤ 2N`). Words are written last letter first.
Note the correction to the generic bound: `pb s Z L O = if Z \ O ⊆ L.toFinset then s^|Z \ O| else 0` (the naive
`s^|Z \ O|` is not inductive).
Remaining in T-list: T2 (Eb = graphE), instantiate `Colouring` for `leftover` with `I = Fin d`, T5, T6, T8, T9.
T2 done: `Transfer/GraphModel.lean`, `DTree.Eb_eval_root`:
`Eb x (univ.erase u) (B ↦ eval (τ ↦ decide (φ τ ∉ B)) t) = graphE (1 - x) φ (c ↦ if c = u then some true else none) t`.
NEXT (in order): (i) `Colouring` of `leftover (trunc X k _)` by `I = Fin (n-k)` (rows `k..n-1`, `o` = row `k`; use
`leftover_adj_row`, `rowEquiv`), so `costAt` of `cavGuess` = `graphE` of the tree
`map (O ↦ -log (guessT o (· ∈ O) r m ε)) (run (Req o) (Llist o N) ∅)` with `φ = posC ρ u`; (ii) T3/T5: apply `graphE_le`,
`bad_le`, `reach_run_le`, `reach1_run_le`, `hit_run_le`, `pb_le_pow` (leaf bound `B = log(m/ε)`-type: guess ≥ ε/m when
`|A| ≤ m`; for `|A| > m` the cost `log |A|` is unbounded, so split the leaf as `min`/truncate, T8);
(iii) T6 patterns → `sum_copies_le`; (iv) T9.
(i) done: `Transfer/LatinCover.lean`: `latinColouring X k`, `cavTree o N r m ε : DTree (List (Fin d)) ℝ`,
`costAt_cavGuess`: `(cavGuess r m ε).costAt (X.1 k) u x = graphE (1-x) (posC (latinColouring X k).ρ u) h₀ (cavTree (rowZero k) N r m ε)`
for `r + 2 ≤ 2N`. So `C_d(s) := treeE s (cavTree 0 N r m ε)` and the remaining transfer work is (ii) T3/T5/T8, (iii) T6, (iv) T9.

### Patterns block: design fixed on 28 Nov (evening); follow this
`bad_le` now takes a finset `Q` of queries: `Within Q t → bad s φ h t ≤ badBound s φ Q h t` (no `Fintype V`).
`Transfer/Repeat.lean` (DONE): contract the matching `ρ o`. `par o v` (parent word), `wedge ρ o u v : C × C`
(pair `(x, y)` with `ρ j x = ρ o y`, `j ≠ o`: `wedge_late`), `pg T` graph on columns, `wedges A`, `Closed o A`
(root ∈ A, nonroot words are `b::a::p`, reduced, parent ∈ A), `tree_reach`, and
`exists_extra`: `Closed o A → ¬ InjOn (posC ρ u) A → ∃ v ∈ A, v ≠ [] ∧ ∀ w ∈ A, (pg ((wedges A).erase (wedge v))).Reachable u (posC w)`.
(Proof: remove a word of maximal `rank`; the first repeated word has a new pair, `wedge_ne`.) No spanning tree needed.
REMAINING STEPS:
1. Guarded: `Within (Lset N) (run ..)`, `reach/hit` of `map`, `hit s τ τ (run L O) = 0` for nodup `L`.
2. Collisions. For `τ, τ' ∈ Lset N ∪ {[]}`, `τ ≠ τ'`, `posC τ = posC τ'`: `A = insert [] (need τ ∪ need τ')` is `Closed`
   (to prove; `need [] = ∅`), not injective. `badBound ≤ 2 ∑_{(τ,τ') collide} s^(|need τ ∪ need τ'| - 1)`
   (`reach ≤ s^|Req τ|`, `hit ≤ s^|Req τ ∪ Req τ' ∪ {τ'}| + s^|.. ∪ {τ}|`, both exponents ≥ `|need τ ∪ need τ'| - 1`).
3. From `exists_extra`: `V = image posC A`, `K = |V| ≤ |A| - 1`, `c : Fin K ≃ V`; `P.T = ` index pairs of
   `(wedges A).erase f`, `P.f = ` index pair of `f = wedge v`; `|P.T| ≤ |A| - 2 = |need τ ∪ need τ'| - 1`; `c ∈ copies P X k`
   (late: `k < erow` from `wedge_late` with `ρ j = rowEquiv X (lateRow k j)`). `Fintype (Pattern K)` via injection to `(T, f)`.
4. Count: for fixed `X, K` the map `(u, τ, τ') ↦ (P, code τ, code τ', c)` is injective, `code τ = ` list of indices
   (in `Fin K`) of `trace u τ` (columns `u, y₁, z₁, …`; the letters are recovered from the trace by `inj`/`inj'`),
   codes ∈ `(range (2N+2)).biUnion wordsOf` over `Fin K`. So
   `∑_u badBound ≤ 2 ∑_{K ≤ 4N} |codes|² ∑_P s^|P.T| |copies P X k|`, then `sum_copies_le` + `IntercalateBound` with
   `s ≤ Λ/d`: `∑_X ∑_u bad ≤ M (d + n/d) L`, `M = M(N, Λ, C)`.
5. Tail `|A| > m`: split the leaf `-log guess = F1 + 1[|A|>m] log|A|`; `Eb` of the second ≤ `E(1+Bin(d-1,s))²/m` (`Eb_compl`,
   `Eb_card`, `Colouring.card_avail`). `Bdd (log(m/ε)) cavTree1`.
6. `TreeLimit` (statement about `treeE s (cavTree1 0 N r m ε)` only) and `IntercalateBound → TreeLimit → PointwiseMiddle`
   with `η = δ/(16 Λ B M)`, `d₀` large.

### Patterns block status (28 Nov, night)
DONE steps 1-4 of the list above:
- `Transfer/BadBound.lean`: `within_run`, `*_map`, `hit_run_self`, `collW o s φ (τ, τ')` (= `s^(|need τ ∪ need τ'| - 1)` if
  `τ ≠ τ'`, `φ τ = φ τ'`), `badBound_run_le`: `badBound s φ (Lset N) h₀ (run (Req o) (Llist o N) ∅) ≤ 2 ∑_{Q×Q} collW`, `Q = insert [] (Lset N)`.
- `Transfer/Collide.lean`: `exists_pattern`, `need_closed`, `trace`, `trace_injective`, `exists_copy` (Lemma "patterns").
- `Transfer/CollideCount.lean`: `sum_collW_le_copies`, `pattern_weight_le`, and
  `sum_coll_le : IntercalateBound → ∀ N Λ, ∃ M ≥ 0, ∀ n k s, 0 ≤ s ≤ 1 → s (n-k) ≤ Λ →
     ∑_X ∑_u ∑_{Q×Q} collW (rowZero k) s (posC (latinColouring X k).ρ u) ≤ M (d + n/d) L_n`.
NEXT (steps 5, 6): bounded leaf (`Bdd`), tail `|A| > m`, assemble
`∑_X ∑_u costAt ≤ n L treeE(1-x) + B · 2 M (d + n/d) L + tail`, then state `TreeLimit` and derive `PointwiseMiddle`.

### Design of steps 5-6 (transfer assembly), fixed 28 Nov night
Leaf of `cavTree` is `-log (guessT o (decide ∘ (· ∈ O)) r m ε)`. Split `F = F1 + F2`:
`F1 O = if |availT| ≤ m then -log guessT else 0` (in `[0, log(m/ε)]`: `guessT ≥ ε/|A| ≥ ε/m`, `guessT ≤ 1` as `w_o ≤ ∑ w`, `o ∈ availT`),
`F2 O = if |availT| > m then log |availT| else 0`.
(a) `graphE_map_add`: `graphE s φ h (map (F1+F2) t) = graphE .. (map F1 t) + graphE .. (map F2 t)` (induction).
(b) `Bdd (log (m/ε)) (map F1 (run ..))`; then `graphE_le` + `bad_le` (+ `bad_map`, `within_run`) + `badBound_run_le`:
    `graphE (map F1 t) ≤ treeE s (map F1 t) + log(m/ε) · 2 ∑_{Q×Q} collW`; sum over `u, X` with `sum_coll_le`.
(c) tail: `graphE (map F2 t) = Eb x (univ.erase u) (B ↦ F2 (finalSet ..))` (`Eb_eval_root`, `eval_map`, `eval_run`);
    `[o,b] ∈ finalSet ↔ φ [o,b] ∉ B` (its `Req` is empty), so `|availT| = 1 + Z`, `Z = #{b ≠ o : (ρ o).symm (ρ b u) ∉ B}`,
    `F2 ≤ (1+Z)²/m`, `Eb (1+Z)² ≤ 1 + 3 d s + (d s)² ≤ (2+Λ)²`. Needs Eb of products of two indicators.
(d) Result `transfer`: `∑_X ∑_u costAt ≤ L (n treeE s (map F1 (cavTree-run)) + n (2+Λ)²/m + 2 log(m/ε) M (d + n/d))`.
(e) `TreeLimit` := ∀ δ, ∃ θ Λ (conditions of PointwiseMiddle) c (integrable, integral bound) N r m ε, r+2 ≤ 2N, ∃ d₀, ∀ d ≥ d₀, ∀ s ∈ [θ/d, Λ/d]:
    `treeE s (map F1 (run (Req 0) (Llist 0 N) ∅)) (over Fin d) + (2+Λ)²/m ≤ c (d s) + δ/(4Λ)`.
    Then `IntercalateBound → TreeLimit → PointwiseMiddle` with `η` s.t. `2 log(m/ε) M (d/n + 1/d) ≤ δ/(4Λ)` for `d ≥ d₀'`, `d ≤ η n`;
    `mid k M := cavGuess r m ε` on `leftover M` (for `k < n`), positivity of the guess needed (check `cavGuess` API).
(a),(b) DONE in `Transfer/Assemble.lean`: `DTree.graphE_map_add`, `DTree.bdd_map`, `graphE_run_le`
(`graphE s φ h₀ (map F run) ≤ treeE s (map F run) + B · 2 ∑_{Q×Q} collW o s φ` for `0 ≤ F ≤ B`). NEXT: (c) tail, (d), (e).
(c),(d) DONE: `Transfer/Tail.lean` (`leafMain`, `leafTail`, `leaf_split`, `leafMain_bdd`, `graphE_tail_le`),
`Transfer/TransferThm.lean` (`treeCost o N r m ε s`, `tailBound d m s`, `costAt_le`, and
`transfer : IntercalateBound → r+2 ≤ 2N → 0<m → 0<ε≤1 → ∀ Λ, ∃ M ≥ 0, ∀ n k x ∈ [0,1], (1-x) d ≤ Λ →
  ∑_X ∑_u costAt(cavGuess r m ε) ≤ L (n (treeCost (rowZero k) N r m ε (1-x) + tailBound d m (1-x)) + M (d + n/d))`).
NEXT: (e) `TreeLimit` (statement purely about `treeCost` on words over `Fin d`) and `IntercalateBound → TreeLimit → PointwiseMiddle`.
(e) DONE: `Transfer/Reduce.lean`: `TreeLimit` (about `treeCost (0 : Fin d) N r m ε s + tailBound d m s ≤ c (d s) + δ/(4Λ)`
for `d ≥ d₀`, `s ∈ [θ/d, Λ/d]`, with the same θ, Λ, c conditions as PointwiseMiddle), `pointwiseMiddle_of_treeLimit`,
`mainStatement_of_treeLimit : IntercalateBound → TreeLimit → MainStatement`. The TRANSFER BLOCK IS COMPLETE.
REMAINING: prove `TreeLimit` = (binomial tree of words → Poisson tree) + (Section 11 tree limit). No Latin squares involved.

### TreeLimit block (started 28 Nov night)
DONE `Transfer/TreeModel.lean`: `DTree.Fresh`, `DTree.treeE_eq_Eb`, `costT o r m ε η` (= `-log guessT o η r m ε` if `|availT| ≤ m`, else 0),
`treeCost_eq : treeCost o N r m ε s = Eb s (Lset N) (U ↦ costT o r m ε (· ∈ U))` for `r+2 ≤ 2N`. So the exploration is gone:
`treeCost` = expectation of `costT` under i.i.d. Bernoulli(s) answers on the even reduced words of length ≤ 2N over `Fin d`.
NEXT: recursive (distributional) description of `msgT` under i.i.d. answers -> binomial recursion -> Poisson limit.

#### Design for TreeLimit (not started; written 28 Nov night)
Types of words under i.i.d. answers `η` on even reduced words (from `msgT`):
* column word `p`: sum over symbols `b :: p`, `b ∈ excl p`, with `b = o` (partner, always available) or `η (o :: b :: p)`.
  - `p = o :: _` (column is the partner of its parent symbol): children `b ≠ o`: Bin(d-1, s) non-partner symbols.
  - `p = b' :: _`, `b' ≠ o` (chooser) or `p = []`... root `[]`: partner symbol `[o]` + Bin(d-1,s) others;
    chooser: partner symbol `o :: p` + Bin(d-2, s) others.
* symbol word `q = a :: p`: sum over columns `b :: q`, `b ≠ a`, with `η (b :: q)`.
  - `a = o` (partner symbol of `p`): Bin(d-1, s) choosers.
  - `a ≠ o`, available: child `o :: q` open for sure (it is the conditioning), + Bin(d-2, s) choosers.
All independent. So 4 message laws per depth: `μ^{Cp}_j, μ^{Cc}_j` (column partner/chooser), `μ^{Sp}_j, μ^{Sn}_j`:
  `Cp_{j+1} = (Σ_{Bin(d-1,s)} Sn_j)^{-1}`, `Cc_{j+1} = (Sp_j + Σ_{Bin(d-2,s)} Sn_j)^{-1}`,
  `Sp_{j+1} = (Σ_{Bin(d-1,s)} Cc_j)^{-1}`, `Sn_{j+1} = (Cp_j + Σ_{Bin(d-2,s)} Cc_j)^{-1}`; all `= 1` at `j = 0`.
  Root: weights `Sp_r` (letter o) and Bin(d-1,s) copies of `Sn_r`; cost `costT` is a function of this multiset.
Plan:
 B1. Laws as `PMF ℝ≥0∞` (or finitely supported for binomial) by the recursion, offspring law a parameter `ν : PMF ℕ`
     (binomial or Poisson), so the same definition gives both trees. Cost `costLaw ν ν' r m ε`.
 B2. `treeCost_eq` + independence over disjoint subtrees (product formula for `Eb` over disjoint index sets)
     ⇒ `treeCost = costLaw (Bin(d-1,s)) (Bin(d-2,s))`. Finite combinatorics, long.
 B3. Continuity of `costLaw` in the offspring laws in total variation (cost bounded by `log(m/ε)`, depth fixed, but
     number of children unbounded: use coupling/TV with tail) ⇒ `|treeCost(d,s) - C_∞^{r,m,ε}(d s)| → 0` uniformly on `[θ/d, Λ/d]`.
 B4. Section 11 on the Poisson recursion: posterior lemma, `c_r ↓ c_*`, `(b)`, `(c)`, Bethe inequality (martingale in λ),
     large Λ. Then choose `r, m, ε` and `c := C_∞^{r,m,ε} + tail`. Each of these is a major block; B4 is the largest of the project.

#### B1/B2 progress (28 Nov, late)
Decision: laws are expectation functionals `Law := (ℝ≥0∞ → ℝ) → ℝ` (no PMF), offspring as sums of `d-1`/`d-2` THINNED iid
variables (`Law.thin s L f = s L f + (1-s) f 0`, `Law.sumN L n`), not binomial mixtures. Poisson limit later = compound-Poisson limit of `sumN (thin s L) n`.
DONE `Tree/Indep.lean`: `Eb_union`, `Eb_restrict`, `iterE`, `Eb_list` (independence over pairwise disjoint index sets).
DONE `Tree/WordLaw.lean`: `Law`, `Law.thin`, `Law.sumN`, `MsgLaws {cp cc sp sn}`, `msgLaw s d j`, `iterE_sum`, `Eb_sum_inv`, `Eb_add_sum_inv`.
DONE `Tree/WordMsg.lean` (part 1): `msgT_dep`, `etaQ N U τ = decide (τ ∈ U ∧ τ ∈ Lset N)`, `subQ N w` (queries ending with `w`),
`subQ_disjoint`, `etaQ_inter`, `etaQ_insert`, `etaQ_of_subset`, `Eb_sub`, `Eb_thin`.
TODO `msg_law` (induction on j), with `Q = Lset N`, `d = Fintype.card I`:
 (C) column word `p` (nonempty), `Red p`, `p.length = 2i`, `2i + j + 1 ≤ 2N`:
     `Eb s Q (U ↦ f ((msgT o (etaQ N U) j).1 p)) = cp f` if `p.head? = some o`, `= cc f` otherwise.
 (S) symbol word `q = a :: p`, `Red q`, `p.length = 2i`, `2i + j + 2 ≤ 2N`:
     `a = o`: `Eb s Q (U ↦ f ((msgT o (etaQ N U) j).2 q)) = sp f`;
     `a ≠ o`: `Eb s (Q.erase (o::q)) (U ↦ f ((msgT o (etaQ N (insert (o::q) U)) j).2 q)) = sn f`.
 Steps: write the filtered Finset sum as `(l.map (g · U)).sum` with `l = (univ.erase h).toList` (or `((univ.erase h).erase o).toList` plus
 the letter `o` separately), `g b U = if etaQ N U x_b then msg else 0`, `A b = subQ N (b :: p)`; apply `Eb_sum_inv` / `Eb_add_sum_inv`;
 each factor: `Eb_sub` (A b → Q), then `Eb_thin` at the bit `x_b` and the induction hypothesis. For the column children of a symbol the
 message does not depend on its own bit (`msgT_dep` + `etaQ_insert`). In the `sn` case the ambient set is `Q.erase x`, `x = o::q`,
 variables are `G b (insert x U)`, sets `A' o = (subQ N (o::q)).erase x`, `A' b = subQ N (b::q)`.
 Then root: `costT` as a function of `x_o ~ sp_r` and the list of thinned `sn_r` (needs a list version: `iterE` with `Option`/0 entries;
 note `cavWT` uses the multiset of messages, not only their sum) ⇒ `treeCost = costLaw s d r m ε`.
DONE (28 Nov, later) `Tree/WordMsg.lean`: `msg_law` (all four laws, induction on the height; statements as in the TODO above with the
`sn` case over the full `Lset N` and `insert (o::a::p) U`). `Tree/RootLaw.lean`: `Law.listB s L n` (list of n optional iid values),
`wsum`, `rootCost m ε x zs`, `costT_eq`, and
`treeCost_law : treeCost o N r m ε s = (msgLaw s d r).sp fun x ↦ (msgLaw s d r).sn.listB s (d-1) fun os ↦ rootCost m ε x os.reduceOption`.
So `treeCost` is now a closed recursion in (s, d) with no words/trees. NEXT: Poisson version of the recursion and the comparison.

#### Plan for the rest of TreeLimit (written 28 Nov after `treeCost_law`)
B2 (Poisson comparison), file `Tree/Poisson.lean`:
 - `Law.poSum lam L f = ∑' k, exp(-lam) lam^k / k! * L.sumN k f`, `Law.poList lam L F` (lists, no Option; `Law.listK L k F`).
 - `msgLawP lam j : MsgLaws` same recursion as `msgLaw` with `(thin s L).sumN (d-1)` and `(d-2)` both replaced by `poSum lam L`.
 - `costP r m ε lam = (msgLawP lam r).sp fun x ↦ (msgLawP lam r).sn.poList lam (rootCost m ε x)`.
 - Needed facts on laws as predicates: linear, positive, `L 1 = 1` (so `|L f| ≤ sup |f|`); prove for msgLaw / msgLawP by induction.
 - `listB s L n F = ∑ k, C(n,k) s^k (1-s)^(n-k) * L.listK k (F ∘ map some)` needs F symmetric in positions of `none` – true for
   `F os = G os.reduceOption`; similarly `(thin s L).sumN n f = ∑ k binom * L.sumN k f`.
 - TV(Bin(n,s), Po(d s)) for n ∈ {d-1, d-2}, s ≤ Λ/d: ≤ C(Λ)/d (e.g. Le Cam: n s² + |n - d| s). Then induction on the height:
   `|msgLaw s d j . f - msgLawP (d s) j . f| ≤ a_j(Λ)/d * sup|f|`; root: rootCost ∈ [0, log(m/ε)] when m ≥ 1 (check: `leafMain_bdd`).
 - Continuity of `costP r m ε` in lam (for the integrability in TreeLimit; or take `c` := costP + const and prove IntervalIntegrable via
   continuity of each term of the series – uniform convergence on [θ, Λ]).
B3 (Section 11 of the paper; the real difficulty), needs for some r, m, ε:
   `∫_θ^Λ costP r m ε ≤ Λ ln Λ - Λ + 1/2 + δ/2 - (tail terms)`.
 Paper route: costP_r ≤ c_r + ln(1/(1-ε)) + truncation; c_r ↓ c_* (posterior = cavity rule, Lévy); Bethe inequality
 `∫_0^Λ c_* ≤ Λ c_*(Λ) - Λ² A(Λ)` (stationarity, martingale in λ, kernel bounds, concavity for jumps); large Λ moments.
 This uses infinite Galton–Watson trees, σ-fields G_λ, martingale convergence. Nothing of this exists in Mathlib for trees.
 Before formalizing, look for a finite-depth version (statements about the recursion `msgLawP lam r` only, with errors → 0 as r → ∞),
 since TreeLimit only needs finite r. Open design question – think before writing Lean.
DONE (28 Nov, night) `Tree/LawProp.lean`: `Bdd`, `Law.IsProb` (const/add/smul/mono on bounded functions), `abs_le`, closure under
`dirac`, `map`, `bind`, `thin`, `sumN`; `msgLaw_isProb`. `Tree/Poisson.lean`: `poW`, `poW_tsum`, `Law.poSum`, `Law.listK`, `Law.poList`,
`msgLawP lam j`, `costP r m ε lam`, `Law.IsProb.poSum`, `msgLawP_isProb`.
NEXT for B2: (1) `(L.thin s).sumN n f = ∑ k ≤ n, C(n,k) s^k (1-s)^(n-k) * L.sumN k f` (needs IsProb linearity; f bounded);
(2) same for `listB` with `F os = G os.reduceOption` → `listK`; (3) `∑_k |binom(n,s,k) - poW (d s) k| ≤ C(Λ)/d` for n = d-1, d-2;
(4) induction on j: `|msgLaw s d j . f - msgLawP (d s) j . f| ≤ a_j / d * B` for |f| ≤ B; (5) `rootCost` bounded (0 ≤ · ≤ log(m/ε));
(6) `|treeCost - costP| ≤ a / d`. Then TreeLimit reduces to: `∫_θ^Λ costP r m ε ≤ Λ ln Λ - Λ + 1/2 + δ/2 - small` (B3).
Design note for B2 step (3): `Law.IsProb` is only finitely additive, so a law cannot be exchanged with a `tsum`; therefore do NOT prove
the Poisson convolution semigroup (operator Le Cam). Use explicit weights instead: `bW n s k = C(n,k) s^k (1-s)^(n-k)`,
prove `(L.thin s).sumN n f = ∑ k ∈ range (n+1), bW n s k * L.sumN k f` (induction + Pascal; needs a finite-sum linearity lemma
`IsProb.sum`), and `∑_{k≤n} |bW n s k - poW (d s) k| + ∑_{k>n} poW (d s) k ≤ η(d,Λ) → 0` for n ∈ {d-1,d-2}, s ≤ Λ/d by truncation at K
(tails ≤ Λ/K by `k poW k = lam poW (k-1)` and the binomial mean) and ratio bounds for k ≤ K. Any rate → 0 suffices.
Then step (4): `|L_d.sumN k f - L_P.sumN k f| ≤ k a B` (telescoping), weights `∑ k poW k = lam`.
DONE `Tree/BinMix.lean`: `Law.IsProb.comm_binE` (a law commutes with `binE s n` of bounded functions) and
`Law.thin_sumN : (L.thin s).sumN n f = binE s n fun k ↦ L.sumN k f` (f bounded). So step (1) is stated with the existing recursive
`binE` (Upper/Bernoulli.lean) instead of explicit `bW`; step (3) becomes: `|binE s n a - ∑' k, poW (d s) k * a k| ≤ η(d,Λ) * B` for
`|a k| ≤ B` (check what closed forms of `binE` exist in Upper/Bernoulli*.lean before proving). Step (2) (`listB` → `binE` of `listK`) is next.
DONE (B2 complete, 28 Nov night): `Tree/PoSemi.lean` (`poE`, `poW_add`, `poE_add` semigroup), `Tree/PoBin.lean` (`poE_bern`,
`binE_poE'`: |binE s n a − poE (n s) a| ≤ 2 n s² B, `poE_shift`), `Tree/Close.lean` (`Law.Close`, `.map`, `.bind`, `.listK`,
`binE_listK_poE`), `Tree/PoCompare.lean` (`Law.Close.sum`, `poErr`, `msgLaw_close`, `rootCost_abs_le`,
`treeCost_poisson : |treeCost − costP r m ε (d s)| ≤ poErr Λ s (r+1) * log(m/ε)`), `Tree/PoLimit.lean`:
`PoissonLimit` (only `costP`: ∃ θ Λ r m ε, ∫_θ^Λ costP r m ε + (Λ−θ)(Λ+(Λ+1)²)/m ≤ Λ ln Λ − Λ + 1/2 + δ/2, with integrability),
`treeLimit_of_poissonLimit`, `mainStatement_of_poissonLimit : IntercalateBound → PoissonLimit → MainStatement`.
REMAINING: `PoissonLimit` = Section 11 of the paper (B3). `costP` is defined in Tree/Poisson.lean through `msgLawP`, `Law.poList`,
`rootCost` (Tree/RootLaw.lean). Note `Law` here is a bare functional; for B3 one will want honest measures (or continue with
functionals on bounded functions) – decide first.

#### B3 design notes (after reading Section 11 again, 28 Nov night)
B3a (tractable, next): remove ε, `max 1`, `wsum` from `costP`. Support invariant by induction on the height: D-type messages
(cc, sn) are < ∞, U-type messages (cp, sp) are > 0 (define `Law.Supp L S := ∀ f, (∀ x ∈ S, f x = 0) → L f = 0`, or prove directly
`L f = L (f·1_S)`). Under it, at the root `p + wsum x zs = 1` (x > 0, zs finite; cases x = ∞ and x < ∞), so
`rootCost m ε x zs ≤ -log(1-ε) + [len+1 ≤ m] log(1 + zs.sum / x)`. Gives `costP r m ε λ ≤ cT r m λ - log(1-ε)` with
`cT r m λ := sp_r (x ↦ sn_r.poList λ (zs ↦ if len+1 ≤ m then log(1 + zs.sum * x⁻¹) else 0))` (truncated c_r of the paper).
B3b (hard, design open): `∫_θ^Λ c_r ≤ Λ ln Λ - Λ + 1/2 + small` for large r, Λ. The paper goes through r = ∞: Lévy convergence,
ℓ = dP_U/dP_D, stationarity, a martingale in λ (coupling of all λ), kernel bounds, concavity for jumps, large-Λ moments. Bare
functionals (`Law`) cannot express couplings/a.s. limits; this needs honest measures on a space of trees (not in Mathlib) or a new
finite-r proof (new mathematics: Bethe inequality with boundary terms at depth r). Estimated size: larger than the whole project so far.

#### B3 DESIGN (decided 28 Nov, late): law-level proof, NO tree space, NO sigma-fields
Survey of Mathlib (pinned v4.33.1-ish): EXISTS `ProbabilityTheory.poissonMeasure` (+ convolution semigroup, integral as tsum),
`Measure.infinitePi`, Ionescu-Tulcea, Kolmogorov ext., `tendsto_ae_condExp` (Lévy upward, ℕ-indexed), conditional Jensen
(`ConcaveOn.condExp_map_le`), `CompactSpace (ProbabilityMeasure E)` (Prokhorov.lean:176), `klDiv`, `Kernel.posterior`, rnDeriv.
MISSING: Galton–Watson trees, Poisson thinning/Mecke, reverse martingales, anything on likelihood ratios of trees.
=> Do everything with honest measures on `ℝ≥0∞` (compact!) defined by the recursion; replace trees/σ-fields by the
"Nishimori consistency" of pairs of laws. Paper statements are re-proved in this form (same mathematics, new exposition).

Objects (parameter λ>0, height j): `νU j`, `νD j : Measure ℝ≥0∞` (laws of ℓ^{(j)} below a U-/D-vertex):
 νU 0 = νD 0 = δ_1;  νU (j+1) = law of λ/Σ_{Po(λ)} D_j;  νD (j+1) = law of λ/(U_j + Σ_{Po(λ)} D_j)  (U_j, D_j same height).
 Bridge to existing functionals: msgLawP: cp=sp (U), cc=sn (D) by symmetry, and ℓ_j = λ^{[j odd]} m_j; costP's root ratio is
 scale-free. `Law.poSum`/`poList` = integrals against `Measure.sum (k ↦ poW k • (list/sum of k iid))`.
S1 (General Nishimori lemma). Mark space E, κD, κU measures, L : E → ℝ≥0∞ with κU = L·κD (+ singular part where L=∞ if needed).
 For symmetric measurable f ≥ 0 on lists: ∫ f d(U-kid inserted + Po(λ) D-kids) = ∫ (ΣL/λ) f d(Po(λ) D-kids)
 (proof: p(k)/(k+1)·Σ_i = p(k+1)/λ). Consequences: (I) νU j (dx) = x νD j (dx) on x<∞, νD{∞}=0, νU{0}=0, mean of νD ≤ 1.
 (II) vector marks: pairs (ℓ^j, ℓ^{j+1}) and pairs across λ<λ' (thinning flag: κ'D = κD ⊗ Bern(λ/λ'), κ'U = κU ⊗ δ_true,
 L' = (λ'/λ)·L·1[surv], parent density λ'/ΣL' = λ/Σ_surv L): πU = L_fine · πD, coarse marginal consistent.
 Hence with ρ = ½(νU+νD) and M = ℓ/(1+ℓ): E[g(M_coarse)(M_fine − M_coarse)] = 0 (martingale pair, no cond. exp. needed).
S2 Convex order: E φ(M^j_λ) is nondecreasing in j and nonincreasing in λ for convex φ (supporting line + S1). At finite j
 everything is continuous in λ. So ρ^j_λ → ρ_λ weakly (compactness + convex functions span a dense set), ρ_λ right-continuous
 in λ (two monotone limits commute), V_φ(λ) = ∫φ(M) dρ_λ nonincreasing. ν_λ := 2(1−M)ρ_λ (D-law), fixed point T_λ ν_λ = ν_λ
 (continuity of the recursion on ℝ≥0∞), mean ≤ 1.
S3 c_r(λ) = E ln(1+σ_r/u_r) → c_*(λ) := E_ν ln(1+σσ'/λ) pointwise (weak conv. + UI), bounded on [θ,Λ] ⇒ ∫c_r → ∫c_*.
 costP ≤ c_r − ln(1−ε) (B3a: support invariant, p + wsum = 1).
S4 Stationarity (Lemma stat): for a fixed point ν and any ν' (means ≤ 1): F(λ,ν') − F(λ,ν) = ∫_0^1 (1−t) g''(t) dt,
 g'' = ∬ δδ K_t; and ∂_λ F(λ,ν) formula, = A(λ) at the fixed point. Needs derivative of Poisson functionals in the rate
 (`poE` : d/dλ poE λ a = poE λ (Δa)) for a of linear growth.
S5 Kernel bounds (Lemma kernels) + mixed second difference (Lemma mart (c)) at finite j via the martingale pair, limit j→∞ in
 the marginals only (the form ∬ k d(ρ−ρ')⊗(ρ−ρ') depends on marginals). ⇒ |F(λ,ν_λ') − F(λ,ν_λ)| ≤ C (V_φ(λ) − V_φ(λ'))².
S6 G(λ) := F(λ,ν_λ) is NONDECREASING (replaces Lemma betheform/jumps): at finite j, G_j(λ) ≤ G_j(λ') by Jensen for the
 perspective Ψ(y) = (Σy)Ξ(y/Σy) (concave, homogeneous; use the supergradient inequality Ψ(a) ≤ ⟨∇Ψ(b),a⟩ and the
 martingale relation coordinatewise under the U-root measure, where kids are iid); G_j → G.
S7 Bethe inequality without left limits: uniform partitions; intervals with V-drop > η are at most V_tot/η, use G monotone
 there (loses ≤ #bad · mesh · sup A → 0); good intervals: G-diff ≥ ∫∂_λF(μ,ν_{λ_{i+1}})dμ − Cη·drop; ∂_λF(μ,ν_{λ'}) → A(μ) as
 λ'↓μ (right-continuity), dominated. ⇒ S(λ) = G(λ) − ∫_θ^λ A nondecreasing on [θ,Λ]. No subcritical analysis needed:
 ∫_θ^Λ c_* = ∫(λA + 𝒜_θ + S) ≤ Λ G(Λ) − θ S(Λ) ≤ Λ G(Λ) + θ   (S(Λ) ≥ G(θ) ≥ −θA(θ) ≥ −1, since A ≤ (Eℓ)²/θ).
S8 Large Λ (Lemma moments, Prop largeL) at finite j uniformly, pass to the limit: Λ G(Λ) ≤ Λ ln Λ − Λ + ½ + C/Λ.
S9 Assemble `PoissonLimit` (θ small, Λ large, then r large, m large, ε small).
Order of work: B3a/S3-bridge → S1 → S2 → S6 → S4 → S5 → S7 → S8 → S9.
DONE S1-core (`Tree/Nishimori.lean`, compiles): `iid κ k := Measure.pi fun _ : Fin k ↦ κ`, `poWe lam k : ℝ≥0∞`, `poWe_succ`,
`lintegral_iid_perm`, `lintegral_iid_succ` (cons), `lintegral_iid_sum`, `ae_iid_sum_ne_top`, and
`nishimori_core`: for probability κU, κD, measurable L with `∀ᵐ x ∂κD, L x ≠ ∞` and `κU.restrict {L ≠ ∞} = κD.withDensity L`,
symmetric measurable `F k : (Fin k → E) → ℝ≥0∞`:
 `∑' k, poWe k * ∫⁻ z ∂κU ∫⁻ y ∂iid κD k, F (k+1) (cons z y) * (ofReal lam / (L z + ∑ L (y i)))
   = ∑' k, poWe k * ∫⁻ y ∂iid κD k, F k y * (if ∑ L (y i) = 0 then 0 else 1)`.
NEXT: define `parentU lam κD g := Measure.sum fun k ↦ poWe lam k • (iid κD k).map (g k)` and
`parentD lam κU κD g := Measure.sum fun k ↦ poWe lam k • (κU.prod (iid κD k)).map (fun p ↦ g (k+1) (Fin.cons p.1 p.2))`
for symmetric measurable mark maps `g k : (Fin k → E) → E'` with `L' (g k y) = ofReal lam / ∑ L (y i)`; prove
`Consistent (parentU) (parentD) L'` (structure: `∀ᵐ ∂κD, L ≠ ∞` ∧ `κU.restrict {L ≠ ∞} = κD.withDensity L`), both probability
measures (needs `∑' poWe = 1`); note κU{L=0}=0 follows from consistency. Then instantiate: E = ℝ≥0∞, L = id (laws νU j, νD j),
pairs in j, pairs in λ with thinning flags (see design above), bridge to `msgLawP`.
DONE (`Tree/Consistent.lean`, compiles, no sorry): `Consistent κU κD L` (fields `fin`, `eq`), `Consistent.pos` (κU{L=0}=0),
`parentU lam κD g`, `parentD lam κU κD g`, `measurable_finCons`, `lintegral_parentU`, `lintegral_parentD`, and
`Consistent.parent` (0 < lam, g measurable + symmetric, `L' (g k y) = ofReal lam / ∑ L (y i)` ⇒ parents consistent w.r.t. L').
NEXT (S1 instances): (a) `parentU/parentD` are probability measures (`∑' poWe = 1` from `poW_tsum`);
(b) `nuU lam j`, `nuD lam j : Measure ℝ≥0∞` by recursion with `g k y = ofReal lam / ∑ y i`, `Consistent (nuU j) (nuD j) id`,
mean of nuD ≤ 1; (c) bridge: `msgLawP lam j` functionals = integrals against nuU/nuD rescaled (cp = sp, cc = sn; ℓ_j = λ^{[j odd]} m_j)
for bounded measurable f, hence `costP ≤ c_r − log(1−ε)` (B3a); (d) pair marks (j, j+1) and thinning pairs (λ < λ') ⇒ S2.
DONE (`Tree/Laws.lean`): `poWe_tsum`, instances `parentU_prob`/`parentD_prob` (need `Fact (0 ≤ lam)`, `Fact (∀ k, Measurable (g k))`),
`ellMap lam k y = ofReal lam / ∑ y i`, `nuU lam j`, `nuD lam j` (`nuU_succ`, `nuD_succ` by rfl), `nu_prob`, `nu_consistent : Consistent (nuU j) (nuD j) id`.
DONE (`Tree/Bridge.lean`): `Bdd.integrable`, `integral_iid_succ`, `Law.Rep L κ c := ∀ f meas bdd, L f = ∫ f (c * x) ∂κ`, `Law.Rep.sumN`,
`integral_parentU`, `integral_parentD` (Bochner, bounded measurable f, as `∑' poW k * ∫…`), `scl lam j` (1 / λ⁻¹ alternating), `scl_step`,
`msgLawP_rep`: cp, sp ~ (nuU j, scl j); cc, sn ~ (nuD j, scl j).
NEXT: cost bridge. `costP r m ε lam = sp(x ↦ sn.poList lam (rootCost m ε x))`; need `Law.Rep.listK` (list version of sumN; lists vs Fin k → via
`List.ofFn`), then costP = ∑' poW k ∫∫ rootCost(m, ε, s x, s•ofFn y); show `p + wsum = 1` a.e. (messages in (0,∞): nuU{0}=0 by `Consistent.pos`,
nuD{∞}=0 by `.fin`; nuU{∞}: only if all D-children... nuU j {∞} = P(no children or all D = 0) > 0!  handle: x = ∞ ⇒ p = 1, fine) and
−log((1−ε)p + ε/n) ≤ −log(1−ε) − log p; so costP ≤ −log(1−ε) + c_r, c_r := ∑' poW k ∫ log(1 + Σy/x) dνU_r(x) d iid νD_r (y)  [∈ [0,∞], use lintegral].
DONE (`Tree/Cost.lean`, B3a finished): `frac_toReal`, `wsum_le` (c ≠ 0, zs.sum ≠ ∞ ⇒ p + wsum ≤ 1), `psi x t = -log ((1 + t x⁻¹)⁻¹).toReal`
(irreducible after its lemmas! `psi_nonneg`, `measurable_psi`, `measurable_psi_div`, `psi_scale`), `rootCost_le_psi`, `Law.IsProb.listK_mono`,
`cB lam r B := ∫ x ∂nuU r, ∫ u ∂nuU (r+1), min B (psi x (ofReal lam / u))`, and
`costP_le : 0 < lam → 0 < ε < 1 → costP r m ε lam ≤ -log (1 - ε) + cB lam r (log (m / ε))`.
LEAN GOTCHA: `hf.comp …` for a `def` whose body contains `Real.log` makes `isDefEq/whnf` time out; mark the def `[irreducible]`
after proving its basic lemmas (or keep it a local `set` variable).
So PoissonLimit follows from: ∀ δ, ∃ θ Λ r (with the constraints), ∀ B, λ ↦ cB λ r B interval-integrable and
 ∫_θ^Λ cB λ r B dλ ≤ Λ ln Λ − Λ + ½ + δ/4  (then m large, ε small).  cB ≤ c_r := sup_B cB.
NEXT: S2 (pair laws / convex order in j and in λ), then S6, S4, S5, S7, S8, S9 as in the design above.
Full `lake build` passed (9088 jobs) after Cost.lean.
DONE (`Tree/ParentMap.lean`): `parentU_map`, `parentD_map` (push forward = compose g with φ), `iid_map`, `parentU_of_map`, `parentD_of_map`
(children marks κ.map ψ = precompose g with ψ coordinatewise).
NEXT (S2, file `Tree/Pair.lean`): pair laws on E = ℝ≥0∞ × ℝ≥0∞ for heights (j, j+1):
 base `piU 0 = parentU lam (dirac 1) (fun k y ↦ (1, ellMap lam k y))`, `piD 0 = parentD lam (dirac 1) (dirac 1) (same g)`;
 step g k y = (ellMap lam k (fst ∘ y), ellMap lam k (snd ∘ y)). `Consistent (piU j) (piD j) Prod.snd` by `Consistent.parent`
 (base from `Consistent (dirac 1) (dirac 1) id`, L' = snd). Marginals: `(piU j).map fst = nuU j`, `.map snd = nuU (j+1)` (same for D)
 by ParentMap lemmas + induction. Martingale: for bounded measurable g, with M x = x/(1+x) and ρ = ½(piU + piD):
 ∫ g(a)(M b − M a) dρ = 0  [E_U f = E_D b f on {b<∞}; E_U g(a) = E_D a g(a) by marginal consistency]. ⇒ ∫ φ(M) dρ_j nondecreasing in j
 for convex φ. Same scheme across λ < λ' with thinning flags.
DONE (`Tree/Pair.lean`, compiles, no sorry): `pairMap`, `baseMap`, `piU lam j`, `piD lam j : Measure (ℝ≥0∞ × ℝ≥0∞)` (law of (ℓ^j, ℓ^{j+1})),
`pi_prob`, `pi_consistent : Consistent (piU j) (piD j) Prod.snd`, `parentU_const`, `parentD_const`,
`pi_snd : (piU j).map snd = nuU (j+1) ∧ (piD j).map snd = nuD (j+1)`, `pi_fst : (piU j).map fst = nuU j ∧ (piD j).map fst = nuD j`.
NEXT in Pair.lean (or `Tree/Mart.lean`): martingale identity. M x := x/(1+x) (M ∞ = 1; as real: (x/(1+x)).toReal, careful ∞/∞ = 0 in ENNReal →
define M x := 1 − ((1+x)⁻¹).toReal). For bounded measurable g : ℝ≥0∞ → ℝ:
 ∫ g(p.1)(M p.2 − M p.1) d piU + ∫ g(p.1)(M p.2 − M p.1) d piD = 0.
 Proof via lintegral identities from `Consistent` (general lemma: Consistent κU κD L ⇒ ∫⁻ f ∂κU = ∫⁻ L f ∂κD + ∫⁻_{L=∞} f ∂κU; and
 ∫⁻ (1+L)⁻¹ f d(κU+κD) = ∫⁻ f ∂κD;  ∫⁻ L/(1+L) f d(κU+κD) = ∫⁻ f ∂κU  -- "Bayes": M is the posterior prob. of U under ρ).
 So cleanest statement: `Consistent.bayes : ∫⁻ M(L x) f x d(κU+κD) = ∫⁻ f dκU` (with M ∞ = 1); apply to pair (L = snd, f = g∘fst) and
 to marginal (L = id): both equal ∫⁻ g d nuU j. Then convex order ⇒ monotone in j.
DONE (`Tree/Bayes.lean`, compiles): `Mfun x = 1 - (1+x)⁻¹`, `measurable_Mfun`, `Mfun_top`, `Mfun_le_one`, `Mfun_mul`,
`Consistent.lintegral : ∫⁻ f ∂κU = ∫⁻ L f ∂κD + ∫⁻_{L=∞} f ∂κU`,
`Consistent.bayes : ∫⁻ M(L) f ∂κU + ∫⁻ M(L) f ∂κD = ∫⁻ f ∂κU`.
User was told the remaining list: 1 monotone in height, 2 λ-coupling, 3 r→∞, 4 stationarity+kernels, 5 Bethe, 6 large Λ, 7 assembly.
NEXT: step 1 = `Tree/Mart.lean`: apply bayes to (piU j, piD j, snd, g∘fst) and to (nuU j, nuD j, id, g), use pi_fst to get
 ∫⁻ M(p.2) g(p.1) d(piU+piD) = ∫⁻ M(p.1) g(p.1) d(piU+piD); then convex-order / monotonicity of c_r.
DONE step 1 (`Tree/Mart.lean`, compiles): `piMix`, `nuMix` (= U + D, mass 2), `piMix_fst/snd`, `lintegral_piMix_mart`, `Mr x = (Mfun x).toReal`,
`structure MartPair ρ X Y` (X,Y ∈ [0,1] measurable, `orth : ∀ g meas Bdd, ∫ g(X)(Y − X) = 0`), `MartPair.convex_le` (φ with bounded measurable
subgradient φ' on [0,1]: ∫φ(X) ≤ ∫φ(Y)), `piMix_martPair`, `Vphi φ lam j = ∫ φ(Mr x) ∂nuMix lam j`, `Vphi_mono` (in j).
STEP 2 DESIGN (λ-coupling, CORRECTED): use SUPERPOSITION not thinning. λ < λ' = λ + μ. Mark (a, b): a = ratio of the rate-λ subtree,
b = ratio of the full rate-λ' tree. Parent: group-1 children k1 ~ Po(λ), group-2 children k2 ~ Po(μ), all with pair marks ~ πD
(+ the U-child in group 1 for a D-parent); parent mark = (λ/Σ_{grp1} a, λ'/Σ_{all} b).
 (A) b-marginal = nu at λ' (Poisson convolution + append-equivalence of product measures; NO symmetry needed); a-marginal = nu at λ (trivial:
     group 2 is ignored, integrates out).
 (B) Consistent πU πD fst (coarse!) — posterior given the finer information is M(a); need `Consistent.parent` with extra independent
     passive randomness z (group 2): apply `nishimori_core` with F k y := ∫ 1_s(g k y z) dζ(z).
 ⇒ MartPair πmix (M∘snd) (M∘fst): E[M(a) g(b)] = E_U g(b) = ∫ g dnuU_λ' = E[M(b) g(b)].  ⇒ Vphi(λ') ≤ Vphi(λ) for convex φ at each j.
DONE (`Tree/ParentZ.lean`): `parentUZ lam κD ζ g`, `parentDZ lam κU κD ζ g` (g k y z, z ~ ζ independent), `MeasZ g`, `MeasZ.cons`,
`lintegral_parentUZ` (= ∑' poWe k * ∫⁻ y ∫⁻ z f (g k y z)), `lintegral_parentDZ` (∫⁻ x ∫⁻ y ∫⁻ z f (g (k+1) (cons x y) z)),
`parentUZ_prob`, `parentDZ_prob` (theorems, need `0 ≤ lam`, `MeasZ g`), `Consistent.parentZ` (L' (g k y z) = ofReal lam / ∑ L (y i)).
DONE (`Tree/Compound.lean`): `poWe_add`, `tsum_poWe_add` (∑' i, poWe x i * ∑' j, poWe y j * c (i+j) = ∑' k, poWe (x+y) k * c k),
`sumI κ k f = ∫⁻ y, f (∑ y i) ∂iid κ k`, `measurable_finSum`, `measurable_sumI`, `sumI_zero`, `sumI_succ`, `sumI_add`,
`csum nu κ = parentU nu κ (sum)`, `lintegral_csum` (= ∑' poWe k * sumI κ k f), `csum_prob`,
`lintegral_csum_add : ∫⁻ s, ∫⁻ z, f (s + z) ∂csum y κ ∂csum x κ = ∫⁻ f ∂csum (x + y) κ`.
NEXT `Tree/LamPair.lean` (λ' = lam + mu): gL lam mu k y z = (ofReal lam / ∑ (y i).1, ofReal (lam+mu) / (∑ (y i).2 + z)),
 qPair 0 = (dirac (1,1), dirac (1,1)); qU (j+1) = parentUZ lam (qD j) (csum mu (nuD (lam+mu) j)) gL, qD (j+1) = parentDZ lam (qU j) (qD j) ζ gL.
 Prove: prob; `Consistent qU qD fst` (parentZ; base needs `consistent_dirac`); fst-marginals = nu at lam; snd-marginals = nu at lam+mu
 (via lintegral forms: ∫⁻ f dnuU(j+1) = ∫⁻ s, f(lam/s) dcsum lam (nuD j); ∫⁻ f dnuD(j+1) = ∫⁻ x ∫⁻ s f(lam/(x+s)); for q use
 sumI (κ.map ψ) k F = ∫⁻ y, F (∑ ψ (y i)) ∂iid κ k and lintegral_csum_add; measure ext via indicators).
 Then MartPair (qU+qD) (Mr∘snd) (Mr∘fst) ⇒ Vphi φ (lam+mu) j ≤ Vphi φ lam j for convex φ.
DONE (`Tree/SumForm.lean`): `measure_ext_lintegral`, `sumI_map`, `lintegral_parentUZ_sum`, `lintegral_parentDZ_sum`,
`lintegral_nuU_succ : ∫⁻ f ∂nuU lam (j+1) = ∫⁻ s, f (ofReal lam / s) ∂csum lam (nuD lam j)`,
`lintegral_nuD_succ : ∫⁻ f ∂nuD lam (j+1) = ∫⁻ x, ∫⁻ s, f (ofReal lam / (x + s)) ∂csum lam (nuD lam j) ∂nuU lam j`.
DONE (`Tree/MartGen.lean`): `martPair_gen`, `convex_gen` (Consistent ρU ρD L, Consistent (map K) id ⇒ ∫φ(Mr) d(map K mix) ≤ ∫φ(Mr) d(map L mix)), `consistent_dirac`.
DONE (`Tree/LamPair.lean`): `qU/qD lam mu j`, `q_prob`, `q_consistent` (fst), `q_fst`, `q_snd`,
`Vphi_anti : 0 < lam → 0 ≤ mu → Vphi φ (lam + mu) j ≤ Vphi φ lam j` (convex φ with bdd subgradient). STEP 2 COMPLETE.
FULL BUILD OK after LamPair (9097 jobs). Steps 1 (height) and 2 (λ) of the monotonicity are complete.
REVIEW OF SHORTCUTS (28 Nov, after LamPair) — all rejected, do NOT retry:
 * Jensen/second moment on a finite planted graph gives ∫c ≤ ΛlnΛ−Λ+1 (constant 1, not ½): too weak.
 * "Hybrid" functional H(μ,λ') (root rate μ, subtrees rate λ'): G(λ')−G(λ) ≥ ∫∂₁H, but ∂₁H ≈ 1/λ − 1/λ² < A ≈ 1/λ − 1/(2λ²):
   loses ½ ln Λ. So stationarity + second-order remainder (paper's S4/S5) are really needed.
 * Purely finite-depth Bethe argument: first-order terms (depth-increment × λ-increment) are not uniformly small (jumps).
 => keep Option L: limit laws ν_λ, F(λ,ν) one-argument, exact stationarity.
NOTE `PoissonLimit` contains `IntervalIntegrable (costP r m ε)`: need measurability in λ. PLAN: (a) generalise is possible
 (`poissonLimit` proof only uses hint via `hint.add const`), or (b) prove λ ↦ nuU lam j, nuD lam j are measurable kernels:
 P(k): ∀ α (κ : α → Measure E measurable, prob), F : α × (Fin k → E) → ℝ≥0∞ measurable ⇒ a ↦ ∫⁻ F (a, y) ∂iid (κ a) k measurable
 (induction with `lintegral_iid_succ`, parameter space α × E, `Measurable.lintegral_kernel_prod_right'`).
 Monotone functions of λ (Vphi) are measurable for free.
NEXT STEP 3 (limit r→∞), file `Tree/Limit.lean`:
 (i) monomials x^n are convex on [0,1] with bounded subgradient ⇒ `Vphi (·^n) lam j` monotone in j (Vphi_mono), bounded ⇒ converges;
 (ii) law of Mr under nuMix/2 is a probability measure on [0,1] (compact); subsequential limits exist (Prokhorov,
  `ProbabilityMeasure` on compact space) and agree on monomials ⇒ on polynomials ⇒ on C[0,1] (Weierstrass
  `polynomialFunctions.topologicalClosure`) ⇒ unique ⇒ ρ^j_λ → ρ_λ weakly. Vphi_anti passes to the limit.
 (iii) ν_λ := D-law = 2(1−M)ρ_λ pushed to ℓ = M/(1−M); fixed point T_λ ν_λ = ν_λ; mean ≤ 1; c_*^B, c_*, A.
 (iv) c_r^B(λ) → c_*^B(λ) ≤ c_*(λ), dominated ⇒ ∫_θ^Λ c_r^B → ∫ c_*^B.
THEN S4 (stationarity; derivative of Poisson functionals in rate via superposition `lintegral_csum_add`), S5 (4th-order kernel
bounds, weights w = x^{-3/2}+(1-x)^{-3/2}, φ = −4(√x+√(1−x))), S7, S8, S9.
DONE (`Tree/MeasLam.lean`, in full build): `measurable_lintegral_param`, `measurable_lintegral_iid`, `measurable_nu`
 (a ↦ nuU |a| j, nuD |a| j measurable measure-valued; rate written |a| so all are probability measures),
 `measurable_lintegral_nuU/nuD : Measurable fun a ↦ ∫⁻ x, F (a, x) ∂nuU |a| j`. Use for IntervalIntegrable in λ.
DONE (`Tree/Limit.lean`, in full build, 9099 jobs): `clamp`, `pow_tangent`,
 `mom n lam j = ∫ Mr^n ∂nuMix lam j` (`mom_eq`), `mom_mono` (in j), `mom_anti` (in λ), `mom_nonneg`, `mom_le` (≤ 2),
 `momLim n lam = ⨆ j, mom n lam j`, `mom_tendsto`, `momLim_anti`.
NEXT in `Limit.lean` (step 3 (ii)): ρ^j := (1/2)•(nuMix lam j).map Mr is a probability measure on ℝ supported in [0,1];
 build the weak limit ρ_λ: either Prokhorov on `ProbabilityMeasure (Set.Icc 0 1)` + uniqueness by moments (Weierstrass), or
 directly: Λ(f) := lim_j ∫ f dρ^j exists for polynomials (momLim), extend by density, Riesz–Markov (`RealRMK`) — choose the
 one with less Lean. Then (iii) ν_λ, fixed point, (iv) c_r^B → c_*^B.
MATHLIB FOR STEP 3(ii) (checked): `instance [CompactSpace E] : CompactSpace (ProbabilityMeasure E)` (Measure/Prokhorov.lean:176),
 `polynomialFunctions.topologicalClosure (s : Set ℝ)` (Topology/ContinuousMap/StoneWeierstrass.lean:451),
 `ext_of_forall_integral_eq_of_IsFiniteMeasure` (Measure/HasOuterApproxClosed.lean:269), `tendsto_of_subseq_tendsto`.
 No ready MetrizableSpace/SeqCompact instance for ProbabilityMeasure found by grep — use cluster points of the filter
 (`exists_clusterPt_of_compactSpace` / `IsCompact.tendsto_nhds_of_unique_mapClusterPt`) instead of subsequences.
 Work on E = ℝ≥0∞ directly (compact): ρ^j := law (nuU+nuD)/2 on ℝ≥0∞; moments of Mr are continuous functions of x∈ℝ≥0∞
 and polynomials in Mr separate points (Mr injective, continuous) ⇒ Stone–Weierstrass on C(ℝ≥0∞, ℝ) gives uniqueness.
DONE (`Tree/WeakLim.lean`, compiles alone): `continuous_Mr`, `Mr_injective`, `MrC`, `eq_of_moments` (prob. measures on ℝ≥0∞ with equal
 ∫ Mr^n are equal; Stone–Weierstrass), `MapClusterPt.eq_of_tendsto`, `rhoP lam h j : ProbabilityMeasure ℝ≥0∞ = ½ nuMix`,
 `exists_rho_limit`, `rhoLim lam : Measure ℝ≥0∞` (prob. instance), `tendsto_integral_nuMix (h : 0<lam) (hf : Continuous f) :
 ∫ f ∂nuMix lam j → 2 * ∫ f ∂rhoLim lam`, `integral_Mr_pow_rhoLim`.
NEXT (iii): nuD^j = (1−Mfun)·nuMix^j, nuU^j = Mfun·nuMix^j (from nu_consistent) ⇒ nuDLim := (2(1−Mfun))·rhoLim, nuULim := (2 Mfun)·rhoLim,
 weak convergence of nuD^j, nuU^j, prob., Consistent nuULim nuDLim id. Then fixed point via continuity of parentU/parentD
 (y ↦ f(λ/Σy_i) continuous on ℝ≥0∞^k for λ>0; need weak convergence of iid κ k — check Mathlib for pi/prod of weak limits).

#### B3 DESIGN v2 (29 Nov) — "Laplace route": replaces S4/S5/S7 of the design above. DO NOT go back to t-interpolation / 4th-order kernels.
Full build OK (9102 jobs) incl. `Tree/Weak.lean` (`WTendsto`, `nuULim_fixed`, `nuDLim_fixed`); pushed f57dc68.
Notation: ν_λ = nuDLim λ (D-law, no mass at ∞, mean ≤ 1), ν^U_λ = nuULim λ = law of λ/σ', σ = Po(λ)-sum of ν_λ.
 c_*(λ) = E ln(1+σ/x) (x ~ ν^U_λ, indep.), A(λ) = E ln(1+ℓℓ'/λ), F(λ,ν) = Ψ_λ(ν,ν) − λ B_λ(ν,ν), G(λ) = F(λ,ν_λ) = c_* − λA.
 Laplace: L_ν(τ) = ∫ e^{−τy} dν, J_ν(τ) = ∫ e^{−τλ/ℓ} dν (ℓ=0 ↦ 0), Û_ν(τ) = E e^{−τλ/σ_ν} (σ=0 ↦ 0) = Laplace transform of parentU λ ν.
 Frullani: ln(1+σ/x) = ∫_0^∞ e^{−τx}(1−e^{−τσ}) dτ/τ  (x ∈ (0,∞], σ ∈ [0,∞)); proof: (e^{-aτ}−e^{-bτ})/τ = ∫_a^b e^{-sτ} ds + Tonelli.
 ⇒ Ψ(ν,ν') = E ln(1+σ_ν σ'_ν'/λ) = ∫ Û_ν'(τ)(1 − e^{−λ(1−L_ν(τ))}) dτ/τ (E e^{−τσ} = e^{−λ(1−L)}), B(ν,ν') = ∫ J_ν'(τ)(1−L_ν(τ)) dτ/τ.
 Fixed point (from nuDLim_fixed): J_* = Û_* · e^{−λ(1−L_*)}.
P3 (second-order remainder, EXACT algebra, no calculus): for ν_* = T_λ-fixed point, ν arbitrary, d = L_ν − L_*:
 F(λ,ν) − F(λ,ν_*) = T1 + T2 + T3,  T1 = ∫ (Û_ν−Û_*)(e^{−λ(1−L_*)} − e^{−λ(1−L_ν)}) dτ/τ,
 T2 = 2∫ J_*(1 − e^{λd} + λd) dτ/τ (≤ 0),  T3 = λ∫ (J_ν−J_*) d dτ/τ.
 Convex order tool (CO): W(λ) := ∫ √ℓ dν_λ·4 is NONDECREASING in λ (Φ(x) = −4√(x(1−x)) is convex; perspective of −4√y).
  For f bounded continuous on [0,∞), C² on (0,∞), |f''(y)| ≤ C y^{−3/2}:  |∫f dν_λ − ∫f dν_λ'| ≤ C (W(λ') − W(λ)) =: C ε.
  (C(−4√y) ± f convex on [0,∞) ⇒ perspective Φ(x) = (1−x) g(x/(1−x)) convex on [0,1) ⇒ Φ_η(x) = Φ(η+(1−2η)x) convex with bounded
  derivative ⇒ Vphi_anti + tendsto_integral_nuMix, then η → 0.)
 Families: f = e^{−τy}: C1 = c τ^{1/2}; f = e^{−c/(s+y)} (s ≥ 0, c = τλ): C2 = c' (τλ)^{−1/2}, uniformly in s
  ⇒ |d| ≤ c ε τ^{1/2}, |J_ν−J_*| ≤ c' ε (τλ)^{−1/2}, |Û_ν−Û_*| ≤ λ ε C2 (telescoping over the k iid kids; E N = λ).
 Trivial bounds: |d| ≤ 2τ (means ≤ 1), |d| ≤ 1, J(τ) ≤ 1/(eλτ) (t e^{−t} ≤ 1/e, mean ≤ 1), Û ≤ 1.
 ⇒ split ∫ = ∫_0^{τ1} + ∫_{τ1}^T + ∫_T^∞ : |F(λ,ν)−F(λ,ν_*)| ≤ C_λ ε (√τ1 + ε ln(T/τ1) + T^{−1/2}) = o(ε).
P4 (λ-derivative at fixed ν = ν_λ, one-sided, explicit inequalities, no DCT): F(λ+h,ν_λ) − F(λ,ν_λ) ≥ h A(λ) − C h².
 superposition σ_{λ+h} = σ + Z (`lintegral_csum_add`), keep only "0 or 1 extra kid" terms (all terms ≥ 0),
 ln(1+a/(μ+w)) ≥ (λ/μ) ln(1+a/(λ+w)), μ ↦ μ ln(1+w/μ) concave (tangent bound), Mecke E[σ f(σ)] = λ E[ℓ f(σ+ℓ)], fixed point.
P5 (G nondecreasing; replaces Lemma betheform): scoring-rule form. For prob. vectors y, z on the kids:
 Σ y_i ln(y_i/z_i) ≥ Σ (1−y_i) ln((1−y_i)/(1−z_i))   [Q(t) along z→y: Q(0)=Q'(0)=0, Q'' = −Σ f''(w_i)v_i² ≥ 0, Lemma concave].
 With y = true posterior in the coupled model (pair marks (a,b), Consistent πU πD fst, marginals = limit laws at λ and λ'=λ+μ;
 πmix := cluster point of ½(qU j + qD j), πU := 2M(a)πmix, πD := 2(1−M(a))πmix), z_i = b_i/Σ_all b:
 c(λ') + λA(λ) ≥ c(λ) + λ'A(λ') as an ENNReal inequality of four nonneg. expectations (planted = tilted null model, Mecke,
 superposition for group 2). Only the fine Bayes identity is needed.
P6 Fatou: G monotone ⇒ measurable; at a.e. λ W is differentiable ⇒ ε = O(h) ⇒ liminf (G(λ+h)−G(λ))/h ≥ A(λ);
 ∫_a^b A ≤ liminf n[∫_b^{b+1/n}G − ∫_a^{a+1/n}G] ≤ G(b+) − G(a) ⇒ G(b) − G(a) ≥ ∫_a^b A.
 Then ∫_θ^Λ c_* = ∫(G + λA) ≤ (Λ−θ)G(Λ) − ∫(μ−θ)A + ∫λA = (Λ−θ)G(Λ) + θ∫A ≤ ΛG(Λ) − θG(θ) ≤ ΛG(Λ) + θ.
 Measurability in λ: λ ↦ rhoLim λ is a measurable kernel (limits of measurable ∫f dnuMix; closed sets; π-λ).
P7 large Λ (paper Lemma moments + Prop largeL), P8 limsup_r cB ≤ c_* (continuous majorants min(B, ln(1+λ/(min(u,K) min(x,K))))), P9 assembly.
Order: CO → Laplace/Frullani → P3 → P4 → P5 → P6 → P7 → P8 → P9.

NUMERIC CHECK (29 Nov): scoring inequality Σ y ln(y/z) ≥ Σ (1−y) ln((1−y)/(1−z)) holds on 1e5 random Dirichlet pairs, N=2..6 (equality N=2).
NEXT: file `Tree/ConvOrd.lean` = CO tool (W nondecreasing, |∫f dν_λ − ∫f dν_λ'| ≤ C ΔW).

#### B3 DESIGN v2.1 (29 Nov, refinements; all re-derived and checked by hand) — READ THIS FIRST
Everything is expressed through D(λ) := nuDLim λ (no mass at ∞) and S_λ := csum λ D(λ). U-law = map (λ/·) S_λ (from nuULim_fixed);
D fixed point: D = law of λ/(λ/σ' + σ) = λσ'/(λ+σσ'), σ,σ' iid S_λ (from nuDLim_fixed).
Defs (ENNReal lintegrals, `elog t = ofReal (log (1+t))`, ∞ ↦ ∞): Psi λ ν ν' = ∫⁻∫⁻ elog(σσ'/λ) dcsum λ ν dcsum λ ν', Bf λ ν ν' = ∫⁻∫⁻ elog(ℓℓ'/λ) dν dν';
 cStar λ = Psi λ D D, Astar λ = Bf λ D D, F(λ,ν) = Psi − λ Bf, G(λ) = F(λ, D(λ)).
CO (file Tree/ConvOrd.lean): (1) co_limit: Φ continuous on [0,1], convex + differentiable on (0,1) ⇒ ∫Φ(Mr) dρ_{λ+μ} ≤ ∫Φ(Mr) dρ_λ
 [Vphi_anti with φ = Φ(η+(1−2η)x), φ' = (1−2η)·deriv Φ(·) bounded via slopes; tendsto_integral_nuMix; η = 1/(n+3) → 0 by DCT].
 (2) perspective: g convex on (0,∞) ⇒ m ↦ (1−m) g(m/(1−m)) convex on (0,1) (algebraic). ∫F(x.toReal) dD = 2∫Φ_F(Mr) dρ, Φ_F(m) = (1−m)F(m/(1−m)).
 (3) co_bound: F cont. on [0,∞), bounded, F', F'' (HasDerivAt on y>0), |F''(y)|·y√y ≤ C ⇒ |∫F dD(λ+μ) − ∫F dD(λ)| ≤ 4C (W(λ+μ) − W(λ)), W(λ) = ∫√y dD(λ) ≤ 1, W nondecreasing.
 Families: e^{−τy}: C = 2√τ·τ^0.. (u^{3/2}e^{−u} ≤ 2); e^{−c/(s+y)}: |f''| ≤ K c^{−1/2} y^{−3/2}, K = sup e^{−u}(u^{5/2}+2u^{3/2}) ≤ 20.
P3 (no T2 bound needed, only its sign): F(ν_*) − F(ν) = −T1 − T2 − T3 ≥ −|T1| − |T3|;
 T1 = Ψ(ν,ν) − 2Ψ(ν,ν_*) + Ψ(ν_*,ν_*) = ∫(Û_ν−Û_*)(e_*−e_ν)dτ/τ, T3 = λ[B(ν,ν) − 2B(ν,ν_*) + B(ν_*,ν_*)] = λ∫(J_ν−J_*)(L_ν−L_*)dτ/τ,
 T2/2 = [Ψ(ν,ν_*) − λB(ν,ν_*)] − [Ψ(ν_*,ν_*) − λB(ν_*,ν_*)] = ∫J_*(1 − e^{λd} + λd)dτ/τ ≤ 0 (uses J_* = Û_* e_*; Ψ, B symmetric by Tonelli).
 Integral bound WITHOUT logs: min(1,x) ≤ x^θ: on τ ≤ 1 use (aε√τ)·(bε/√τ)^{1/2}, on τ ≥ 1 use (aε√τ)^{1/2}(bε/√τ) ⇒ ∫ ≤ 4(a√b + √a b) ε^{3/2}.
 Result: F(λ',D(λ')) − F(λ',D(λ)) ≥ −C ε^{3/2}, ε = W(λ') − W(λ), C uniform for λ,λ' in a compact of (0,∞).
 Û-difference: telescoping over kids, H_k(s) = ∫ g(s+Σy) d iid ν k, sup_s |H_k − H*_k| ≤ k δ.
P4 verified by hand: ∂_λ F(λ,ν)|_{ν=D(λ)} = 2B − B = B = A. One-sided: Ψ_{λ+h} ≥ E ln(1+σσ'/(λ+h)) + (he^{−h}+he^{−2h}) E ln(1+ℓσ'/(μ+σσ'));
 ln(1+w/μ) ≥ ln(1+w/λ) − h w/(λ(λ+w)); ln(1+a/(μ+w)) ≥ (λ/μ)ln(1+a/(λ+w)); μ ln(1+w/μ) ≤ λ ln(1+w/λ) + h[ln(1+w/λ) − w/(λ+w)];
 E ln(1+ℓσ'/(λ+σσ')) = B (fixed point); Mecke E[σ f(σ)] = λE[ℓ f(σ+ℓ)] ⇒ E[σσ'/(λ(λ+σσ'))] = E[ℓℓ'/(λ+ℓℓ')]. ⇒ F(λ+h,D(λ)) − F(λ,D(λ)) ≥ hA(λ) − Ch².
P5 verified by hand: coupled limit pair laws πU, πD on [0,∞]² (cluster point of ½(qU j+qD j), densities 2M(a), 2(1−M(a))): Consistent πU πD fst,
 fst-marginals = U/D laws at λ, snd-marginals = U/D laws at λ' = λ+μ. Planted family: partner m0 ~ πU, kept kids iid πD Po(λ), extras b ~ D(λ') Po(μ).
 y_i = a_i/Σ_kept a (0 on extras; δ_partner if a0 = ∞), z_i = b_i/Σ_all b. Bayes identity (finite exchangeability): E f(m0; rest) = E Σ_i y_i f(m_i; rest_i).
 c(λ') = E ln(1/z_0) = E Σ y_i ln(1/z_i); c(λ) = E Σ y_i ln(1/y_i); E Σ(1−y_i) ln(1/(1−z_i)) = E Σ_{i≠0} ln(1+b_i/Σ_{j≠i}b_j) = λ'A(λ') (Mecke + D fixed point);
 E Σ (1−y_i) ln(1/(1−y_i)) = λA(λ). Scoring: Σ y ln(1/z) + Σ(1−y)ln(1/(1−y)) ≥ Σ y ln(1/y) + Σ (1−y) ln(1/(1−z)) ⇒ G(λ') ≥ G(λ).
P6 (no a.e. differentiability needed): for ε0 > 0: (G(λ+h)−G(λ))/h ≥ A(λ)·1[ε_h(λ) ≤ ε0] − Ch − C√ε0·ε_h(λ)/h (P3+P4 on {ε_h ≤ ε0}, P5 otherwise);
 integrate over [a,b]: |{ε_h > ε0}| ≤ hΔW/ε0, ∫ε_h/h ≤ ΔW; LHS ≤ G(b+h) − G(a). h → 0 then ε0 → 0, then b' ↑ b. G monotone ⇒ measurable;
 A measurable: A(λ) = sup_K lim_j ∫∫ log(1+min(ℓ,K)min(ℓ',K)/λ) dnuD_j dnuD_j (measurable_nu). G(θ) ≥ −1.
P7 option: G(Λ) = F(Λ,δ_1) − T1 − T2 − T3 with ν = δ_1 (F(Λ,δ_1) = E ln(1+NN'/Λ) − Λ ln(1+1/Λ) explicit); needs moments of D(Λ) anyway.
P8: cB lam r B = ∫∫ min B (psi x (λ/u)) dnuU_{r+1} dnuU_r; majorant with min(u,K)min(x,K) continuous; reverse Fatou in λ (bounded by B).
DONE (29 Nov): CO tool. `Tree/ConvOrd.lean` (`co_limit`), `Tree/ConvBound.lean`: `persp F m = (1−m)F(m/(1−m))`, `sW lam = ∫√(M(1−M)) dρ`,
 `co_bound : |∫ persp F (Mr) dρ_{λ+μ} − ∫ persp F (Mr) dρ_λ| ≤ 4C (sW(λ+μ) − sW λ)` for |F''|·y√y ≤ C, `sW_mono`, `sW_le : sW ≤ 1`,
 `integral_nuDLim_persp : ∫F(x.toReal) dnuDLim = 2∫persp F (Mr) dρ`. Both files compile (direct check). NEXT: Laplace/Frullani file
 (elog, Psi, Bf, cStar, Astar, L/J/Û transforms, Frullani in lintegral form, the two test-function families with their F', F'' bounds).
Frullani plan (file Tree/Frullani.lean): ∫⁻ τ in Ioi 0, ofReal(e^{−τx}(1−e^{−τb})/τ) = ofReal(log(1+b/x)) (x>0, b≥0):
 inner = ∫⁻ s in Ioc x (x+b), ofReal(e^{−τs}); swap (`lintegral_lintegral_swap`); `integral_exp_mul_Ioi` (a<0) gives ∫_{Ioi 0} e^{−τs} = 1/s;
 `integral_inv_of_pos` gives log((x+b)/x); `ofReal_integral_eq_lintegral_ofReal` to pass between Bochner and lintegral.
DONE (29 Nov, each file direct-checked, full build pending): `Tree/Frullani.lean` (`frullani`), `Tree/Laplace.lean` (`ee τ y` = e^{−τy}, 0 at ∞;
 `Lap κ τ = ∫⁻ ee τ`; `sumI_ee`; `Lap_csum : Lap (csum lam κ) τ = ofReal (exp (−lam (1 − (Lap κ τ).toReal)))`),
 `Tree/Bethe.lean` (`elog`, `fru`, `frullani_enn`, `Kf α β = ∫⁻b∫⁻x elog(b/x)`, `Kf_laplace : Kf α β = ∫⁻ τ in Ioi 0, Lap α τ (1 − Lap β τ)/τ`
 for α{0}=0, β{∞}=0, β prob; `Kf_le`), `Tree/Mecke.lean` (`mecke`, `lintegral_csum_id`),
 `Tree/BetheF.lean` (`GoodLaw ν` = prob + mean ≤ 1; `nuDLim_good`; `iv lam y = lam / y`; `Ulaw lam ν = (csum lam ν).map (iv lam)` (= parentU .. ellMap,
 `nuULim_eq : nuULim lam = Ulaw lam (nuDLim lam)`); `Jlaw lam ν = ν.map (iv lam)`; `Psi lam ν ν' = Kf (Ulaw lam ν') (csum lam ν)`,
 `Bf lam ν ν' = Kf (Jlaw lam ν') ν`; `Psi_comm`, `Bf_comm`, `Psi_le ≤ ofReal lam`, `Bf_le ≤ (ofReal lam)⁻¹`, `Psi_laplace`, `Bf_laplace`,
 `Lap_Jlaw_nuDLim : Lap (Jlaw D) τ = Lap (Ulaw D) τ * Lap (csum D) τ`),
 `Tree/KeyInt.lean` (`key_int`: |p| ≤ min(1, A√τ), |q| ≤ min(1, B/√τ), measurable ⇒ p q/τ integrable on Ioi 0, |∫| ≤ 4(A√B + √A B)).
NEXT (P3 real part, file `Tree/Remainder.lean`): with real transforms l, j, u, e (toReal of Lap of ν, Jlaw, Ulaw, csum), d = l − l*:
 F(ν) − F(*) = T1 − λT3' + 2∫ j*(1 − e^{λd} + λd)/τ ≤ |T1| + λ|T3'|, T1 = ∫(u−u*)(e*−e)/τ, T3' = ∫(j−j*)(l*−l)/τ, |e*−e| ≤ λ|d|;
 convert lintegrals to Bochner integrals on Ioi 0 (all Kf finite by Psi_le/Bf_le); apply key_int twice.
 Then pointwise bounds (file `Tree/TestFun.lean`): |d| ≤ 8·c1·ε√τ from co_bound with F = e^{−τy} (c1 = sup u^{3/2}e^{−u});
 F_{c,s}(y) = exp(−c/(s+y)) (0 at s+y=0): |F''|y√y ≤ K c^{−1/2} ⇒ |j−j*| ≤ 8Kε(τλ)^{−1/2}; |u−u*| ≤ λ·8Kε(τλ)^{−1/2} by telescoping over kids.

DONE (P3, 29 Nov; each file direct-checked): `Tree/Remainder.lean` (`lap κ τ = (Lap κ τ).toReal`, `Fr lam ν = (Psi lam ν ν).toReal − lam (Bf lam ν ν).toReal`,
 `Psi_real`, `Bf_real` (Bochner forms on Ioi 0), `remainder : Fr lam ν − Fr lam νs ≤ |T1| + lam |T3|` given hfix for νs),
 `Tree/TestFun.lean` (`Ec c x` = e^{−c/x} for x>0 else 0, continuous; `G1`, `G2`, `G2_bound ≤ 3/√c`, `expF_bound ≤ √τ`),
 `Tree/LapClose.lean` (`dW lam mu = sW(lam+mu) − sW lam`; `lint_close`, `lint_close_enn` (generic: f x = ofReal(F x.toReal));
 `lap_close ≤ 8√τ dW`, `lapJ_close ≤ 8(3/√(τL)) dW`, `lapU_close ≤ L·…` (telescoping `sumI_close`, `Ulaw_close`, `tsum_poWe_mul`), `lapS_close`),
 `Tree/RemBound.lean`: `rem_bound : Fr (lam+mu) (nuDLim lam) − Fr (lam+mu) (nuDLim (lam+mu)) ≤ remK (lam+mu) * (dW lam mu * √(dW lam mu))`.
NEXT: P4 (file `Tree/Deriv.lean`): Fr (lam+h) (nuDLim lam) − Fr lam (nuDLim lam) ≥ h·Astar(lam) − C h², Astar lam = (Bf lam D D).toReal.

#### P4 DESIGN v3 (29 Nov, re-derived; Q cancels exactly, final constant explicit) — file `Tree/Deriv.lean`
Goal: for ν = nuDLim lam (fixed point at lam), μ = lam + h, h ≥ 0:  Fr μ ν − Fr lam ν ≥ h·A·(2e^{−h}·lam/μ − 1), A = (Bf lam ν ν).toReal ≤ 1/lam
 (⇒ ≥ hA − 2h²(1+1/lam)A). S = csum lam ν, Z ~ csum h ν, S_μ = S + Z (`lintegral_csum_add`); all laws have no mass at ∞ (`GoodLaw.top`, `csum_good_top`)
 so pointwise inequalities are only needed for FINITE arguments (use `lintegral_mono_ae`), via elog a = ofReal(log(1+a.toReal)) for a ≠ ∞.
 Psi L ν ν = ∫⁻b∫⁻x elog(b·x/L) dcsum L ν dcsum L ν (`Kf_map_iv`). Three ENNReal statements (no subtraction):
 (I)  Psi μ ν ν + h·QΨ ≥ Psi lam ν ν + 2·poWe h 1·(lam/μ)·A,   QΨ = ∫∫ σσ'/(lam(lam+σσ')) dS dS
 (III) μ·Bf μ ν ν + h·QB ≤ lam·A + h·A,   QB = ∫∫ ℓℓ'/(lam+ℓℓ') dν dν   [pointwise: μ ln(1+w/μ) + h w/(lam+w) ≤ (lam+h) ln(1+w/lam), concavity]
 (Q)  QΨ = QB  [Mecke `mecke` with f(s) = ∫ σ'/(lam(lam+sσ')) dS, then D fixed point: law of lam·σ'/(lam+σσ') (= lam/(lam/σ'+σ)) is ν,
       needs lemma `lintegral_nuDLim_fixed : ∫⁻ g dnuDLim = ∫⁻∫⁻ g(lam/(lam/σ'+σ)) dS dS` from `nuDLim_fixed` + `nuULim_eq`]
 Proof of (I), sequential (no supermodularity): Step A (t finite): ∫_{s∼S_μ} elog(st/μ) ≥ ∫_{σ∼S} elog(σt/μ) + poWe h 1·∫_σ∫_{ℓ∼ν} elog(ℓt/(μ+σt))
   [elog((σ+Z)t/μ) = elog(σt/μ) + elog(Zt/(μ+σt)); `lintegral_csum` ≥ k=1 term, sumI ν 1 f = ∫ f dν].
  Apply A in the inner variable, swap, apply A again to the first term; in the second term use t ↦ elog(ℓt/(μ+σt)) nondecreasing and S_μ = S+Z ≥ S.
  Then elog(σσ'/μ) + h·σσ'/(lam(lam+σσ')) ≥ elog(σσ'/lam);  elog(ℓσ'/(μ+σσ')) ≥ (lam/μ)·elog(ℓσ'/(lam+σσ'));  ∫∫∫ elog(ℓσ'/(lam+σσ')) dν dS dS = A (fixed point).
P6 then: G(λ+h) − G(λ) ≥ −remK(λ+h)·ε√ε + hA(λ)(2e^{−h}λ/(λ+h) − 1), ε = dW λ h. (rem_bound is exactly the first bracket.)

DONE (P4, direct-checked): `Tree/DerivPt.lean` (pointwise `pt_a..pt_e, pt_q`, `exists_ofReal`, `elog_ofReal`), `Tree/Deriv.lean`:
 `Pf`, `Rf`, `QPsi`, `QB`, `RR0`, `Psi_eq`, `Bf_eq` (product forms), `lintegral_nuDLim_fix : ∫⁻ f dnuDLim = ∫⁻t∫⁻σ f(iv lam (iv lam t + σ)) dS dS`,
 `Astar lam = (Bf lam D D).toReal`, `deriv_lower : h * Astar lam * (2 * exp(-h) * (lam/(lam+h)) - 1) ≤ Fr (lam+h) (nuDLim lam) - Fr lam (nuDLim lam)`.

#### P5 DESIGN v3 (29 Nov) — G(λ') ≥ G(λ), λ' = λ+μ. P5 is NOT avoidable (W may jump from the left; checked: two-fixed-point algebra gives no sign).
Files planned: `Tree/Scoring.lean`, `Tree/PairLim.lean`, `Tree/MeckeG.lean`, `Tree/Mono.lean`.
(S) Scoring (pure reals, finite index): y, z prob. vectors ⇒ Σ y ln(1/z) + Σ(1−y)ln(1/(1−y)) ≥ Σ y ln(1/y) + Σ(1−y)ln(1/(1−z)).
   = tangent inequality of concave Ξ(x) = Σ[−x ln x + (1−x)ln(1−x)] on the simplex (∇Ξ(z)·(y−z) expands exactly, uses Σ(y−z)=0).
   Concavity: paper Lemma `concave` (second derivative + Cauchy–Schwarz, φ(x) = x(1−x)/(1−2x) superadditive). ENNReal form needed with conventions for 0/∞.
(a) Pair limit: πmix = cluster point (compactness of ProbabilityMeasure on [0,∞]², as `exists_rho_limit`) of ½(qU j + qD j) (`LamPair.lean`:
   `q_consistent`, `q_fst`, `q_snd`). πD := 2(1−M(a))πmix, πU := 2M(a)πmix. Need: πU = a·πD (a<∞ a.e.), fst πD = D(λ), snd πD = D(λ'), snd πU = U(λ')
   (test with continuous g(b): ∫2M(a)g(b) dmix_j = ∫g dnuU_{λ'} j → ∫ g dnuULim λ'). NO fixed-point equation for pairs is needed.
(b) Planted family: partner m0=(a0,b0) ~ πU, kept kids k ~ Po(λ) iid πD, extras Po(μ) iid D(λ') (only b). A_tot = Σ a (partner+kept), B_tot = Σ b (all).
   y_i = a_i/A_tot (0 on extras), z_i = b_i/B_tot. All four terms are functions φ(a_i,b_i,A_tot,B_tot) summed over i:
   E Σ y_i ln(1/y_i) = E ln(1/y_0) = Psi λ D D;  E Σ y_i ln(1/z_i) = E ln(1/z_0) = Psi λ' D' D' (b0 ~ U(λ'), rest ~ csum λ' D');
   E Σ(1−y_i)ln(1/(1−y_i)) = λ·Bf λ D D;  E Σ(1−y_i)ln(1/(1−z_i)) = λ'·Bf λ' D' D'  (Bayes: E Σ(1−y_i)f_i = E Σ_{i≠0} f_i; then Mecke + D fixed point `lintegral_nuDLim_fix`).
   Bayes (BY): E Σ_i (a_i/A_tot) φ(m_i,A_tot,B_tot) = E φ(m_0,A_tot,B_tot): from generic Mecke on pairs twice + πU = a·πD + Tonelli swap m0↔m.
   Generic Mecke (E additive monoid, here ℝ≥0∞×ℝ≥0∞): ∑' k poWe λ k ∫ Σ_{i<k} ψ(y_i, Σ y) d iid κ k = ofReal λ ∫∫ ψ(m, s+m) dcsumG dκ.
P6 after that: integrate P3+P4 over λ (see P6 note above), needs measurability of λ ↦ G, A (G monotone ⇒ measurable; A: via limits of measurable finite-depth integrals).
P5 progress: `Tree/Scoring.lean` `quad_nonneg` (x in open simplex, Σv=0 ⇒ 0 ≤ Σ v_i²(1/x_i − 1/(1−x_i))) — check status with `lake env lean`.
 NEXT in Scoring.lean: tangent inequality (reals): z_i∈(0,1), Σz=1, y_i ≥ 0, Σy=1 ⇒ Σ[−y ln y + (1−y)ln(1−y)] ≤ Σ[−y ln z + (1−y)ln(1−z)].
 Proof: x(t) = z + t(y−z), R(t) = Ξ(x(t)) − Ξ(z) + ψ(0)t with ψ(t) = Σ v_i[ln x_i + ln(1−x_i)], ψ' = quad form ≥ 0 ⇒ ψ monotone on [0,1)
 (`monotoneOn_of_deriv_nonneg`), Ξ(x(t))' = −ψ(t) ⇒ Ξ(x(s)) − Ξ(z) ≤ −ψ(0)s (`Convex.image_sub_le_mul_sub_of_deriv_le`), s → 1 (continuity of x ln x).

#### P5 DESIGN v4 (FINAL, 29 Nov late) — FINITE DEPTH, no pair limit. Supersedes v3 (a),(b). `Scoring.lean` DONE: `quad_nonneg`, `scoring_pos`
(reals: z_i>0, Σz=1, y_i≥0, Σy=1 ⇒ Σ(−y ln y + (1−y)ln(1−y)) ≤ Σ(−y ln z + (1−y)ln(1−z))). Direct-checked, imported in aggregate, pushed.
NOTE `Tree/Bayes.lean` already exists (other content) — new files: `Tree/ScoreE.lean`, `Tree/Planted.lean`, `Tree/MonoFin.lean`, `Tree/KfLim.lean`, `Tree/Mono.lean`.
Target at depth j (λ'=λ+μ, U_j=nuU λ j, D_j=nuD λ j, primes at λ'), ENNReal, NO subtraction:
 (MF) Kf U'_j (csum λ' D'_j) + ofReal λ · Kf (Jlaw λ D_{j+1}) D_j ≥ Kf U_j (csum λ D_j) + ofReal λ' · Kf (Jlaw λ' D'_{j+1}) D'_j.
 Then j→∞ (KfLim: Kf_laplace + dominated convergence, bounds Lap α(τ) ≤ c/τ via e^{−x} ≤ 1/x and (1−Lap β)/τ ≤ mean β; weak conv. `wTendsto_nuU/nuD` in Weak.lean,
 ee τ continuous) gives Psi λ' D' D' + λ Bf λ D D ≥ Psi λ D D + λ' Bf λ' D' D', i.e. Fr λ' (nuDLim λ') ≥ Fr λ (nuDLim λ) = G monotone. KfLim also serves P8 (c_r = Kf U_r (csum λ D_r)).
Proof of (MF): κU = qU λ μ j, κD = qD λ μ j on pairs (a,b) (`LamPair`: `q_consistent` (L = fst), `q_fst`, `q_snd`, `q_prob`). Family m : Fin (k+1) → pairs, m 0 = partner ~ κU,
 others iid κD, k ~ Po(λ); extras ONLY via their sum Z ~ csum μ D'_j (merged into one super-symbol with weight 0; NO individual extras).
 (1) ScoreE.lean, `scoreE` (w-form): ι Fintype, w b R : ι → ℝ≥0∞, Σw = 1, ∀i, R i + b i = B, Σ b = B, i0 with b i0 ≠ 0, ∀ i ≠ i0, b i ≠ ∞ ⇒
   Σ w_i elog(R_i/b_i) + Σ (1−w_i) elog(w_i/(1−w_i)) ≥ Σ w_i elog((1−w_i)/w_i) + Σ (1−w_i) elog(b_i/R_i).
   Cases: B=∞ (then b i0=∞; w i0 = 1 ⇒ all 0; else some i≠i0 with w_i>0, R_i=∞ ⇒ LHS=∞); ∃ i, w_i>0, b_i=0 ⇒ LHS=∞ (R_i=B>0);
   else restrict to S={b_i≠0} (terms off S vanish), y=w.toReal, z=(b/B).toReal, `scoring_pos`; helper: ofReal c * elog(ofReal p/ofReal q) = ofReal(c(log(p+q) − log q)) if (q=0→c=0).
 (2) `wt m j := if 0 < ΣL ∧ ΣL < ∞ then L(m j)/ΣL else (if j = 0 then 1 else 0)` (Σ_j wt = 1 always). a–w relations per index (need a_i≠∞ for i≠0):
   (1−w_i) elog(a_i/Ra_i) = (1−w_i) elog(w_i/(1−w_i)),  w_i elog(Ra_i/a_i) = w_i elog((1−w_i)/w_i), Ra_i = Σ_{erase i} a. (cases 0<A<∞ / A=∞ / A=0 checked.)
   ⇒ `scoreP` pointwise (apply scoreE on ι = Option (Fin (k+1)), none = merged extras: w=0, b=Z, R=Σb; some j: R = Σ_{erase j} b + Z; i0 = some 0):
   Σ_j w_j elog((Σ_{erase j}b+Z)/b_j) + Σ_j w_j Σ_{i∈erase j} elog(a_i/Ra_i) ≥ Σ_j w_j elog(Ra_j/a_j) + Σ_j w_j[Σ_{i∈erase j} elog(b_i/(Σ_{erase i}b+Z)) + elog(Z/Σb)]
   under: b_0 ≠ 0, ∀ i≠0: a_i ≠ ∞ ∧ b_i ≠ ∞ (Z arbitrary? Z ≠ ∞ needed for b none ≠ ∞). (Σ_j w_j Σ_{i∈erase j} g_i = Σ_i (1−w_i) g_i.)
 (3) Planted.lean, `bayes_k` (generic E, Consistent κU κD L, G measurable on Fin (k+1) → E):
   ∫⁻z∂κU ∫⁻y∂iid κD k, Σ_j wt (cons z y) j * G (cons z y ∘ Equiv.swap 0 j) = ∫⁻z ∫⁻y, G (cons z y).
   Proof: split κU on {L=∞} (wt = δ_0 since ΣL=∞) and {L≠∞} = κD.withDensity L ⇒ ∫ over iid κD (k+1) of L(m 0)·Σ_j wt·G∘swap (`lintegral_iid_succ`),
   `lintegral_iid_perm` with swap 0 j, a.e. ΣL<∞ (`ae_iid_sum_ne_top`), ΣL=0 ⇒ L(m 0)=0.
   Generic Mecke `mecke_ind`: ∑' k poWe λ k ∫ Σ_{i<k} ψ(y_i, Σ_{l∈erase i} s(y_l)) d iid κ k = ofReal λ ∫⁻m∂κ ∫⁻t∂csum λ (κ.map s), ψ(m,t) (perm + iid_succ + poWe_succ; `sumI_map`).
   Helpers: Σ_{i:Fin k} f(swap 0 j i.succ) = Σ_{i∈univ.erase j} f i; Σ_{l∈univ.erase i.succ} f(cons z y l) = f z + Σ_{l∈univ.erase i} f(y l).
 (4) MonoFin.lean: G1(m,Z)=elog((Σ_{i:Fin k} b_{i.succ}+Z)/b_0), G2=Σ_i elog(a_{i.succ}/Σ_{erase i.succ}a), G3=elog(Σ_i a_{i.succ}/a_0),
   G4=Σ_i elog(b_{i.succ}/(Σ_{erase i.succ}b+Z)) + elog(Z/Σ_all b). X_r = ∫⁻Z∂csum μ D'_j ∑' k poWe λ k ∫⁻z∫⁻y G_r. bayes_k + scoreP (a.e.) ⇒ X1+X2 ≥ X3+X4.
   X1 = Kf U'_j (csum λ' D'_j) (sumI_map, lintegral_csum, lintegral_csum_add, q_snd); X3 = Kf U_j (csum λ D_j) (q_fst);
   X2 = λ∫_{a0~U_j}∫_{ℓ~D_j}∫_{t~csum λ D_j} elog(ℓ/(a0+t)) = λ Kf (Jlaw λ D_{j+1}) D_j (mecke_ind, `lintegral_nuD_succ`, iv_iv);
   X4 ≥ λ'·Kf (Jlaw λ' D'_{j+1}) D'_j: kept part by mecke_ind + csum_add = λ·(..); extras part: (*) ∫ elog(Z/c) dcsum μ κ ≥ μ∫∫ elog(ℓ/(c+Z)) dκ dcsum μ κ
   from existing `mecke` with f(s)=elog(s/c)/s and pointwise convexity elog(ℓ/(c+Z)) ≤ ℓ·elog((Z+ℓ)/c)/(Z+ℓ)  [−ln(1−ℓ/(c+s)) ≤ (ℓ/s)(−ln(1−s/(c+s)))].
   a.s. facts: κU-a.s. b≠0 (snd marg nuU λ' j {0}=0), κD-a.s. a≠∞ (Consistent.fin), b≠∞ (snd marg nuD, `nu_consistent`.fin), Z≠∞.
DONE (v4 step 1, direct-checked): `Scoring.lean` `scoring_nonneg` (z_i ≥ 0, z_i=0 → y_i=0); `Tree/ScoreE.lean`: `mul_elog`, `scoreE` exactly as in (1) with
 conclusion order: Σ w elog((1−w)/w) + Σ (1−w) elog(b/R) ≤ Σ w elog(R/b) + Σ (1−w) elog(w/(1−w)); args (hw) (hR) (hb) (i0) (h0 : b i0 ≠ 0) (hfin : ∀ i, i ≠ i0 → b i ≠ ∞).
NEXT: v4 step (2) `wt`, a–w relations, `scoreP` (Option family) — put in `Tree/Planted.lean` together with (3) `bayes_k`, `mecke_ind`.
DONE (v4 step 2, direct-checked): `Tree/ScoreP.lean` (generic Fintype ι, distinguished i0): `wt a i0 j`, `wt_sum`, `sum_erase_swap`, `wt_rel`,
 `scoreP (i0) (hb0 : b i0 ≠ 0) (hfa : ∀ i, i ≠ i0 → a i ≠ ∞) (hfb : ∀ i, i ≠ i0 → b i ≠ ∞) (hZ : Z ≠ ∞)`:
 Σ_j wt_j elog(Σ_{erase j}a / a_j) + Σ_j wt_j (Σ_{i∈erase j} elog(b_i/(Σ_{erase i}b+Z)) + elog(Z/Σb))
   ≤ Σ_j wt_j elog((Σ_{erase j}b+Z)/b_j) + Σ_j wt_j Σ_{i∈erase j} elog(a_i/Σ_{erase i}a).
NEXT: v4 step (3) `Tree/Planted.lean`: `bayes_k` (weights = `wt (fun i ↦ L (m i)) 0 j`, ι = Fin (k+1)), `mecke_ind`, the two Fin helpers; then (4) MonoFin, KfLim, Mono.
IN PROGRESS: `Tree/Planted.lean` created with `mecke_ind` STATEMENT (sorry) — NOT committed. Imports ScoreP + Mecke (SumForm needed for `sumI_map`, `iid_map`).
 mecke_ind proof sketch: split k=0 (empty sum) / k+1; Σ_i ∫ ψ(y_i, Σ_{erase i}) = (k+1)∫ψ(y_0, Σ_{erase 0}) via `lintegral_iid_perm (Equiv.swap 0 i)`;
 `lintegral_iid_succ`; Σ_{l∈erase 0} s(cons z y l) = Σ_l s(y l); `sumI_map`; `poWe_succ`; `lintegral_csum` + `lintegral_tsum`.
 Must run `lake build LatinAsymptotics.Tree.ScoreP` before direct-checking Planted.lean.
DONE (v4 step 3, direct-checked): `Tree/Planted.lean`: `erase_zero_eq`, `sum_erase_zero_cons f z y`, `sum_erase_perm σ g i`, `mecke_ind h κ hs hψ` (as stated in (3)),
 `measurable_cons'`, `lintegral_planted hc hL hH`, `bayes_k hc hL hG` (weights `wt (fun i ↦ L (cons z y i)) 0 j`, G evaluated at `cons z y ∘ Equiv.swap 0 j`).
NEXT: (4) `Tree/MonoFin.lean`.
(4) REFINED DESIGN (Z INNERMOST to minimise Fubini swaps). P = ℝ≥0∞×ℝ≥0∞, κU=qU λ μ j, κD=qD λ μ j, ζ=csum μ D'_j. For H : (Fin (k+1) → P) × ℝ≥0∞ → ℝ≥0∞:
  II k H := ∫⁻z∂κU ∫⁻y∂iid κD k ∫⁻Z∂ζ H (cons z y, Z).  Lemmas: `II_add` (measurable), `II_outer`: ∫Z∫z∫y H = II k H (2 swaps, generic).
  T1(m,Z)=elog((Σ_{l∈erase 0} b_l+Z)/b_0); T2(m)=Σ_{i∈erase 0} elog(a_i/Σ_{l∈erase i}a_l); T3(m)=elog(Σ_{l∈erase 0}a_l/a_0);
  T4(m,Z)=Σ_{i∈erase 0} elog(b_i/(Σ_{l∈erase i}b_l+Z)) + elog(Z/Σ_l b_l). (erase-form so that T(m∘swap 0 j) is the j-term of `scoreP`, via `sum_erase_perm`.)
  File A `MonoFinA.lean`: ∀ k, II k (T3+T4) ≤ II k (T1+T2)  [fixed Z≠∞: bayes_k both sides + scoreP a.e.; then ∫Z, II_outer].
  File B `MonoFinB.lean` (evaluate ∑' k poWe λ k · II k T_r; cons-forms: Σ_{i∈erase 0} g i = Σ_{i:Fin k} g i.succ; Σ_{l∈erase i.succ} f(cons z y l) = f z + Σ_{l∈erase i} f(y l)):
   T1: sumI_map (F_z(t)=∫Z elog((t+Z)/b z)), lintegral_csum, q_snd, lintegral_csum_add ⇒ ∫b0∂U'∫s∂csum λ' D' elog(s/b0) = (swap) Kf U' (csum λ' D').
   T3: ⇒ ∫a0∂U∫t∂csum λ D elog(t/a0) = (swap) Kf U (csum λ D).
   T2: mecke_ind (s=fst, ψ(m,t)=elog(m.1/(a z+t))) ⇒ λ∫a0∂U∫ℓ∂D∫t elog(ℓ/(a0+t)) = (swap a0,ℓ; lintegral_nuD_succ; iv_iv) λ·Kf (Jlaw λ D_{j+1}) D_j.
   T4a: mecke_ind (s=snd, ψ(m,t)=∫Z elog(m.2/(b z+t+Z))) + csum_add ⇒ λ·K', K' = Kf (Jlaw λ' D'_{j+1}) D'_j = ∫ℓ∂D'∫b0∂U'∫s∂csum λ' D' elog(ℓ/(b0+s)).
   T4b: ∫b0∫t∫Z elog(Z/(b0+t)) ≥ μ∫b0∫t∫ℓ∫Z elog(ℓ/(b0+t+Z)) [(*) below] = μ·K' (swap ℓ past t, csum_add, swap b0,ℓ).
   (*) ∫ elog(Z/c) dcsum μ κ ≥ μ∫ℓ∂κ∫Z elog(ℓ/(c+Z)): `mecke` with f(s)=elog(s/c)/s + pointwise elog(ℓ/(c+Z)) ≤ ℓ·elog((Z+ℓ)/c)/(Z+ℓ).
  Result (MF): Kf U (csum λ D) + λ'·K' ≤ Kf U' (csum λ' D') + λ·Kf (Jlaw λ D_{j+1}) D_j.
DONE (direct-checked): `Tree/MonoFinA.lean`: defs `T1 m Z`, `T2 m`, `T3 m`, `T4 m Z` (m : Fin (k+1) → ℝ≥0∞×ℝ≥0∞), `measurable_T1..4` (joint in p=(m,Z)), `ae_iid_all`,
 `score_int hc hU hD hζ k`: ∫⁻Z∂ζ ∫⁻z∂κU ∫⁻y∂iid κD k, (T3 (cons z y) + T4 (cons z y) Z) ≤ ∫⁻Z ∫⁻z ∫⁻y, (T1 (cons z y) Z + T2 (cons z y))
 (hc : Consistent κU κD Prod.fst, hU : ∀ᵐ z∂κU, z.2 ≠ 0, hD : ∀ᵐ x∂κD, x.2 ≠ ∞, hζ : ∀ᵐ Z∂ζ, Z ≠ ∞; ζ arbitrary measure).
NEXT: `MonoFinB.lean` (II_outer, splitting, evaluation of the four terms; needs: csum a.e. ≠ ∞ when κ{∞}=0; nuU λ j {0} = 0 (induction: j+1 is λ/s, s ≠ ∞ a.s.)).
IN PROGRESS `Tree/MonoFinB.lean` (uncommitted): DONE+checked generic lemmas `tsum_planted_sum κU κD lam hs hF`, `tsum_planted_ind κU κD h hs hψ`, `lintegral_Z_in κU κD ζ hH`;
 being debugged: `lintegral2_add`, `sum_erase_zero_succ`, `sum_erase_succ_cons`, `T1_cons..T4_cons`, `score_sum` (generic κU κD ζ):
 S3 + (λ·S4a + S4b) ≤ S1 + λ·S2 with S1=∫z∂κU∫t∂csum λ (κD.map snd)∫Z∂ζ elog((t+Z)/z.2), S2=∫z∫m∂κD∫t∂csum λ (κD.map fst) elog(m.1/(z.1+t)),
 S3=∫z∫t∂csum λ (κD.map fst) elog(t/z.1), S4a=∫z∫m∫t∂csum λ (κD.map snd)∫Z elog(m.2/(z.2+t+Z)), S4b=∫z∫t∫Z elog(Z/(z.2+t)).
 Then `MonoFinC.lean`: specialise to qU/qD/ζ=csum μ D' → (MF).
DONE (direct-checked, pushed): `Tree/MonoFinB.lean` complete: `lintegral2_add`, `sum_erase_zero_succ`, `sum_erase_succ_cons`, `T1_cons..T4_cons`,
 `score_sum hc hU hD hζ (h : 0 ≤ lam)` [ζ prob]: S3 + (ofReal λ * S4a + S4b) ≤ S1 + ofReal λ * S2 (S's exactly as listed above; `measurable_elog` is now `@[fun_prop]`).
NEXT `Tree/MonoFinC.lean`: κU=qU λ μ j, κD=qD λ μ j, ζ=csum μ (nuD (λ+μ) j). Needs: (i) `ae_csum_ne_top` (κ{∞}=0 ⇒ csum a.e. ≠ ∞; via lintegral_csum of indicator + ae_iid_sum_ne_top),
 (ii) nuU λ j a.e. ≠ 0 (induction; j+1 = λ/s), nuD a.e. ≠ ∞ (`nu_consistent`.fin), (iii) lintegral_map to marginals (q_fst/q_snd), lintegral_csum_add, swaps,
 (iv) (*) from `mecke`. Output (MF). Then KfLim.lean (j→∞), Mono.lean.
MonoFinC DESIGN (generic first: κU κD prob on pairs, Ua=κU.map fst, Ub=κU.map snd, Da=κD.map fst, Db=κD.map snd, ζ=csum μ Db, λ,μ ≥ 0, λ'=λ+μ):
 `score_marg`: P + ofReal λ' * Q' ≤ P' + ofReal λ * Q, where
  P=∫a∂Ua∫t∂csum λ Da elog(t/a), Q=∫a∂Ua∫ℓ∂Da∫t∂csum λ Da elog(ℓ/(a+t)), P'=∫b∂Ub∫s∂csum λ' Db elog(s/b), Q'=∫b∂Ub∫ℓ∂Db∫s∂csum λ' Db elog(ℓ/(b+s)).
  From `score_sum`: lintegral_map (z ↦ z.1 / z.2, m ↦ m.1/m.2) on each S; S1: `lintegral_csum_add` (inner ∫t∂csum λ∫Z∂csum μ f(t+Z)) ⇒ P';
  S4a: add_assoc + csum_add ⇒ Q'; S4b ≥ ofReal μ * Q' by (*) with c=b+t then swap ℓ past t (lintegral_lintegral_swap) + csum_add; ofReal λ + ofReal μ = ofReal λ'.
 (*) `mecke_log` (κ prob, hκ : κ {∞} = 0 [so ℓ≠∞ a.e., Z≠∞ a.e. — BOTH NEEDED, false otherwise], c arbitrary):
   ofReal μ * ∫ℓ∂κ∫Z∂csum μ κ elog(ℓ/(c+Z)) ≤ ∫Z∂csum μ κ elog(Z/c).
   Proof: `mecke` f(s)=elog(s/c)/s; s*(e/s) ≤ e (`ENNReal.mul_div_le`); pointwise (ℓ,Z finite) elog(ℓ/(c+Z)) ≤ ℓ*(elog((Z+ℓ)/c)/(Z+ℓ)):
   ℓ=0 trivial; c=0 ⇒ RHS=∞; c=∞ ⇒ LHS=0; else reals: with s=Z+ℓ, u=ℓ/s, w=s/(c+s): −log(1−uw) ≤ −u log(1−w) by concavity of log
   (`Real.strictConcaveOn_log_Ioi.concaveOn`: log(u(1−w)+(1−u)·1) ≥ u log(1−w)).
 Then specialise (q_fst, q_snd, q_consistent, a.e. facts) and convert to Kf: P = Kf U_j (csum λ D_j) (one swap), Q = Kf (Jlaw λ D_{j+1}) D_j (swap a,ℓ; lintegral_nuD_succ; iv_iv), same with primes.
DONE (direct-checked, pushed): `Tree/MonoFinC.lean` (`log_pt`, `mecke_pt`, `ae_csum_ne_top`, `mecke_log`, `score_marg`), `Tree/MonoFinD.lean` (`pair_map1/2`, `Q_nu`,
 `score_nu h hm j : Kf (nuU λ j) (csum λ (nuD λ j)) + ofReal λ' * Kf (Jlaw λ' (nuD λ' (j+1))) (nuD λ' j) ≤ Kf (nuU λ' j) (csum λ' (nuD λ' j)) + ofReal λ * Kf (Jlaw λ (nuD λ (j+1))) (nuD λ j)`, λ'=λ+μ).
NEXT `Tree/KfLim.lean`: `ee_eq_exp` (ee τ y = EReal.exp (-(↑(ofReal τ * y)))), continuity of (ee τ ·).toReal, `lap_tendsto` (WTendsto ⇒ lap converges),
 `one_sub_lap_le` (1 − lap β τ ≤ τ Mb), `lap_le_inv` (lap α τ ≤ Ma/τ), `kf_tendsto` (dominated by (Ma+Mb)/(1+τ²), `integrable_inv_one_add_sq`), `nuD_good`.
 Then `Tree/Mono.lean`: at depth j+1, Kf (nuU λ (j+1)) (csum λ (nuD λ (j+1))) = Psi λ (nuD λ (j+1)) (nuD λ j) [Ulaw_eq, nuU_succ], Kf (Jlaw ..) = Bf λ (nuD λ (j+1)) (nuD λ (j+2)) [rfl];
 toReal (Psi_le, Bf_le), limits via Psi_real/Bf_real + kf_tendsto ⇒ `Fr_mono : Fr λ (nuDLim λ) ≤ Fr (λ+μ) (nuDLim (λ+μ))`.
DONE (direct-checked, pushed): `Tree/KfLim.lean` (`lap_tendsto`, `one_sub_lap_le`, `lap_le_inv`, `kf_tendsto`), `Tree/Mono.lean` (`nuD_good`, `continuous_iv`, `psi_tendsto`, `bf_tendsto`,
 **`Fr_mono h hm : Fr lam (nuDLim lam) ≤ Fr (lam + mu) (nuDLim (lam + mu))`**). P5 (monotonicity of G = c_* − λA) is COMPLETE.
NEXT: P6 Bethe inequality (integrate over λ using `rem_bound`, `deriv_lower`, `sW_mono`, `Fr_mono`), P7 large Λ, P8 c_r → c_* and assembly of `PoissonLimit`.
P6 DESIGN v2 (G λ := Fr λ (nuDLim λ), A := Astar, W := sW ∈ [0,1] monotone, ε_h(λ) := dW λ h, c_h(λ) := 2e^{−h}λ/(λ+h) − 1, K̄ := sup remK on [θ, Λ+1]):
 (a) pointwise, from rem_bound + deriv_lower + Fr_mono: for ε0>0,  h·A(λ)·c_h(λ)·1[ε_h(λ) ≤ ε0] ≤ G(λ+h) − G(λ) + K̄·√ε0·ε_h(λ).
     (on {ε_h ≤ ε0}: ε√ε ≤ √ε0·ε; off it use G(λ+h) − G(λ) ≥ 0 and RHS ≥ 0.)
 (b) ∫_θ^Λ ε_h ≤ h (shift; W ∈ [0,1]); Markov: vol{λ∈[θ,Λ] : ε_h > ε0} ≤ h/ε0; there λA(λ) ≤ 1 (Bf_le).
 (c) shift: ∫_θ^Λ λ(G(λ+h) − G(λ)) dλ = ∫_Λ^{Λ+h} uG − ∫_θ^{θ+h} uG − h∫_{θ+h}^{Λ+h} G; |G| ≤ max(λ,1) (Psi_le, Bf_le), G monotone.
 (d) ⇒ ∫_θ^Λ λA ≤ (Λ+h)·G(Λ+h)⁺-type boundary − θG(θ) − ∫_{θ+h}^{Λ+h} G + ΛK̄√ε0 + h/ε0 + (Λ−θ)·sup(1−c_h); ε0→0 after h→0:
     **BI: ∫_θ^Λ c_* ≤ Λ'·G(Λ') + θ + δ for Λ' slightly > Λ** (c_* = Psi.toReal = G + λA; −θG(θ) ≤ θ since G ≥ −1). Enough for PoissonLimit (large-Λ bound applied at Λ').
 Measurability in λ: G monotone ⇒ measurable; W monotone ⇒ measurable; A = lim_j (Bf λ (nuD λ (j+1)) (nuD λ (j+2))).toReal (`bf_tendsto`), c_* = lim_j Psi.toReal (`psi_tendsto`);
     finite-depth measurability from `Tree/MeasLam.lean` (`measurable_nu`) — CHECK its form first.
DONE (direct-checked): `Tree/BethePt.lean`: `Gs lam := Fr lam (nuDLim lam)`, `Gs_mono`, `remK_nonneg`,
 `bethe_pt hlam hh hε0 (hK : remK (lam+h) ≤ K) : (if dW lam h ≤ ε0 then h * Astar lam * (2 * exp (-h) * (lam/(lam+h)) - 1) else 0) ≤ Gs (lam+h) - Gs lam + K * √ε0 * dW lam h` = step (a) of P6 DESIGN v2.
NEXT: steps (b),(c),(d) in `Tree/BetheInt.lean` (measurability of Gs, sW via Monotone; Astar via bf_tendsto + measurable_lintegral_nuD), then P7, P8.
DONE (direct-checked): `Tree/BetheInt.lean`: `cs lam := (Psi lam (nuDLim lam) (nuDLim lam)).toReal`, `cs_eq : cs = Gs + lam * Astar`, `lam_Astar_le`, `Gs_ge : -1 ≤ Gs`, `Gs_monoOn`, `sW_monoOn`, `Phi`,
 **`bethe_int hθ hθΛ hh hh1 hε0 (hK : ∀ L ∈ Icc θ (Λ+1), remK L ≤ K) (hf : IntervalIntegrable f volume θ Λ) (hfc : ∀ lam ∈ Icc θ Λ, f lam ≤ cs lam) :
   ∫ θ..Λ f ≤ (Λ+h) * Gs (Λ+h) + θ + 2h + Λ K √ε0 + h/ε0 + 2h(1+1/θ)(Λ−θ)`**. No measurability of cs/Astar needed (f is any integrable minorant, e.g. limsup of finite-depth costs).
 P6 COMPLETE. NEXT: P7 (large Λ: L·Gs L ≤ L ln L − L + 1/2 + O(1/L) for L ≥ L0), P8 (f := limsup_r cB ≤ cs, reverse Fatou), P9 assembly.
P7 NEW ROUTE (30 Nov; replaces paper Lemma `moments` + Prop `largeL`; no moments of the fixed point, no induction, no Chernoff):
 (A) scoring inequality with a depth-1 predictor: children pair law (a,b) = (LR of depth j+1, LR of depth 1), Consistent wrt fst; `score_marg` with mu = 0 gives
     Psi λ (nuD (j+1)) (nuD j) + λ·Bf λ (nuD 1) (nuD 2) ≤ Psi λ (nuD 1) (nuD 0) + λ·Bf λ (nuD (j+1)) (nuD (j+2));  j→∞ (psi_tendsto, bf_tendsto):
     **Gs λ ≤ G0 λ := (Psi λ (nuD λ 1) (nuD λ 0)).toReal − λ (Bf λ (nuD λ 1) (nuD λ 2)).toReal.**  (nuD λ 0 = δ_1; nuU λ 1 = law of λ/N', nuD λ 1 = law of λ/(1+N).)
     Pair law: one parentUZ/parentDZ step (gL lam 0, ζ = dirac 0) from (nuU j).map (·,1), (nuD j).map (·,1); or reuse the height-pair law if it is Consistent wrt the deeper coordinate.
 (B) Laplace: lap (Jlaw λ (nuD 2)) = lap (nuU 1) · lap (csum λ (nuD 1)) ⇒ G0 = ∫_{τ>0} Û1(τ) φ(λ(1 − L1(τ))) dτ/τ, φ(x) = 1 − e^{−x}(1+x) (increasing), Û1 = lap (nuU 1), L1 = lap (nuD 1).
 (C) 1 − L1(τ) ≤ 1 − e^{−τ} (Jensen, E λ/(1+N) ≤ 1). With s = 1 − e^{−τ}: s ≥ τe^{−τ}, τ − s ≥ (τ²/2)e^{−τ}, and x e^{−x} unimodal ⇒ φ(λτ) − φ(λs) ≥ λ²(τ³/2)e^{−(λ+2)τ}.
     For u ∈ (0,∞]: ∫ e^{−uτ} φ(λ s(τ)) dτ/τ ≤ ln(1+λ/u) − λ/(u+λ) − λ²/(λ+2+u)³   (Frullani + Gamma integrals).
     Integrate u = λ/N', N' ~ Po(λ): E ln(1+N') ≤ ln(1+λ) − λ/(2(1+λ)²) + λ/(3(1+λ)³)  [ln(1+t) ≤ t − t²/2 + t³/3, Poisson central moments λ, λ];
     E[N'/(1+N')] ≥ 1 − 1/λ;  λ²/(λ+2+λ/n)³ ≥ (1/λ)(1 − 6/λ − 6/(n+1)) ⇒ E ≥ (1/λ)(1 − 12/λ).
     ⇒ **G0 λ ≤ ln λ − 1 + 1/(2λ) + C/λ²**, so λ·Gs λ ≤ λ ln λ − λ + 1/2 + C/λ. (Checked by hand to second order: ln λ + 1/λ − 1/(2λ) − 1 + 1/λ − 1/λ.)
DONE (direct-checked): `Tree/MonoDepth.lean` = P7(A): `Consistent.swap`, `score_depth` (uses existing `piU/piD` height pair, swapped), `Gd lam j := (Psi lam (nuD (j+1)) (nuD j)).toReal − lam (Bf lam (nuD (j+1)) (nuD (j+2))).toReal`,
 `Gd_anti`, `Gd_tendsto`, **`Gs_le_Gd h j : Gs lam ≤ Gd lam j`**. NEXT P7(B),(C): bound `Gd lam 0` (file `Tree/LargeL.lean`): Laplace form via Psi_real/Bf_real, then the explicit estimates.
P7(B),(C) DETAILED DESIGN (hand-checked; write as `Tree/LargeL1.lean` (analysis in τ), `Tree/LargeL2.lean` (Poisson sums), `Tree/LargeL.lean` (assembly)):
 φ(x) := 1 − e^{−x}(1+x). Û := lap (nuU λ 1), L := lap (nuD λ 1), S := lap (csum λ (nuD λ 1)) = exp(−λ(1−L)) (`lap_csum`).
 B1. lap (Jlaw λ (nuD λ 2)) τ = Û τ · S τ  (copy proof of `Lap_Jlaw_nuDLim`: `Lap_Jlaw`, `lintegral_nuD_succ`, iv_iv, ee τ (x+s) = ee τ x · ee τ s).
 B2. `Psi_real h (g 1) (g 0)`, `Bf_real h (g 1) (g 2)` (g = nuD_good; Ulaw λ (nuD λ 0) = nuU λ 1 by Ulaw_eq/nuU_succ) ⇒ Gd λ 0 = ∫_{Ioi 0} Û·φ(λ(1−L))/τ  (integral_sub, both integrable).
 B3. L τ ≥ e^{−τ}: pointwise ee τ y + e^{−τ}τ·y ≥ e^{−τ}(1+τ) (tangent of exp at y = 1; y = ∞ ok), integrate, mean ≤ 1 (as in `one_sub_lap_le`). φ monotone on [0,∞) ⇒ φ(λ(1−L)) ≤ φ(λ(1−e^{−τ})).
 C1. φ(b) − φ(a) ≥ a(b−a)e^{−b} for 0 ≤ a ≤ b  [e^{−a}(1+a) = e^{−b}e^{d}(1+a) ≥ e^{−b}(1+d)(1+a) ≥ e^{−b}(1+b+ad), d = b−a].
     s := 1 − e^{−τ}: s ≥ τe^{−τ} (e^τ ≥ 1+τ); τ − s ≥ (τ²/2)e^{−τ} (g(τ) = (τ−1)e^τ + 1 − τ²/2 has g' = τ(e^τ − 1) ≥ 0, g(0) = 0; use monotoneOn_of_deriv_nonneg).
     ⇒ φ(λ(1−e^{−τ})) ≤ φ(λτ) − λ²(τ³/2)e^{−(λ+2)τ}  for τ ≥ 0.
 C2. pass to lintegral (`ofReal_integral_eq_lintegral_ofReal`), Û τ = ∫ ee τ u ∂nuU 1, Tonelli: ofReal (Gd λ 0) ≤ ∫⁻ u ∂nuU λ 1, I(u), I(u) := ∫⁻ τ in Ioi 0, ee τ u · ofReal(φ(λ(1−e^{−τ}))/τ).
     For 0 < u < ∞ (real): I(u) + ofReal(λ/(u+λ)) + ofReal(λ²/(λ+2+u)³) ≤ ofReal(ln(1+λ/u))
       [pointwise: e^{−uτ}φ(λτ)/τ = e^{−uτ}(1−e^{−λτ})/τ − λe^{−(u+λ)τ}; `frullani` (Tree/Frullani.lean, lintegral form), ∫_0^∞ e^{−aτ} = 1/a, ∫_0^∞ τ²e^{−aτ} = 2/a³ (`Real.integral_rpow_mul_exp_neg_mul_Ioi` / Gamma)]. I(∞) = 0.
 C3. `lintegral_nuU_succ` with nuD λ 0 = δ_1: ∫⁻ f ∂nuU λ 1 = ∑' k, poWe λ k · f(λ/k). So Gd λ 0 ≤ Σ_{k≥1} poW λ k · Bk, Bk := ln(1+k) − k/(1+k) − λ²/(λ+2+λ/k)³.
     Bk ≤ R(k) := ln(1+λ) + t − t²/2 + t³/3 − 1 + (1+6/λ)/(k+1) − (1/λ)(1 − 6/λ), t = (k−λ)/(1+λ) > −1; also 0 ≤ R(0).
       [ln(1+x) ≤ x − x²/2 + x³/3 for x > −1; (1+2/λ+1/k)^{−3} ≥ 1 − 6/λ − 3/k ≥ 1 − 6/λ − 6/(k+1)]
     Poisson: E t = 0, E t² = λ/(1+λ)², E t³ = λ/(1+λ)³, E 1/(N+1) ≤ 1/λ (shift poW (k+1) = poW k·λ/(k+1)).
     ⇒ **Gd λ 0 ≤ ln λ − 1 + 1/(2λ) + 14/λ²** (λ ≥ 1), hence with `Gs_le_Gd`: λ·Gs λ ≤ λ ln λ − λ + 1/2 + 14/λ.
P8/P9 after that: f := limsup_r cB ≤ cs (reverse Fatou; `kf_tendsto`/`psi_tendsto` identify the limit), choose Λ, h, ε0 in `bethe_int`, K := bound of remK on [θ, Λ+1], assemble `PoissonLimit`.

P7 DONE (`Tree/LargeL1.lean`, `LargeL2.lean`, `LargeL.lean`): `Gs_large : 1 ≤ lam → Gs lam ≤ log lam − 1 + 1/(2 lam) + 14/lam²`.

P8/P9 DESIGN (29 Nov, after P7):
 * costP r m ε λ ≤ −log(1−ε) + cB λ r B ≤ −log(1−ε) + P_r(λ), where for r = j+1:
   P_{j+1}(λ) := (Psi λ (nuD λ (j+1)) (nuD λ j)).toReal = (Kf (nuU λ (j+1)) (csum λ (nuD λ (j+1)))).toReal
   [min B · ≤ ·; psi x t = log(1 + t/x) = (elog (t/x)).toReal; `lintegral_nuU_succ` turns the u ~ nuU (j+2) integral of f(λ/u) into the csum λ (nuD (j+1)) integral; Ulaw λ (nuD j) = nuU (j+1)].
   `psi_tendsto`: P_{j+1}(λ) → cs λ.  P ≤ log(1+λ)-type bound (`Psi_le`) gives domination on [θ, Λ].
 * measurability in λ: `measurable_lintegral_nuU/nuD`, `measurable_lintegral_param` (Tree/MeasLam.lean) ⇒ λ ↦ ofReal-version of P_j measurable (write P via lintegral over nuU (j+1), nuU (j+2)).
 * reverse Fatou (`limsup_lintegral_le`) or dominated convergence (`tendsto_integral_of_dominated_convergence` on Ioc θ Λ — simplest since P_j → cs pointwise and cs is then measurable as a limit): ∫_θ^Λ P_j → ∫_θ^Λ cs. So pick j with ∫ P_j ≤ ∫ cs + δ/16.
 * `bethe_int` with f = cs (needs IntervalIntegrable cs: measurable limit, bounded), K := sup of remK on [θ, Λ+1] (remK monotone/continuous: just bound explicitly), `Gs_large` at Λ+h, then choose θ, Λ, h, ε0, ε, m. Also need IntervalIntegrable (costP r m ε) — check how costP depends on λ (msgLawP recursion; `msgLawP_rep` gives integrals against nuU/nuD ⇒ measurable; bounded by log(m/ε)).
 * OPEN SUBTASK for P9: `IntervalIntegrable (costP r m ε) volume θ Λ`. costP is defined by Law functionals (`(msgLawP lam r).sp fun x ↦ (msgLawP lam r).sn.poList lam (rootCost m ε x)`, Tree/Poisson.lean:56); bounded by log(m/ε) (`rootCost_abs_le`), so only measurability in λ is needed: rewrite via `msgLawP_rep` as ∫ against nuU/nuD of a Poisson series of iid integrals, then `measurable_lintegral_nuU`, `measurable_lintegral_iid`, `measurable_poWe` (Tree/MeasLam.lean). Check how `costP_le` (Tree/Cost.lean:148) already rewrites costP as integrals — reuse that representation.
P8 part 1 DONE (`Tree/DepthLim.lean`): `Psi_depth` (Psi λ (nuD (j+1)) (nuD j) = ∫⁻ u ∂nuU (j+2), ∫⁻ x ∂nuU (j+1), elog (iv λ u / x)), `cB_le : 0 ≤ B → cB λ (j+1) B ≤ (Psi λ (nuD λ (j+1)) (nuD λ j)).toReal`.
 NEXT: (a) measurability in λ of λ ↦ Psi |λ| (nuD |λ| (j+1)) (nuD |λ| j) from `Psi_depth` + `measurable_lintegral_nuU` twice (inner needs `measurable_lintegral_param` with parameter (a,u)); (b) dominated convergence on Ioc θ Λ with `psi_tendsto` (bound: `Psi_le` ≤ λ ≤ Λ) ⇒ ∫ P_j → ∫ cs, cs interval integrable; (c) measurability of costP in λ; (d) assembly with `bethe_int`, `Gs_large`, `costP_le`, `cB_le`.
P8 (a),(b) DONE (`Tree/DepthMeas.lean`): `Pd j lam := (Psi lam (nuD lam (j+1)) (nuD lam j)).toReal`, `measurableOn_Pd`, `Pd_le`, `Pd_tendsto`, `Pd_integral : 0 < θ → θ ≤ Λ → IntervalIntegrable cs θ Λ ∧ (∀ j, IntervalIntegrable (Pd j) θ Λ) ∧ ∫ Pd j → ∫ cs`.
 REMAINING: (c) `IntervalIntegrable (costP r m ε) volume θ Λ` (measurability of costP in λ; see OPEN SUBTASK above); (d) assembly `PoissonLimit` in a new file `Tree/PoFinal.lean`:
   costP (j+1) m ε λ ≤ −log(1−ε) + cB λ (j+1) (log(m/ε)) ≤ −log(1−ε) + Pd j λ  (`costP_le`, `cB_le`; need 0 ≤ log(m/ε), i.e. m ≥ 1, ε ≤ 1);
   ∫ Pd j ≤ ∫ cs + η (`Pd_integral`);  ∫ cs ≤ (Λ+h) Gs(Λ+h) + θ + 2h + Λ K √ε0 + h/ε0 + 2h(1+1/θ)(Λ−θ) (`bethe_int` with f = cs);
   (Λ+h) Gs(Λ+h) ≤ (Λ+h) log(Λ+h) − (Λ+h) + 1/2 + 14/(Λ+h) (`Gs_large`); K := any bound of remK on [θ, Λ+1] (remK is explicit: Tree/RemBound.lean:16);
   choose θ small (θ ≤ δ/…, and log 2·θ²/(1−θ) ≤ δ), Λ ≥ max(4, 16/δ, …) so 14/Λ small, then ε0, h small, then j, then ε, m.
   Then full `lake build`, `#print axioms`, update pull-request description.
P8 (c) DONE (`Tree/MeasCost.lean`): `costP_intervalIntegrable r m hε0 hε1 hθ hθΛ`, `costP_abs_le`, `measurable_costP` (abstract measurable families of Law functionals `MF`, no measures). Only (d) assembly `Tree/PoFinal.lean` remains.

## STATUS 29 Nov: COMPLETE (conditional on KSS only)
`Tree/PoFinal.lean`: `poissonLimit : PoissonLimit`, `mainStatement_of_intercalateBound : IntercalateBound → MainStatement`.
Full `lake build` passes (9136 jobs); `#print axioms mainStatement_of_intercalateBound` = [propext, Classical.choice, Quot.sound]; no `sorry`.
Remaining (optional): update README/PR description; port the simplified Section 11 argument (Laplace form, depth-one bound) back into the paper.

## PAPER REWRITE (requested 29 Nov 00:15: "rewrite the paper to better match the Lean proof")
Lean is DONE and pushed (pull-request description + READMEs updated). Now: rewrite `writeup/latin_squares.tex` Section 11
(`\section{The coefficient $\frac32$}\label{sec:programme}`, lines ~1209–1796, subsections: planted matching on the tree,
reduction to one identity, limit Λ→∞, stationarity, martingale in λ, jumps, coefficient, summary) to follow the Lean route:
 1. laws ν_U^j, ν_D^j of the likelihood ratio on [0,∞] by the recursion (nuU_succ, nuD_succ); ν_U = ℓ·ν_D (nu_consistent); cost bound costP ≤ −ln(1−ε)+c_r^B (Cost.lean), c_r^B ≤ P_j := Ψ(λ; ν_D^{j+1}, ν_D^j) (DepthLim.lean).
 2. weak limits ν_U^λ, ν_D^λ, fixed point (nuULim_fixed/nuDLim_fixed); P_j → c_*(λ) (psi_tendsto), dominated convergence in λ (DepthMeas.lean).
 3. Bethe functional F(λ,ν) = Ψ − λ B (Fr; Kf, Psi, Bf in Bethe.lean/BetheF.lean), Laplace/Frullani forms; G(λ) = F(λ,ν_λ) = c_* − λA (cs_eq).
 4. convex-order control W(λ) (sW, co_bound, ConvBound.lean); remainder F(λ',ν_λ) − F(λ',ν_λ') ≤ K ε^{3/2} (rem_bound); derivative lower bound (deriv_lower); monotonicity G(λ) ≤ G(λ') (Fr_mono via scoring inequality scoreP/score_nu, mecke_log, kf_tendsto).
 5. pointwise Bethe increment (bethe_pt), integrated (bethe_int): ∫_θ^Λ c_* ≤ (Λ+h)G(Λ+h)+θ+2h+ΛK√ε0+h/ε0+2h(1+1/θ)(Λ−θ).
 6. large rate: G ≤ G_j (Gs_le_Gd, Gd_anti), depth-one computation phiB/gB/Bq, Poisson moments ⇒ G(λ) ≤ ln λ −1 +1/(2λ)+14/λ² (Gs_large).
 7. assembly (PoFinal.lean: cs_integral, poissonLimit); measurability (MeasCost.lean) is a remark.
Keep the theorem statement and labels used elsewhere (check \ref's to labels inside Section 11 from other sections before deleting). Add a remark that the section is formalized in Lean (file names). Recompile PDF (pdflatex twice), commit tex+pdf, push to the same branch. Do NOT stage writeup/figures/.
Method: read each Lean file's main statements (grep theorem) to transcribe exact formulas; do not rely on memory.

## KSS BLOCK (requested 29 Nov 08:49: "formalise KSS to make the proof fully independent")
Source read: Kwan–Sah–Sawhney, Large deviations in random Latin squares (from the first author's web page).
Their upper tail (Thm 1.2(b), the only source of E I = O(n²)) uses: Thm 3.3 (completion counts of k-row rectangles agree up to e^{O(n log² n)};
Bregman + Egorychev–Falikman), Thm 3.4 (subset probabilities in random Latin rectangles = Godsil–McKay 1990 Thm 4.7, long switching paper),
Lemma 6.1 (Rödl–Ruciński deletion), Lemma 6.3 (stars/matchings decomposition), Lemmas 6.4–6.7 (switching), union bound over (n choose k)³.
The loss e^{O(n log² n)} of Thm 3.3 is why even E I = O(n²) needs the whole large-deviation argument.
CHEAPER ROUTE (my derivation, NOT verified in Lean): Lemma 6.4 alone (switching: #intercalates between row 1 and rows 2..k in a uniform k×n
rectangle, k ≤ n/10, has tail (k/t)^{Ω(t)}, t ≥ 20k) + Thm 3.3 ⇒ for a random Latin square P(N ≥ t) ≤ e^{c n log² n}(k/t)^{c' t}; with k = n/10,
t = A n log² n / log log n this is tiny ⇒ E I = O(n² log² n). Needs in Lean: Bregman upper bound for d-regular 0-1 matrices (check whether the
entropy framework Upper/OrderGibbs + BGraph.nbrGuess already gives it), Gurvits lower bound (have), Lemma 6.4.
Then the 3/2 proof must accept C = C(n) polylog instead of a constant. Where C enters (all lemmas already take a fixed-n hypothesis
`hI : ∑ I ≤ C n² L` with C a parameter): (a) early rows: use the Uncond.lean accounting (`integral_errT_sub_le`: C-part ≤ 90 C/d per row ⇒
O(C ln n) total) instead of `η n (9+3C) ln n` in Upper/Final.lean/Main.lean; (b) transfer: `sum_coll_le` (Transfer/CollideCount.lean:162,267)
has M depending on C; pattern count `sum_copies_le` has the I-term separate (4 t d^t/n² ∑ I) ⇒ C-part of the collision weight is O(C/n) relative,
so M = M0 + M1·C(n)/… must be made explicit and propagated through Transfer/TransferThm.lean, Transfer/Reduce.lean (quantifier order ∃ M ∀ n).
User to choose between full KSS (O(n²), very large) and the cheaper route (no hypothesis at all, new argument).

### KSS-lite: DETAILED DESIGN (user chose the cheaper route, 29 Nov). Hand-checked; follow this. New dir `LatinAsymptotics/Inter/`.
Goal: `intercalateBoundLog : ∃ C, ∀ n, ∑ X : Rect n n, I(X) ≤ C n² (1 + ln n)² L_n`, then main theorem with NO hypothesis.
(A) `Inter/Bregman.lean`: per rectangle M : Rect k n, d = n − k ≥ 1: `(Nat.card (Ext M.1) : ℝ) ≤ exp (n * log d! / d)`.
    Proof (Radhakrishnan): `exists_order_rule` (Upper/OrderGibbs.lean) with C = S = Fin n, T = extensions σ (as functions), guess
    ρ u R σ w = 1/#{w' : Adj u w' ∧ ∀ c ∈ R, σ c ≠ w'} if w is such, else 0 (Adj = leftover M). For an extension σ (bijective, σ c ∼ c):
    #avail(u,R) = 1 + |I_u \ R|, I_u = {c ≠ u : Adj u (σ c)}, |I_u| = d − 1. The R-sum is `Eb` (Upper/Bernoulli.lean; weights
    (1−s)^{|R|} s^{rest}; `Eb_compl`), `Eb_card` ⇒ binE s (d−1) (j ↦ ln(1+j)), `integral_binE` (Upper/DenseInt.lean:14) ⇒ (Σ_{j<d} ln(1+j))/d = ln d!/d.
    So −ln Q σ = n ln d!/d for every σ ∈ T and Σ Q ≤ 1 ⇒ |T| ≤ exp(n ln d!/d).
(B) `Inter/Complete.lean`: for p : Rect k n → Prop and n = k + j: restr (X : Rect (k+j) n) : Rect k n (rows castAdd); by induction on j with
    `rectSuccEquiv` (RowExtension.lean:75; its first component is X ∘ castSucc):
    #{Y : Rect (k+j) n | p (restr Y)} ≤ #{Q | p Q} · Π_{i<j} U(n−k−i),   |Rect (k+j) n| ≥ |Rect k n| · Π_{i<j} rowBound n (n−k−i)
    (U d = exp(n ln d!/d); lower bound per rectangle = `key` inside `L_succ_ge`, LowerBound.lean:23). Ratio:
    ln U(d) − ln rowBound n d ≤ n(ln n + 1)/(2d) + 1/2 (`log_factorial_le` DenseInt.lean:72, `log_rowBound_ge` LowerBound.lean:107) ⇒ Π ≤ exp(n (1+ln n)²).
    ⇒ `#{X : Rect n n | p (restr X)} · |Rect k n| ≤ exp(n(1+ln n)²) · #{Q | p Q} · L_n`.
(C) `Inter/PermSwap.lean` (pure permutations; τ : Perm α, x ≠ y, τ' = τ * swap x y, P σ = {c | σ (σ c) = c}):
    L1: P τ' ⊆ P τ ∪ {x, y, τ⁻¹ x, τ⁻¹ y} (so |P τ'| ≤ |P τ| + 4).
    L2: τ, τ' fixed-point-free, τ(τ y) ≠ x, τ(τ x) ≠ y ⇒ P τ' ⊆ P τ.
    L3: τ fixed-point-free, x ∈ P τ, y ≠ τ x ⇒ x ∉ P τ'.
    `Inter/Switch.lean`: rectangles with k+1 rows, n ≥ 4(k+1). ρ_i = row i as Perm (Fin n), τ_i = ρ_0⁻¹ ∘ ρ_i (fixed-point-free by column-Latin),
    T(Q) = Σ_{i ≠ 0} |P τ_i|. Switch S = (i, x, y), i ≠ 0, x ≠ y: swap entries (i,x),(i,y) (τ_i ↦ τ_i * swap x y); valid iff result Latin; involution
    on valid pairs (Q,S) ⇒ Σ_{(Q,S) valid} (2^{T(Q)} − 2^{T(SQ)}) = 0.
    Cr(Q) = {S : τ_i² y = x ∨ τ_i² x = y}, |Cr| ≤ 2kn.  D(Q) = {S valid : x ∈ P τ_i, y ≠ τ_i x}, |D| ≥ T(Q)(n − 2(k+1))
    (for fixed (i,x) at most k columns y have Q i y in column x of another row, at most k have Q i x in column y of another row; minus y = x, τx).
    Per Q: Σ_{S valid}(2^T − 2^{T(SQ)}) ≥ 2^T [½(|D| − |Cr|) − 15|Cr|] ≥ 2^T (½ T (n−2k−2) − 31·(k+1)n).
    ⇒ Σ_Q 2^{T(Q)} (T(Q) n/4 − 31 (k+1) n) ≤ 0 ⇒ `#{Q : T(Q) ≥ t} · 2^t ≤ 31 · 2^{128(k+1)} · |Rect (k+1) n|`.
(D) `Inter/Bound.lean`: Tpair a b X = #{c | ∃ c', X a c' = X b c ∧ X b c' = X a c}; 2 I(X) = Σ_{a<b} Tpair a b X; exchangeability (`permRows`,
    Upper/RowPerm.lean:19): Σ_X Tpair a b X = Σ_X Tpair 0 1 X; T(restr X) = Σ_{j<k} Tpair 0 (j+1) X ⇒ Σ_X I = n(n−1)/(4k) Σ_X T(restr X).
    Σ_X T(restr X) ≤ L_n (t0 + (k+1) n · P(T ≥ t0)), with (B),(C): P ≤ exp(n(1+ln n)²)·31·2^{128(k+1) − t0}; t0 = 128(k+1) + (n(1+ln n)² + ln(31 (k+1) n))/ln 2 + 1.
    k + 1 = ⌊n/4⌋ (n ≥ 16), small n by I ≤ n³ (`intercalates_le` in Upper/Uncond.lean). Result C n² (1+ln n)².
(E) Assembly with C = C(n): (a) early rows: reuse the Uncond.lean accounting (C-part of errT integrates to ≤ 90 C/d per row ⇒ O(C ln n) in total)
    inside the frame with the middle rule (Upper/Final.lean, Upper/Main.lean); (b) `pattern_weight_le`/`sum_coll_le` (Transfer/CollideCount.lean:160,267):
    the C-term is `B·4 t0·C'` without the factor (d + n/d); make M explicit as M0·(d + n/d) + M1·C and propagate through
    Transfer/TransferThm.lean, Transfer/Reduce.lean, Upper/Middle.lean (currently ∃ M ∀ n; per-row error must be ≤ δ n/Λ-type: C(n)/n → 0).
    Final theorem `mainStatement : MainStatement` + `#print axioms`.
(A) DONE (`Inter/Bregman.lean`, builds): `availSet`, `availGuess`, `altCols`, `card_altCols`, `card_availSet`,
 **`card_ext_le (M : Rect k n) (hk : k < n) : (Nat.card (Ext M.1) : ℝ) ≤ exp (n * log (n-k)! / ((n-k : ℕ) : ℝ))`**.
 NEXT: (B) `Inter/Complete.lean`, then (C) `Inter/PermSwap.lean`, `Inter/Switch.lean`, (D) `Inter/Bound.lean`, (E) assembly. Tasks 51 done; 52–55 open.
(B) DONE (`Inter/Complete.lean`, compiles): `restr (h : k ≤ m) : Rect m n → Rect k n` (rows `Fin.castLE`), `cnt`, `card_ext_ge` (now a theorem in LowerBound.lean),
 **`sum_restr_le (hk : k ≤ n) (g : Rect k n → ℝ) (hg : ∀ Q, 0 ≤ g Q) : (∑ X : Rect n n, g (restr hk X)) * L k n ≤ exp (n (1+log n)^2) * L n n * ∑ Q, g Q`**.
(C) SIMPLIFIED DESIGN (hand-checked 29 Nov; supersedes L1–L3 above). Perms α β of Fin n (row 0, row i), τ = α⁻¹β, Pp α β = {c | ∃ c', α c' = β c ∧ β c' = α c} = {c | ττc = c}.
  R1: |Pp α (β*swap x y)| ≤ |Pp α β| + 4 (new elements ⊆ {x, y, τ⁻¹x, τ⁻¹y}).
  R2: β c ≠ α c ∀c, β y ≠ α x, β x ≠ α y, ττy ≠ x, ττx ≠ y ⇒ Pp α (β*swap x y) ⊆ (Pp α β).erase x.   R3: x ∈ Pp α β, x ≠ y ⇒ ττy ≠ x ∧ ττx ≠ y.
  T Q = Σ_{i≠0} |Pset Q i| (raw matrices, k+1 rows), w = 2^T. sw Q (i,x,y) = update Q i (Q i ∘ swap x y), involutive ⇒
  Σ_Q Σ_S [i≠0, Q Latin, sw Q S Latin] (w Q − w (sw Q S)) = 0. Per Latin Q: each term ≥ w(½[D] − 15[Cr]), D = valid ∧ i≠0 ∧ x∈Pset Q i ∧ x≠y,
  Cr = i≠0 ∧ (ττy=x ∨ ττx=y); #Cr ≤ 2kn, #D ≥ T(n−1−2k) ⇒ Σ_Q w(T(n−1−2k)/2 − 30kn) ≤ 0 ⇒ (n ≥ 4(k+1))
  **Σ_{Q : Rect (k+1) n} 2^{T Q} ≤ (120k+1) 2^{120k} L (k+1) n**.
(D) with (B): Σ_X 2^{T(restr X)} ≤ e^{n(1+ln n)²}(120k+1)2^{120k} L_n; x ≤ a + e^{x−a} − 1 ⇒ ln2·Σ_X T(restr X) ≤ L_n (n(1+ln n)² + ln(120k+1) + 120k ln2).
  pairT X a b = #{c | ∃c', X a c' = X b c ∧ X b c' = X a c}; I(X) ≤ Σ_{a<b} pairT X a b (inject (c,c') ↦ c); Σ_X pairT X a b = Σ_X pairT X (π a)(π b) (permRows);
  T(restr X) = Σ_{j=1..k} pairT X 0 j ⇒ Σ_X I ≤ (n²/k) Σ_X T(restr X). k+1 = ⌊n/4⌋; small n trivial.
(C) DONE (`Inter/PermSwap.lean`, `Inter/Switch.lean`, build): `Pp`, `Pt`, `Tn`, `sw`, `switch_ineq`,
 **`switch_exp (hn : 4*(k+1) ≤ n) : ∑ Q : Rect (k+1) n, (2:ℝ)^Tn Q.1 ≤ (120k+1) 2^(120k) L (k+1) n`**. Tn Q = Σ_{i≠0} #Pp (Q 0) (Q i).
(E) WARNING found 29 Nov: `log_L_le_final` (Upper/Final.lean:45) has the C-term `η n (9+3C) ln n` (rowG adds (9+3C) ln n for EVERY row with d ≤ ηn) —
 with C(n) ~ ln² n this is NOT o(n ln n). Must replace by the finer per-row accounting (C-part ≤ const·C/d per row, as in Uncond.lean `integral_errT_sub_le`)
 so the total is O(C(n) ln n). Inspect where (9+3C) ln n comes from (Upper/Frame*.lean, RowSum.lean, EarlyInt.lean) before changing statements.
(D) DONE (`Inter/Bound.lean`, builds, standard axioms): **`intercalate_log_bound (n : ℕ) : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ 496 * n^2 * (1 + log n)^2 * L n n`**.
 Only (E) is left (task 55): assembly with C(n) = 496 (1+ln n)²; see the WARNING above about `log_L_le_final`.
(E) PLAN (29 Nov, decided after reading the code; keep every lemma's fixed-n hypothesis `hI : ∑ I ≤ C n² L` with C a parameter, instantiate C := 496 (1+ln n)² at the end via `intercalate_log_bound`):
 E1. `Upper/EarlyInt.lean:19` / `Upper/RowKinds.lean:41-44` (`early_row`): replace `(9 + 3C) ln n` by `9 ln n + 10 C / d`:
     split errT C = errT 0 + (errT C − errT 0); use existing `errT_le` with C = 0 (gives 9/s) and `RowConst.errT_sub_le` (Uncond.lean:71:
     errT C s d − errT 0 s d ≤ 40 C/d² · s^(−2) for ds ≥ 4 [check exact hypothesis hμ]) ⇒ ∫_{Λ/d}^1 ≤ 40C/(dΛ) ≤ 10C/d (Λ ≥ 4). Uncond.lean imports Weak.lean → may need to move
     errT_sub/errT_sub_le into a file before EarlyInt (check import order).
 E2. `Upper/Final.lean` rowG/log_L_le_final: C-term becomes `η n · 9 ln n + 10 C (1 + ln n)` (Σ_{d≤n} 1/d ≤ 1 + ln n; `sum_inv_sub`-type lemma or existing harmonic bound in Final.lean).
 E3. `Upper/Main.lean` upperBound_of_middleBound: take hI for C = 496(1+ln n)² per n (inside filter_upwards); need 10·496 (1+ln n)³ ≤ (ε/…) n ln n eventually.
     BUT MiddleBound/PointwiseMiddle are ∀ n with ∃ mid — proved from transfer with hKSS; so E4:
 E4. Transfer: `sum_coll_le` (Transfer/CollideCount.lean:267, uses lemma at :162 with C') gives M depending on C₀; `transfer` (TransferThm.lean:56), `pointwiseMiddle_of_treeLimit` (Reduce.lean:28).
     Read how M enters the per-row error (δ/(2Λ) slack in PointwiseMiddle, holds only for d₀ ≤ d ≤ ηn): need the C-part of the error → 0 as n → ∞ for d ≤ ηn; with C(n) polylog
     the C-part should be O(C(n)/n)·(const depending on N, Λ) or O(C(n)·d/n); then restrict to n ≥ n₀ (PointwiseMiddle is ∀ n: handle small n by making d₀ > n impossible… check; may need
     to weaken PointwiseMiddle/MiddleBound to "∀ᶠ n" or add n₀ and adapt Main.lean).
 E5. `mainStatement : MainStatement` in Tree/PoFinal.lean (or new `Unconditional.lean`), `#print axioms`, full `lake build`, README/PLAN/paper status remark/pull-request description. Keep IntercalateBound-based theorems or delete them? Prefer: delete `IntercalateBound` hypothesis chain only if simple; otherwise keep both.
 E4 RESOLVED DESIGN (29 Nov): `patConst N Λm C'` = B(1+t0+t0²) + 4 t0 B C' (linear in C'), and in `pattern_weight_le` (CollideCount.lean:160) the C'-part needs NO factor (d + n/d)
     (I-term of sum_copies_le is 4 t d^t/n² ΣI ≤ 4 t d^t C L, times s^t ≤ (Λ/d)^t). So restate:
       pattern_weight_le : … ≤ (P0 * (d + n/d) + P1 * C') * L   (P0 = B(1+t0+t0²), P1 = 4 t0 B)   [check the proof's a1..a4/b1..b4 lines to confirm]
       sum_coll_le (no hKSS): ∃ M0 M1 ≥ 0, ∀ n C (0 ≤ C) (hI for this n, C) k s …, Σ collW ≤ (M0 (d + n/d) + M1 C) L.
     Propagate through `transfer` (TransferThm.lean:56) and `pointwiseMiddle_of_treeLimit` (Reduce.lean:28): instantiate C := 496 (1+ln n)² by `intercalate_log_bound`;
     the extra term M1·C(n) must be ≤ (slack)·n: true for n ≥ n₀. PointwiseMiddle is ∀ n but only for rows with d₀ ≤ n − k: enlarge d₀ to max d₀ n₀ (then n ≥ d ≥ n₀). NO change of
     PointwiseMiddle/MiddleBound statements. (Do NOT use a factor d on the C-part: M1·C(n)·d ≤ small·n would fail for d ~ ηn.)
 Then E1–E3 as above (early rows: 9 ln n + 10 C/d), and Main.lean uses `intercalate_log_bound` instead of hKSS. Final: `theorem mainStatement : MainStatement`.
 E4 CONFIRMED by reading CollideCount.lean:160-262: only step `b4` multiplies the C'-term by q = d + n/d. Edit: new conclusion
   `≤ (patConst N Λm 0 * (d + n/d) + 4 * ((4N+2)^2 : ℕ) * Λm ^ ((4N+2)^2) * C') * L` (drop b4; `e` becomes W0*q + 4 t0 B C'), then sum_coll_le takes
   `(C : ℝ) (hC : 0 ≤ C) (hI : … ≤ C n² L)` per n instead of hKSS, with M0 = Σ_K |codeSet K N|·|Pattern K|·patConst N (max 1 Λ) 0 and M1 = Σ_K |codeSet|·|Pattern K|·4 t0 (max 1 Λ)^t0.
 STATE: (A)-(D) committed and pushed (last commit "PLAN: resolved design…"); nothing of (E) edited yet. Start with CollideCount.lean, then TransferThm.lean:56-70, Reduce.lean:28-40.
(E) DONE 29 Nov: **`mainStatement : MainStatement`** (Tree/PoFinal.lean) with NO hypothesis; full `lake build` OK (9141 jobs); axioms propext, Classical.choice, Quot.sound.
 Remaining: docs only (README here and ../README.md, paper status remark + a short section on the O(n² log² n) intercalate bound, pull-request title/description).
