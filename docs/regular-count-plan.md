# Plan: the number of `d`-regular bipartite graphs for `1 ≤ d ≤ ⌈n^{0.55}⌉`

Target: `Erdos725Proof.RegCountUniform` (`Erdos725Proof/AssemblyInputs.lean`):

    ∃ ε → 0, ∀ᶠ n, ∀ d, 1 ≤ d ≤ ⌈n^{11/20}⌉ →
      |(regGraphs n d).card − regForm n d| ≤ ε n · regForm n d,
    regForm n d = C(n,d)^{2n} / C(n², nd) · e^{−1/2}.

This is Lemma `lem:Nj` of `paper/erdos725.tex`. It is the only form in which the paper uses Inputs
`in:lw` and `in:lwsparse` (`thm:squares` uses `d = ⌈n^{0.55}⌉`, `thm:near` uses all
`1 ≤ j ≤ n^{0.55}`).

Source: A. Liebenau, N. Wormald, *Asymptotic enumeration of digraphs and bipartite graphs by degree
sequence*, arXiv:2006.15797 (cited as LW; numbering of the arXiv version), which relies on
A. Liebenau, N. Wormald, *Asymptotic enumeration of graphs by degree sequence, and the degree
sequence of a random graph*, arXiv:1702.08373 (cited as LW17).

## 1. Which proof

* The range cannot be reduced below `n^{1/2}`: `thm:C` has error `n/(n−k)²`, so the deduction needs
  `N_d` for at least one `d ≫ n^{1/2}`, and then (through `thm:near`) for every smaller `d`.
* Switching proofs (McKay 1984; McKay–Wang 2003; Greenhill–McKay–Wang 2006) stop at `d = o(n^{1/2})`.
  Saddle-point proofs (Canfield–McKay 2005; Canfield–Greenhill–McKay 2008) need `d ≥ c n / log n`.
  The window `n^{1/2} ≲ d ≤ n^{0.55}` is covered only by LW, Theorem 1.1.
* LW also covers the sparse range by the same method (Theorem 1.3; `d ≤ n^{1/4−ε}`), and the two
  ranges overlap. So the plan is: LW's method only, bipartite case only (no digraphs,
  `δ^{di} = 0`), both parts of size `n`.
* The method does not close inside regular sequences: it compares the numbers of graphs of two
  degree sequences differing by moving one unit of degree, and fixes the normalisation by summing
  over all sequences with `nd` edges. General degree sequences `(s, t)` are therefore needed, in
  the ranges `|s_a − d|, |t_v − d| ≤ d^φ` (dense) and `max ≤ 2d + n^{ε/6}` (sparse).

## 2. Notation (Lean names)

`Graph n = Finset (Fin n × Fin n)`; first coordinate `a, b` (set `S`), second `v, w` (set `T`).
For `s t : Fin n → ℕ`:

* `degGraphs s t` — graphs with `(colCells G a).card = s a`, `(symCells G v).card = t v`;
  `degCount s t` its cardinality (LW: `𝒩(d)`);
* `degCountWith F s t` — those containing the set of cells `F` (LW: `𝒩_F`);
* `eS a = Pi.single a 1`. LW writes `d − e_a`; here everything is written additively
  (`s + eS a`), so no truncated subtraction occurs;
* `edgeProb s t a v = 𝒩_{av}/𝒩` (LW `P_{av}`), `pathProb s t a v b = 𝒩_{av,bv}/𝒩` (LW `Y_{avb}`),
  `ratio s t a b = 𝒩(s + e_b, t)/𝒩(s + e_a, t)` (LW `R_{ab}(d)` with `d = (s + e_a + e_b, t)`).

## 3. Milestones

Status: **M1, M2, M3 done**. M4–M9 not started. The sparse range (`RegCountSparse`) is proved
independently in `RegAsymp.lean` by the pairing model, so M6–M7 are not needed.

### M1. Exact identities (`DegSeq.lean`, `DegSeqRecursion.lean`, `DegSeqSwitching.lean`)

1. `regGraphs_eq_degGraphs`: `regGraphs n d = degGraphs (fun _ ↦ d) (fun _ ↦ d)`.
2. `sum_degCount`: `∑_{(s,t)} 𝒩(s,t) [∑ s = m] = C(n², m)` (every graph with `m` cells has exactly
   one degree sequence), and `degCount_swap : 𝒩(s,t) = 𝒩(t,s)`.
3. LW Lemma 2.3 (`trick17`): `𝒩_{av}(s + e_a, t + e_v) + 𝒩_{av}(s, t) = 𝒩(s, t)`; with a path:
   `𝒩_{av,bv}(s + e_a, t + e_v) + 𝒩_{av,bv}(s,t) = 𝒩_{bv}(s,t)`.
4. Degree sums: `∑_v 𝒩_{av}(s,t) = s_a 𝒩(s,t)`, `∑_a 𝒩_{av}(s,t) = t_v 𝒩(s,t)`.
5. LW Proposition 2.8(b) in counting form, `a ≠ b`:
   `(s_a + 1) 𝒩(s + e_a, t) − ∑_v 𝒩_{av,bv}(s + e_a, t) = (s_b + 1) 𝒩(s + e_b, t) − ∑_v 𝒩_{av,bv}(s + e_b, t)`
   (move an edge `av` to `bv`).
6. LW Proposition 2.8(b), (c) for the real quantities `edgeProb`, `pathProb`, `ratio`, `bad`;
   LW Proposition 2.8(a) in counting form only (`edge_recursion_counting`); its quotient form
   needs the realisability of M5 and is left to M6/M8.
7. LW Lemma 2.4 (one switching): `𝒩_{av} (M − 2 Δ_S Δ_T) ≤ Δ_S Δ_T (𝒩 − 𝒩_{av})`, hence
   `P_{av} ≤ Δ_S Δ_T / (M − Δ_S Δ_T)` (slightly stronger than LW's statement).

### M2. LW Lemma 2.1 (`RatioComparison.lean`)

Two positive weights `p, p'` on a finite set `W`, of total mass in `(1 − ε₀, 1]`, whose ratios
along the edges of a connected graph on `W` of diameter `≤ r` agree up to `e^{±δ}`. Then
`p'(v) = e^{±(rδ + 2ε₀)} p(v)` for `ε₀ ≤ 1/2`.

### M3. The binomial model (`BinomialModel.lean`)

`binW s t = ∏_a C(n, s_a) ∏_v C(n, t_v)`; Vandermonde: `∑_{∑ s = m} ∏_a C(n, s_a) = C(n², m)`; so
`Pr_{B_m}(s,t) = binW s t / C(n²,m)²` is a probability on balanced pairs, and
`Pr_{D(G)}(s,t) = 𝒩(s,t)/C(n²,m)`. Ratio (LW (2.1)):
`binW (s + e_b) t / binW (s + e_a) t = (s_a + 1)(n − s_b) / ((s_b + 1)(n − s_a))`.
Marginal of one coordinate: hypergeometric with parameters `(n², m, n)` in both models.

### M4. Concentration (LW Lemma 2.11; LW17 Lemma 6.2)

(i) hypergeometric tail `Pr(|s_a − d| ≥ α) ≤ 2 exp(−α²/(2(d + α/3)))` (Bernstein for sampling
without replacement; Hoeffding's comparison with the binomial).
(ii) concentration of `σ²(s) = (1/n) ∑ (s_a − d)²` around `d(1 − μ)(1 − 1/n)` in both models, with
failure probability `n^{−ω(1)}`: McDiarmid's inequality for random `m`-subsets (LW Lemma 2.10)
applied to the truncated function `∑_a min((s_a − d)², x)`. For the binomial model the two halves
are independent and each is a product measure conditioned on its sum; LW17 handles this by the
comparison `Pr_{B_m}(A) ≤ O(√m) Pr_{B_p}(A)`.
Largest self-contained probabilistic block. Nothing of it is in Mathlib for subsets of fixed size.

### M5. Realisability (LW Lemma 2.7)

Existence of a graph with degrees `(s,t)` when `∑ s = ∑ t = m`, `m ≤ n²/9`, `max s, max t ≤ 2m/n`
(case (a)), or `max s, max t ≤ √m/2 − 1` (case (b)). LW quote Mirsky's theorem; for 0–1 matrices
without forbidden cells this is Gale–Ryser, provable by max-flow or by induction on `m` with a
switching. Needed to make `ratio`, `edgeProb` well defined (non-zero denominators) on the
neighbourhoods `Q_r` of the typical sequences.

### M6. Sparse ratios (LW Claim 3.1), bipartite case

For `S`-heavy sequences within `L₁`-distance 1 of `D⁺ = {max s ≤ Δ̂_S, max t ≤ Δ̂_T}`:
`ratio = (s_a+1)/(s_b+1) · (1 + (s_a − s_b) M₂(t)/M₁²) · (1 + O(Δ̂_S³ Δ̂_T³ /(d m²)))`.
Proof: bootstrap through M1.7 (`P = O(Δ̂²/M₁)`), M1.6(c) (`Y = O(P²)`), M1.6(b), M1.6(a), M1.6(c),
M1.6(b), on the nested neighbourhoods `Q₈ ⊇ Q₆ ⊇ … ⊇ Q₁`. All constants must be made explicit.

### M7. Sparse theorem (LW Theorem 1.3 for `ℓ = n`, at the regular sequence)

Combine M2 (graph on `W = D⁺ ∩ {σ² ≤ 2d}`, diameter `≤ 2m`), M3, M4, M6:
`𝒩(d,…,d) = regMain n d · exp(−1/2 + O(d⁴ n^{ε−1} + n^{ε−1/2}))` for `1 ≤ d`, `d⁴ ≤ n^{1−2ε}`.
To be stated with explicit constants and for all `(n, d)` in the range, not for sequences `d(n)`
(this is what `RegCountUniform` needs; LW's uniformity over `D` gives it).

### M8. Dense ratios (LW Lemma 2.9, Lemma 4.1, Claim 4.2)

1. Contraction (LW Lemma 2.9 = LW17 Lemma 5.2, bipartite case): relative perturbations `ξ` of
   `(p, y)` on `Π_μ` change `𝓡`, `𝓟`, `𝓨` by `O(μ ξ)`.
2. Approximate fixed point (LW Lemma 4.1, done with Maple in LW): the explicit `π, ρ, Y*` satisfy
   `𝓡(P*,Y*) = R*(1 + O(με⁴))`, etc., `ε = d^{φ−1}`. Rational-function expansions to order `ε⁴`.
3. Iteration (LW Claim 4.2): `k₀ = 4 log n` rounds on neighbourhoods of radius `O(log n)` of
   `D = {|s_a − d| ≤ d^φ, |t_v − d| ≤ d^φ}`, starting from M1.7; gives
   `ratio = R*(1 + O(μ ε⁴))` on `D`.

### M9. Dense theorem and `RegCountUniform`

M2 on `W ⊆ D` (diameter `O(n d^φ)`), M3, M4, M8:
`𝒩(d,…,d) = regMain n d · exp(−1/2 + O(log² n/√n + d^{5φ−3}))` for `(log n)^K ≤ d ≤ μ₀ n`, uniform
in `d`. With `φ = 0.55` and M7 (`d ≤ n^{0.2}`), this gives `RegCountUniform`.

## 4. Size

LW is 40 pages and uses about 15 pages of LW17. Estimated Lean size of M3–M9: well above 15 000
lines, most of it in M4 and M8. M1 and M2 (about 1 000 lines) are the exact, hypothesis-free part.

## 5. Check of the paper's Inputs against the source

Input `in:lw` and Input `in:lwsparse` of `paper/erdos725.tex` agree with LW Theorem 1.1 with
Remark 1.2 and LW Theorem 1.3 (arXiv v1 source) specialised to `ℓ = n`, `m = nd`, all degrees `d`:
the second hypothesis of Theorem 1.1 becomes `1 = o(d^{3−5φ})`, the error terms become
`log² n/√n + d^{5φ−3}` and `d⁴ n^{ε−1} + n^{ε−1/2}`. No discrepancy found.
