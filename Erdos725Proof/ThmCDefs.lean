/-
Copyright (c) 2026 The Erdos725 Project. All rights reserved.
-/
import Erdos725Proof.Setting
import Erdos725Proof.SettingIdentities
import LatinAsymptotics.Switching.Second
import LatinAsymptotics.Switching.LinkSym2
import LatinAsymptotics.Switching.LinkCol

/-!
# Section 9 (`sec:thmC`): quantities and the Section-8 hypotheses

This file fixes the directed probability analogues of the paper's Section-8
quantities at level `J` of the occupation process `Om m n J` (the paper's
`P_J`), and states, as named hypotheses, exactly the parts of Section 8 that
Section 9 uses: the a priori bound `lem:apriori` and the level bounds of
`cor:four`.

Convention (see `Erdos725Proof/Setting.lean`): the paper's `Link` counts both
cells `(s, h)` and `(h, s)`, so every paper quantity `τ, 𝔲, 𝔳, σ, D, D^M` is
`2 ×` the directed Lean analogue `tp, up, vp, vq, dp, dpm` below.  All
identities and bounds are homogeneous, so they transfer with the *same*
constants after division by `2`.
-/

namespace Erdos725Proof.ThmC

open Finset Real
open LatinAsymptotics.Switching

variable {m n : ℕ} (hn3 : 3 ≤ n)

local notation "tA" => top (two_le hn3)
local notation "tB" => top' (two_le hn3)
local notation "tC" => top'' hn3

/-- The number of rectangles at level `J`, as a real. -/
noncomputable def cardOm (m n J : ℕ) : ℝ := ((Om m n J).card : ℝ)

/-- The directed analogue of the paper's `τ_J`: `P_J(Link)` to a fixed free cell. -/
noncomputable def tp (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := (cT m n hn3 J : ℝ) / cardOm m n J

/-- The directed analogue of `𝔲_J`. -/
noncomputable def up (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := (cU m n hn3 J : ℝ) / cardOm m n J

/-- The directed analogue of `𝔳_J` (first column of the link). -/
noncomputable def vp (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := (cV m n hn3 J : ℝ) / cardOm m n J

/-- The directed analogue of `𝔳'_J` (second column of the link). -/
noncomputable def vq (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := (cV' m n hn3 J : ℝ) / cardOm m n J

/-- The directed analogue of `σ_J`. -/
noncomputable def wp (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := (cW m n hn3 J : ℝ) / cardOm m n J

/-- The directed analogue of `D_J = σ_J − 𝔲_J`. -/
noncomputable def dp (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := wp m n hn3 J - up m n hn3 J

/-- The directed analogue of `D^M_J`: `P_J(Link ∧ Occ x tC) − P_J(Link ∧ Occ x tB)`
for a matched column `x`. -/
noncomputable def dpm (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) (x : Fin n) : ℝ :=
    ((cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3)) (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ x (top'' hn3) R) : ℝ)
      - (cnt (m := m) J (fun R : PRect m n ↦ Link R (top (two_le hn3)) (top' (two_le hn3)) (top (two_le hn3)) (top' (two_le hn3)) ∧ Occ x (top' (two_le hn3)) R) : ℝ))
    / cardOm m n J

/-- The normalisation `τ̄ = m(n−m)/n³` of the paper's `prop:omega`. -/
noncomputable def taub (m n : ℕ) : ℝ := (m : ℝ) * ((n : ℝ) - m) / (n : ℝ) ^ 3

/-- The relative link probability `w_J = 1 + ω_J = tp_J / τ̄`. -/
noncomputable def wJ (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := tp m n hn3 J / taub m n

/-- `ω_J = tp_J/τ̄ − 1`. -/
noncomputable def omJ (m n : ℕ) (hn3 : 3 ≤ n) (J : ℕ) : ℝ := wJ m n hn3 J - 1

/-- `r_J = λ · ā_J`. -/
noncomputable def rJ (m n J : ℕ) : ℝ := ((n : ℝ) / ((n : ℝ) - m)) * Setting.abar m n J

/-- The sparse parameter `ρ = m/(n−m)`. -/
noncomputable def rho (m n : ℕ) : ℝ := (m : ℝ) / ((n : ℝ) - m)

/-- `λ = n/(n−m)`. -/
noncomputable def lam (m n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) - m)

/-- `α = m/n`. -/
noncomputable def al (m n : ℕ) : ℝ := (m : ℝ) / (n : ℝ)

/-- The level size `n_* := (n − 3)/3.2` appearing in the Section-8 error bounds. -/
noncomputable def nStar (n : ℕ) : ℝ := ((n : ℝ) - 3) / 3.2

/-- The additive `n³ e^{−n}` error term of Section 8. -/
noncomputable def errE (n : ℕ) : ℝ := (n : ℝ) ^ 3 * Real.exp (-(n : ℝ))

/-- **Paper `lem:apriori` (Section 8), in the directed normalisation:**
for `d = n − m ≥ n^{11/20}`, every link probability satisfies
the paper's `τ_K ≤ 4d/(n(n−1)) + e^{−n}` for `0 ≤ K ≤ n − 2`, with `τ_K = 2 tp_K`.
(We only use the weaker directed form `tp_K ≤ 2d/(n(n−1)) + e^{−n}`.) -/
def ThmCApriori : Prop :=
  ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ m : ℕ, m < n →
    (n : ℝ) ^ (11 / 20 : ℝ) ≤ (n : ℝ) - m →
    ∀ (hn3 : 3 ≤ n) (K : ℕ), K ≤ n - 2 →
      tp m n hn3 K ≤ 2 * ((n : ℝ) - m) / ((n : ℝ) * ((n : ℝ) - 1)) + Real.exp (-(n : ℝ))

/-- **Paper `cor:four` (ii), (iii), (iv) (Section 8), in the directed
normalisation** for `1 ≤ K ≤ n − 3`, with `λ := n/d`, `n_* := (n−3)/3.2`,
`e := n³ e^{−n}` and `t' := tp_{K−1}`:
* `|up − (m−1)tp/(n−2)| ≤ λ t'/(2 n_*) + e` (paper: `|ϑ_K| ≤ λτ_{K−1}/(2n_*)`),
* `|vp − (m−1)tp/(n−2)| ≤ 4 λ t'/n_* + e` (paper: `|ϑ'_K| ≤ 4λτ_{K−1}/n_*`),
* `|vq − (m−1)tp/(n−2)| ≤ 4 λ t'/n_* + e` (the same for the second column, which the
  paper identifies with `𝔳` by the transposition of the two link columns),
* for every matched column `x`, `|dp − dpm_x| ≤ 80 λ d/(n² n_*²) + e`.

Each paper bound is homogeneous of degree one in `(τ, 𝔲, 𝔳, D)`, so halving gives the
directed bounds with the same constants; for (iv) the paper's `32λτ_*/n_*²` with
`τ_* = 5d/n²` becomes `16λτ_*/n_*² = 80λd/(n² n_*²)`. -/
def ThmCFour : Prop :=
  ∃ n₃ : ℕ, ∀ n : ℕ, n₃ ≤ n → ∀ m : ℕ, (n : ℝ) / 2 ≤ m → m < n →
    (n : ℝ) ^ (11 / 20 : ℝ) ≤ (n : ℝ) - m →
    ∀ (hn3 : 3 ≤ n) (K : ℕ), 1 ≤ K → K ≤ n - 3 →
      |up m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        lam m n * tp m n hn3 (K - 1) / (2 * nStar n) + errE n ∧
      |vp m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        4 * lam m n * tp m n hn3 (K - 1) / nStar n + errE n ∧
      |vq m n hn3 K - ((m : ℝ) - 1) * tp m n hn3 K / ((n : ℝ) - 2)| ≤
        4 * lam m n * tp m n hn3 (K - 1) / nStar n + errE n ∧
      ∀ x : Fin n, x.val < K →
        |dp m n hn3 K - dpm m n hn3 K x| ≤
          80 * lam m n * ((n : ℝ) - m) / ((n : ℝ) ^ 2 * nStar n ^ 2) + errE n

section exacts

variable {J : ℕ}

/-- The three labels are distinct and free at every level `J ≤ n − 3`. -/
theorem label_free (hJ : J ≤ n - 3) :
    J ≤ (top (two_le hn3)).val ∧ J ≤ (top' (two_le hn3)).val ∧
      J ≤ (top'' hn3).val ∧ top (two_le hn3) ≠ top' (two_le hn3) ∧
      top'' hn3 ≠ top (two_le hn3) ∧ top'' hn3 ≠ top' (two_le hn3) := by
  have hA : (top (two_le hn3)).val = n - 1 := rfl
  have hB : (top' (two_le hn3)).val = n - 2 := rfl
  have hC : (top'' hn3).val = n - 3 := rfl
  refine ⟨by omega, by omega, by omega, top_ne_top' _, top''_ne_top _, top''_ne_top' _⟩

end exacts

end Erdos725Proof.ThmC
