import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absolute estimates from ratios

Liebenau–Wormald (arXiv:2006.15797, cited as LW), Lemma 2.1 (which is Lemma 2.1 of
arXiv:1702.08373), with explicit constants: two positive weights on a finite set `W` that both
carry mass in `(1 - ε₀, 1]` and whose ratios agree up to `e^δ` along the edges of a graph on `W` of
diameter at most `r` agree pointwise up to `e^{r δ + 2 ε₀}`.

* `chain_ratio_le`: the ratio comparison along a path.
* `ratio_comparison`: LW Lemma 2.1.

This file is not used by `erdos725_statement`: the count of dense regular graphs is taken from
the Goel–Sah formalisation of Liebenau–Wormald (`RegDenseInput.lean`).
-/

open Finset

namespace Erdos725Proof

variable {α : Type*}

/-- Along a path `x 0, …, x k` in `W` on whose steps
`p' (x i) p (x (i+1)) ≤ e^δ p (x i) p' (x (i+1))`, we have
`p' (x 0) p (x k) ≤ e^{k δ} p (x 0) p' (x k)`. -/
theorem chain_ratio_le {W : Finset α} {p p' : α → ℝ} (hp : ∀ v ∈ W, 0 < p v)
    (hp' : ∀ v ∈ W, 0 < p' v) {δ : ℝ} {adj : α → α → Prop}
    (hadj : ∀ u ∈ W, ∀ v ∈ W, adj u v → p' u * p v ≤ Real.exp δ * (p u * p' v))
    (x : ℕ → α) (k : ℕ) (hx : ∀ i < k, x i ∈ W ∧ x (i + 1) ∈ W ∧ adj (x i) (x (i + 1))) :
    p' (x 0) * p (x k) ≤ Real.exp (k * δ) * (p (x 0) * p' (x k)) := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    have ih := ih fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
    obtain ⟨hk, hk1, ha⟩ := hx k (Nat.lt_succ_self k)
    have h1 := hadj _ hk _ hk1 ha
    have hpk := hp _ hk
    have hpk' := hp' _ hk
    have h0 : 0 ≤ p' (x 0) * p (x k) := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact (mul_pos hpk' hpk).le
      · exact (mul_pos (hp' _ (hx 0 (Nat.succ_pos k)).1) hpk).le
    have h2 : 0 ≤ p' (x k) * p (x (k + 1)) := (mul_pos hpk' (hp _ hk1)).le
    have hmul := mul_le_mul ih h1 h2 (le_trans h0 ih)
    have hexp : Real.exp ((k + 1 : ℕ) * δ) = Real.exp (k * δ) * Real.exp δ := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [hexp]
    have hpos : 0 < p (x k) * p' (x k) := mul_pos hpk hpk'
    refine le_of_mul_le_mul_right ?_ hpos
    calc p' (x 0) * p (x (k + 1)) * (p (x k) * p' (x k))
        = p' (x 0) * p (x k) * (p' (x k) * p (x (k + 1))) := by ring
      _ ≤ Real.exp (k * δ) * (p (x 0) * p' (x k)) * (Real.exp δ * (p (x k) * p' (x (k + 1)))) :=
        hmul
      _ = Real.exp (k * δ) * Real.exp δ * (p (x 0) * p' (x (k + 1))) * (p (x k) * p' (x k)) := by
        ring

/-- **LW Lemma 2.1** (absolute estimates from ratios), with explicit constants. Let `p`, `p'` be
positive on the finite set `W`, with $1-\varepsilon_0<\sum_W p\le1$ and
$1-\varepsilon_0<\sum_W p'\le1$, $\varepsilon_0\le1/2$. Suppose that
$p'(u)\,p(v)\le e^{\delta}p(u)\,p'(v)$ for every ordered pair of adjacent elements of `W`, and
that any two elements of `W` are joined by a path in `W` with at most `r` steps. Then for every
`v ∈ W`,
$$e^{-(r\delta+2\varepsilon_0)}\,p(v)\le p'(v)\le e^{r\delta+2\varepsilon_0}\,p(v).$$ -/
theorem ratio_comparison {W : Finset α} {p p' : α → ℝ} (hp : ∀ v ∈ W, 0 < p v)
    (hp' : ∀ v ∈ W, 0 < p' v) {ε₀ δ : ℝ} {r : ℕ}
    (hsum : ∑ v ∈ W, p v ≤ 1) (hsum' : ∑ v ∈ W, p' v ≤ 1)
    (hε : 1 - ε₀ < ∑ v ∈ W, p v) (hε' : 1 - ε₀ < ∑ v ∈ W, p' v) (hε₀ : ε₀ ≤ 1 / 2)
    (hδ : 0 ≤ δ) {adj : α → α → Prop}
    (hadj : ∀ u ∈ W, ∀ v ∈ W, adj u v → p' u * p v ≤ Real.exp δ * (p u * p' v))
    (hconn : ∀ u ∈ W, ∀ v ∈ W, ∃ k ≤ r, ∃ x : ℕ → α, x 0 = u ∧ x k = v ∧
      ∀ i < k, x i ∈ W ∧ x (i + 1) ∈ W ∧ adj (x i) (x (i + 1)))
    {v : α} (hv : v ∈ W) :
    Real.exp (-(r * δ + 2 * ε₀)) * p v ≤ p' v ∧ p' v ≤ Real.exp (r * δ + 2 * ε₀) * p v := by
  have hε0 : 0 < ε₀ := by linarith
  set E := Real.exp (r * δ) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have key : ∀ u ∈ W, ∀ w ∈ W, p' u * p w ≤ E * (p u * p' w) := by
    intro u hu w hw
    obtain ⟨k, hk, x, rfl, rfl, hx⟩ := hconn u hu w hw
    refine (chain_ratio_le hp hp' hadj x k hx).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (mul_pos (hp _ hu) (hp' _ hw)).le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ
  have hpv := hp v hv
  have hpv' := hp' v hv
  -- `p' v (1 - ε₀) ≤ E p v` and `p v (1 - ε₀) ≤ E p' v`
  have up : p' v * (1 - ε₀) ≤ E * p v := by
    have h := sum_le_sum fun u hu ↦ key v hv u hu
    rw [← mul_sum, ← mul_sum, ← mul_sum] at h
    calc p' v * (1 - ε₀) ≤ p' v * ∑ u ∈ W, p u := mul_le_mul_of_nonneg_left hε.le hpv'.le
      _ ≤ E * (p v * ∑ u ∈ W, p' u) := h
      _ ≤ E * (p v * 1) := by gcongr
      _ = E * p v := by ring
  have lo : p v * (1 - ε₀) ≤ E * p' v := by
    have h := sum_le_sum fun u hu ↦ key u hu v hv
    rw [← sum_mul, ← mul_sum, ← sum_mul] at h
    calc p v * (1 - ε₀) ≤ p v * ∑ u ∈ W, p' u := mul_le_mul_of_nonneg_left hε'.le hpv.le
      _ = (∑ u ∈ W, p' u) * p v := mul_comm _ _
      _ ≤ E * ((∑ u ∈ W, p u) * p' v) := h
      _ ≤ E * (1 * p' v) := by gcongr
      _ = E * p' v := by ring
  have hexp : 1 + 2 * ε₀ ≤ Real.exp (2 * ε₀) := by
    have := Real.add_one_le_exp (2 * ε₀); linarith
  have hfac : 1 ≤ (1 - ε₀) * (1 + 2 * ε₀) := by nlinarith
  have hsplit : Real.exp (r * δ + 2 * ε₀) = E * Real.exp (2 * ε₀) := Real.exp_add _ _
  have gen : ∀ {y z : ℝ}, 0 < y → 0 < z → y * (1 - ε₀) ≤ E * z →
      y ≤ Real.exp (r * δ + 2 * ε₀) * z := by
    intro y z hy hz h
    rw [hsplit]
    calc y ≤ y * ((1 - ε₀) * (1 + 2 * ε₀)) := le_mul_of_one_le_right hy.le hfac
      _ = y * (1 - ε₀) * (1 + 2 * ε₀) := by ring
      _ ≤ E * z * (1 + 2 * ε₀) := mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ E * z * Real.exp (2 * ε₀) := mul_le_mul_of_nonneg_left hexp (mul_pos hEpos hz).le
      _ = E * Real.exp (2 * ε₀) * z := by ring
  refine ⟨?_, gen hpv' hpv up⟩
  have h := gen hpv hpv' lo
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

end Erdos725Proof
