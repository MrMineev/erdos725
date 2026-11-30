import Mathlib

/-!
# Summing the switching inequalities

This file is the analytic part of the switching method for the sparse regular bipartite count
(paper input `in:lwsparse`, used in Lemma `lem:Nj`).  It is independent of the combinatorics: it
deals with a sequence `a : ℕ → ℝ` of nonnegative reals (in the application, `a d` is the number
of pairings with exactly `d` double edges and no triple edge) satisfying the three switching
inequalities, with real parameters `M` (the number of points), `κ = (j-1)²` and `s = j²`:

* `(L)` `a d * (κ * (M - (8 d + 3 s))) ≤ a (d+1) * (2 (d+1) M)`,
* `(U)` `a (d+1) * (2 (d+1) (M - (4 (d+1) + 6 s))) ≤ a d * (M κ)`,
* `(T)` `a (d+2) * (4 (d+2) (d+2-s)) ≤ a d * (M s)`.

The results are `sum_lower` and `sum_upper`: the sum of the `a d` is `a 0 * exp (κ/2)` up to
explicit relative errors.
-/

open Finset

namespace Erdos725Proof.RegSum

variable {a : ℕ → ℝ} {M κ s : ℝ}

/-- The Poisson weight `x ^ d / d!`. -/
noncomputable def pf (x : ℝ) (d : ℕ) : ℝ := x ^ d / d.factorial

theorem pf_nonneg {x : ℝ} (hx : 0 ≤ x) (d : ℕ) : 0 ≤ pf x d := by
  unfold pf; positivity

theorem pf_succ (x : ℝ) (d : ℕ) : pf x (d + 1) = pf x d * (x / (d + 1)) := by
  unfold pf
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem hasSum_pf (x : ℝ) : HasSum (pf x) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h

theorem hasSum_mul_pf (x : ℝ) : HasSum (fun d : ℕ ↦ (d : ℝ) * pf x d) (x * Real.exp x) := by
  have h := (hasSum_pf x).mul_left x
  have e : (fun d : ℕ ↦ x * pf x d) = fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) * pf x (d + 1) := by
    funext d
    rw [pf_succ]
    push_cast
    field_simp
  rw [e] at h
  have h' := (hasSum_nat_add_iff (f := fun d : ℕ ↦ (d : ℝ) * pf x d) 1).mp h
  simpa using h'

theorem hasSum_mul_mul_pf (x : ℝ) :
    HasSum (fun d : ℕ ↦ (d : ℝ) * ((d : ℝ) - 1) * pf x d) (x * (x * Real.exp x)) := by
  have h := (hasSum_mul_pf x).mul_left x
  have e : (fun d : ℕ ↦ x * ((d : ℝ) * pf x d)) =
      fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1) * pf x (d + 1) := by
    funext d
    rw [pf_succ]
    push_cast
    field_simp
    ring
  rw [e] at h
  have h' := (hasSum_nat_add_iff
    (f := fun d : ℕ ↦ (d : ℝ) * ((d : ℝ) - 1) * pf x d) 1).mp h
  simpa using h'

/-- Iterating `(L)`: `a d ≥ a 0 · (κ/2)^d/d! · (1 - d (8 d + 3 s)/M)`. -/
theorem lower_term (hM : 0 < M) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (ha : ∀ d, 0 ≤ a d)
    (hL : ∀ d : ℕ, a d * (κ * (M - (8 * d + 3 * s))) ≤ a (d + 1) * (2 * (d + 1) * M))
    (d : ℕ) :
    a 0 * pf (κ / 2) d * (1 - d * (8 * d + 3 * s) / M) ≤ a d := by
  induction d with
  | zero => simp [pf]
  | succ d ih =>
    have hg : 0 ≤ pf (κ / 2) d := pf_nonneg (by linarith) d
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hu0 : 0 ≤ 8 * (d : ℝ) + 3 * s := by linarith
    by_cases hu : 8 * (d : ℝ) + 3 * s ≤ M
    · have hc : 0 ≤ κ * (M - (8 * d + 3 * s)) := mul_nonneg hκ (by linarith)
      have h2 : a 0 * pf (κ / 2) d * (1 - d * (8 * d + 3 * s) / M) *
          (κ * (M - (8 * d + 3 * s))) ≤ a (d + 1) * (2 * (d + 1) * M) :=
        le_trans (mul_le_mul_of_nonneg_right ih hc) (hL d)
      rw [pf_succ]
      push_cast
      have hpos : (0 : ℝ) < 2 * (d + 1) * M := by positivity
      refine le_of_mul_le_mul_right (le_trans ?_ h2) hpos
      set q : ℝ := d * (8 * d + 3 * s) / M with hq
      have hqM : q * M = d * (8 * d + 3 * s) := div_mul_cancel₀ _ hM.ne'
      have hq0 : 0 ≤ q := div_nonneg (mul_nonneg hd hu0) hM.le
      have key : (M - ((d : ℝ) + 1) * (8 * (d + 1) + 3 * s)) ≤
          (1 - q) * (M - (8 * d + 3 * s)) := by
        have : 0 ≤ q * (8 * d + 3 * s) := mul_nonneg hq0 hu0
        nlinarith
      have h0 : 0 ≤ a 0 * pf (κ / 2) d * κ := mul_nonneg (mul_nonneg (ha 0) hg) hκ
      calc a 0 * (pf (κ / 2) d * (κ / 2 / (d + 1))) *
            (1 - (d + 1) * (8 * (d + 1) + 3 * s) / M) * (2 * (d + 1) * M)
          = a 0 * pf (κ / 2) d * κ * (M - ((d : ℝ) + 1) * (8 * (d + 1) + 3 * s)) := by
            field_simp
        _ ≤ a 0 * pf (κ / 2) d * κ * ((1 - q) * (M - (8 * d + 3 * s))) :=
            mul_le_mul_of_nonneg_left key h0
        _ = _ := by ring
    · have h1 : a 0 * pf (κ / 2) (d + 1) *
          (1 - ((d + 1 : ℕ) : ℝ) * (8 * ((d + 1 : ℕ) : ℝ) + 3 * s) / M) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos
        · exact mul_nonneg (ha 0) (pf_nonneg (by linarith) _)
        · rw [sub_nonpos, le_div_iff₀ hM]
          push_cast
          nlinarith [mul_nonneg hd hs, mul_nonneg hd hd]
      linarith [ha (d + 1)]

/-- **Lower bound for the sum.**  If `(L)` holds then
`∑_{d ≤ m} a d ≥ a 0 · e^{κ/2} · (1 - (8 (κ/2)² + (8 + 3 s)(κ/2))/M)` for every `m ≥ M`. -/
theorem sum_lower (hM : 0 < M) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (ha : ∀ d, 0 ≤ a d)
    (hL : ∀ d : ℕ, a d * (κ * (M - (8 * d + 3 * s))) ≤ a (d + 1) * (2 * (d + 1) * M))
    (m : ℕ) (hm : M ≤ m) :
    a 0 * (Real.exp (κ / 2) * (1 - (8 * (κ / 2) ^ 2 + (8 + 3 * s) * (κ / 2)) / M)) ≤
      ∑ d ∈ range (m + 1), a d := by
  set x : ℝ := κ / 2 with hx
  set f : ℕ → ℝ := fun d ↦ pf x d * (1 - d * (8 * d + 3 * s) / M) with hf
  have hsum : HasSum f (Real.exp x * (1 - (8 * x ^ 2 + (8 + 3 * s) * x) / M)) := by
    have h := ((hasSum_pf x).sub ((hasSum_mul_mul_pf x).mul_left (8 / M))).sub
      ((hasSum_mul_pf x).mul_left ((8 + 3 * s) / M))
    have hM' := hM.ne'
    have e1 : f = fun b : ℕ ↦ pf x b - 8 / M * ((b : ℝ) * ((b : ℝ) - 1) * pf x b) -
        (8 + 3 * s) / M * ((b : ℝ) * pf x b) := by
      funext d
      simp only [hf]
      field_simp
      ring
    have e2 : Real.exp x * (1 - (8 * x ^ 2 + (8 + 3 * s) * x) / M) =
        Real.exp x - 8 / M * (x * (x * Real.exp x)) - (8 + 3 * s) / M * (x * Real.exp x) := by
      field_simp
      ring
    rw [e1, e2]
    exact h
  have hneg : ∀ d ∉ range (m + 1), 0 ≤ (-f) d := by
    intro d hd
    have hd' : (m : ℝ) + 1 ≤ d := by
      have : m + 1 ≤ d := by simpa using hd
      exact_mod_cast this
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : f d ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (pf_nonneg (by linarith) d)
      rw [sub_nonpos, le_div_iff₀ hM]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hs]
    simpa using this
  have h1 : ∑ d ∈ range (m + 1), (-f) d ≤ -(Real.exp x * (1 - (8 * x ^ 2 + (8 + 3 * s) * x) / M)) :=
    sum_le_hasSum _ (fun d hd ↦ hneg d hd) hsum.neg
  have h2 : Real.exp x * (1 - (8 * x ^ 2 + (8 + 3 * s) * x) / M) ≤ ∑ d ∈ range (m + 1), f d := by
    simp only [Pi.neg_apply, sum_neg_distrib] at h1
    linarith
  calc a 0 * (Real.exp x * (1 - (8 * x ^ 2 + (8 + 3 * s) * x) / M))
      ≤ a 0 * ∑ d ∈ range (m + 1), f d := mul_le_mul_of_nonneg_left h2 (ha 0)
    _ = ∑ d ∈ range (m + 1), a 0 * pf x d * (1 - d * (8 * d + 3 * s) / M) := by
        rw [mul_sum]
        exact sum_congr rfl fun d _ ↦ by simp only [hf]; ring
    _ ≤ ∑ d ∈ range (m + 1), a d := sum_le_sum fun d _ ↦ lower_term hM hκ hs ha hL d

/-- Iterating `(U)` for a small number of double edges: `a d ≤ a 0 · λ'^d/d!` with
`λ' = (κ/2)/(1-y)`, as long as `4 d + 6 s ≤ y M`. -/
theorem upper_small (hM : 0 < M) (hκ : 0 ≤ κ) (ha : ∀ d, 0 ≤ a d)
    (hU : ∀ d : ℕ, a (d + 1) * (2 * (d + 1) * (M - (4 * (d + 1) + 6 * s))) ≤ a d * (M * κ))
    (D : ℕ) (y : ℝ) (hy : y < 1) (hD : 4 * (D : ℝ) + 6 * s ≤ y * M) :
    ∀ d ≤ D, a d ≤ a 0 * pf (κ / 2 / (1 - y)) d := by
  intro d
  induction d with
  | zero => intro _; simp [pf]
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hdD : (d : ℝ) + 1 ≤ D := by exact_mod_cast hd
    have hy' : 0 < 1 - y := by linarith
    have hge : M * (1 - y) ≤ M - (4 * ((d : ℝ) + 1) + 6 * s) := by nlinarith
    have hd0 : (0 : ℝ) ≤ 2 * (d + 1) := by positivity
    have h3 : a (d + 1) * (2 * (d + 1) * (M * (1 - y))) ≤
        a (d + 1) * (2 * (d + 1) * (M - (4 * (d + 1) + 6 * s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge hd0) (ha _)
    have h4 : a d * (M * κ) ≤ a 0 * pf (κ / 2 / (1 - y)) d * (M * κ) :=
      mul_le_mul_of_nonneg_right ih' (mul_nonneg hM.le hκ)
    have hpos : (0 : ℝ) < 2 * (d + 1) * (M * (1 - y)) := by positivity
    rw [pf_succ]
    refine le_of_mul_le_mul_right ?_ hpos
    calc a (d + 1) * (2 * (d + 1) * (M * (1 - y)))
        ≤ a 0 * pf (κ / 2 / (1 - y)) d * (M * κ) := h3.trans ((hU d).trans h4)
      _ = _ := by
        field_simp

/-- Iterating `(U)` and `(T)` for a large number of double edges: geometric decay. -/
theorem upper_large (hM : 0 < M) (hκs : κ ≤ s) (ha : ∀ d, 0 ≤ a d)
    (hU : ∀ d : ℕ, a (d + 1) * (2 * (d + 1) * (M - (4 * (d + 1) + 6 * s))) ≤ a d * (M * κ))
    (hT : ∀ d : ℕ, a (d + 2) * (4 * (d + 2) * (d + 2 - s)) ≤ a d * (M * s))
    (D : ℕ) (hD4 : 4 * s ≤ D) (hDM : 16 * ((D : ℝ) + 2) ≤ M) (hsM : 512 * s ≤ M)
    (P : ℝ) (hP : a D ≤ P) :
    ∀ e : ℕ, a (D + e) ≤ P / 2 ^ e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rcases e with _ | e
    · simpa using hP
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    by_cases hA : 16 * (((D + e : ℕ) : ℝ) + 1) ≤ M
    · have ih' := ih e (by omega)
      change a (D + e + 1) ≤ _
      have hx := ha (D + e + 1)
      have h1 := hU (D + e)
      set x := a (D + e + 1)
      set dd : ℝ := ((D + e : ℕ) : ℝ) + 1 with hdd
      have hdd0 : 0 < dd := by positivity
      have hdd4 : 4 * s ≤ dd := by rw [hdd]; push_cast; linarith
      have h2 : x * (2 * dd * (M / 2)) ≤ x * (2 * dd * (M - (4 * dd + 6 * s))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hx
      have h3 : a (D + e) * (M * κ) ≤ a (D + e) * (M * (dd / 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hM.le) (ha _)
      have h4 : x * (dd * M) ≤ a (D + e) / 4 * (dd * M) := by
        calc x * (dd * M) = x * (2 * dd * (M / 2)) := by ring
          _ ≤ a (D + e) * (M * (dd / 4)) := h2.trans (h1.trans h3)
          _ = _ := by ring
      have h5 : x ≤ a (D + e) / 4 := le_of_mul_le_mul_right h4 (by positivity)
      have h6 : 0 ≤ P / 2 ^ e := (ha _).trans ih'
      rw [pow_succ, ← div_div]
      linarith
    · rcases e with _ | e
      · exfalso
        apply hA
        push_cast
        linarith
      have ih' := ih e (by omega)
      have e1 : D + (e + 1 + 1) = D + e + 2 := by ring
      rw [e1]
      have hx := ha (D + e + 2)
      have h1 := hT (D + e)
      set x := a (D + e + 2)
      set t : ℝ := ((D + e : ℕ) : ℝ) + 2 with ht
      have hMt : M < 16 * t := by
        have := not_le.mp hA
        rw [ht]
        push_cast at this ⊢
        linarith
      have ht0 : 0 < t := by positivity
      have hts : t / 2 ≤ t - s := by linarith
      have h2 : x * (4 * t * (t / 2)) ≤ x * (4 * t * (t - s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hts (by positivity)) hx
      have hMs : M * s ≤ t * t / 2 := by nlinarith
      have h3 : a (D + e) * (M * s) ≤ a (D + e) * (t * t / 2) :=
        mul_le_mul_of_nonneg_left hMs (ha _)
      have h4 : x * (t * t) ≤ a (D + e) / 4 * (t * t) := by
        nlinarith [h2.trans (h1.trans h3)]
      have h5 : x ≤ a (D + e) / 4 := le_of_mul_le_mul_right h4 (by positivity)
      rw [pow_succ, pow_succ, ← div_div, ← div_div]
      linarith

/-- **Upper bound for the sum.**  If `(U)` and `(T)` hold then, for a threshold `D`,
`∑_{d < N} a d ≤ a 0 · (e^{λ'} + 2 λ'^D/D!)` with `λ' = (κ/2)/(1-y)`. -/
theorem sum_upper (hM : 0 < M) (hκ : 0 ≤ κ) (hκs : κ ≤ s) (ha : ∀ d, 0 ≤ a d)
    (hU : ∀ d : ℕ, a (d + 1) * (2 * (d + 1) * (M - (4 * (d + 1) + 6 * s))) ≤ a d * (M * κ))
    (hT : ∀ d : ℕ, a (d + 2) * (4 * (d + 2) * (d + 2 - s)) ≤ a d * (M * s))
    (D : ℕ) (y : ℝ) (hy : y < 1) (hD : 4 * (D : ℝ) + 6 * s ≤ y * M)
    (hD4 : 4 * s ≤ D) (hDM : 16 * ((D : ℝ) + 2) ≤ M) (hsM : 512 * s ≤ M) (N : ℕ) :
    ∑ d ∈ range N, a d ≤
      a 0 * (Real.exp (κ / 2 / (1 - y)) + 2 * pf (κ / 2 / (1 - y)) D) := by
  set x : ℝ := κ / 2 / (1 - y) with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hs : 0 ≤ s := hκ.trans hκs
  have hsm := upper_small hM hκ ha hU D y hy hD
  have hlg := upper_large hM hκs ha hU hT D hD4 hDM hsM _ (hsm D le_rfl)
  have h1 : ∑ d ∈ range D, a d ≤ a 0 * Real.exp x := by
    calc ∑ d ∈ range D, a d ≤ ∑ d ∈ range D, a 0 * pf x d :=
          sum_le_sum fun d hd ↦ hsm d (mem_range.mp hd).le
      _ = a 0 * ∑ d ∈ range D, x ^ d / (d.factorial : ℝ) := by rw [mul_sum]; rfl
      _ ≤ a 0 * Real.exp x :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx0 D) (ha 0)
  have hP0 : 0 ≤ a 0 * pf x D := mul_nonneg (ha 0) (pf_nonneg hx0 D)
  have h2 : ∑ e ∈ range N, a (D + e) ≤ a 0 * pf x D * 2 := by
    calc ∑ e ∈ range N, a (D + e) ≤ ∑ e ∈ range N, a 0 * pf x D * (1 / (2 : ℝ)) ^ e :=
          sum_le_sum fun e _ ↦ by
            have := hlg e
            rwa [div_eq_mul_inv, ← inv_pow, ← one_div] at this
      _ = a 0 * pf x D * ∑ e ∈ range N, (1 / (2 : ℝ)) ^ e := by rw [mul_sum]
      _ ≤ a 0 * pf x D * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hP0
  calc ∑ d ∈ range N, a d ≤ ∑ d ∈ range (D + N), a d :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun d _ _ ↦ ha d
    _ = ∑ d ∈ range D, a d + ∑ e ∈ range N, a (D + e) := sum_range_add _ _ _
    _ ≤ a 0 * Real.exp x + a 0 * pf x D * 2 := add_le_add h1 h2
    _ = _ := by ring

/-- `x^(m+L)/(m+L)! ≤ e^x / 4^L` when `4 x ≤ m`. -/
theorem pf_le {x : ℝ} (hx : 0 ≤ x) (m L : ℕ) (h : 4 * x ≤ m) :
    pf x (m + L) ≤ Real.exp x / 4 ^ L := by
  induction L with
  | zero =>
    have h1 := Real.sum_le_exp_of_nonneg hx (m + 1)
    have h2 : pf x m ≤ ∑ i ∈ range (m + 1), x ^ i / (i.factorial : ℝ) :=
      single_le_sum (f := fun i : ℕ ↦ x ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (self_mem_range_succ m)
    simpa using h2.trans h1
  | succ L ih =>
    rw [← add_assoc, pf_succ, pow_succ, ← div_div]
    have h0 := pf_nonneg hx (m + L)
    have h1 : x / (((m + L : ℕ) : ℝ) + 1) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      linarith
    calc pf x (m + L) * (x / (((m + L : ℕ) : ℝ) + 1)) ≤ pf x (m + L) * (1 / 4) :=
          mul_le_mul_of_nonneg_left h1 h0
      _ ≤ Real.exp x / 4 ^ L * (1 / 4) := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = _ := by ring

end Erdos725Proof.RegSum
