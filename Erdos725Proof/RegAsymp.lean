import Erdos725Proof.RegReal

/-!
# The number of sparse regular bipartite graphs

This file proves the sparse case of the asymptotic count of regular bipartite graphs, which the
paper quotes from Liebenau–Wormald (Theorem 1.3) as input `in:lwsparse` and uses in
Lemma `lem:Nj`.  The proof here is self-contained: the pairing model (`RegPairing.lean`),
switchings (`RegSwitch.lean`, `RegSwitchCount.lean`) and their summation (`RegSum.lean`,
`RegReal.lean`).

* `regGraphs_card_explicit`: for `j ≥ 1` and `512 j³ + 64 j (⌊log₂ n⌋ + 1) ≤ n`,
  `|N_j - F| ≤ (28 j³/n + 4 j (⌊log₂ n⌋ + 1)/n) F`, where `N_j = (regGraphs n j).card` and
  `F = C(n,j)^{2n} C(n²,nj)⁻¹ e^{-1/2}`.
* `regGraphs_card_sparse`: the statement of input `in:lwsparse`, word for word the body of the
  definition `RegCountSparse` of the final deduction.

`regMain` and `regForm` below are the same expressions as `Erdos725Proof.regMain` and
`Erdos725Proof.regForm` of `AssemblyInputs.lean`; they are repeated here (in the namespace
`Erdos725Proof.Pairing`) because that file is not on `main` yet.
-/

open Finset Filter Topology

namespace Erdos725Proof

namespace Pairing

/-- $\binom nd^{2n}\binom{n^2}{nd}^{-1}$. -/
noncomputable def regMain (n d : ℕ) : ℝ :=
  (n.choose d : ℝ) ^ (2 * n) / ((n * n).choose (n * d) : ℝ)

/-- $\binom nd^{2n}\binom{n^2}{nd}^{-1}e^{-1/2}$, the asymptotic value of the number of
`d`-regular bipartite graphs on `n + n` vertices. -/
noncomputable def regForm (n d : ℕ) : ℝ := regMain n d * Real.exp (-1 / 2)

theorem regMain_nonneg (n d : ℕ) : 0 ≤ regMain n d := by
  unfold regMain; positivity

theorem regForm_nonneg (n d : ℕ) : 0 ≤ regForm n d :=
  mul_nonneg (regMain_nonneg n d) (Real.exp_pos _).le

theorem choose_eq {q m : ℕ} (h : m ≤ q) :
    (q.choose m : ℝ) = (q : ℝ) ^ m * dprod q m / m.factorial := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose q m
  have h2 : (q.descFactorial m : ℝ) = (m.factorial : ℝ) * (q.choose m : ℝ) := by
    exact_mod_cast h1
  rw [descFactorial_eq h] at h2
  have h3 : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [h2]
  field_simp

theorem real_up {N RF x : ℝ} (hN0 : 0 ≤ N) (hRF0 : 0 ≤ RF) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 512)
    (h4 : N * (1 - 8 * x) ≤ RF * Real.exp (5 * x)) : N - RF ≤ 26 * x * RF := by
  have hx' : x ≤ 1 / 512 := hx
  have h5 : Real.exp (5 * x) * (1 - 5 * x) ≤ 1 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 5 * x) (by linarith) (by linarith)
    rwa [le_div_iff₀ (by linarith)] at h
  have h6 : N * (1 - 13 * x) ≤ RF := by
    have h7 : N * (1 - 13 * x) ≤ N * (1 - 8 * x) * (1 - 5 * x) := by
      have : 0 ≤ N * (x * x) := mul_nonneg hN0 (mul_nonneg hx0 hx0)
      nlinarith
    have h8 : N * (1 - 8 * x) * (1 - 5 * x) ≤ RF * Real.exp (5 * x) * (1 - 5 * x) :=
      mul_le_mul_of_nonneg_right h4 (by linarith)
    have h9 : RF * (Real.exp (5 * x) * (1 - 5 * x)) ≤ RF * 1 :=
      mul_le_mul_of_nonneg_left h5 hRF0
    linarith
  have k : 1 ≤ (1 - 13 * x) * (1 + 26 * x) := by
    have := mul_nonneg hx0 (by linarith : 0 ≤ 1 - 26 * x)
    nlinarith
  have h10 : N * 1 ≤ N * ((1 - 13 * x) * (1 + 26 * x)) := mul_le_mul_of_nonneg_left k hN0
  have h11 : N * (1 - 13 * x) * (1 + 26 * x) ≤ RF * (1 + 26 * x) :=
    mul_le_mul_of_nonneg_right h6 (by linarith)
  linarith

theorem real_lo {N RF x w u : ℝ} (hN0 : 0 ≤ N) (hRF0 : 0 ≤ RF) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 512)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4)
    (g4 : RF * (1 - 2 * x) * (1 - 2 * x - w) ≤ N * (1 + u)) :
    RF * (1 - 4 * x - w - u) ≤ N := by
  have hx' : x ≤ 1 / 512 := hx
  have hw1' : w ≤ 1 / 4 := hw1
  have p1 : 1 - 2 * x - (2 * x + w) ≤ (1 - 2 * x) * (1 - 2 * x - w) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) (by linarith : (0 : ℝ) ≤ 2 * x + w)
    nlinarith
  have p2 : 1 - 4 * x - w - u ≤ (1 - 2 * x) * (1 - 2 * x - w) * (1 - u) := by
    have h1 := mul_le_mul_of_nonneg_right p1 (by linarith : (0 : ℝ) ≤ 1 - u)
    have h2 := mul_nonneg hu0 (by linarith : (0 : ℝ) ≤ 4 * x + w)
    linarith
  have g5 : RF * ((1 - 2 * x) * (1 - 2 * x - w) * (1 - u)) ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right g4 (by linarith : (0 : ℝ) ≤ 1 - u)
    have h2 : N * (1 + u) * (1 - u) ≤ N := by
      have := mul_nonneg hN0 (mul_nonneg hu0 hu0)
      nlinarith
    linarith
  exact (mul_le_mul_of_nonneg_left p2 hRF0).trans g5

variable {n j : ℕ}

/-- `C(n,j)^{2n} / C(n²,nj)` in terms of factorials and the products `dprod`. -/
theorem regMain_eq (hj : 1 ≤ j) (hn : 2 * j ≤ n) :
    regMain n j * ((j.factorial : ℝ) ^ (2 * n) * dprod (n * n) (n * j)) =
      ((n * j).factorial : ℝ) * dprod n j ^ (2 * n) := by
  have hjn : j ≤ n := by omega
  have h2 : 2 * (n * j) ≤ n * n := by nlinarith
  have hd2 : 0 < dprod (n * n) (n * j) := lt_of_lt_of_le (Real.exp_pos _) (le_dprod h2)
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    positivity
  have hp : ((n : ℝ) ^ j) ^ (2 * n) = ((n : ℝ) * n) ^ (n * j) := by
    rw [← pow_mul, ← sq, ← pow_mul]
    congr 1
    ring
  have hP : ((n : ℝ) * n) ^ (n * j) ≠ 0 := by positivity
  have hF : (j.factorial : ℝ) ≠ 0 := by positivity
  have hMf : ((n * j).factorial : ℝ) ≠ 0 := by positivity
  unfold regMain
  rw [choose_eq hjn, choose_eq (Nat.mul_le_mul_left n hjn), div_pow, mul_pow, hp]
  push_cast
  field_simp

/-- **Sparse regular bipartite graphs, explicit form** (paper input `in:lwsparse`, in the range
`512 j³ + 64 j (⌊log₂ n⌋ + 1) ≤ n`, with an explicit error term): the number `N_j` of `j`-regular
bipartite graphs on `n + n` vertices satisfies
`|N_j - F| ≤ (28 j³/n + 4 j (⌊log₂ n⌋ + 1)/n) · F`, `F = C(n,j)^{2n} C(n²,nj)⁻¹ e^{-1/2}`. -/
theorem regGraphs_card_explicit (hj : 1 ≤ j)
    (H : 512 * j ^ 3 + 64 * j * (Nat.log 2 n + 1) ≤ n) :
    |((regGraphs n j).card : ℝ) - regForm n j| ≤
      (28 * (j : ℝ) ^ 3 / n + 4 * j * ((Nat.log 2 n + 1 : ℕ) : ℝ) / n) * regForm n j := by
  obtain ⟨L, hLd⟩ : ∃ L : ℕ, L = Nat.log 2 n + 1 := ⟨_, rfl⟩
  rw [← hLd] at H ⊢
  have hL1n : 1 ≤ L := by omega
  have hj3 : 1 ≤ j ^ 3 := Nat.one_le_pow _ _ hj
  have hjL : L ≤ j * L := Nat.le_mul_of_pos_left L hj
  have H' : 512 * j ^ 3 + 64 * (Nat.log 2 n + 1) ≤ n := by
    rw [← hLd]
    have : 64 * j * L = 64 * (j * L) := by ring
    omega
  have hn : 1 ≤ n := by omega
  have hjn : 2 * j ≤ n := by
    have : j ≤ j ^ 3 := Nat.le_self_pow (by norm_num) j
    omega
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1n
  have hH : 512 * (j : ℝ) ^ 3 + 64 * j * (L : ℝ) ≤ n := by exact_mod_cast H
  have hj0 : (0 : ℝ) < j := by linarith
  have hj30 : (0 : ℝ) < (j : ℝ) ^ 3 := pow_pos hj0 3
  have hjL0 : (0 : ℝ) < (j : ℝ) * L := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  have hj13 : (j : ℝ) ≤ (j : ℝ) ^ 3 := by nlinarith [mul_pos hj0 hj0]
  have h13 : (1 : ℝ) ≤ (j : ℝ) ^ 3 := by linarith
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = (j : ℝ) ^ 3 / n := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v : ℝ, v = (j : ℝ) * L / n := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hxd]; positivity
  have hv0 : 0 ≤ v := by rw [hvd]; positivity
  have hx : x ≤ 1 / 512 := by
    rw [hxd, div_le_iff₀ hn0]
    linarith
  have hv : v ≤ 1 / 64 := by
    rw [hvd, div_le_iff₀ hn0]
    linarith
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = 2 / (n : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hud]; positivity
  have hu : u ≤ 2 * x := by
    rw [hud, hxd, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hjx : (j : ℝ) / (2 * n) ≤ x := by
    rw [hxd, div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  obtain ⟨N, hNd⟩ : ∃ N : ℝ, N = ((regGraphs n j).card : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hNd]; positivity
  obtain ⟨F, hFd⟩ : ∃ F : ℝ, F = (j.factorial : ℝ) ^ (2 * n) := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hFd]; positivity
  obtain ⟨Mf, hMfd⟩ : ∃ Mf : ℝ, Mf = ((n * j).factorial : ℝ) := ⟨_, rfl⟩
  obtain ⟨d1, hd1d⟩ : ∃ d1 : ℝ, d1 = dprod n j ^ (2 * n) := ⟨_, rfl⟩
  obtain ⟨d2, hd2d⟩ : ∃ d2 : ℝ, d2 = dprod (n * n) (n * j) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = regMain n j := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRd]; exact regMain_nonneg n j
  have hR : R * (F * d2) = Mf * d1 := by
    rw [hRd, hFd, hd2d, hMfd, hd1d]
    exact regMain_eq hj hjn
  have ha0 : acl n j 0 = N * F := by
    rw [acl, cls_zero, card_simple, hNd, hFd]
    push_cast
    ring
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = ((j : ℝ) - 1) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ, B1 = (j : ℝ) * ((j : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℝ, A2 = (j : ℝ) ^ 2 / 2 - (j : ℝ) / (2 * n) := ⟨_, rfl⟩
  have hexp : -A2 - lam + B1 = -1 / 2 + (j : ℝ) / (2 * n) := by
    rw [hA2, hlam, hB1]; ring
  have hjn' : j ≤ n := by omega
  have h2M : 2 * (n * j) ≤ n * n := by nlinarith
  -- bounds for the products
  have hd2le : d2 ≤ Real.exp (-A2) := by
    have h := dprod_le (q := n * n) (m := n * j) (Nat.mul_le_mul_left n hjn')
    have e : ((n * j : ℕ) : ℝ) * (((n * j : ℕ) : ℝ) - 1) / 2 / ((n * n : ℕ) : ℝ) = A2 := by
      rw [hA2]; push_cast; field_simp
    rwa [e, ← hd2d] at h
  have hd2ge : Real.exp (-A2 - 2 * x) ≤ d2 := by
    have h := le_dprod (q := n * n) (m := n * j) h2M
    have e : -(((n * j : ℕ) : ℝ) * (((n * j : ℕ) : ℝ) - 1) / 2 / ((n * n : ℕ) : ℝ)) -
        2 * ((n * j : ℕ) : ℝ) ^ 3 / ((n * n : ℕ) : ℝ) ^ 2 = -A2 - 2 * x := by
      rw [hA2, hxd]; push_cast; field_simp
    rwa [e, ← hd2d] at h
  have hdn : 0 ≤ dprod n j := dprod_nonneg hjn'
  have hd10 : 0 ≤ d1 := by rw [hd1d]; exact pow_nonneg hdn _
  have hd1le : d1 ≤ Real.exp (-B1) := by
    have h := pow_le_pow_left₀ hdn (dprod_le (q := n) (m := j) hjn') (2 * n)
    rw [← Real.exp_nat_mul] at h
    have e : ((2 * n : ℕ) : ℝ) * -((j : ℝ) * ((j : ℝ) - 1) / 2 / n) = -B1 := by
      rw [hB1]; push_cast; field_simp
    rwa [e, ← hd1d] at h
  have hd1ge : Real.exp (-B1 - 4 * x) ≤ d1 := by
    have h := pow_le_pow_left₀ (Real.exp_pos _).le (le_dprod (q := n) (m := j) hjn) (2 * n)
    rw [← Real.exp_nat_mul] at h
    have e : ((2 * n : ℕ) : ℝ) *
        (-((j : ℝ) * ((j : ℝ) - 1) / 2 / n) - 2 * (j : ℝ) ^ 3 / (n : ℝ) ^ 2) = -B1 - 4 * x := by
      rw [hB1, hxd]; push_cast; field_simp; ring
    rwa [e, ← hd1d] at h
  obtain ⟨RF, hRFd⟩ : ∃ RF : ℝ, RF = regForm n j := ⟨_, rfl⟩
  have hRF : RF = R * Real.exp (-1 / 2) := by rw [hRFd, hRd, regForm]
  have hRF0 : 0 ≤ RF := by rw [hRFd]; exact regForm_nonneg n j
  -- upper bound for `N`
  have hup : N - RF ≤ 26 * x * RF := by
    have hLB : N * F * (Real.exp lam * (1 - 8 * x)) ≤ Mf := by
      have h := lower_bound hj hn
      have e : 8 * (j : ℝ) ^ 3 / n = 8 * x := by rw [hxd]; ring
      rwa [e, ha0, ← hlam, ← hMfd] at h
    have hc : 0 ≤ Real.exp lam * (1 - 8 * x) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    have h1 : N * (Real.exp lam * (1 - 8 * x)) * Real.exp (-B1 - 4 * x) * F ≤
        R * Real.exp (-A2) * F := by
      calc N * (Real.exp lam * (1 - 8 * x)) * Real.exp (-B1 - 4 * x) * F
          ≤ N * (Real.exp lam * (1 - 8 * x)) * d1 * F :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd1ge (mul_nonneg hN0 hc)) hF0.le
        _ = N * F * (Real.exp lam * (1 - 8 * x)) * d1 := by ring
        _ ≤ Mf * d1 := mul_le_mul_of_nonneg_right hLB hd10
        _ = R * (F * d2) := hR.symm
        _ ≤ R * (F * Real.exp (-A2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2le hF0.le) hR0
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hF0
    have h3 : N * (1 - 8 * x) ≤ R * Real.exp (-A2 + (-lam + B1 + 4 * x)) := by
      have h := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-lam + B1 + 4 * x)).le
      have e1 : Real.exp lam * Real.exp (-B1 - 4 * x) * Real.exp (-lam + B1 + 4 * x) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : lam + (-B1 - 4 * x) + (-lam + B1 + 4 * x) = 0 := by ring
        rw [this, Real.exp_zero]
      have e0 : N * (Real.exp lam * (1 - 8 * x)) * Real.exp (-B1 - 4 * x) *
          Real.exp (-lam + B1 + 4 * x) = N * (1 - 8 * x) *
          (Real.exp lam * Real.exp (-B1 - 4 * x) * Real.exp (-lam + B1 + 4 * x)) := by ring
      rwa [e0, e1, mul_one, mul_assoc R, ← Real.exp_add] at h
    have h4 : N * (1 - 8 * x) ≤ RF * Real.exp (5 * x) := by
      have e : Real.exp (-A2 + (-lam + B1 + 4 * x)) ≤ Real.exp (-1 / 2) * Real.exp (5 * x) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith
      calc N * (1 - 8 * x) ≤ R * Real.exp (-A2 + (-lam + B1 + 4 * x)) := h3
        _ ≤ R * (Real.exp (-1 / 2) * Real.exp (5 * x)) := mul_le_mul_of_nonneg_left e hR0
        _ = _ := by rw [hRF]; ring
    exact real_up hN0 hRF0 hx0 hx h4
  -- lower bound for `N`
  have hlo : -((28 * x + 4 * v) * RF) ≤ N - RF := by
    obtain ⟨w, hwd⟩ : ∃ w : ℝ, w = 22 * x + 4 * v := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by rw [hwd]; linarith
    have hw1 : w ≤ 1 / 4 := by rw [hwd]; linarith
    have hUB : Mf * (1 - 2 * x) ≤ N * F * (Real.exp (lam + w) * (1 + u)) := by
      have h := upper_bound hj H'
      have e : 2 * (j : ℝ) ^ 3 / n = 2 * x := by rw [hxd]; ring
      have e' : (22 * (j : ℝ) ^ 3 + 4 * j * ((Nat.log 2 n + 1 : ℕ) : ℝ)) / n = w := by
        rw [hwd, hxd, hvd, ← hLd]; ring
      rwa [e, e', ha0, ← hlam, ← hMfd, ← hud] at h
    have hc : 0 ≤ N * F * (Real.exp (lam + w) * (1 + u)) :=
      mul_nonneg (mul_nonneg hN0 hF0.le) (mul_nonneg (Real.exp_pos _).le (by linarith))
    have hc' : 0 ≤ R * (1 - 2 * x) := mul_nonneg hR0 (by linarith)
    have g1 : R * (1 - 2 * x) * Real.exp (-A2 - 2 * x) * F ≤
        N * (Real.exp (lam + w) * (1 + u)) * Real.exp (-B1) * F := by
      calc R * (1 - 2 * x) * Real.exp (-A2 - 2 * x) * F
          ≤ R * (1 - 2 * x) * d2 * F :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2ge hc') hF0.le
        _ = R * (F * d2) * (1 - 2 * x) := by ring
        _ = Mf * (1 - 2 * x) * d1 := by rw [hR]; ring
        _ ≤ N * F * (Real.exp (lam + w) * (1 + u)) * d1 :=
            mul_le_mul_of_nonneg_right hUB hd10
        _ ≤ N * F * (Real.exp (lam + w) * (1 + u)) * Real.exp (-B1) :=
            mul_le_mul_of_nonneg_left hd1le hc
        _ = _ := by ring
    have g2 := le_of_mul_le_mul_right g1 hF0
    have g3 : R * (1 - 2 * x) * Real.exp (-A2 - 2 * x + (-lam - w + B1)) ≤ N * (1 + u) := by
      have h := mul_le_mul_of_nonneg_right g2 (Real.exp_pos (-lam - w + B1)).le
      have e1 : Real.exp (lam + w) * Real.exp (-B1) * Real.exp (-lam - w + B1) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have : lam + w + -B1 + (-lam - w + B1) = 0 := by ring
        rw [this, Real.exp_zero]
      have e0 : N * (Real.exp (lam + w) * (1 + u)) * Real.exp (-B1) *
          Real.exp (-lam - w + B1) = N * (1 + u) *
          (Real.exp (lam + w) * Real.exp (-B1) * Real.exp (-lam - w + B1)) := by ring
      rwa [e0, e1, mul_one, mul_assoc (R * (1 - 2 * x)), ← Real.exp_add] at h
    have g4 : RF * (1 - 2 * x) * (1 - 2 * x - w) ≤ N * (1 + u) := by
      have e : Real.exp (-1 / 2) * (1 - 2 * x - w) ≤
          Real.exp (-A2 - 2 * x + (-lam - w + B1)) := by
        have h1 : 1 - 2 * x - w ≤ Real.exp (-2 * x - w) := by
          have := Real.add_one_le_exp (-2 * x - w)
          linarith
        have h2 : Real.exp (-1 / 2) * Real.exp (-2 * x - w) ≤
            Real.exp (-A2 - 2 * x + (-lam - w + B1)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have : (0 : ℝ) ≤ (j : ℝ) / (2 * n) := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2
      calc RF * (1 - 2 * x) * (1 - 2 * x - w)
          = R * (1 - 2 * x) * (Real.exp (-1 / 2) * (1 - 2 * x - w)) := by rw [hRF]; ring
        _ ≤ R * (1 - 2 * x) * Real.exp (-A2 - 2 * x + (-lam - w + B1)) :=
            mul_le_mul_of_nonneg_left e hc'
        _ ≤ N * (1 + u) := g3
    have g6 : RF * (1 - 4 * x - w - u) ≤ N :=
      real_lo hN0 hRF0 hx0 hx hw0 hw1 hu0 (by linarith) g4
    have g7 : RF * (1 - 28 * x - 4 * v) ≤ RF * (1 - 4 * x - w - u) :=
      mul_le_mul_of_nonneg_left (by rw [hwd]; linarith) hRF0
    linarith
  have hgoal : (28 * (j : ℝ) ^ 3 / n + 4 * j * (L : ℝ) / n) * RF = (28 * x + 4 * v) * RF := by
    rw [hxd, hvd]; ring
  rw [← hNd, ← hRFd, hgoal, abs_le]
  refine ⟨hlo, ?_⟩
  have : 26 * x * RF ≤ (28 * x + 4 * v) * RF :=
    mul_le_mul_of_nonneg_right (by linarith) hRF0
  linarith

/-- **Sparse regular bipartite graphs** (paper input `in:lwsparse`, Liebenau–Wormald
Theorem 1.3, regular case; used in Lemma `lem:Nj`): for `0 < ε < 1/2` and every sequence
`j(n) ≥ 1` with `j⁴ = o(n^{1-ε})`,
`N_j = C(n,j)^{2n} C(n²,nj)⁻¹ e^{-1/2} (1 + θ_n)` with `|θ_n| ≤ C (j⁴ n^{ε-1} + n^{ε-1/2})`
for all large `n`.  The statement is the body of the definition `RegCountSparse`. -/
theorem regGraphs_card_sparse :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ j : ℕ → ℕ, (∀ n, 1 ≤ j n) →
      Tendsto (fun n ↦ (j n : ℝ) ^ 4 / (n : ℝ) ^ (1 - ε)) atTop (𝓝 0) →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
        |((regGraphs n (j n)).card : ℝ) - regForm n (j n)|
          ≤ C * ((j n : ℝ) ^ 4 * (n : ℝ) ^ (ε - 1) + (n : ℝ) ^ (ε - 1 / 2)) * regForm n (j n) := by
  intro ε hε _ j hj ht
  obtain ⟨c0, hc0d⟩ : ∃ c0 : ℝ, c0 = 4 / ε + 1 := ⟨_, rfl⟩
  have hc0 : 1 ≤ c0 := by
    rw [hc0d]
    have : 0 < 4 / ε := by positivity
    linarith
  refine ⟨28 + 4 * c0, ?_⟩
  have e1 : ∀ᶠ n : ℕ in atTop, (j n : ℝ) ^ 4 / (n : ℝ) ^ (1 - ε) < 1 :=
    (tendsto_order.1 ht).2 1 one_pos
  have t2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(ε / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
  have e2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(ε / 2)) < 1 / (512 + 64 * c0) :=
    (tendsto_order.1 t2).2 _ (by positivity)
  filter_upwards [e1, e2, eventually_ge_atTop 1] with n h1 h2 hn1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hj1 : (1 : ℝ) ≤ j n := by exact_mod_cast hj n
  have hj0 : (0 : ℝ) < j n := by linarith
  have hj14 : (j n : ℝ) ≤ (j n : ℝ) ^ 4 := by
    have := pow_le_pow_right₀ hj1 (show 1 ≤ 4 by norm_num)
    simpa using this
  have hj34 : (j n : ℝ) ^ 3 ≤ (j n : ℝ) ^ 4 := pow_le_pow_right₀ hj1 (by norm_num)
  have hjn : (j n : ℝ) ^ 4 < (n : ℝ) ^ (1 - ε) :=
    (div_lt_one (Real.rpow_pos_of_pos hn0 _)).mp h1
  obtain ⟨L, hLd⟩ : ∃ L : ℕ, L = Nat.log 2 n + 1 := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = (n : ℝ) ^ (ε / 2) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hEd]; exact Real.one_le_rpow hn (by linarith)
  have hL : (L : ℝ) ≤ c0 * E := by
    have h3 : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.logb 2 n := by
      have := Real.natLog_le_logb n 2
      simpa using this
    have h4 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg hn
    have h5 : Real.logb 2 n ≤ 2 * Real.log n := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      nlinarith
    have h6 : Real.log n ≤ E / (ε / 2) := by
      rw [hEd]; exact Real.log_le_rpow_div hn0.le (by linarith)
    have h7 : E / (ε / 2) = 2 / ε * E := by field_simp
    have h8 : (L : ℝ) = (Nat.log 2 n : ℕ) + 1 := by rw [hLd]; push_cast; ring
    have h9 : c0 * E = 2 * (2 / ε * E) + E := by rw [hc0d]; ring
    linarith
  have hEP : (n : ℝ) ^ (1 - ε) * E ≤ n * (n : ℝ) ^ (-(ε / 2)) := by
    have h3 : (n : ℝ) ^ (1 - ε) * E = (n : ℝ) ^ (1 - ε + ε / 2) := by
      rw [hEd, ← Real.rpow_add hn0]
    have h4 : (n : ℝ) * (n : ℝ) ^ (-(ε / 2)) = (n : ℝ) ^ (1 + -(ε / 2)) := by
      rw [Real.rpow_add hn0, Real.rpow_one]
    rw [h3, h4]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hP0 : 0 < (n : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hn0 _
  have H : 512 * j n ^ 3 + 64 * j n * (Nat.log 2 n + 1) ≤ n := by
    rw [← hLd]
    have h3 : (j n : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - ε) * E := by nlinarith
    have h4 : (j n : ℝ) * L ≤ c0 * ((n : ℝ) ^ (1 - ε) * E) := by
      have h5 : (j n : ℝ) * L ≤ (n : ℝ) ^ (1 - ε) * (c0 * E) :=
        mul_le_mul (by linarith) hL (by positivity) hP0.le
      linarith
    have h6 : (512 + 64 * c0) * (n : ℝ) ^ (-(ε / 2)) ≤ 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < 512 + 64 * c0)).mp h2
      linarith
    have h7 : (512 + 64 * c0) * ((n : ℝ) * (n : ℝ) ^ (-(ε / 2))) ≤ n := by
      have := mul_le_mul_of_nonneg_left h6 hn0.le
      linarith
    have h8 : (512 + 64 * c0) * ((n : ℝ) ^ (1 - ε) * E) ≤
        (512 + 64 * c0) * ((n : ℝ) * (n : ℝ) ^ (-(ε / 2))) :=
      mul_le_mul_of_nonneg_left hEP (by positivity)
    have h9 : (512 : ℝ) * (j n : ℝ) ^ 3 + 64 * (j n : ℝ) * (L : ℝ) ≤ n := by linarith
    exact_mod_cast h9
  refine (regGraphs_card_explicit (hj n) H).trans
    (mul_le_mul_of_nonneg_right ?_ (regForm_nonneg _ _))
  rw [← hLd]
  obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = (n : ℝ) ^ (ε - 1) := ⟨_, rfl⟩
  have hQ1 : (n : ℝ)⁻¹ ≤ Q := by
    rw [hQd, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hQ2 : E * (n : ℝ)⁻¹ ≤ Q := by
    rw [hQd, hEd, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hS0 : 0 ≤ (n : ℝ) ^ (ε - 1 / 2) := Real.rpow_nonneg hn0.le _
  have hi0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
  have hj40 : 0 ≤ (j n : ℝ) ^ 4 := by positivity
  have k1 : (j n : ℝ) ^ 3 * (n : ℝ)⁻¹ ≤ (j n : ℝ) ^ 4 * Q :=
    mul_le_mul hj34 hQ1 hi0 hj40
  have k2 : (j n : ℝ) * (L : ℝ) * (n : ℝ)⁻¹ ≤ c0 * ((j n : ℝ) ^ 4 * Q) := by
    have h3 : (j n : ℝ) * (L : ℝ) ≤ (j n : ℝ) ^ 4 * (c0 * E) :=
      mul_le_mul hj14 hL (by positivity) hj40
    have h4 := mul_le_mul_of_nonneg_right h3 hi0
    have h5 : (j n : ℝ) ^ 4 * c0 * (E * (n : ℝ)⁻¹) ≤ (j n : ℝ) ^ 4 * c0 * Q :=
      mul_le_mul_of_nonneg_left hQ2 (by positivity)
    linarith
  rw [← hQd]
  have k3 : 28 * (j n : ℝ) ^ 3 / n + 4 * (j n : ℝ) * (L : ℝ) / n =
      28 * ((j n : ℝ) ^ 3 * (n : ℝ)⁻¹) + 4 * ((j n : ℝ) * (L : ℝ) * (n : ℝ)⁻¹) := by
    field_simp
  have k4 : 0 ≤ (28 + 4 * c0) * (n : ℝ) ^ (ε - 1 / 2) := by positivity
  rw [k3]
  linarith

end Pairing

end Erdos725Proof
