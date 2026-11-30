import Erdos725Proof.RegSwitchCount
import Erdos725Proof.RegSum

/-!
# The number of simple pairings

Real-number consequences of the switching inequalities of `RegSwitchCount.lean`, obtained with
the summation lemmas of `RegSum.lean`.  With `M = n j` points on each side and
`a₀ = (cls n j 0).card` the number of simple pairings, we prove for `j ≥ 1` and
`512 j³ + 64 (⌊log₂ n⌋ + 1) ≤ n`:

* `lower_bound`: `a₀ · e^{(j-1)²/2} · (1 - 8 j³/n) ≤ M!`;
* `upper_bound`: `M! · (1 - 2 j³/n) ≤ a₀ · e^{(j-1)²/2 + (22 j³ + 4 j (⌊log₂ n⌋+1))/n} · (1 + 2/n)`.

The file also contains elementary bounds for the product `∏_{i<m} (1 - i/q)`, which is the ratio
`q (q-1) ⋯ (q-m+1) / q^m`.  These are steps in the proof of the sparse case of the asymptotic
count of regular bipartite graphs (paper input `in:lwsparse`, used in Lemma `lem:Nj`).
-/

open Finset

namespace Erdos725Proof

namespace Pairing

/- ### The product `∏_{i<m} (1 - i/q)` -/

/-- `∏_{i<m} (1 - i/q)`. -/
noncomputable def dprod (q m : ℕ) : ℝ := ∏ i ∈ range m, (1 - (i : ℝ) / q)

theorem descFactorial_eq {q m : ℕ} (h : m ≤ q) :
    (q.descFactorial m : ℝ) = (q : ℝ) ^ m * dprod q m := by
  have e : (q : ℝ) ^ m = ∏ _i ∈ range m, (q : ℝ) := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, e, dprod, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have hi' : i < q := lt_of_lt_of_le (mem_range.mp hi) h
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := by omega
    positivity
  rw [Nat.cast_sub hi'.le]
  field_simp

theorem sum_range_cast (m : ℕ) : ∑ i ∈ range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem dprod_nonneg {q m : ℕ} (h : m ≤ q) : 0 ≤ dprod q m := by
  refine prod_nonneg fun i hi ↦ ?_
  have hi' : i < q := lt_of_lt_of_le (mem_range.mp hi) h
  have hq : (0 : ℝ) < q := by
    have : 0 < q := by omega
    positivity
  rw [sub_nonneg, div_le_one hq]
  exact_mod_cast hi'.le

theorem dprod_le {q m : ℕ} (h : m ≤ q) :
    dprod q m ≤ Real.exp (-((m : ℝ) * ((m : ℝ) - 1) / 2 / q)) := by
  calc dprod q m ≤ ∏ i ∈ range m, Real.exp (-((i : ℝ) / q)) := by
        refine prod_le_prod (fun i hi ↦ ?_) fun i _ ↦ Real.one_sub_le_exp_neg _
        have hi' : i < q := lt_of_lt_of_le (mem_range.mp hi) h
        have hq : (0 : ℝ) < q := by
          have : 0 < q := by omega
          positivity
        rw [sub_nonneg, div_le_one hq]
        exact_mod_cast hi'.le
    _ = Real.exp (∑ i ∈ range m, -((i : ℝ) / q)) := (Real.exp_sum _ _).symm
    _ = _ := by rw [sum_neg_distrib, ← sum_div, sum_range_cast]

theorem exp_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  have h2 : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) := by
    have h3 := Real.add_one_le_exp (x + 2 * x ^ 2)
    have h4 : (1 - x) * (x + 2 * x ^ 2 + 1) ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    nlinarith [h0]
  have h6 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.exp_pos (x + 2 * x ^ 2)).le)
  rwa [mul_one, mul_comm (1 - x), inv_mul_cancel_left₀ (Real.exp_pos _).ne', ← Real.exp_neg]
    at h6

theorem le_dprod {q m : ℕ} (h : 2 * m ≤ q) :
    Real.exp (-((m : ℝ) * ((m : ℝ) - 1) / 2 / q) - 2 * (m : ℝ) ^ 3 / (q : ℝ) ^ 2) ≤
      dprod q m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dprod]
  have hq : (0 : ℝ) < q := by
    have : 0 < q := by omega
    positivity
  calc Real.exp (-((m : ℝ) * ((m : ℝ) - 1) / 2 / q) - 2 * (m : ℝ) ^ 3 / (q : ℝ) ^ 2)
      ≤ Real.exp (∑ i ∈ range m, -((i : ℝ) / q + 2 * ((i : ℝ) / q) ^ 2)) := by
        rw [Real.exp_le_exp]
        have h1 : ∑ i ∈ range m, (-((i : ℝ) / q) - 2 * (m : ℝ) ^ 2 / (q : ℝ) ^ 2) ≤
            ∑ i ∈ range m, -((i : ℝ) / q + 2 * ((i : ℝ) / q) ^ 2) := by
          refine sum_le_sum fun i hi ↦ ?_
          have hi' : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hi).le
          have h2 : ((i : ℝ) / q) ^ 2 ≤ (m : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
            rw [div_pow]
            gcongr
          have h3 : 2 * (m : ℝ) ^ 2 / (q : ℝ) ^ 2 = 2 * ((m : ℝ) ^ 2 / (q : ℝ) ^ 2) := by ring
          linarith
        refine le_trans (le_of_eq ?_) h1
        rw [sum_sub_distrib, sum_neg_distrib, ← sum_div, sum_range_cast, sum_const, card_range,
          nsmul_eq_mul]
        ring
    _ = ∏ i ∈ range m, Real.exp (-((i : ℝ) / q + 2 * ((i : ℝ) / q) ^ 2)) := Real.exp_sum _ _
    _ ≤ dprod q m := by
        refine prod_le_prod (fun i _ ↦ (Real.exp_pos _).le) fun i hi ↦ ?_
        refine exp_le_one_sub (by positivity) ?_
        rw [div_le_iff₀ hq]
        have h1 : 2 * i ≤ q := by
          have := mem_range.mp hi
          omega
        have h2 : (2 : ℝ) * i ≤ q := by exact_mod_cast h1
        linarith

/- ### Real forms of the switching inequalities -/

theorem cast_sub_le (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]
    exact_mod_cast h

theorem cast_ineq0 {A X Y R : ℕ} (h : A * (X - Y) ≤ R) : (A : ℝ) * ((X : ℝ) - Y) ≤ R := by
  have h1 : (A : ℝ) * ((X - Y : ℕ) : ℝ) ≤ R := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (cast_sub_le X Y) (Nat.cast_nonneg A)).trans h1

theorem cast_ineq1 {A c X Y R : ℕ} (h : A * (c * (X - Y)) ≤ R) :
    (A : ℝ) * ((c : ℝ) * ((X : ℝ) - Y)) ≤ R := by
  have h1 : (A : ℝ) * ((c : ℝ) * ((X - Y : ℕ) : ℝ)) ≤ R := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cast_sub_le X Y)
    (Nat.cast_nonneg c)) (Nat.cast_nonneg A)).trans h1

variable {n j : ℕ}

/-- The number of pairings with exactly `d` double edges and no triple edge, as a real number. -/
noncomputable def acl (n j d : ℕ) : ℝ := ((cls n j d).card : ℝ)

theorem acl_nonneg (d : ℕ) : 0 ≤ acl n j d := Nat.cast_nonneg _

theorem pred_cast (hj : 1 ≤ j) : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
  rw [Nat.cast_sub hj, Nat.cast_one]

/-- Real form of `switch_lower`. -/
theorem real_lower (hj : 1 ≤ j) (hn : 1 ≤ n) (d : ℕ) :
    acl n j d * (((j : ℝ) - 1) ^ 2 * ((n : ℝ) * j - (8 * d + 3 * (j : ℝ) ^ 2))) ≤
      acl n j (d + 1) * (2 * ((d : ℝ) + 1) * ((n : ℝ) * j)) := by
  have h := cast_ineq0 (switch_lower (n := n) (j := j) d)
  push_cast [pred_cast hj] at h
  have hM : (0 : ℝ) < (n : ℝ) * j := by positivity
  refine le_of_mul_le_mul_right ?_ hM
  unfold acl
  linarith [h]

/-- Real form of `switch_upper` (slightly weakened: `4 j² + 2 j ≤ 6 j²`). -/
theorem real_upper (hj : 1 ≤ j) (hn : 1 ≤ n) (d : ℕ) :
    acl n j (d + 1) *
        (2 * ((d : ℝ) + 1) * ((n : ℝ) * j - (4 * ((d : ℝ) + 1) + 6 * (j : ℝ) ^ 2))) ≤
      acl n j d * ((n : ℝ) * j * ((j : ℝ) - 1) ^ 2) := by
  have h := cast_ineq1 (switch_upper (n := n) (j := j) d)
  push_cast [pred_cast hj] at h
  have hM : (0 : ℝ) < (n : ℝ) * j := by positivity
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjs : 0 ≤ 2 * (j : ℝ) ^ 2 - 2 * j := by nlinarith
  have t := mul_nonneg (mul_nonneg (acl_nonneg (n := n) (j := j) (d + 1))
    (by positivity : (0 : ℝ) ≤ 2 * ((d : ℝ) + 1))) (mul_nonneg hM.le hjs)
  refine le_of_mul_le_mul_right ?_ hM
  unfold acl at t ⊢
  linarith [h, t]

/-- Real form of `switch_tail`. -/
theorem real_tail (d : ℕ) :
    acl n j (d + 2) * (4 * ((d : ℝ) + 2) * ((d : ℝ) + 2 - (j : ℝ) ^ 2)) ≤
      acl n j d * ((n : ℝ) * j * (j : ℝ) ^ 2) := by
  have h := cast_ineq1 (switch_tail (n := n) (j := j) d)
  push_cast at h
  unfold acl
  linarith [h]

/- ### The two bounds for the number of simple pairings -/

/-- **Lower bound for `M!/a₀`.**  `a₀ · e^{(j-1)²/2} · (1 - 8 j³/n) ≤ (n j)!`. -/
theorem lower_bound (hj : 1 ≤ j) (hn : 1 ≤ n) :
    acl n j 0 * (Real.exp (((j : ℝ) - 1) ^ 2 / 2) * (1 - 8 * (j : ℝ) ^ 3 / n)) ≤
      ((n * j).factorial : ℝ) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM : (0 : ℝ) < (n : ℝ) * j := by positivity
  set κ : ℝ := ((j : ℝ) - 1) ^ 2 with hκd
  set s : ℝ := (j : ℝ) ^ 2 with hsd
  have hκ : 0 ≤ κ := sq_nonneg _
  have hκs : κ ≤ s := by rw [hκd, hsd]; nlinarith
  have hs1 : 1 ≤ s := by rw [hsd]; nlinarith
  have h := RegSum.sum_lower hM hκ (by linarith) (acl_nonneg (n := n) (j := j))
    (real_lower hj hn) (n * j) (by push_cast; exact le_rfl)
  have htot : ∑ d ∈ range (n * j + 1), acl n j d ≤ ((n * j).factorial : ℝ) := by
    have h1 := card_perm_eq (n := n) (j := j)
    have h2 : ((n * j).factorial : ℝ) =
        ∑ d ∈ range (n * j + 1), acl n j d + ((trip n j).card : ℝ) := by
      unfold acl
      exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((trip n j).card : ℝ) := Nat.cast_nonneg _
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (acl_nonneg 0)) (h.trans htot)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hE : 8 * (κ / 2) ^ 2 + (8 + 3 * s) * (κ / 2) ≤ 8 * s ^ 2 := by
    have h1 : κ * κ ≤ s * s := mul_self_le_mul_self hκ hκs
    have h2 : s * κ ≤ s * s := mul_le_mul_of_nonneg_left hκs (by linarith)
    have h3 : s ≤ s * s := by nlinarith
    nlinarith
  have hE' : (8 * (κ / 2) ^ 2 + (8 + 3 * s) * (κ / 2)) / ((n : ℝ) * j) ≤
      8 * (j : ℝ) ^ 3 / n := by
    rw [div_le_div_iff₀ hM (by linarith)]
    have h4 : 8 * s ^ 2 * (n : ℝ) = 8 * (j : ℝ) ^ 3 * ((n : ℝ) * j) := by rw [hsd]; ring
    have h5 := mul_le_mul_of_nonneg_right hE (by linarith : (0 : ℝ) ≤ n)
    linarith
  linarith

/-- **Upper bound for `M!/a₀`.**  If `512 j³ + 64 (⌊log₂ n⌋ + 1) ≤ n` then
`(n j)! · (1 - 2 j³/n) ≤ a₀ · e^{(j-1)²/2 + (22 j³ + 4 j (⌊log₂ n⌋+1))/n} · (1 + 2/n)`. -/
theorem upper_bound (hj : 1 ≤ j) (H : 512 * j ^ 3 + 64 * (Nat.log 2 n + 1) ≤ n) :
    ((n * j).factorial : ℝ) * (1 - 2 * (j : ℝ) ^ 3 / n) ≤
      acl n j 0 * (Real.exp (((j : ℝ) - 1) ^ 2 / 2 +
        (22 * (j : ℝ) ^ 3 + 4 * j * ((Nat.log 2 n + 1 : ℕ) : ℝ)) / n) * (1 + 2 / (n : ℝ))) := by
  set L : ℕ := Nat.log 2 n + 1 with hLd
  have hj3 : 1 ≤ j ^ 3 := Nat.one_le_pow _ _ hj
  have hn : 1 ≤ n := by omega
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hL1 : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := by omega
    exact_mod_cast this
  have hH : 512 * (j : ℝ) ^ 3 + 64 * (L : ℝ) ≤ n := by exact_mod_cast H
  have hn0 : (0 : ℝ) < n := by linarith [pow_pos (by linarith : (0 : ℝ) < j) 3]
  have hj2 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have hj23 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 3 := by nlinarith
  have hM : (0 : ℝ) < (n : ℝ) * j := by positivity
  have hnM : (n : ℝ) ≤ (n : ℝ) * j := by nlinarith
  set κ : ℝ := ((j : ℝ) - 1) ^ 2 with hκd
  set s : ℝ := (j : ℝ) ^ 2 with hsd
  have hκ : 0 ≤ κ := sq_nonneg _
  have hκs : κ ≤ s := by rw [hκd, hsd]; nlinarith
  set y : ℝ := (22 * s + 4 * L) / ((n : ℝ) * j) with hyd
  have hyM : y * ((n : ℝ) * j) = 22 * s + 4 * L := div_mul_cancel₀ _ hM.ne'
  have hy0 : 0 ≤ y := by rw [hyd]; positivity
  have hy : y ≤ 1 / 2 := by
    rw [hyd, div_le_iff₀ hM]
    linarith
  set D : ℕ := 4 * j ^ 2 + L with hDd
  have hDc : (D : ℝ) = 4 * s + L := by rw [hDd, hsd]; push_cast; ring
  set w : ℝ := (22 * (j : ℝ) ^ 3 + 4 * j * (L : ℝ)) / n with hwd
  have hsy : s * y = w := by
    rw [hyd, hwd, hsd]
    field_simp
  set x' : ℝ := κ / 2 / (1 - y) with hx'd
  have hx'0 : 0 ≤ x' := div_nonneg (by linarith) (by linarith)
  have hx'1 : x' ≤ κ / 2 + w := by
    have h1 : x' ≤ κ / 2 * (1 + 2 * y) := by
      rw [hx'd, div_le_iff₀ (by linarith)]
      have := mul_nonneg hκ (mul_nonneg hy0 (by linarith : 0 ≤ 1 - 2 * y))
      nlinarith
    have h2 : κ * y ≤ s * y := mul_le_mul_of_nonneg_right hκs hy0
    linarith
  have hx'2 : 4 * x' ≤ ((4 * j ^ 2 : ℕ) : ℝ) := by
    have h1 : x' ≤ κ := by
      rw [hx'd, div_le_iff₀ (by linarith)]
      nlinarith
    push_cast
    linarith
  have hsum := RegSum.sum_upper hM hκ hκs (acl_nonneg (n := n) (j := j)) (real_upper hj hn)
    real_tail D y (by linarith) (by rw [hyM, hDc]; linarith) (by rw [hDc]; linarith)
    (by rw [hDc]; linarith) (by linarith) (n * j + 1)
  have hpf := RegSum.pf_le hx'0 (4 * j ^ 2) L hx'2
  have h4L : (n : ℝ) ≤ (4 : ℝ) ^ L := by
    have h1 : n < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two n
    have h2 : 2 ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by norm_num) L
    have h3 : n ≤ 4 ^ L := by omega
    exact_mod_cast h3
  have hpf' : RegSum.pf x' D ≤ Real.exp x' / n :=
    hpf.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le hn0 h4L)
  have hex : Real.exp x' ≤ Real.exp (κ / 2 + w) := Real.exp_le_exp.mpr hx'1
  have hS : ∑ d ∈ range (n * j + 1), acl n j d ≤
      acl n j 0 * (Real.exp (κ / 2 + w) * (1 + 2 / (n : ℝ))) := by
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (acl_nonneg 0))
    have h1 : Real.exp x' + 2 * RegSum.pf x' D ≤ Real.exp x' * (1 + 2 / (n : ℝ)) := by
      have : Real.exp x' * (1 + 2 / (n : ℝ)) = Real.exp x' + 2 * (Real.exp x' / n) := by ring
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hex (by positivity))
  -- triple edges
  set T : ℝ := ((trip n j).card : ℝ) with hTd
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have htot : ((n * j).factorial : ℝ) = ∑ d ∈ range (n * j + 1), acl n j d + T := by
    have h1 := card_perm_eq (n := n) (j := j)
    unfold acl
    rw [hTd]
    exact_mod_cast h1
  have hM4 : 4 ≤ n * j := by
    have : n ≤ n * j := Nat.le_mul_of_pos_right n hj
    omega
  have htr : T * (((n : ℝ) * j - 3) * ((n : ℝ) * j - 4)) ≤
      ((n * j).factorial : ℝ) * ((n : ℝ) * j * (((j : ℝ) - 1) ^ 2 * ((j : ℝ) - 1) ^ 2)) := by
    have h1 := triple_bound (n := n) (j := j)
    have h2 : (((trip n j).card * ((n * j - 3) * (n * j - 4)) : ℕ) : ℝ) ≤
        (((n * j).factorial * (n * j * ((j - 1) * (j - 1) * ((j - 1) * (j - 1)))) : ℕ) : ℝ) :=
      by exact_mod_cast h1
    push_cast [Nat.cast_sub (show 3 ≤ n * j by omega), Nat.cast_sub hM4, pred_cast hj] at h2
    rw [hTd]
    linarith [h2]
  have hMf : (0 : ℝ) ≤ ((n * j).factorial : ℝ) := Nat.cast_nonneg _
  have hT : T ≤ ((n * j).factorial : ℝ) * (2 * (j : ℝ) ^ 3 / n) := by
    have hM24 : (24 : ℝ) ≤ (n : ℝ) * j := by linarith [pow_pos (by linarith : (0 : ℝ) < j) 3]
    have h1 : (n : ℝ) * j * ((n : ℝ) * j) / 2 ≤ ((n : ℝ) * j - 3) * ((n : ℝ) * j - 4) := by
      nlinarith
    have h2 : κ * κ ≤ s * s := mul_self_le_mul_self hκ hκs
    have h3 : T * ((n : ℝ) * j * ((n : ℝ) * j) / 2) ≤
        ((n * j).factorial : ℝ) * ((n : ℝ) * j * (s * s)) :=
      (mul_le_mul_of_nonneg_left h1 hT0).trans (htr.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hM.le) hMf))
    have h4 : ((n * j).factorial : ℝ) * ((n : ℝ) * j * (s * s)) =
        ((n * j).factorial : ℝ) * (2 * (j : ℝ) ^ 3 / n) * ((n : ℝ) * j * ((n : ℝ) * j) / 2) := by
      rw [hsd]
      field_simp
    rw [h4] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  linarith

end Pairing

end Erdos725Proof
