import Erdos725Proof.Latala
import Erdos725Proof.Talagrand

/-!
# The operator norm of a centred random `0`–`1` matrix: step (3) of Lemma `lem:S`

Let `A` be the random `n × n` matrix whose entries are independent and equal to `1` with
probability `p` and to `0` with probability `1 - p`, and let `J` be the all-ones matrix. Step (3)
of the proof of Lemma `lem:S` (spectral gap of the leftover graph) claims that
`P(‖A - pJ‖ > 4 √n ln n) ≤ exp(-3 n ln² n)` for large `n`, from Inputs `in:latala` and
`in:talagrand`. This file proves it for `n ≥ e¹²`, from `Latala.lean` (the median of `‖A - pJ‖` is
at most `6 √n`) and `Talagrand.lean`.

* `l2_opNorm_le_sqrt_sum_sq`: the operator norm is at most the Frobenius norm;
* `convexOn_norm_centred`, `abs_norm_centred_sub_le`: `x ↦ ‖x - pJ‖` is convex and `1`-Lipschitz
  for the Euclidean norm of the entries;
* `prob_bernoulli_opNorm_ge_le`: `P(‖A - pJ‖ ≥ 6 √n + t) ≤ 2 exp(-t² / 4)`;
* `prob_bernoulli_opNorm_ge_le_exp`: `P(‖A - pJ‖ ≥ 4 √n ln n) ≤ exp(-3 n ln² n)` for `n ≥ e¹²`.

The probability space is `n × n → Bool` with the product weight of `bern p`, as in
`TalagrandDistance.lean`; `ind b` is the `0`–`1` value of `b : Bool`, and `centred p x` is the
matrix with entries `x (i, j) - p`.
-/

set_option linter.unusedSectionVars false

namespace Erdos725Proof.Latala

open Finset Erdos725Proof.Talagrand

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The `ℓ²` operator norm of a real matrix is at most its Frobenius norm. -/
theorem l2_opNorm_le_sqrt_sum_sq (A : Matrix m n ℝ) :
    ‖A‖ ≤ Real.sqrt (∑ e : m × n, A e.1 e.2 ^ 2) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => A i j) (fun j => x j)

/-- The matrix with entries `x (i, j) - p`, i.e. `x - pJ`. -/
def centred (p : ℝ) (x : m × n → ℝ) : Matrix m n ℝ := Matrix.of fun i j => x (i, j) - p

/-- `x ↦ ‖x - pJ‖` is convex. -/
theorem convexOn_norm_centred (p : ℝ) :
    ConvexOn ℝ (Set.Icc (0 : m × n → ℝ) 1) fun x => ‖centred p x‖ := by
  refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
  have e : centred p (a • x + b • y) = a • centred p x + b • centred p y := by
    ext i j
    simp only [centred, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply]
    linear_combination p * hab
  change ‖centred p (a • x + b • y)‖ ≤ a • ‖centred p x‖ + b • ‖centred p y‖
  rw [e]
  calc ‖a • centred p x + b • centred p y‖ ≤ ‖a • centred p x‖ + ‖b • centred p y‖ :=
        norm_add_le _ _
    _ = a • ‖centred p x‖ + b • ‖centred p y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, smul_eq_mul,
          smul_eq_mul]

/-- `x ↦ ‖x - pJ‖` is `1`-Lipschitz for the Euclidean norm of the entries. -/
theorem abs_norm_centred_sub_le (p : ℝ) (u v : m × n → ℝ) :
    |‖centred p u‖ - ‖centred p v‖| ≤ Real.sqrt (∑ e, (u e - v e) ^ 2) := by
  refine (abs_norm_sub_norm_le _ _).trans ((l2_opNorm_le_sqrt_sum_sq _).trans (le_of_eq ?_))
  simp [centred]

/-- The weight of a Bernoulli variable of parameter `p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The `0`–`1` value of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- **Concentration of `‖A - pJ‖`** (Lemma `lem:S`, step (3)): for the random `0`–`1` matrix `A`
with independent entries of mean `p` (`n` nonempty) and `t ≥ 0`,
`P(‖A - pJ‖ ≥ 6 √n + t) ≤ 2 exp(-t² / 4)`. -/
theorem prob_bernoulli_opNorm_ge_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : 1 ≤ Fintype.card n) {t : ℝ} (ht : 0 ≤ t) :
    prob (fun _ : n × n => bern p)
        {ω | 6 * Real.sqrt (Fintype.card n) + t ≤ ‖centred p fun e => ind (ω e)‖}
      ≤ 2 * Real.exp (-t ^ 2 / 4) := by
  have hq0 : ∀ (_ : n × n) (b : Bool), 0 ≤ bern p b := fun _ b => by
    cases b <;> simp [bern] <;> linarith
  have hq1 : ∀ _ : n × n, ∑ b, bern p b = 1 := fun _ => by simp [bern]
  have hX : ∀ (_ : n × n) (b : Bool), ind b - p ∈ Set.Icc (-p) (-p + 1) := fun _ b => by
    cases b <;> simp [ind]
  have hmean : ∀ _ : n × n, ∑ b, bern p b * (ind b - p) = 0 := fun _ => by
    simp [bern, ind]
    ring
  have hind : ∀ (_ : n × n) (b : Bool), ind b ∈ Set.Icc (0 : ℝ) 1 := fun _ b => by
    cases b <;> simp [ind]
  have hlt := prob_six_sqrt_le_opNorm_lt (X := fun (_ : n × n) b => ind b - p)
    (l := fun _ => -p) hq0 hq1 hX hmean hn
  have hM : 1 / 2 ≤ prob (fun _ : n × n => bern p)
      {ω | (fun x => ‖centred p x‖) (eval (fun _ => ind) ω) ≤ 6 * Real.sqrt (Fintype.card n)} := by
    have hcov : (Set.univ : Set (n × n → Bool))
        ⊆ {ω | (fun x => ‖centred p x‖) (eval (fun _ => ind) ω)
              ≤ 6 * Real.sqrt (Fintype.card n)}
          ∪ {ω | 6 * Real.sqrt (Fintype.card n)
              ≤ ‖randMatrix (fun (_ : n × n) b => ind b - p) ω‖} := fun ω _ => by
      rcases le_total (‖centred p (eval (fun _ => ind) ω)‖) (6 * Real.sqrt (Fintype.card n))
        with h | h
      · exact Or.inl h
      · exact Or.inr h
    have h1 := (prob_mono hq0 hcov).trans (prob_union_le hq0 _ _)
    rw [prob_univ hq1] at h1
    linarith
  exact prob_ge_median_add_le hq0 hq1 hind (convexOn_norm_centred p)
    (fun u _ v _ => abs_norm_centred_sub_le p u v) hM ht

/-- **Lemma `lem:S`, step (3)**: for the random `n × n` `0`–`1` matrix `A` with independent
entries of mean `p` and `n ≥ e¹²`, `P(‖A - pJ‖ ≥ 4 √n ln n) ≤ exp(-3 n ln² n)`. -/
theorem prob_bernoulli_opNorm_ge_le_exp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hn : Real.exp 12 ≤ Fintype.card n) :
    prob (fun _ : n × n => bern p)
        {ω | 4 * Real.sqrt (Fintype.card n) * Real.log (Fintype.card n)
            ≤ ‖centred p fun e => ind (ω e)‖}
      ≤ Real.exp (-3 * Fintype.card n * Real.log (Fintype.card n) ^ 2) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by linarith [Real.add_one_le_exp (12 : ℝ)]
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  have hcard : 1 ≤ Fintype.card n := by exact_mod_cast hN1
  have hL : 12 ≤ Real.log (Fintype.card n) := (Real.le_log_iff_exp_le hN0).2 hn
  have hs := Real.sqrt_nonneg (Fintype.card n : ℝ)
  have hsq := Real.sq_sqrt hN0.le
  set N : ℝ := ((Fintype.card n : ℕ) : ℝ) with hN
  set s := Real.sqrt N with hs'
  set L := Real.log N with hL'
  have ht : 0 ≤ 4 * s * L - 6 * s := by nlinarith
  have h := prob_bernoulli_opNorm_ge_le (n := n) hp0 hp1 hcard ht
  rw [← hN, ← hs'] at h
  have e : 6 * s + (4 * s * L - 6 * s) = 4 * s * L := by ring
  rw [e] at h
  refine h.trans ?_
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (-(4 * s * L - 6 * s) ^ 2 / 4)
      ≤ Real.exp 1 * Real.exp (-(4 * s * L - 6 * s) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (1 + -(4 * s * L - 6 * s) ^ 2 / 4) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-3 * N * L ^ 2) := Real.exp_le_exp.2 (by
        have e2 : (4 * s * L - 6 * s) ^ 2 / 4 = N * (2 * L - 3) ^ 2 := by
          rw [← hsq]
          ring
        have h3 : 9 ≤ L ^ 2 - 12 * L + 9 := by nlinarith
        have h4 : 9 ≤ N * (L ^ 2 - 12 * L + 9) := by nlinarith
        have e3 : -(4 * s * L - 6 * s) ^ 2 / 4 = -(N * (2 * L - 3) ^ 2) := by
          rw [← e2]
          ring
        rw [e3]
        nlinarith)

end Erdos725Proof.Latala
