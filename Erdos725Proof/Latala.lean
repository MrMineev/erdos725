import Erdos725Proof.TalagrandDistance
import Erdos725Proof.LatalaNet

/-!
# The operator norm of a random matrix with independent bounded centred entries

Input `in:latala` of the paper (Latała's bound `E‖X‖ ≤ C₀(…)`) is used once, in Lemma `lem:S`,
for the matrix `A - pJ` of independent centred Bernoulli variables, and only through its
consequences `E‖A - pJ‖ = O(√n)` and `median ‖A - pJ‖ = O(√n)`. This file proves these
consequences with explicit constants, for independent centred entries each taking values in an
interval of length `1`, by an `ε`-net argument and Hoeffding's inequality. Latała's theorem in
its general form (entries with arbitrary second and fourth moments) is **not** proved.

Setting (as in `TalagrandDistance.lean`): `m`, `n` are finite types; for each `e : m × n`,
`α e` is a finite type with probability weights `p e : α e → ℝ`, and `X e : α e → ℝ` is the
entry at `e`. The entries are independent under the product weight `weight p`, and
`prob p A = ∑ ω ∈ A, weight p ω`. The random matrix is `randMatrix X ω`, and `‖·‖` is the `ℓ²`
operator norm of matrices (`Matrix.Norms.L2Operator`).

Main results, for `X e ω ∈ [l e, l e + 1]` and `∑ ω, p e ω * X e ω = 0`:

* `sum_mul_exp_le`: Hoeffding's lemma on a finite probability space;
* `prob_sum_ge_le`: Hoeffding's inequality `P(∑ a_e X_e ≥ s) ≤ exp(-2 s²)` when `∑ a_e² ≤ 1`;
* `prob_opNorm_ge_le`: `P(‖X‖ ≥ t) ≤ 5^(|m| + |n|) exp(-t² / 8)`;
* `prob_six_sqrt_le_opNorm_lt`: `P(‖X‖ ≥ 6 √n) < 1/2` (square case);
* `median_opNorm_le`: every `M` with `P(‖X‖ ≥ M) ≥ 1/2` satisfies `M ≤ 6 √n` (square case);
* `expect_opNorm_le`: `E‖X‖ ≤ 8 √n` (square case).
-/

set_option linter.unusedSectionVars false

namespace Erdos725Proof.Latala

open Finset MeasureTheory ProbabilityTheory Erdos725Proof.Talagrand

/-- **Hoeffding's lemma** on a finite probability space: if `X` has mean zero and values in
`[a, b]` then `E exp X ≤ exp((b - a)² / 8)`. -/
theorem sum_mul_exp_le {α : Type*} [Fintype α] {p : α → ℝ} (hp0 : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) {X : α → ℝ} {a b : ℝ} (hX : ∀ ω, X ω ∈ Set.Icc a b)
    (h0 : ∑ ω, p ω * X ω = 0) :
    ∑ ω, p ω * Real.exp (X ω) ≤ Real.exp ((b - a) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let μ : Measure α := ∑ ω, ENNReal.ofReal (p ω) • Measure.dirac ω
  have hμ : ∀ x, μ.real {x} = p x := by
    intro x
    have : ∀ ω, (Measure.dirac ω) {x} = if ω = x then 1 else 0 := fun ω => by
      rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
      by_cases h : ω = x <;> simp [h]
    simp [μ, Measure.real, this, hp0 x]
  have : IsProbabilityMeasure μ := ⟨by
    simp [μ, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp0 i), hp1]⟩
  have hint : ∀ f : α → ℝ, ∫ ω, f ω ∂μ = ∑ ω, p ω * f ω := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    simp [hμ]
  have hab : a ≤ b := by
    rcases isEmpty_or_nonempty α with h | ⟨⟨ω⟩⟩
    · simp at hp1
    · exact (hX ω).1.trans (hX ω).2
  have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := X) (a := a)
    (b := b) measurable_from_top.aemeasurable (ae_of_all _ hX) (by rw [hint]; exact h0)
  have h := hsg.mgf_le 1
  rw [mgf, hint] at h
  simp only [one_mul] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  {p : ∀ i, α i → ℝ}

/-- The expectation of a product of functions of the coordinates is the product of the
expectations. -/
theorem sum_weight_mul_prod (p : ∀ i, α i → ℝ) (f : ∀ i, α i → ℝ) :
    ∑ x, weight p x * ∏ i, f i (x i) = ∏ i, ∑ ω, p i ω * f i ω := by
  have h := Finset.prod_univ_sum (fun (i : ι) => (Finset.univ : Finset (α i)))
    (fun i ω => p i ω * f i ω)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun x _ => by rw [weight, Finset.prod_mul_distrib]

/-- The union bound for a finite family of events. -/
theorem prob_biUnion_le (hp0 : ∀ i ω, 0 ≤ p i ω) {κ : Type*} (s : Finset κ)
    (S : κ → Set (∀ i, α i)) : prob p (⋃ k ∈ s, S k) ≤ ∑ k ∈ s, prob p (S k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    exact (prob_union_le hp0 _ _).trans (by linarith)

/-- **Hoeffding's inequality**: let `X i` be independent, of mean zero, with values in an
interval `[l i, l i + 1]` of length `1`, and let `∑ a_i² ≤ 1`. Then
`P(∑ a_i X_i ≥ s) ≤ exp(-2 s²)` for `s ≥ 0`. -/
theorem prob_sum_ge_le (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    {X : ∀ i, α i → ℝ} {l : ι → ℝ} (hX : ∀ i ω, X i ω ∈ Set.Icc (l i) (l i + 1))
    (hmean : ∀ i, ∑ ω, p i ω * X i ω = 0) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) :
    prob p {ω | s ≤ ∑ i, a i * X i (ω i)} ≤ Real.exp (-2 * s ^ 2) := by
  have hoeff : ∀ i, ∑ ω, p i ω * Real.exp (4 * s * a i * X i ω)
      ≤ Real.exp (2 * s ^ 2 * a i ^ 2) := by
    intro i
    have hm : ∑ ω, p i ω * (4 * s * a i * X i ω) = 0 := by
      have : ∑ ω, p i ω * (4 * s * a i * X i ω) = 4 * s * a i * ∑ ω, p i ω * X i ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hmean i, mul_zero]
    rcases le_total 0 (4 * s * a i) with hc | hc
    · have := sum_mul_exp_le (hp0 i) (hp1 i) (X := fun ω => 4 * s * a i * X i ω)
        (a := 4 * s * a i * l i) (b := 4 * s * a i * (l i + 1))
        (fun ω => ⟨mul_le_mul_of_nonneg_left (hX i ω).1 hc,
          mul_le_mul_of_nonneg_left (hX i ω).2 hc⟩) hm
      refine this.trans (le_of_eq ?_)
      congr 1
      ring
    · have := sum_mul_exp_le (hp0 i) (hp1 i) (X := fun ω => 4 * s * a i * X i ω)
        (a := 4 * s * a i * (l i + 1)) (b := 4 * s * a i * l i)
        (fun ω => ⟨mul_le_mul_of_nonpos_left (hX i ω).2 hc,
          mul_le_mul_of_nonpos_left (hX i ω).1 hc⟩) hm
      refine this.trans (le_of_eq ?_)
      congr 1
      ring
  have h1 : ∀ x : ∀ i, α i,
      weight p x * Set.indicator {ω | s ≤ ∑ i, a i * X i (ω i)} (fun _ => (1 : ℝ)) x
        ≤ weight p x * (Real.exp (-4 * s ^ 2) * ∏ i, Real.exp (4 * s * a i * X i (x i))) := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp0 x)
    rw [← Real.exp_sum, ← Real.exp_add]
    by_cases hx : x ∈ {ω | s ≤ ∑ i, a i * X i (ω i)}
    · rw [Set.indicator_of_mem hx, ← Real.exp_zero]
      refine Real.exp_le_exp.2 ?_
      have hx' : s ≤ ∑ i, a i * X i (x i) := hx
      have e : ∑ i, 4 * s * a i * X i (x i) = 4 * s * ∑ i, a i * X i (x i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      nlinarith
    · rw [Set.indicator_of_notMem hx]
      exact (Real.exp_pos _).le
  rw [prob_eq]
  calc ∑ x, weight p x * Set.indicator {ω | s ≤ ∑ i, a i * X i (ω i)} (fun _ => (1 : ℝ)) x
      ≤ ∑ x, weight p x * (Real.exp (-4 * s ^ 2) * ∏ i, Real.exp (4 * s * a i * X i (x i))) :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = Real.exp (-4 * s ^ 2) * ∏ i, ∑ ω, p i ω * Real.exp (4 * s * a i * X i ω) := by
        rw [← sum_weight_mul_prod, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.exp (-4 * s ^ 2) * ∏ i, Real.exp (2 * s ^ 2 * a i ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun ω _ =>
            mul_nonneg (hp0 i ω) (Real.exp_pos _).le) fun i _ => hoeff i) (Real.exp_pos _).le
    _ = Real.exp (-4 * s ^ 2 + 2 * s ^ 2 * ∑ i, a i ^ 2) := by
        rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]
    _ ≤ Real.exp (-2 * s ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])

/-- Layer-cake bound: if `Z ≤ a + K` everywhere then
`E Z ≤ a + ∑ k < K, P(Z ≥ a + k)`. -/
theorem sum_weight_mul_le_add_sum_prob (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (Z : (∀ i, α i) → ℝ) (a : ℝ) (K : ℕ) (hK : ∀ ω, Z ω ≤ a + K) :
    ∑ ω, weight p ω * Z ω ≤ a + ∑ k ∈ range K, prob p {ω | a + k ≤ Z ω} := by
  have key : ∀ (K : ℕ) (y : ℝ), y ≤ K →
      y ≤ ∑ k ∈ range K, Set.indicator {z : ℝ | (k : ℝ) ≤ z} (fun _ => (1 : ℝ)) y := by
    intro K
    induction K with
    | zero => intro y hy; simpa using hy
    | succ K ih =>
      intro y hy
      rw [Finset.sum_range_succ]
      rcases le_or_gt y K with h | h
      · exact (ih y h).trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by simp) _))
      · have : ∀ k ∈ range (K + 1),
            Set.indicator {z : ℝ | (k : ℝ) ≤ z} (fun _ => (1 : ℝ)) y = 1 := fun k hk => by
          have hk' : (k : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          exact Set.indicator_of_mem (show (k : ℝ) ≤ y by linarith) _
        rw [← Finset.sum_range_succ, Finset.sum_congr rfl this]
        simpa using hy
  have h1 : ∀ ω, weight p ω * Z ω ≤ weight p ω * a
      + ∑ k ∈ range K, weight p ω * Set.indicator {ω | a + k ≤ Z ω} (fun _ => (1 : ℝ)) ω := by
    intro ω
    have h := key K (Z ω - a) (by linarith [hK ω])
    have e : ∀ k : ℕ, Set.indicator {z : ℝ | (k : ℝ) ≤ z} (fun _ => (1 : ℝ)) (Z ω - a)
        = Set.indicator {ω | a + k ≤ Z ω} (fun _ => (1 : ℝ)) ω := fun k => by
      by_cases hk : a + k ≤ Z ω
      · have h' : (k : ℝ) ≤ Z ω - a := by linarith
        simp [Set.indicator, hk, h']
      · have h' : ¬ (k : ℝ) ≤ Z ω - a := fun h => hk (by linarith)
        simp [Set.indicator, hk, h']
    rw [Finset.sum_congr rfl fun k _ => e k] at h
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (weight_nonneg hp0 ω)
  refine (Finset.sum_le_sum fun ω _ => h1 ω).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weight hp1, one_mul, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (prob_eq p _).symm

/-! ### Random matrices -/

section matrix

open scoped Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  {β : m × n → Type*} [∀ e, Fintype (β e)] {q : ∀ e, β e → ℝ}

/-- The matrix with entries `X (i, j) (ω (i, j))`. -/
def randMatrix (X : ∀ e : m × n, β e → ℝ) (ω : ∀ e, β e) : Matrix m n ℝ :=
  Matrix.of fun i j => X (i, j) (ω (i, j))

/-- **Tail bound for the operator norm**: let `X e` (`e : m × n`) be independent, of mean zero,
each with values in an interval `[l e, l e + 1]` of length `1`. Then
`P(‖X‖ ≥ t) ≤ 5^(|m| + |n|) exp(-t² / 8)` for `t ≥ 0`. -/
theorem prob_opNorm_ge_le (hq0 : ∀ e ω, 0 ≤ q e ω) (hq1 : ∀ e, ∑ ω, q e ω = 1)
    {X : ∀ e : m × n, β e → ℝ} {l : m × n → ℝ} (hX : ∀ e ω, X e ω ∈ Set.Icc (l e) (l e + 1))
    (hmean : ∀ e, ∑ ω, q e ω * X e ω = 0) {t : ℝ} (ht : 0 ≤ t) :
    prob q {ω | t ≤ ‖randMatrix X ω‖}
      ≤ 5 ^ (Fintype.card m + Fintype.card n) * Real.exp (-t ^ 2 / 8) := by
  classical
  have hne : (net m ×ˢ net n).Nonempty := by
    obtain ⟨c, hc, -⟩ := exists_mem_net_norm_sub_le (n := m) (u := 0) (by simp)
    obtain ⟨d, hd, -⟩ := exists_mem_net_norm_sub_le (n := n) (u := 0) (by simp)
    exact ⟨(c, d), Finset.mk_mem_product hc hd⟩
  have hsub : {ω | t ≤ ‖randMatrix X ω‖} ⊆ ⋃ c ∈ net m ×ˢ net n,
      {ω | t / 4 ≤ ∑ e : m × n, (c.1 e.1 * c.2 e.2) * X e (ω e)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hlt := (Finset.sup'_lt_iff (f := fun c : EuclideanSpace ℝ m × EuclideanSpace ℝ n =>
      ∑ e : m × n, (c.1 e.1 * c.2 e.2) * X e (ω e)) hne).2 fun c hc => hcon c hc
    have hle := l2_opNorm_le_of_net (randMatrix X ω) (M := (net m ×ˢ net n).sup' hne
      fun c => ∑ e : m × n, (c.1 e.1 * c.2 e.2) * X e (ω e)) fun v hv u hu => by
        refine le_of_eq_of_le ?_ (Finset.le_sup' (fun c : EuclideanSpace ℝ m × EuclideanSpace ℝ n
          => ∑ e : m × n, (c.1 e.1 * c.2 e.2) * X e (ω e)) (Finset.mk_mem_product hv hu))
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          simp only [randMatrix, Matrix.of_apply]
          ring
    have hω' : t ≤ ‖randMatrix X ω‖ := hω
    linarith
  have hone : ∀ c ∈ net m ×ˢ net n,
      prob q {ω | t / 4 ≤ ∑ e : m × n, (c.1 e.1 * c.2 e.2) * X e (ω e)}
        ≤ Real.exp (-t ^ 2 / 8) := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 hc
    have ha : ∑ e : m × n, (c.1 e.1 * c.2 e.2) ^ 2 ≤ 1 := by
      have e1 : ∑ e : m × n, (c.1 e.1 * c.2 e.2) ^ 2 = (∑ i, c.1 i ^ 2) * ∑ j, c.2 j ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e1]
      exact mul_le_one₀ (sum_sq_le_one_of_mem_net hc1) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (sum_sq_le_one_of_mem_net hc2)
    refine (prob_sum_ge_le hq0 hq1 hX hmean ha (by positivity)).trans (le_of_eq ?_)
    congr 1
    ring
  calc prob q {ω | t ≤ ‖randMatrix X ω‖}
      ≤ ∑ c ∈ net m ×ˢ net n,
          prob q {ω | t / 4 ≤ ∑ e : m × n, (c.1 e.1 * c.2 e.2) * X e (ω e)} :=
        (prob_mono hq0 hsub).trans (prob_biUnion_le hq0 _ _)
    _ ≤ ∑ _c ∈ net m ×ˢ net n, Real.exp (-t ^ 2 / 8) := Finset.sum_le_sum hone
    _ = ((net m).card * (net n).card : ℕ) * Real.exp (-t ^ 2 / 8) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    _ ≤ 5 ^ (Fintype.card m + Fintype.card n) * Real.exp (-t ^ 2 / 8) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [pow_add]
        exact_mod_cast Nat.mul_le_mul (card_net_le m) (card_net_le n)

/-- For `N ≥ 1` and `25 exp(-c) ≤ 1`: `25^N exp(-c N) ≤ 25 exp(-c)`. -/
theorem pow_mul_exp_le {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 25 * Real.exp (-c) ≤ 1) :
    (25 : ℝ) ^ N * Real.exp (-(c * N)) ≤ 25 * Real.exp (-c) := by
  have e : (25 : ℝ) ^ N * Real.exp (-(c * N)) = (25 * Real.exp (-c)) ^ N := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [e]
  exact pow_le_of_le_one (by positivity) hc (by omega)

theorem exp_six_gt : (387 : ℝ) < Real.exp 6 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  calc (387 : ℝ) < 2.7 ^ 6 := by norm_num
    _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6

/-- Tail bound for square matrices: `P(‖X‖ ≥ t) ≤ 25^n exp(-t² / 8)`. -/
theorem prob_opNorm_ge_le_square {β : n × n → Type*} [∀ e, Fintype (β e)] {q : ∀ e, β e → ℝ}
    (hq0 : ∀ e ω, 0 ≤ q e ω) (hq1 : ∀ e, ∑ ω, q e ω = 1)
    {X : ∀ e : n × n, β e → ℝ} {l : n × n → ℝ} (hX : ∀ e ω, X e ω ∈ Set.Icc (l e) (l e + 1))
    (hmean : ∀ e, ∑ ω, q e ω * X e ω = 0) {t : ℝ} (ht : 0 ≤ t) :
    prob q {ω | t ≤ ‖randMatrix X ω‖} ≤ 25 ^ Fintype.card n * Real.exp (-t ^ 2 / 8) := by
  refine (prob_opNorm_ge_le hq0 hq1 hX hmean ht).trans (le_of_eq ?_)
  rw [← two_mul, pow_mul]
  norm_num

/-- `P(‖X‖ ≥ 6 √n) < 1/2` for a square matrix of independent centred entries, each with values
in an interval of length `1`. -/
theorem prob_six_sqrt_le_opNorm_lt {β : n × n → Type*} [∀ e, Fintype (β e)] {q : ∀ e, β e → ℝ}
    (hq0 : ∀ e ω, 0 ≤ q e ω) (hq1 : ∀ e, ∑ ω, q e ω = 1)
    {X : ∀ e : n × n, β e → ℝ} {l : n × n → ℝ} (hX : ∀ e ω, X e ω ∈ Set.Icc (l e) (l e + 1))
    (hmean : ∀ e, ∑ ω, q e ω * X e ω = 0) (hn : 1 ≤ Fintype.card n) :
    prob q {ω | 6 * Real.sqrt (Fintype.card n) ≤ ‖randMatrix X ω‖} < 1 / 2 := by
  have hs := Real.sqrt_nonneg (Fintype.card n : ℝ)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ Fintype.card n)
  have h1 := prob_opNorm_ge_le_square hq0 hq1 hX hmean
    (show (0 : ℝ) ≤ 6 * Real.sqrt (Fintype.card n) by positivity)
  have h2 : Real.exp (-(6 * Real.sqrt (Fintype.card n)) ^ 2 / 8)
      ≤ Real.exp (-((9 / 2 : ℝ) * Fintype.card n)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h6 := exp_six_gt
  have h92 : (50 : ℝ) < Real.exp (9 / 2) := by
    have e : Real.exp 6 = Real.exp (9 / 2) * Real.exp (3 / 2) := by
      rw [← Real.exp_add]
      norm_num
    have h32 : Real.exp (3 / 2) ≤ Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by norm_num)
    have h3 : Real.exp 1 ^ 2 ≤ 7.4 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    nlinarith [Real.exp_pos (9 / 2), Real.exp_pos (3 / 2)]
  have h4 : 25 * Real.exp (-(9 / 2 : ℝ)) < 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h5 := pow_mul_exp_le hn (c := 9 / 2) (by linarith)
  have h7 : (25 : ℝ) ^ Fintype.card n * Real.exp (-(6 * Real.sqrt (Fintype.card n)) ^ 2 / 8)
      ≤ 25 ^ Fintype.card n * Real.exp (-((9 / 2 : ℝ) * Fintype.card n)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- **The median of the operator norm is `O(√n)`** (the consequence of Input `in:latala` used in
Lemma `lem:S`): let `X e` (`e : n × n`, `n` nonempty) be independent, of mean zero, each with
values in an interval of length `1`. If `P(‖X‖ ≥ M) ≥ 1/2`, in particular if `M` is a median of
`‖X‖`, then `M ≤ 6 √n`. -/
theorem median_opNorm_le {β : n × n → Type*} [∀ e, Fintype (β e)] {q : ∀ e, β e → ℝ}
    (hq0 : ∀ e ω, 0 ≤ q e ω) (hq1 : ∀ e, ∑ ω, q e ω = 1)
    {X : ∀ e : n × n, β e → ℝ} {l : n × n → ℝ} (hX : ∀ e ω, X e ω ∈ Set.Icc (l e) (l e + 1))
    (hmean : ∀ e, ∑ ω, q e ω * X e ω = 0) (hn : 1 ≤ Fintype.card n) {M : ℝ}
    (hM : 1 / 2 ≤ prob q {ω | M ≤ ‖randMatrix X ω‖}) :
    M ≤ 6 * Real.sqrt (Fintype.card n) := by
  by_contra hcon
  push Not at hcon
  have h1 := prob_six_sqrt_le_opNorm_lt hq0 hq1 hX hmean hn
  have h2 : prob q {ω | M ≤ ‖randMatrix X ω‖}
      ≤ prob q {ω | 6 * Real.sqrt (Fintype.card n) ≤ ‖randMatrix X ω‖} :=
    prob_mono hq0 fun ω hω => by
      have hω' : M ≤ ‖randMatrix X ω‖ := hω
      exact (show 6 * Real.sqrt (Fintype.card n) ≤ ‖randMatrix X ω‖ by linarith)
  linarith

/-- **The expected operator norm is `O(√n)`** (the consequence of Input `in:latala` used in
Lemma `lem:S`): let `X e` (`e : n × n`, `n` nonempty) be independent, of mean zero, each with
values in an interval of length `1`. Then `E‖X‖ ≤ 8 √n`. -/
theorem expect_opNorm_le {β : n × n → Type*} [∀ e, Fintype (β e)] {q : ∀ e, β e → ℝ}
    (hq0 : ∀ e ω, 0 ≤ q e ω) (hq1 : ∀ e, ∑ ω, q e ω = 1)
    {X : ∀ e : n × n, β e → ℝ} {l : n × n → ℝ} (hX : ∀ e ω, X e ω ∈ Set.Icc (l e) (l e + 1))
    (hmean : ∀ e, ∑ ω, q e ω * X e ω = 0) (hn : 1 ≤ Fintype.card n) :
    ∑ ω, weight q ω * ‖randMatrix X ω‖ ≤ 8 * Real.sqrt (Fintype.card n) := by
  have hs1 : 1 ≤ Real.sqrt (Fintype.card n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ Fintype.card n)
  set s := Real.sqrt (Fintype.card n : ℝ) with hs
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ ω, ‖randMatrix X ω‖ ≤ 7 * s + K := by
    refine ⟨⌈∑ ω, ‖randMatrix X ω‖⌉₊, fun ω => ?_⟩
    have h1 : ‖randMatrix X ω‖ ≤ ∑ ω, ‖randMatrix X ω‖ :=
      Finset.single_le_sum (f := fun ω => ‖randMatrix X ω‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ ω)
    have h2 := Nat.le_ceil (∑ ω, ‖randMatrix X ω‖)
    linarith
  have h1 := sum_weight_mul_le_add_sum_prob hq0 hq1 (fun ω => ‖randMatrix X ω‖) (7 * s) K hK
  have h6 := exp_six_gt
  have hc : 25 * Real.exp (-(49 / 8 : ℝ)) ≤ 1 / 9 := by
    have : Real.exp 6 ≤ Real.exp (49 / 8) := Real.exp_le_exp.2 (by norm_num)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h5 := pow_mul_exp_le hn (c := 49 / 8) (by linarith)
  have hterm : ∀ k ∈ range K, prob q {ω | 7 * s + k ≤ ‖randMatrix X ω‖}
      ≤ 1 / 9 * Real.exp (-(1 / 8 : ℝ)) ^ k := by
    intro k _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine (prob_opNorm_ge_le_square hq0 hq1 hX hmean (by positivity)).trans ?_
    have e : Real.exp (-(7 * s + k) ^ 2 / 8)
        ≤ Real.exp (-((49 / 8 : ℝ) * Fintype.card n)) * Real.exp (-(1 / 8 : ℝ)) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg hk (by linarith : (0 : ℝ) ≤ s - 1), sq_nonneg (k : ℝ)]
    calc (25 : ℝ) ^ Fintype.card n * Real.exp (-(7 * s + k) ^ 2 / 8)
        ≤ 25 ^ Fintype.card n * (Real.exp (-((49 / 8 : ℝ) * Fintype.card n))
            * Real.exp (-(1 / 8 : ℝ)) ^ k) := mul_le_mul_of_nonneg_left e (by positivity)
      _ = (25 ^ Fintype.card n * Real.exp (-((49 / 8 : ℝ) * Fintype.card n)))
            * Real.exp (-(1 / 8 : ℝ)) ^ k := by ring
      _ ≤ 1 / 9 * Real.exp (-(1 / 8 : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hr : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
    have := Real.add_one_le_exp (1 / 8 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hgeom : ∑ k ∈ range K, Real.exp (-(1 / 8 : ℝ)) ^ k ≤ 9 := by
    have h := mul_neg_geom_sum (Real.exp (-(1 / 8 : ℝ))) K
    have hpos : 0 ≤ Real.exp (-(1 / 8 : ℝ)) ^ K := by positivity
    have hsum : 0 ≤ ∑ k ∈ range K, Real.exp (-(1 / 8 : ℝ)) ^ k :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have h2 : ∑ k ∈ range K, prob q {ω | 7 * s + k ≤ ‖randMatrix X ω‖} ≤ 1 := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    linarith
  linarith

end matrix

end Erdos725Proof.Latala
