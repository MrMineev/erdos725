import LatinAsymptotics.Inter.Complete
import LatinAsymptotics.Inter.Switch
import LatinAsymptotics.Upper.RowPerm
import LatinAsymptotics.Upper.Uncond

/-!
# The expected number of intercalates is `O(n² log² n)`

`intercalate_log_bound`: the total number of intercalates over all Latin squares of order `n`
is at most `496 n² (1 + ln n)² L_n`.  This replaces the theorem of Kwan, Sah and Sawhney
(`O(n²)`) in the proof of the main statement.
-/

open Finset

namespace LatinAsymptotics

variable {k n : ℕ}

theorem L_pos_of_le {m n : ℕ} (h : m ≤ n) : (0 : ℝ) < Erdos725.L m n :=
  lt_of_lt_of_le (prod_pos fun i hi ↦ rowBound_pos n (n - i)
    (by have := mem_range.1 hi; omega)) (L_ge_prod_aux n m h)

theorem sum_exp_restr (hk : k + 1 ≤ n) (h4 : 4 * (k + 1) ≤ n) :
    ∑ X : Rect n n, (2 : ℝ) ^ Tn (restr hk X).1
      ≤ Real.exp ((n : ℝ) * (1 + Real.log n) ^ 2) * ((120 * k + 1) * 2 ^ (120 * k))
        * Erdos725.L n n := by
  have hLk := L_pos_of_le hk
  have h1 := sum_restr_le hk (fun Q ↦ (2 : ℝ) ^ Tn Q.1) (fun Q ↦ by positivity)
  have h2 := switch_exp (k := k) (n := n) h4
  have hE : (0 : ℝ) ≤ Real.exp ((n : ℝ) * (1 + Real.log n) ^ 2) * (Erdos725.L n n : ℝ) := by
    positivity
  refine le_of_mul_le_mul_right ?_ hLk
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hE).trans (le_of_eq ?_))
  ring

theorem sum_Tn_restr (hk : k + 1 ≤ n) (h4 : 4 * (k + 1) ≤ n) :
    Real.log 2 * ∑ X : Rect n n, (Tn (restr hk X).1 : ℝ)
      ≤ Erdos725.L n n * ((n : ℝ) * (1 + Real.log n) ^ 2 + 240 * k) := by
  set E : ℝ := Real.exp ((n : ℝ) * (1 + Real.log n) ^ 2) with hEdef
  set B : ℝ := (120 * k + 1) * 2 ^ (120 * k) with hBdef
  have hE : 0 < E := Real.exp_pos _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB : 0 < B := by positivity
  have hA : 0 < E * B := mul_pos hE hB
  have hL : (Erdos725.L n n : ℝ) = ∑ _X : Rect n n, (1 : ℝ) := by
    unfold Erdos725.L
    rw [Nat.card_eq_fintype_card]
    simp
  have hlogB : Real.log B ≤ 240 * k := by
    rw [hBdef, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 : Real.log (120 * (k : ℝ) + 1) ≤ 120 * k := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 120 * k + 1)
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 : ((120 * k : ℕ) : ℝ) * Real.log 2 ≤ 120 * k := by
      push_cast
      nlinarith
    linarith
  have hlogA : Real.log (E * B) ≤ (n : ℝ) * (1 + Real.log n) ^ 2 + 240 * k := by
    rw [Real.log_mul hE.ne' hB.ne', hEdef, Real.log_exp]
    linarith
  have hpt : ∀ X : Rect n n, Real.log 2 * (Tn (restr hk X).1 : ℝ)
      ≤ Real.log (E * B) - 1 + (2 : ℝ) ^ Tn (restr hk X).1 / (E * B) := by
    intro X
    have h := Real.add_one_le_exp (Real.log 2 * (Tn (restr hk X).1 : ℝ) - Real.log (E * B))
    rw [Real.exp_sub, Real.exp_log hA, mul_comm (Real.log 2), Real.exp_nat_mul,
      Real.exp_log (by norm_num)] at h
    linarith
  have hsum := sum_exp_restr hk h4
  calc Real.log 2 * ∑ X : Rect n n, (Tn (restr hk X).1 : ℝ)
      ≤ ∑ X : Rect n n, (Real.log (E * B) - 1 + (2 : ℝ) ^ Tn (restr hk X).1 / (E * B)) := by
        rw [mul_sum]; exact sum_le_sum fun X _ ↦ hpt X
    _ = (Real.log (E * B) - 1) * Erdos725.L n n
          + (∑ X : Rect n n, (2 : ℝ) ^ Tn (restr hk X).1) / (E * B) := by
        rw [sum_add_distrib, sum_div, hL, mul_sum]; simp
    _ ≤ (Real.log (E * B) - 1) * Erdos725.L n n + Erdos725.L n n := by
        refine add_le_add_right ?_ _
        rw [div_le_iff₀ hA]
        linarith
    _ = Erdos725.L n n * Real.log (E * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogA (Nat.cast_nonneg _)

/-- The number of columns in an intercalate of the rows `a`, `b`. -/
def pairT (X : Rect n n) (a b : Fin n) : ℕ := (Pp (X.1 a) (X.1 b)).card

theorem exists_perm_pair {a b a' b' : Fin n} (h : a ≠ b) (h' : a' ≠ b') :
    ∃ π : Equiv.Perm (Fin n), π a' = a ∧ π b' = b := by
  refine ⟨Equiv.swap (Equiv.swap a' a b') b * Equiv.swap a' a, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ h
    intro e
    have := congrArg (Equiv.swap a' a) e
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    exact h' this
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

theorem sum_pairT_eq {a b a' b' : Fin n} (h : a ≠ b) (h' : a' ≠ b') :
    ∑ X : Rect n n, (pairT X a b : ℝ) = ∑ X : Rect n n, (pairT X a' b' : ℝ) := by
  obtain ⟨π, h1, h2⟩ := exists_perm_pair h h'
  rw [← Equiv.sum_comp (permRows π) fun X ↦ (pairT X a' b' : ℝ)]
  refine sum_congr rfl fun X _ ↦ ?_
  have : pairT (permRows π X) a' b' = pairT X (π a') (π b') := rfl
  rw [this, h1, h2]

theorem Tn_restr (hk : k + 1 ≤ n) (X : Rect n n) :
    Tn (restr hk X).1 = ∑ i ∈ univ.erase (0 : Fin (k + 1)),
      pairT X (Fin.castLE hk 0) (Fin.castLE hk i) := rfl

theorem sum_Tn_eq (hk : k + 1 ≤ n) {a b : Fin n} (h : a ≠ b) :
    ∑ X : Rect n n, (Tn (restr hk X).1 : ℝ) = k * ∑ X : Rect n n, (pairT X a b : ℝ) := by
  simp_rw [Tn_restr hk, Nat.cast_sum]
  rw [sum_comm]
  have : ∀ i ∈ univ.erase (0 : Fin (k + 1)),
      ∑ X : Rect n n, (pairT X (Fin.castLE hk 0) (Fin.castLE hk i) : ℝ)
        = ∑ X : Rect n n, (pairT X a b : ℝ) := fun i hi ↦
    sum_pairT_eq (fun e ↦ (mem_erase.1 hi).1 (Fin.castLE_injective hk e).symm) h
  rw [sum_congr rfl this, sum_const, card_erase_of_mem (mem_univ _), nsmul_eq_mul]
  simp

theorem intercalates_le_sum (X : Rect n n) :
    intercalates X.1 ≤ ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      pairT X p.1 p.2 := by
  classical
  unfold intercalates
  have hc : ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), pairT X p.1 p.2
      = ((univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).sigma
          fun p ↦ Pp (X.1 p.1) (X.1 p.2)).card := by
    rw [card_sigma]; rfl
  rw [hc]
  refine card_le_card_of_injOn (fun q ↦ ⟨q.1, q.2.1⟩) ?_ ?_
  · intro q hq
    obtain ⟨h1, -, h3, h4⟩ := (mem_filter.1 (mem_coe.1 hq)).2
    exact mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩,
      mem_Pp.2 ⟨q.2.2, h4, h3.symm⟩⟩)
  · intro q hq q' hq' e
    obtain ⟨-, -, h3, -⟩ := (mem_filter.1 (mem_coe.1 hq)).2
    obtain ⟨-, -, h3', -⟩ := (mem_filter.1 (mem_coe.1 hq')).2
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨e1, e2⟩ := e
    have e3 : q.2.2 = q'.2.2 := by
      apply X.2.1 q.1.2
      rw [← h3, e2, e1, h3']
    exact Prod.ext e1 (Prod.ext e2 e3)

theorem sum_intercalates_le (hk : k + 1 ≤ n) :
    (k : ℝ) * ∑ X : Rect n n, (intercalates X.1 : ℝ)
      ≤ (n : ℝ) ^ 2 * ∑ X : Rect n n, (Tn (restr hk X).1 : ℝ) := by
  classical
  have hT0 : (0 : ℝ) ≤ ∑ X : Rect n n, (Tn (restr hk X).1 : ℝ) :=
    sum_nonneg fun X _ ↦ Nat.cast_nonneg _
  have hcard : ((univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card ≤ n ^ 2 := by
      refine (card_le_univ _).trans ?_
      simp [sq]
    exact_mod_cast this
  calc (k : ℝ) * ∑ X : Rect n n, (intercalates X.1 : ℝ)
      ≤ (k : ℝ) * ∑ X : Rect n n, ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (pairT X p.1 p.2 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun X _ ↦ ?_) (Nat.cast_nonneg _)
        exact_mod_cast intercalates_le_sum X
    _ = ∑ p ∈ univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          ∑ X : Rect n n, (Tn (restr hk X).1 : ℝ) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        rw [sum_Tn_eq hk (mem_filter.1 hp).2.ne]
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard hT0

/-- **The expected number of intercalates of a uniform Latin square is `O(n² log² n)`.** -/
theorem intercalate_log_bound (n : ℕ) :
    ∑ X : Rect n n, (intercalates X.1 : ℝ)
      ≤ 496 * (n : ℝ) ^ 2 * (1 + Real.log n) ^ 2 * Erdos725.L n n := by
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hsq : (1 : ℝ) ≤ (1 + Real.log n) ^ 2 := by nlinarith
  have hL0 : (0 : ℝ) ≤ Erdos725.L n n := Nat.cast_nonneg _
  have hL : (Erdos725.L n n : ℝ) = ∑ _X : Rect n n, (1 : ℝ) := by
    unfold Erdos725.L
    rw [Nat.card_eq_fintype_card]
    simp
  by_cases hn : n < 16
  · have h1 : ∑ X : Rect n n, (intercalates X.1 : ℝ) ≤ ∑ _X : Rect n n, (n : ℝ) ^ 3 :=
      sum_le_sum fun X _ ↦ by exact_mod_cast intercalates_le X
    simp only [sum_const, nsmul_eq_mul, mul_one] at hL h1
    rw [← hL] at h1
    have hn' : (n : ℝ) ≤ 16 := by exact_mod_cast (by omega : n ≤ 16)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (n : ℝ) ^ 3 ≤ 496 * (n : ℝ) ^ 2 * (1 + Real.log n) ^ 2 := by
      have : (n : ℝ) ^ 3 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      nlinarith [sq_nonneg (n : ℝ)]
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hL0
  · obtain ⟨k, hkdef⟩ : ∃ k, k = n / 4 - 1 := ⟨_, rfl⟩
    have hk : k + 1 ≤ n := by omega
    have h4 : 4 * (k + 1) ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    have h8 : n ≤ 8 * k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h8' : (n : ℝ) ≤ 8 * k := by exact_mod_cast h8
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    have ha := sum_intercalates_le hk
    have hb := sum_Tn_restr hk h4
    set S : ℝ := ∑ X : Rect n n, (intercalates X.1 : ℝ)
    set T : ℝ := ∑ X : Rect n n, (Tn (restr hk X).1 : ℝ)
    have hT0 : 0 ≤ T := sum_nonneg fun X _ ↦ Nat.cast_nonneg _
    have hT : T ≤ 2 * (Erdos725.L n n * ((n : ℝ) * (1 + Real.log n) ^ 2 + 240 * k)) := by
      nlinarith
    have hc : (n : ℝ) * (1 + Real.log n) ^ 2 + 240 * k ≤ 248 * k * (1 + Real.log n) ^ 2 := by
      nlinarith
    have hd : (k : ℝ) * S ≤ k * (496 * (n : ℝ) ^ 2 * (1 + Real.log n) ^ 2 * Erdos725.L n n) := by
      calc (k : ℝ) * S ≤ (n : ℝ) ^ 2 * T := ha
        _ ≤ (n : ℝ) ^ 2 * (2 * (Erdos725.L n n * (248 * k * (1 + Real.log n) ^ 2))) := by
            refine mul_le_mul_of_nonneg_left (hT.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hL0) (by norm_num)
        _ = _ := by ring
    exact le_of_mul_le_mul_left hd hk0

/-- Powers of `1 + ln n` are `o(n)`. -/
theorem one_add_log_pow_le (p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ Real.log n ∧ (1 + Real.log n) ^ p ≤ c * n := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := p)).bound
    (show (0 : ℝ) < c / 2 ^ p by positivity)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1
    (h.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨⌈a⌉₊, fun n hn ↦ ?_⟩
  have hna : a ≤ (n : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hn)
  obtain ⟨h1, h2⟩ := ha n hna
  have hl : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h2)]
    exact h2
  refine ⟨hl, ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hn0] at h1
  rw [abs_of_nonneg (by positivity)] at h1
  calc (1 + Real.log n) ^ p ≤ (2 * Real.log n) ^ p :=
        pow_le_pow_left₀ (by linarith) (by linarith) p
    _ = 2 ^ p * Real.log n ^ p := mul_pow _ _ _
    _ ≤ 2 ^ p * (c / 2 ^ p * n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = c * n := by field_simp

end LatinAsymptotics
