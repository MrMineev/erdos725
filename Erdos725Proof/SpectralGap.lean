import Erdos725Proof.SpectralNumeric
import Erdos725Proof.LatalaSpectral
import Erdos725Proof.FixedSupportSpectral
import Erdos725Proof.FixedSupportOrth

/-!
# Section 8, Lemma `lem:S`: the spectral gap of the leftover graph

`Spectral.spectral_gap`: for `n ≥ e¹²` and `1 ≤ m < n`, the number of `m × n` Latin rectangles
`R` whose leftover graph `B_R = (supp R)ᶜ` violates `‖A - (d/n) J‖ ≤ 4 √n ln n`
(in the form `FixedSupport.OpBound` used by Lemma `lem:M`) is at most `e^{-n ln² n} L(m, n)`.

The proof follows the paper, except that the comparison with the number `N_d` of regular
graphs (and hence Input `in:or`) is avoided: the number of bad rectangles is at most
`|𝔅| · max f`, `|𝔅| · (p^d (1-p)^m)^n ≤ P(𝔹 ∈ 𝔅)` and `L(m, n) ≥ ∏_{k<m} ((n-k)/e)^n`.
-/

open Finset Matrix LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

open Erdos725Proof.FixedSupport Erdos725Proof.Latala Erdos725Proof.Talagrand
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The leftover graph of a rectangle is bad if its spectral bound fails. -/
def BadGraph (d : ℕ) (G : Graph n) : Prop :=
  ¬ OpBound ((adj G)ᵀ - constMat (Fin n) (d / n)) (4 * Real.sqrt n * Real.log n)

theorem opBound_of_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) {c : ℝ}
    (h : ‖M‖ ≤ c) : OpBound M c := by
  intro x
  have h1 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have e : ∀ v : ι → ℝ, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ ^ 2 = v ⬝ᵥ v := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, pow_two]
  have h2 : ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ ι)‖ ≤ c * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ :=
    h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← e, ← e, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h2 2

/-- The point of the Bernoulli space attached to a graph. -/
noncomputable def graphPt (G : Graph n) : Fin n × Fin n → Bool := fun e ↦ decide (e ∈ G)

theorem graphPt_injective : Function.Injective (graphPt (n := n)) := by
  intro G H h
  ext e
  have := congrFun h e
  simpa [graphPt] using this

theorem centred_graphPt (p : ℝ) (G : Graph n) :
    centred p (fun e ↦ ind (graphPt G e)) = (adj G)ᵀ - constMat (Fin n) p := by
  ext c s
  simp [centred, graphPt, ind, adj]

theorem weight_graphPt (p : ℝ) {d : ℕ} {G : Graph n} (hG : IsRegular d G) :
    weight (fun _ : Fin n × Fin n ↦ bern p) (graphPt G)
      = (p ^ d * (1 - p) ^ (n - d)) ^ n := by
  classical
  unfold weight
  have : ∀ e : Fin n × Fin n, bern p (graphPt G e) = if e ∈ G then p else 1 - p := by
    intro e; simp [bern, graphPt]
  simp_rw [this]
  rw [prod_ite, prod_const, prod_const]
  have e1 : (univ.filter fun e : Fin n × Fin n ↦ e ∈ G) = G := by ext; simp
  have e2 : (univ.filter fun e : Fin n × Fin n ↦ e ∉ G) = Gᶜ := by ext; simp
  rw [e1, e2, hG.card_eq, hG.compl.card_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm d n,
    mul_comm (n - d) n]

theorem bern_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  unfold bern; split <;> linarith

open scoped Classical in
/-- Step (2)–(3): few bad regular graphs. -/
theorem card_bad_mul_le {d : ℕ} (hd : d ≤ n) (hn : Real.exp 12 ≤ n) :
    (((regGraphs n d).filter (BadGraph d)).card : ℝ)
        * ((d / n : ℝ) ^ d * (1 - (d / n : ℝ)) ^ (n - d)) ^ n
      ≤ Real.exp (-3 * n * Real.log n ^ 2) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  set p : ℝ := d / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast hd)
  have key := prob_bernoulli_opNorm_ge_le_exp (n := Fin n) hp0 hp1 (by simpa using hn)
  simp only [Fintype.card_fin] at key
  refine le_trans ?_ key
  set A : Set (Fin n × Fin n → Bool) :=
    {ω | 4 * Real.sqrt n * Real.log n ≤ ‖centred p fun e => ind (ω e)‖} with hA
  have hw : ∀ ω, 0 ≤ A.indicator (weight fun _ : Fin n × Fin n ↦ bern p) ω := fun ω ↦
    Set.indicator_nonneg (fun x _ ↦ weight_nonneg (fun _ b ↦ bern_nonneg hp0 hp1 b) x) ω
  unfold Talagrand.prob
  calc (((regGraphs n d).filter (BadGraph d)).card : ℝ) * (p ^ d * (1 - p) ^ (n - d)) ^ n
      = ∑ G ∈ (regGraphs n d).filter (BadGraph d),
          A.indicator (weight fun _ : Fin n × Fin n ↦ bern p) (graphPt G) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun G hG ↦ ?_
        rw [mem_filter, mem_regGraphs] at hG
        have hmem : graphPt G ∈ A := by
          show 4 * Real.sqrt n * Real.log n ≤ ‖centred p fun e => ind (graphPt G e)‖
          rw [centred_graphPt]
          by_contra hlt
          exact hG.2 (opBound_of_norm_le _ (not_le.mp hlt).le)
        rw [Set.indicator_of_mem hmem, weight_graphPt p hG.1]
    _ = ∑ ω ∈ ((regGraphs n d).filter (BadGraph d)).image graphPt,
          A.indicator (weight fun _ : Fin n × Fin n ↦ bern p) ω :=
        (sum_image fun _ _ _ _ h ↦ graphPt_injective h).symm
    _ ≤ ∑ ω, A.indicator (weight fun _ : Fin n × Fin n ↦ bern p) ω :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ ↦ hw ω

open scoped Classical in
/-- **Lemma `lem:S` (spectral gap).** For `n ≥ e¹²` and `1 ≤ m < n`, at most
`e^{-n ln² n} L(m, n)` of the `m × n` Latin rectangles have a leftover graph `B_R = (supp R)ᶜ`
with `‖A(B_R) - (d/n) J‖ > 4 √n ln n`, `d = n - m`. -/
theorem spectral_gap {m : ℕ} (hn : Real.exp 12 ≤ n) (hm1 : 1 ≤ m) (hmn : m < n) :
    ((univ.filter fun R : PRect m n ↦ IsLatin R ∧ BadGraph (n - m) (supp R)ᶜ).card : ℝ)
      ≤ Real.exp (-(n : ℝ) * Real.log n ^ 2) * Erdos725.L m n := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hL : 3 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at this; linarith
  set d := n - m with hd
  have hdn : d ≤ n := Nat.sub_le _ _
  have hnd : n - d = m := by omega
  set U : ℝ := ∏ i ∈ range m, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) with hU
  set V : ℝ := ∏ k ∈ range m, (((n - k : ℕ) : ℝ) * Real.exp (-1)) ^ n with hV
  set q : ℝ := ((d / n : ℝ) ^ d * (1 - (d / n : ℝ)) ^ (n - d)) ^ n with hq
  have hU0 : 0 ≤ U := prod_nonneg fun i _ ↦ by positivity
  have hV0 : 0 ≤ V := prod_nonneg fun i _ ↦ by positivity
  -- fibres
  have h1 : ((univ.filter fun R : PRect m n ↦ IsLatin R ∧ BadGraph d (supp R)ᶜ).card : ℝ)
      ≤ ((regGraphs n d).filter (BadGraph d)).card * U := by
    rw [card_eq_sum_card_fiberwise (f := fun R : PRect m n ↦ (supp R)ᶜ)
      (t := (regGraphs n d).filter (BadGraph d)), Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    · refine sum_le_sum fun B hB ↦ ?_
      rw [mem_filter, mem_regGraphs] at hB
      have hreg : IsRegular m Bᶜ := hnd ▸ hB.1.compl
      refine le_trans ?_ (decompCount_le hreg)
      rw [decompCount]
      exact_mod_cast card_le_card fun R hR ↦ by
        rw [mem_filter, mem_filter] at hR
        rw [mem_decomps]
        exact ⟨hR.1.2.1, by rw [← hR.2, compl_compl]⟩
    · intro R hR
      rw [mem_coe, mem_filter] at hR
      exact mem_coe.mpr <| mem_filter.mpr ⟨mem_regGraphs.mpr (isRegular_supp hR.2.1).compl, hR.2.2⟩
  have h2 := card_bad_mul_le (d := d) hdn hn
  rw [← hq] at h2
  have h3 : U ≤ Real.exp (2 * n * Real.log n ^ 2) * (q * V) := by
    have := brègman_le hm1 hmn hL
    have e : (1 - (d / n : ℝ)) = (m : ℝ) / n := by
      rw [hd, Nat.cast_sub hmn.le]; field_simp; ring
    rw [hq, e, hnd]
    exact this
  have h4 : V ≤ Erdos725.L m n := prod_le_L n m hmn.le
  have hE : Real.exp (-3 * n * Real.log n ^ 2) * Real.exp (2 * n * Real.log n ^ 2)
      = Real.exp (-(n : ℝ) * Real.log n ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  set c : ℝ := (((regGraphs n d).filter (BadGraph d)).card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  calc _ ≤ c * U := h1
    _ ≤ c * (Real.exp (2 * n * Real.log n ^ 2) * (q * V)) := mul_le_mul_of_nonneg_left h3 hc0
    _ = (c * q) * Real.exp (2 * n * Real.log n ^ 2) * V := by ring
    _ ≤ Real.exp (-3 * n * Real.log n ^ 2) * Real.exp (2 * n * Real.log n ^ 2) * V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hV0
    _ ≤ Real.exp (-(n : ℝ) * Real.log n ^ 2) * Erdos725.L m n := by
        rw [hE]; exact mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le

end Erdos725Proof.Spectral
